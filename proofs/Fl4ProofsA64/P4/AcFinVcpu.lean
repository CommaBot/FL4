/-
P4 (DESIGN.md §9), S2f, AArch64: **VCPU dissociation** (`vcpu_flush`, `vcpu_invalidate_active`,
`dissociate_vcpu_tcb`, `vcpu_finalise`; l4v `ArchFinalise_AC`). Every object written is the subject's: the VCPU named
by the subject's cap, and the threads it links (`PasRefined`'s `hrefVcpu` edge). The hardware VCPU registers are
written only while the current VCPU is the subject's (`CurVcpuOwned`), so `integrity_hyp` holds for every other VCPU.
No premises.
-/
import Fl4ProofsA64.P4.AcFinObj
import Fl4ProofsA64.P4.AcUtVcpu
import Fl4ProofsA64.P4.AcUtMach
import Fl4ProofsA64.P4.AcUtIVE

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The current VCPU, if any, is the subject's. -/
def CurVcpuOwned (aag : PASA L) (σ : State Z) : Prop :=
  ∀ p b, σ.archState.armCurrentVcpu = some (p, b) → aag.objAbs p = aag.subject

/-- A change of the subject's objects, and of the VCPU hardware only while the current VCPU is the subject's. -/
theorem Integrity.of_vOwned {σ σ' : State Z} (hk : ∀ x, σ'.kheap x ≠ σ.kheap x → aag.objAbs x = aag.subject)
    (hcdt : σ'.cdt = σ.cdt) (horig : σ'.isOriginalCap = σ.isOriginalCap)
    (hirq : σ'.interruptIrqNode = σ.interruptIrqNode) (his : σ'.interruptStates = σ.interruptStates)
    (hrq : σ'.readyQueues = σ.readyQueues) (hrl : σ'.releaseQueue = σ.releaseQueue)
    (hmem : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hdev : σ'.machineState.deviceState = σ.machineState.deviceState)
    (hfpu : σ'.machineState.fpuState = σ.machineState.fpuState)
    (hat : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hnl : σ'.archState.armGicvcpuNumlistregs = σ.archState.armGicvcpuNumlistregs)
    (hcur : σ'.archState.armCurrentVcpu = σ.archState.armCurrentVcpu ∨
      (CurVcpuOwned aag σ ∧ σ'.archState.armCurrentVcpu = none))
    (hv : σ'.machineState.vcpuState = σ.machineState.vcpuState ∨ CurVcpuOwned aag σ) : Integrity aag σ σ' := by
  have same : ∀ x, aag.objAbs x ∉ ({aag.subject} : Set L) → σ'.kheap x = σ.kheap x := by
    intro x hx
    by_contra h
    exact hx (by rw [hk x h]; rfl)
  refine
  { obj := fun x => ?_
    cdt := fun q => Or.inl (by simp [cdtView, hcdt, horig])
    irq := fun i => by rw [hirq, his]; exact IntegrityIrq.refl _ _ _ _
    rq := fun d p => by rw [hrq]; exact IntegrityRq.refl _ _ _ _
    relq := by rw [hrl]; exact IntegrityRelQ.refl _ _ _ _
    mem := fun x => .orefl (by rw [hmem])
    dev := fun x => .orefl (by rw [hdev])
    asids := fun x a => ?_
    hyp := fun x => ?_
    fpu := fun x hx => ?_ }
  · by_cases he : σ'.kheap x = σ.kheap x
    · rw [he]
    · exact Relation.ReflTransGen.single (IntegrityAtomic.lrefl _ _ (show aag.objAbs x ∈ ({aag.subject} : Set L) by
        rw [hk x he]; rfl))
  · refine ⟨fun h => absurd (by rw [hat]) h, fun hn pool hy => ?_⟩
    rw [same x hn]
    refine ⟨⟨pool, hy⟩, fun pool' h hne => ?_⟩
    rw [hy] at h
    simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
    exact absurd h hne
  · refine ⟨hnl.symm, fun hn => ?_⟩
    have hvx : vcpuAt σ' x = vcpuAt σ x := by simp [vcpuAt, same x hn]
    have hc : curVcpuOf σ'.archState.armCurrentVcpu x = curVcpuOf σ.archState.armCurrentVcpu x := by
      rcases hcur with e | ⟨ho, e⟩
      · rw [e]
      · rw [e]
        cases hh : σ.archState.armCurrentVcpu with
        | none => rfl
        | some q =>
          obtain ⟨p, b⟩ := q
          have : x ≠ p := fun h => hn (by rw [h, ho p b hh]; rfl)
          simp [curVcpuOf, this]
    rw [hvx, hc, hnl]
    refine ⟨rfl, Or.inl ?_⟩
    cases hh : curVcpuOf σ.archState.armCurrentVcpu x with
    | none => cases vcpuAt σ x <;> rfl
    | some en =>
      have : σ'.machineState.vcpuState = σ.machineState.vcpuState := by
        rcases hv with e | ho
        · exact e
        · exfalso
          cases hq : σ.archState.armCurrentVcpu with
          | none => rw [hq] at hh; cases hh
          | some q =>
            obtain ⟨p, b⟩ := q
            rw [hq] at hh
            by_cases hxp : x = p
            · exact hn (by rw [hxp, ho p b hq]; rfl)
            · simp [curVcpuOf, hxp] at hh
      rw [this]
  · have : tcbOf σ' x = tcbOf σ x := by simp [tcbOf, same x hx]
    simp [fpuOfState, this, hfpu]

/-! ## Machine operations that keep memory, devices and the FPU -/

def MK3 {α : Type} (m : NonDet MachineState α) : Prop :=
  ∀ ms y, y ∈ (m ms).1 → y.2.underlyingMemory = ms.underlyingMemory ∧ y.2.deviceState = ms.deviceState ∧
    y.2.fpuState = ms.fpuState

theorem MK3.bind {α β : Type} {m : NonDet MachineState α} {f : α → NonDet MachineState β} (h1 : MK3 m)
    (h2 : ∀ a, MK3 (f a)) : MK3 (m >>= f) := by
  intro ms y hy
  obtain ⟨z, hz, hy'⟩ := nbind_mem hy
  obtain ⟨a1, b1, c1⟩ := h1 ms z hz
  obtain ⟨a2, b2, c2⟩ := h2 z.1 z.2 y hy'
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩

theorem MK3.of_keep {α : Type} {m : NonDet MachineState α} (h : MKp m) : MK3 m :=
  fun ms y hy => ⟨(h ms y hy).mem, (h ms y hy).dev, (h ms y hy).fpu⟩

theorem MK3.gets {α : Type} (f : MachineState → α) : MK3 (NonDet.gets f) := MK3.of_keep (MKp.gets f)

theorem MK3.modify (f : MachineState → MachineState) (h : ∀ s, (f s).underlyingMemory = s.underlyingMemory ∧
    (f s).deviceState = s.deviceState ∧ (f s).fpuState = s.fpuState) : MK3 (NonDet.modify f) := by
  intro ms y hy
  have : y = ((), f ms) := hy
  subst this
  exact h ms

theorem MK3.lift (f : MachineRestMonad Unit) : MK3 (machineOpLift f) :=
  MK3.of_keep fun ms y hy => machineOpLift_keep f ms y.1 y.2 hy

/-! ## Steps that keep `CurVcpuOwned` -/

/-- The only objects that change are VCPUs (so no cap slot moves). -/
def OnlyVcpus (σ σ' : State Z) : Prop :=
  ∀ q, σ'.kheap q = σ.kheap q ∨ ∃ v, σ'.kheap q = some (.archObj (.vcpu v))

theorem OnlyVcpus.refl (σ : State Z) : OnlyVcpus σ σ := fun _ => Or.inl rfl

theorem OnlyVcpus.of_kheap {σ σ' : State Z} (h : σ'.kheap = σ.kheap) : OnlyVcpus σ σ' :=
  fun _ => Or.inl (by rw [h])

theorem OnlyVcpus.trans {σ σ' σ'' : State Z} (h1 : OnlyVcpus σ σ') (h2 : OnlyVcpus σ' σ'') : OnlyVcpus σ σ'' := by
  intro q
  rcases h2 q with e | h
  · rcases h1 q with e1 | ⟨v, h⟩
    · exact Or.inl (e.trans e1)
    · exact Or.inr ⟨v, e.trans h⟩
  · exact Or.inr h

/-- From a state whose current VCPU is the subject's, `m` keeps `Integrity`, `PasRefined`, that fact, and changes
only VCPU objects. -/
def VS (aag : PASA L) {α : Type} (m : SMonad Z α) : Prop :=
  ∀ σ, PasRefined aag σ → CurVcpuOwned aag σ → ∀ x ∈ (m σ).1,
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ CurVcpuOwned aag x.2 ∧ OnlyVcpus σ x.2

theorem VS.bind {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (h1 : VS aag m) (h2 : ∀ a, VS aag (f a)) :
    VS aag (m >>= f) := by
  intro σ hp hc x hx
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  obtain ⟨I1, P1, C1, Q1⟩ := h1 σ hp hc y hy
  obtain ⟨I2, P2, C2, Q2⟩ := h2 y.1 y.2 P1 C1 x hx'
  exact ⟨Integrity.trans I1 I2, P2, C2, Q1.trans Q2⟩

theorem VS.same {α : Type} {m : SMonad Z α} (h : ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ) : VS aag m := by
  intro σ hp hc x hx
  rw [h σ x hx]
  exact ⟨Integrity.refl _ _, hp, hc, OnlyVcpus.refl _⟩

theorem VS.pure {α : Type} (a : α) : VS aag (Pure.pure a : SMonad Z α) :=
  VS.same fun _ _ h => by rw [pure_mem h]

theorem VS.gets {α : Type} (f : State Z → α) : VS aag (NonDet.gets f : SMonad Z α) :=
  VS.same fun σ x h => by
    have : x = (f σ, σ) := h
    rw [this]

theorem VS.fail {α : Type} : VS aag (NonDet.fail : SMonad Z α) := fun _ _ _ x hx => by simp [NonDet.fail] at hx

theorem VS.when {c : Prop} [Decidable c] {m : SMonad Z Unit} (h : VS aag m) : VS aag (NonDet.when c m) := by
  unfold NonDet.when
  by_cases hc : c
  · rw [if_pos hc]; exact h
  · rw [if_neg hc]; exact VS.pure ()

theorem VS.mapMx {α β : Type} {f : α → SMonad Z β} (h : ∀ a, VS aag (f a)) :
    ∀ l : List α, VS aag (NonDet.mapMx f l)
  | [] => VS.pure ()
  | a :: l => VS.bind (h a) fun _ => VS.mapMx h l

theorem VS.mapM {α β : Type} {f : α → SMonad Z β} (h : ∀ a, VS aag (f a)) :
    ∀ l : List α, VS aag (NonDet.mapM f l)
  | [] => VS.pure []
  | a :: l => by
    unfold NonDet.mapM
    exact VS.bind (h a) fun _ => VS.bind (VS.mapM h l) fun _ => VS.pure _

theorem VS.doMachineOp {α : Type} {mop : NonDet MachineState α} (hk : MK3 mop) :
    VS aag (doMachineOp mop : SMonad Z α) := by
  intro σ hp hc x hx
  obtain ⟨y, hy, hx1⟩ := hx
  have hy' : y = (σ.machineState, σ) := hy
  subst hy'
  obtain ⟨z, hz, hx2⟩ := hx1
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨w, hw, hx3⟩ := hx2
  have hw' : w = ((), { σ with machineState := z.1.2 }) := by
    have : z.2 = σ := hz2
    simpa [NonDet.modify, this] using hw
  subst hw'
  have hx3' : x = (z.1.1, { σ with machineState := z.1.2 }) := hx3
  subst hx3'
  obtain ⟨a, b, c⟩ := hk _ _ hz1
  exact ⟨Integrity.of_vOwned (fun _ h => absurd rfl h) rfl rfl rfl rfl rfl rfl a b c rfl rfl (Or.inl rfl) (Or.inr hc),
    hp.of_same rfl rfl rfl rfl, hc, OnlyVcpus.refl _⟩

theorem getVcpu_same {p : ObjRef} {σ : State Z} {x : Vcpu × State Z} (h : x ∈ ((getVcpu p : SMonad Z Vcpu) σ).1) :
    x.2 = σ := (getVcpu_mem h).2

/-- A write of the subject's object that only drops authority. -/
theorem ownedWrite_fin {σ : State Z} {p : ObjRef} {old new : KernelObject} (hp : PasRefined aag σ)
    (hown : aag.objAbs p = aag.subject) (hold : σ.kheap p = some old) (hs : ObjShrink old new) :
    Integrity aag σ (updHeap σ p new) ∧ PasRefined aag (updHeap σ p new) :=
  ⟨Integrity.of_ownedUpd σ p new hown, hp.of_shrink hold hs⟩

/-- An update of the subject's VCPU that keeps its links. -/
theorem VS.vcpuUpdate {vr : ObjRef} {f : Vcpu → Vcpu} (hown : aag.objAbs vr = aag.subject)
    (hf : ∀ v, (f v).vcpuTcb = v.vcpuTcb ∧ (f v).vcpuExt.runCaller = v.vcpuExt.runCaller) :
    VS (Z := Z) aag (vcpuUpdate vr f) := by
  intro σ hp hc x hx
  unfold Fl4SpecA64.vcpuUpdate at hx
  obtain ⟨⟨v, s⟩, hy, h1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getVcpu_mem hy
  dsimp only at hk es h1
  subst es
  unfold setVcpu at h1
  obtain ⟨_, _, e⟩ := setObject_memC h1
  subst e
  obtain ⟨I, P⟩ := ownedWrite_fin (new := .archObj (.vcpu (f v))) hp hown hk
    ⟨Or.inl (hf v).1, Or.inl (hf v).2⟩
  refine ⟨I, P, hc, fun q => ?_⟩
  by_cases hq : q = vr
  · exact Or.inr ⟨f v, by subst hq; simp [updHeap]⟩
  · exact Or.inl (by simp [updHeap, Function.update_of_ne hq])

theorem VS.vcpuSaveReg {vr : ObjRef} (hown : aag.objAbs vr = aag.subject) (reg : VCPUReg) :
    VS (Z := Z) aag (vcpuSaveReg vr reg) := by
  unfold Fl4SpecA64.vcpuSaveReg
  exact VS.bind (VS.doMachineOp (MK3.gets _)) fun _ => VS.vcpuUpdate hown fun _ => ⟨rfl, rfl⟩

/-- Closes `MK3` goals of the machine operations the VCPU code uses. -/
macro "mk3" : tactic => `(tactic| repeat' first
  | exact MK3.lift _
  | exact MK3.gets _
  | refine MK3.modify _ (fun _ => ⟨rfl, rfl, rfl⟩)
  | refine MK3.bind ?_ (fun _ => ?_))

/-- Closes `VS` goals made of binds, guards, loops, register saves and machine operations. -/
macro "vsteps" h:ident : tactic => `(tactic| repeat' first
  | (refine VS.doMachineOp ?_
     unfold getGicVcpuCtrlHcr getGicVcpuCtrlVmcr getGicVcpuCtrlApr getGicVcpuCtrlLr readVCPUHardwareReg
       writeVCPUHardwareReg setGicVcpuCtrlHcr setSCTLR writeTCR setHCR enableFpuEL01 checkExportArchTimer
       maskInterrupt dsb isb
     mk3
     done)
  | (refine VS.doMachineOp ?_; mk3; done)
  | exact VS.pure _
  | exact VS.gets _
  | exact VS.fail
  | exact VS.vcpuSaveReg $h _
  | exact VS.vcpuUpdate $h (fun _ => ⟨rfl, rfl⟩)
  | refine VS.when ?_
  | refine VS.mapM (fun _ => ?_) _
  | refine VS.mapMx (fun _ => ?_) _
  | refine VS.bind ?_ (fun _ => ?_))

theorem VS.vcpuSave {vr : ObjRef} {active : Bool} (hown : aag.objAbs vr = aag.subject) :
    VS (Z := Z) aag (vcpuSave (some (vr, active))) := by
  unfold Fl4SpecA64.vcpuSave disableVirtTimer vcpuSaveRegRange vgicUpdateLr vgicUpdate
  dsimp only
  vsteps hown

theorem VS.vcpuDisableNone : VS (Z := Z) aag (vcpuDisable none) := by
  unfold vcpuDisable disableVirtTimer
  dsimp only
  have h : True := True.intro
  vsteps h

/-! ## Steps that keep the heap -/

def KHeapKeep {α : Type} (m : SMonad Z α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, x.2.kheap = σ.kheap

theorem KHeapKeep.bind {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (h1 : KHeapKeep m)
    (h2 : ∀ a, KHeapKeep (f a)) : KHeapKeep (m >>= f) := by
  intro σ x hx
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (h2 y.1 y.2 x hx').trans (h1 σ y hy)

theorem KHeapKeep.pure {α : Type} (a : α) : KHeapKeep (Pure.pure a : SMonad Z α) :=
  fun _ _ h => by rw [pure_mem h]

theorem KHeapKeep.doMachineOp {α : Type} (mop : NonDet MachineState α) :
    KHeapKeep (doMachineOp mop : SMonad Z α) := by
  intro σ x hx
  obtain ⟨y, hy, hx1⟩ := hx
  have hy' : y = (σ.machineState, σ) := hy
  subst hy'
  obtain ⟨z, hz, hx2⟩ := hx1
  obtain ⟨-, hz2⟩ := hz
  obtain ⟨w, hw, hx3⟩ := hx2
  have hw' : w = ((), { σ with machineState := z.1.2 }) := by
    have : z.2 = σ := hz2
    simpa [NonDet.modify, this] using hw
  subst hw'
  have hx3' : x = (z.1.1, { σ with machineState := z.1.2 }) := hx3
  subst hx3'
  rfl

theorem vcpuDisableNone_kheap : KHeapKeep (Z := Z) (vcpuDisable none) := by
  unfold vcpuDisable disableVirtTimer
  dsimp only
  repeat' first
    | exact KHeapKeep.doMachineOp _
    | exact KHeapKeep.pure _
    | refine KHeapKeep.bind ?_ (fun _ => ?_)

/-- `vcpu_flush` while the current VCPU is the subject's. -/
theorem VS.vcpuInvalidateActive_step {σ : State Z} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hc : CurVcpuOwned aag σ) (h : x ∈ ((vcpuInvalidateActive : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ CurVcpuOwned aag x.2 ∧ x.2.kheap = σ.kheap := by
  have clear : ∀ (s : State Z) (y : Unit × State Z), PasRefined aag s → CurVcpuOwned aag s →
      y ∈ ((NonDet.modify fun s : State Z => { s with archState := { s.archState with armCurrentVcpu := none } } :
        SMonad Z Unit) s).1 →
      Integrity aag s y.2 ∧ PasRefined aag y.2 ∧ CurVcpuOwned aag y.2 ∧ y.2.kheap = s.kheap := by
    intro s y hps hcs hy
    have e : y = ((), { s with archState := { s.archState with armCurrentVcpu := none } }) := hy
    subst e
    exact ⟨Integrity.of_vOwned (fun _ h => absurd rfl h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Or.inr ⟨hcs, rfl⟩) (Or.inl rfl), hps.of_same rfl rfl rfl rfl, fun _ _ h => (by cases h), rfl⟩
  unfold vcpuInvalidateActive at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ.archState.armCurrentVcpu, σ) := hy1
  subst e1
  dsimp only at h1
  cases hcur : σ.archState.armCurrentVcpu with
  | none => rw [hcur] at h1; exact clear σ x hp hc h1
  | some q =>
    obtain ⟨p, b⟩ := q
    cases b with
    | false => rw [hcur] at h1; exact clear σ x hp hc h1
    | true =>
      rw [hcur] at h1
      obtain ⟨⟨u, s⟩, h2, h3⟩ := bind_mem h1
      obtain ⟨I, P, C, -⟩ := VS.vcpuDisableNone (aag := aag) σ hp hc _ h2
      have K := vcpuDisableNone_kheap σ _ h2
      obtain ⟨I2, P2, C2, K2⟩ := clear s x P C h3
      exact ⟨Integrity.trans I I2, P2, C2, K2.trans K⟩

/-- `asUser` on a thread of the subject. -/
theorem asUser_owned {α : Type} {σ : State Z} {t : ObjRef} {f : UserMonad α} {x : α × State Z}
    (hp : PasRefined aag σ) (hown : aag.objAbs t = aag.subject) (h : x ∈ ((asUser t f : SMonad Z α) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold asUser at h
  obtain ⟨⟨tc, s1⟩, h1, g1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getsTheTcb_mem h1
  dsimp only at hk es g1
  subst es
  obtain ⟨y2, hy2, g2⟩ := bind_mem g1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨⟨a, uc⟩, s3⟩, hy3, g3⟩ := bind_mem g2
  have es3 : s3 = s1 := hy3.2
  subst es3
  dsimp only at g3
  obtain ⟨y4, hy4, g4⟩ := bind_mem g3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨⟨u5, s5⟩, hy5, g5⟩ := bind_mem g4
  obtain ⟨_, _, e5⟩ := setObject_memC hy5
  cases e5
  have e := pure_mem g5
  subst e
  exact ownedWrite_fin (new := .tcb { tc with tcbArch := archTcbContextSet uc tc.tcbArch }) hp hown hk
    ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩

/-- **`dissociateVcpuTcb`** of the subject's VCPU and thread. -/
theorem dissociateVcpuTcb_fin {σ : State Z} {vr t : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hv : aag.objAbs vr = aag.subject) (ht : aag.objAbs t = aag.subject)
    (h : x ∈ ((dissociateVcpuTcb vr t : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold dissociateVcpuTcb archThreadGet at h
  obtain ⟨y1, hy1, g1⟩ := bind_mem h
  obtain ⟨⟨tc0, s0⟩, hz, hz'⟩ := bind_mem hy1
  obtain ⟨-, es0⟩ := getsTheTcb_mem hz
  dsimp only at es0 hz'
  subst es0
  have e1 := pure_mem hz'
  subst e1
  dsimp only at g1
  obtain ⟨⟨v, s2⟩, hy2, g2⟩ := bind_mem g1
  obtain ⟨hkv, es2⟩ := getVcpu_mem hy2
  dsimp only at hkv es2 g2
  subst es2
  obtain ⟨y3, hy3, g3⟩ := bind_mem g2
  obtain ⟨-, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, g4⟩ := bind_mem g3
  have e4 : y4 = (s2.archState.armCurrentVcpu, s2) := hy4
  subst e4
  dsimp only at g4
  obtain ⟨⟨u5, s5⟩, hy5, g5⟩ := bind_mem g4
  have A : Integrity aag s2 s5 ∧ PasRefined aag s5 ∧ s5.kheap = s2.kheap := by
    unfold NonDet.when at hy5
    by_cases hcur : ∃ a, s2.archState.armCurrentVcpu = some (vr, a)
    · rw [if_pos hcur] at hy5
      have hc : CurVcpuOwned aag s2 := by
        intro p b hpb
        obtain ⟨a, ha⟩ := hcur
        rw [ha] at hpb
        cases hpb
        exact hv
      obtain ⟨I, P, -, K⟩ := VS.vcpuInvalidateActive_step hp hc hy5
      exact ⟨I, P, K⟩
    · rw [if_neg hcur] at hy5
      have e : (u5, s5) = ((), s2) := hy5
      cases e
      exact ⟨Integrity.refl _ _, hp, rfl⟩
  obtain ⟨I1, P1, K1⟩ := A
  obtain ⟨⟨u6, s6⟩, hy6, g6⟩ := bind_mem g5
  unfold archThreadSet at hy6
  obtain ⟨⟨tc, s7⟩, hz7, g7⟩ := bind_mem hy6
  obtain ⟨hk7, es7⟩ := getsTheTcb_mem hz7
  dsimp only at hk7 es7 g7
  subst es7
  obtain ⟨_, _, e6⟩ := setObject_memC g7
  cases e6
  obtain ⟨I2, P2⟩ := ownedWrite_fin (new := .tcb { tc with tcbArch := { tc.tcbArch with tcbVcpu := none } }) P1 ht hk7
    ⟨rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  obtain ⟨⟨u8, s8⟩, hy8, g8⟩ := bind_mem g6
  unfold setVcpu at hy8
  obtain ⟨_, _, e8⟩ := setObject_memC hy8
  cases e8
  have hne : vr ≠ t := by
    intro e
    rw [← e, K1, hkv] at hk7
    cases hk7
  have hkv' : (updHeap s7 t (.tcb { tc with tcbArch := { tc.tcbArch with tcbVcpu := none } })).kheap vr =
      some (.archObj (.vcpu v)) := by
    simp [updHeap, Function.update_of_ne hne, K1, hkv]
  obtain ⟨I3, P3⟩ := ownedWrite_fin (new := .archObj (.vcpu { v with vcpuTcb := none })) P2 hv hkv'
    ⟨Or.inr rfl, Or.inl rfl⟩
  obtain ⟨I4, P4⟩ := asUser_owned P3 ht g8
  exact ⟨Integrity.trans I1 (Integrity.trans I2 (Integrity.trans I3 I4)), P4⟩

/-- A VCPU of the subject links only threads of the subject. -/
theorem PasRefined.vcpu_tcb_owned {σ : State Z} (hp : PasRefined aag σ) {vr t : ObjRef} {v : Vcpu}
    (hv : aag.objAbs vr = aag.subject) (hk : σ.kheap vr = some (.archObj (.vcpu v))) (ht : v.vcpuTcb = some t) :
    aag.objAbs t = aag.subject := by
  have := hp.objs _ _ _ (.hrefVcpu vr t ⟨v, hk, ht⟩)
  rw [hv] at this
  exact (hp.wf.1 _ this).symm

/-- **`vcpuFinalise`** of the subject's VCPU. -/
theorem vcpuFinalise_fin {σ : State Z} {vr : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hv : aag.objAbs vr = aag.subject) (h : x ∈ ((vcpuFinalise vr : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold vcpuFinalise at h
  obtain ⟨⟨v, s⟩, hy, g⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getVcpu_mem hy
  dsimp only at hk es g
  subst es
  cases ht : v.vcpuTcb with
  | none =>
    rw [ht] at g
    have e : x = ((), s) := g
    subst e
    exact ⟨Integrity.refl _ _, hp⟩
  | some t =>
    rw [ht] at g
    exact dissociateVcpuTcb_fin hp hv (hp.vcpu_tcb_owned hv hk ht) g

end

end Fl4ProofsA64.P4
