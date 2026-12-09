/-
P4 (DESIGN.md §9), S2f, AArch64: **the end of a VCPU run and the VCPU cap arm** (FL4 Ext `vcpu::unbind` /
`complete_run`; no l4v counterpart). The run caller of the subject's VCPU, and the VCPU a thread of the subject runs,
are the subject's (`PasRefined`'s `runVcpu` / `runTcb` edges), so no S0 delta constructor is needed. The copy of the
VCPU state into the caller's buffer frame is authorised by that frame cap's `write` edge, given that its range does
not wrap (`FrameNoWrapA`, `P4/AcInvFrA`).
-/
import Fl4ProofsA64.P4.AcFinVcpu
import Fl4ProofsA64.P4.AcFinNtfn
import Fl4ProofsA64.P4.AcFinArms
import Fl4ProofsA64.P4.AcInvFrA
import Fl4ProofsA64.P4.AcUtMem

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- `complete_run`'s copy of the VCPU state into the caller's buffer frame. -/
def runFrameCopy (ct vc : ObjRef) (offset outMask : Word) : SMonad Z Unit := do
  let buf ← getCap (ct, tcbCnodeIndex 2)
  match frameRightsDev buf, stateWindow buf offset with
  | some (R, false), some (some frame) =>
    NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame vc frame outMask
  | _, _ => pure ()

/-- Both postconditions. -/
def OK (aag : PASA L) {α : Type} (m : SMonad Z α) : Prop :=
  ∀ σ, PasRefined aag σ → ∀ x ∈ (m σ).1, Integrity aag σ x.2 ∧ PasRefined aag x.2

theorem OK.bind {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (h1 : OK aag m) (h2 : ∀ a, OK aag (f a)) :
    OK aag (m >>= f) := by
  intro σ hp x hx
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  obtain ⟨I1, P1⟩ := h1 σ hp y hy
  obtain ⟨I2, P2⟩ := h2 y.1 y.2 P1 x hx'
  exact ⟨Integrity.trans I1 I2, P2⟩

/-! ## The copy into the caller's buffer frame -/

/-- A change of memory only, at addresses the subject may write. -/
theorem Integrity.of_memWriteF {σ : State Z} {ms : MachineState} (hm : MemOnly σ.machineState ms)
    (hw : ∀ x, ms.underlyingMemory x ≠ σ.machineState.underlyingMemory x → (aag.subject, Auth.write, aag.objAbs x) ∈ aag.policy) :
    Integrity aag σ { σ with machineState := ms } := by
  have R := Integrity.refl aag σ
  refine
  { obj := R.obj, cdt := R.cdt, irq := R.irq, rq := R.rq, relq := R.relq, asids := R.asids
    mem := fun x => ?_
    dev := fun x => .orefl (by simp [hm.dev])
    hyp := fun x => ?_
    fpu := fun x _ => ?_ }
  · by_cases h : ms.underlyingMemory x = σ.machineState.underlyingMemory x
    · exact .orefl h.symm
    · exact .write ⟨aag.subject, rfl, hw x h⟩
  · refine ⟨rfl, fun _ => ⟨rfl, Or.inl ?_⟩⟩
    show _ = vcpuOfState ms.vcpuState _ _ _
    rw [hm.vcpu]
    rfl
  · show _ = fpuOfState ms.fpuState _ x
    rw [hm.fpu]
    rfl

/-- The subject may write the first `1024` bytes from `frame`. -/
def WindowOk (aag : PASA L) (frame : ObjRef) : Prop :=
  ∀ k i : Nat, k < 128 → i < 8 →
    (aag.subject, Auth.write, aag.objAbs (frame + BitVec.ofNat 64 (k * wordSize) + BitVec.ofNat 64 i)) ∈ aag.policy

theorem OK.pure {α : Type} (a : α) : OK (Z := Z) aag (Pure.pure a : SMonad Z α) := by
  intro σ hp x hx
  have e := pure_mem hx
  subst e
  exact ⟨Integrity.refl _ _, hp⟩

theorem OK.same {α : Type} {m : SMonad Z α} (h : ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ) : OK aag m := by
  intro σ hp x hx
  rw [h σ x hx]
  exact ⟨Integrity.refl _ _, hp⟩

theorem OK.when {c : Prop} [Decidable c] {m : SMonad Z Unit} (h : OK aag m) : OK aag (NonDet.when c m) := by
  intro σ hp x hx
  rcases when_mem hx with g | g
  · exact h σ hp x g
  · subst g; exact ⟨Integrity.refl _ _, hp⟩

theorem OK.mapMx {α β : Type} {f : α → SMonad Z β} :
    ∀ l : List α, (∀ a ∈ l, OK aag (f a)) → OK aag (NonDet.mapMx f l)
  | [], _ => OK.pure ()
  | a :: l, h => OK.bind (h a (List.mem_cons_self ..)) fun _ =>
      OK.mapMx l fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem OK.getVcpu (vc : ObjRef) : OK (Z := Z) aag (getVcpu vc) := OK.same fun _ _ h => getVcpu_same h

theorem OK.fl4VcpuGet (vc : ObjRef) (i : Nat) : OK (Z := Z) aag (fl4VcpuGet vc i) := by
  unfold Fl4SpecA64.fl4VcpuGet
  exact OK.bind (OK.getVcpu vc) fun _ => OK.pure _

theorem OK.storeWordOffs {frame : ObjRef} (hw : WindowOk aag frame) {k : Nat} (hk : k < 128) (w : Word) :
    OK (Z := Z) aag (storeWordOffs frame k w) := by
  intro σ hp x hx
  unfold Fl4SpecA64.storeWordOffs at hx
  obtain ⟨y1, hy1, g1⟩ := bind_mem hx
  have e1 : y1 = (σ, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, g2⟩ := bind_mem g1
  obtain ⟨-, e2⟩ := hy2
  subst e2
  dsimp only at g2
  obtain ⟨y, hy, hx1⟩ := g2
  have hy' : y = (σ.machineState, σ) := hy
  subst hy'
  obtain ⟨z, hz, hx2⟩ := hx1
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨w', hw', hx3⟩ := hx2
  have hw'' : w' = ((), { σ with machineState := z.1.2 }) := by
    have : z.2 = σ := hz2
    simpa [NonDet.modify, this] using hw'
  subst hw''
  have hx3' : x = (z.1.1, { σ with machineState := z.1.2 }) := hx3
  subst hx3'
  obtain ⟨-, hm, hch⟩ := storeWord_spec (a := z.1.1) (ms' := z.1.2) hz1
  refine ⟨Integrity.of_memWriteF hm (fun a ha => ?_), hp.of_same rfl rfl rfl rfl⟩
  obtain ⟨i, hi, rfl⟩ := hch a ha
  exact hw k i hk hi

theorem idxRange_lt {a b r : Nat} (h : r ∈ idxRange a b) (hb : b < 128) (ha : a ≤ 128) : r < 128 := by
  unfold idxRange at h
  rw [List.mem_range'_1] at h
  omega

theorem OK.copyRegsToFrame {vc frame : ObjRef} (hw : WindowOk aag frame) {rs : List Nat} (h : ∀ r ∈ rs, r < 128) :
    OK (Z := Z) aag (copyRegsToFrame vc frame rs) := by
  unfold Fl4SpecA64.copyRegsToFrame
  exact OK.mapMx _ fun r hr => OK.bind (OK.fl4VcpuGet _ _) fun _ => OK.storeWordOffs hw (h r hr) _

/-- **`fl4ReadStateToFrame`** of the subject's VCPU into a window the subject may write. -/
theorem fl4ReadStateToFrame_ok {vc frame : ObjRef} (hv : aag.objAbs vc = aag.subject) (hw : WindowOk aag frame)
    (m : Word) : OK (Z := Z) aag (fl4ReadStateToFrame vc frame m) := by
  have rng : ∀ a b, b < 128 → a ≤ 128 → OK (Z := Z) aag (copyRegsToFrame vc frame (idxRange a b)) :=
    fun a b hb ha => OK.copyRegsToFrame hw fun r hr => idxRange_lt hr hb ha
  have lrs : OK (Z := Z) aag (NonDet.mapMx (fun i => do
      let w ← if i < fl4NumLrs then fl4VcpuGet vc (vrVgicLr0 + i) else pure 0
      storeWordOffs frame (vrVgicLr0 + i) w) (List.range 16)) := by
    refine OK.mapMx _ fun i hi => ?_
    have hk : vrVgicLr0 + i < 128 := by rw [List.mem_range] at hi; show 48 + i < 128; omega
    split
    · exact OK.bind (OK.fl4VcpuGet _ _) fun _ => OK.storeWordOffs hw hk _
    · exact OK.bind (OK.pure _) fun _ => OK.storeWordOffs hw hk _
  unfold fl4ReadStateToFrame
  refine OK.bind (OK.when (OK.bind (rng _ _ (by decide) (by decide)) fun _ => rng _ _ (by decide) (by decide)))
    fun _ => ?_
  refine OK.bind (OK.when (OK.bind (OK.copyRegsToFrame hw (by decide)) fun _ =>
    OK.bind (rng _ _ (by decide) (by decide)) fun _ => rng _ _ (by decide) (by decide))) fun _ => ?_
  refine OK.bind (OK.when (OK.bind (rng _ _ (by decide) (by decide)) fun _ => OK.bind (OK.getVcpu _) fun _ =>
    OK.storeWordOffs hw (by decide) _)) fun _ => ?_
  have gprs : OK (Z := Z) aag (do
      let v ← getVcpu vc
      NonDet.mapMx (fun (i, r) => do
        let w ← match v.vcpuTcb with
          | some t => asUser t (getRegister r)
          | none => pure 0
        storeWordOffs frame (64 + i) w) (List.range fl4UserRegs.length |>.zip fl4UserRegs)) := by
    intro σ hp x hx
    obtain ⟨⟨v, s⟩, hy, g⟩ := bind_mem hx
    obtain ⟨hk, es⟩ := getVcpu_mem hy
    dsimp only at hk es g
    subst es
    refine OK.mapMx _ (fun p hp' => ?_) s hp x g
    obtain ⟨i, r⟩ := p
    have hi : i < fl4UserRegs.length := List.mem_range.1 (List.of_mem_zip hp').1
    have hlen : fl4UserRegs.length ≤ 64 := by decide
    have hk64 : 64 + i < 128 := by omega
    cases ht : v.vcpuTcb with
    | none => exact OK.bind (OK.pure _) fun _ => OK.storeWordOffs hw hk64 _
    | some t =>
      have hown := hp.vcpu_tcb_owned hv hk ht
      refine OK.bind (fun σ' hp'' y hy' => asUser_owned hp'' hown hy') fun _ => OK.storeWordOffs hw hk64 _
  have G := OK.when (c := m &&& smGprs ≠ 0) gprs
  dsimp only
  split
  · refine OK.bind (OK.storeWordOffs hw (by decide) _) fun _ => OK.bind (rng _ _ (by decide) (by decide)) fun _ =>
      OK.bind (OK.mapMx _ fun r hr => ?_) fun _ => OK.bind lrs fun _ => G
    have hk : r < 128 := idxRange_lt hr (by decide) (by decide)
    split
    · exact OK.bind (OK.fl4VcpuGet _ _) fun _ => OK.storeWordOffs hw hk _
    · exact OK.bind (OK.pure _) fun _ => OK.storeWordOffs hw hk _
  · exact OK.bind (OK.when (OK.bind (OK.copyRegsToFrame hw (by decide)) fun _ => lrs)) fun _ => G

/-- A frame cap's window in a thread of the subject is writable by the subject. -/
theorem windowOk_of_cap {σ : State Z} (hp : PasRefined aag σ) {ct p : ObjRef} {R : VMRights} {sz : VMPageSize}
    {dev : Bool} {md : Option (Asid × VSpaceRef)} {offset : Word} (ht : aag.objAbs ct = aag.subject)
    (hc : capsOfState σ (ct, tcbCnodeIndex 2) = some (.archObjectCap (.frameCap p R sz dev md)))
    (hR : Rights.allowWrite ∈ R) (hno : p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)
    (h1 : ¬ offset ≥ (1 : Word) <<< pageBitsForSize sz)
    (h2 : ¬ (1 : Word) <<< pageBitsForSize sz - offset < smSize) : WindowOk aag (p + offset) := by
  intro k i hk hi
  have hb : pageBitsForSize sz < 64 := by cases sz <;> decide
  have h2n : 2 ^ pageBitsForSize sz < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hb
  have hsize : ((1 : Word) <<< pageBitsForSize sz).toNat = 2 ^ pageBitsForSize sz := by
    rw [BitVec.toNat_shiftLeft]
    simp [Nat.shiftLeft_eq]
    try exact h2n
  have ho : offset.toNat < 2 ^ pageBitsForSize sz := by
    rw [ge_iff_le, BitVec.le_def, hsize] at h1; omega
  have hs : offset.toNat + 1024 ≤ 2 ^ pageBitsForSize sz := by
    have hsm : smSize.toNat = 1024 := rfl
    rw [BitVec.lt_def, BitVec.toNat_sub, hsize, hsm] at h2
    have := offset.isLt
    omega
  have hmem : p + offset + BitVec.ofNat 64 (k * wordSize) + BitVec.ofNat 64 i ∈ ptrRange p (pageBitsForSize sz) := by
    have hws : wordSize = 8 := by decide
    have e : (p + offset + BitVec.ofNat 64 (k * wordSize) + BitVec.ofNat 64 i).toNat =
        p.toNat + offset.toNat + k * 8 + i := by
      rw [hws]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine ⟨?_, ?_⟩ <;> rw [e] <;> omega
  have := hp.objs _ _ _ (.caps (ct, tcbCnodeIndex 2) _ _ .write hc
    (show _ ∈ objRefsAc (.archObjectCap (.frameCap p R sz dev md)) from hmem)
    (show Auth.write ∈ capAuthConferred (.archObjectCap (.frameCap p R sz dev md)) from Or.inr ⟨rfl, hR⟩))
  rw [ht] at this
  exact this

theorem getCap_holderZ {σ : State Z} {ptr : CslotPtr} {y : Cap × State Z}
    (h : y ∈ ((getCap ptr : SMonad Z Cap) σ).1) : HolderOkA σ ptr.1 := by
  obtain ⟨oref, cref⟩ := ptr
  unfold getCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | cnode sz cn =>
    dsimp only at h1
    obtain ⟨y2, hy2, -⟩ := bind_mem h1
    exact Or.inr ⟨sz, cn, hk, hy2.1⟩
  | tcb t => exact Or.inl ⟨t, hk⟩
  | _ =>
    dsimp only at h1
    obtain ⟨y3, hy3, -⟩ := bind_mem h1
    simp [NonDet.fail] at hy3

/-- **The copy** `complete_run` makes into the caller's buffer frame. -/
theorem runFrameCopy_fin {σ : State Z} {ct vc : ObjRef} {offset outMask : Word} {x : Unit × State Z}
    (hp : PasRefined aag σ) (hW : FrameNoWrapA σ) (ht : aag.objAbs ct = aag.subject)
    (hv : aag.objAbs vc = aag.subject) (h : x ∈ ((runFrameCopy ct vc offset outMask : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold runFrameCopy at h
  obtain ⟨⟨c, s⟩, hy, g⟩ := bind_mem h
  have hh := getCap_holderZ hy
  obtain ⟨hc, es⟩ := getCap_memC hy
  dsimp only at hc es g
  subst es
  have idle : x = ((), s) → Integrity aag s x.2 ∧ PasRefined aag x.2 := by
    rintro rfl; exact ⟨Integrity.refl _ _, hp⟩
  cases c with
  | archObjectCap a =>
    cases a with
    | frameCap p R sz dev md =>
      cases dev with
      | true => exact idle g
      | false =>
        simp only [frameRightsDev, stateWindow] at g
        by_cases hbad : offset &&& 63 ≠ 0 ∨ offset ≥ (1 : Word) <<< pageBitsForSize sz ∨
            (1 : Word) <<< pageBitsForSize sz - offset < smSize
        · rw [if_pos hbad] at g; exact idle g
        rw [if_neg hbad] at g
        dsimp only at g
        rcases when_mem g with g' | g'
        swap
        · exact idle g'
        by_cases hR : R = vmReadWrite
        swap
        · unfold NonDet.when at g
          rw [if_neg hR] at g
          exact idle g
        have hw := windowOk_of_cap (offset := offset) hp ht hc (by rw [hR]; exact Or.inr rfl)
          (hW _ _ _ _ _ _ hh hc) (fun h => hbad (Or.inr (Or.inl h))) (fun h => hbad (Or.inr (Or.inr h)))
        exact fl4ReadStateToFrame_ok hv hw outMask s hp x g'
    | _ => exact idle g
  | _ => exact idle g

theorem FrameNoWrapA.of_onlyVcpus {σ σ' : State Z} (h : FrameNoWrapA σ) (hk : OnlyVcpus σ σ') : FrameNoWrapA σ' := by
  intro sl p R sz dev md hh hc
  have e : σ'.kheap sl.1 = σ.kheap sl.1 := by
    rcases hk sl.1 with e | ⟨v, e⟩
    · exact e
    · rcases hh with ⟨t, ht⟩ | ⟨r, cs, ht, -⟩ <;> rw [e] at ht <;> cases ht
  refine h sl p R sz dev md ?_ ?_
  · unfold HolderOkA at hh ⊢; rwa [e] at hh
  · unfold capsOfState at hc ⊢; rwa [e] at hc

/-! ## The end of a run -/

theorem fl4VcpuFlush_fin {σ : State Z} {vc : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hv : aag.objAbs vc = aag.subject) (hx : x ∈ ((fl4VcpuFlush vc : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ OnlyVcpus σ x.2 := by
  have idle : x = ((), σ) → Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ OnlyVcpus σ x.2 := by
    rintro rfl; exact ⟨Integrity.refl _ _, hp, OnlyVcpus.refl _⟩
  unfold fl4VcpuFlush at hx
  obtain ⟨y1, hy1, g1⟩ := bind_mem hx
  have e1 : y1 = (σ.archState.armCurrentVcpu, σ) := hy1
  subst e1
  dsimp only at g1
  by_cases hcur : σ.archState.armCurrentVcpu.map Prod.fst = some vc
  swap
  · unfold NonDet.when at g1
    rw [if_neg hcur] at g1
    exact idle g1
  rcases when_mem g1 with g | g
  swap
  · exact idle g
  have hc : CurVcpuOwned aag σ := by
    intro p b hpb
    rw [hpb] at hcur
    cases hcur
    exact hv
  unfold vcpuFlush at g
  obtain ⟨y2, hy2, g2⟩ := bind_mem g
  have e2 : y2 = (σ.archState.armCurrentVcpu, σ) := hy2
  subst e2
  dsimp only at g2
  rcases when_mem g2 with g3 | g3
  swap
  · exact idle g3
  obtain ⟨⟨u, s⟩, h4, g4⟩ := bind_mem g3
  cases hh : σ.archState.armCurrentVcpu with
  | none => rw [hh] at hcur; cases hcur
  | some q =>
    obtain ⟨p, b⟩ := q
    rw [hh] at h4
    obtain ⟨I1, P1, C1, Q1⟩ := VS.vcpuSave (hc p b hh) σ hp hc _ h4
    obtain ⟨I2, P2, -, K2⟩ := VS.vcpuInvalidateActive_step P1 C1 g4
    exact ⟨Integrity.trans I1 I2, P2, Q1.trans (OnlyVcpus.of_kheap K2)⟩

theorem fl4VcpuExtUpdate_fin {σ : State Z} {vc : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hv : aag.objAbs vc = aag.subject)
    (h : x ∈ ((fl4VcpuExtUpdate vc fun e => { e with runCaller := none } : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold fl4VcpuExtUpdate at h
  obtain ⟨⟨v, s⟩, hy, g⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getVcpu_mem hy
  dsimp only at hk es g
  subst es
  unfold setVcpu at g
  obtain ⟨_, _, e⟩ := setObject_memC g
  subst e
  exact ownedWrite_fin (new := .archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } })) hp hv hk
    ⟨Or.inl rfl, Or.inr rfl⟩

theorem setRunVcpuNone_fin {σ : State Z} {t : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (ht : aag.objAbs t = aag.subject) (h : x ∈ ((setRunVcpu t none : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold setRunVcpu at h
  obtain ⟨tc, hk, e⟩ := threadSet_memF h
  subst e
  exact ownedWrite_fin (new := .tcb { tc with tcbExt := { tc.tcbExt with tcbRunVcpu := none } }) hp ht hk
    ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩

theorem setThreadStateRunning_fin {σ : State Z} {t : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (ht : aag.objAbs t = aag.subject) (h : x ∈ ((setThreadState t .running : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold setThreadState at h
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem h
  obtain ⟨tc, hk, e⟩ := threadSet_memF h1
  cases e
  obtain ⟨I1, P1⟩ := ownedWrite_fin (new := .tcb { tc with tcbState := .running }) hp ht hk
    ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, fun _ h => by simp [tcbStToAuth] at h, fun _ _ _ h => by simp at h⟩
  have fr : Frame (updHeap σ t (.tcb { tc with tcbState := .running })) x.2 := by
    unfold setThreadStateAct at g
    obtain ⟨z1, hz1, g1⟩ := bind_mem g
    have e1 := (show z1 = (_, _) from hz1)
    subst e1
    obtain ⟨z2, hz2, g2⟩ := bind_mem g1
    have e2 := (show z2 = (_, _) from hz2)
    subst e2
    obtain ⟨z3, hz3, g3⟩ := bind_mem g2
    have e3 := (show z3 = (_, _) from hz3)
    subst e3
    rcases when_mem g3 with g | g
    · unfold setSchedulerAction at g
      have e : x = ((), _) := g
      subst e
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩
    · subst g
      exact Frame.refl _
  exact ⟨Integrity.trans I1 (Integrity.of_frame fr), P1.of_frameU fr⟩

/-- The VCPU a thread of the subject runs, and the run caller of the subject's VCPU, are the subject's. -/
theorem PasRefined.run_vcpu_owned {σ : State Z} (hp : PasRefined aag σ) {t vc : ObjRef} {tc : Tcb}
    (ht : aag.objAbs t = aag.subject) (hk : σ.kheap t = some (.tcb tc)) (hr : tc.tcbExt.tcbRunVcpu = some vc) :
    aag.objAbs vc = aag.subject := by
  have := hp.objs _ _ _ (.runTcb t vc ⟨tc, by simp [tcbOf, hk], hr⟩)
  rw [ht] at this
  exact (hp.wf.1 _ this).symm

theorem PasRefined.run_caller_owned {σ : State Z} (hp : PasRefined aag σ) {vc c : ObjRef} {v : Vcpu}
    (hv : aag.objAbs vc = aag.subject) (hk : σ.kheap vc = some (.archObj (.vcpu v)))
    (hr : v.vcpuExt.runCaller = some c) : aag.objAbs c = aag.subject := by
  have := hp.objs _ _ _ (.runVcpu vc c ⟨v, hk, hr⟩)
  rw [hv] at this
  exact (hp.wf.1 _ this).symm

/-- **`fl4CompleteRun`** for a thread of the subject. -/
theorem fl4CompleteRun_fin {ct : ObjRef} (ht : aag.objAbs ct = aag.subject) (stop : RunStop) (w1 w2 w3 : Word)
    {σ : State Z} (hp : PasRefined aag σ) (hW : FrameNoWrapA σ) {x : Unit × State Z}
    (hx : x ∈ ((fl4CompleteRun ct stop w1 w2 w3 : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold fl4CompleteRun getRunVcpu at hx
  obtain ⟨y, hy, g⟩ := bind_mem hx
  obtain ⟨tc, hk, e⟩ := threadGet_memF hy
  subst e
  dsimp only at g
  cases hr : tc.tcbExt.tcbRunVcpu with
  | none =>
    rw [hr] at g
    have e : x = ((), σ) := g
    subst e
    exact ⟨Integrity.refl _ _, hp⟩
  | some vc =>
    rw [hr] at g
    have hv := hp.run_vcpu_owned ht hk hr
    obtain ⟨⟨u1, s1⟩, h1, g1⟩ := bind_mem g
    obtain ⟨I1, P1, Q1⟩ := fl4VcpuFlush_fin hp hv h1
    obtain ⟨⟨v, s2⟩, h2, g2⟩ := bind_mem g1
    obtain ⟨-, es⟩ := getVcpu_mem h2
    dsimp only at es g2
    subst es
    obtain ⟨⟨u3, s3⟩, h3, g3⟩ := bind_mem g2
    have F3 : Integrity aag s2 s3 ∧ PasRefined aag s3 := by
      rcases when_mem h3 with h | h
      · exact runFrameCopy_fin (offset := v.vcpuExt.runOffset) (outMask := v.vcpuExt.runOutMask) P1
          (hW.of_onlyVcpus Q1) ht hv h
      · cases h; exact ⟨Integrity.refl _ _, P1⟩
    obtain ⟨I3, P3⟩ := F3
    obtain ⟨⟨u4, s4⟩, h4, g4⟩ := bind_mem g3
    obtain ⟨I4, P4⟩ := fl4VcpuExtUpdate_fin P3 hv h4
    obtain ⟨⟨u5, s5⟩, h5, g5⟩ := bind_mem g4
    obtain ⟨I5, P5⟩ := setRunVcpuNone_fin P4 ht h5
    obtain ⟨⟨u6, s6⟩, h6, g6⟩ := bind_mem g5
    obtain ⟨I6, P6⟩ := asUser_owned P5 ht h6
    obtain ⟨⟨u7, s7⟩, h7, g7⟩ := bind_mem g6
    obtain ⟨I7, P7⟩ := asUser_owned P6 ht h7
    obtain ⟨⟨u8, s8⟩, h8, g8⟩ := bind_mem g7
    unfold setMessageInfo at h8
    obtain ⟨I8, P8⟩ := asUser_owned P7 ht h8
    obtain ⟨⟨u9, s9⟩, h9, g9⟩ := bind_mem g8
    obtain ⟨I9, P9⟩ := asUser_owned P8 ht h9
    obtain ⟨I10, P10⟩ := setThreadStateRunning_fin P9 ht g9
    exact ⟨Integrity.trans I1 (Integrity.trans I3 (Integrity.trans I4 (Integrity.trans I5 (Integrity.trans I6
      (Integrity.trans I7 (Integrity.trans I8 (Integrity.trans I9 I10))))))), P10⟩

/-- **`fl4VcpuEndRun`** of the subject's VCPU. -/
theorem fl4VcpuEndRun_fin {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) {σ : State Z} (hp : PasRefined aag σ)
    (hW : FrameNoWrapA σ) {x : Unit × State Z} (hx : x ∈ ((fl4VcpuEndRun vc : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold fl4VcpuEndRun at hx
  obtain ⟨⟨v, s⟩, hy, g⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getVcpu_mem hy
  dsimp only at hk es g
  subst es
  cases hr : v.vcpuExt.runCaller with
  | none =>
    rw [hr] at g
    have e : x = ((), s) := g
    subst e
    exact ⟨Integrity.refl _ _, hp⟩
  | some c =>
    rw [hr] at g
    have hc := hp.run_caller_owned hv hk hr
    obtain ⟨y2, h2, g2⟩ := bind_mem g
    unfold getThreadState at h2
    obtain ⟨tc, -, e⟩ := threadGet_memF h2
    subst e
    dsimp only at g2
    split at g2
    · exact fl4CompleteRun_fin hc _ _ _ _ hp hW g2
    · obtain ⟨⟨u3, s3⟩, h3, g3⟩ := bind_mem g2
      obtain ⟨I1, P1⟩ := fl4VcpuExtUpdate_fin hp hv h3
      obtain ⟨I2, P2⟩ := setRunVcpuNone_fin P1 hc g3
      exact ⟨Integrity.trans I1 I2, P2⟩

/-- **The VCPU cap arm** of `fl4FinaliseCap`. `hW`: the loop invariant gives `FrameNoWrapA` (established at entry by
`frameNoWrap_of_entry`); `hK`: the arm keeps the loop invariant. Both are owed by `P4-FinInv`. -/
theorem vcpuArm_fin {K : State Unit → Prop} (hW : ∀ σ, K σ → FrameNoWrapA σ) (v : ObjRef)
    (hK : ∀ (σ : State Unit) final, PasRefined aag σ → K σ → aag.objAbs v = aag.subject →
      ∀ x ∈ (fl4FinaliseCap (.archObjectCap (.vcpuCap v)) final σ).1, K x.2) :
    FinArm aag K fl4FinaliseCap (.archObjectCap (.vcpuCap v)) := by
  intro σ slot hp hk _ hc ho x hx
  have hv : aag.objAbs v = aag.subject :=
    hp.cap_ref_owned ho hc (by simp [capAuthConferred, archCapAuthConferred]) (o := v)
      (by simp [objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj])
  have K' := hK σ _ hp hk hv x hx
  unfold fl4FinaliseCap at hx
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem hx
  have F1 : Integrity aag σ s ∧ PasRefined aag s := by
    rcases when_mem h1 with h | h
    · exact fl4VcpuEndRun_fin hv hp (hW σ hk) h
    · cases h; exact ⟨Integrity.refl _ _, hp⟩
  obtain ⟨I1, P1⟩ := F1
  have done : ∀ s', x = ((.nullCap, .nullCap), s') → Integrity aag s s' → PasRefined aag s' →
      Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ K x.2 ∧ ZombieOrNull x.1.1 ∧
        CapPolicyOk aag x.2 slot.1 x.1.1 ∧ CleanupOk aag x.1.2 := by
    intro s' e I P
    subst e
    exact ⟨Integrity.trans I1 I, P, K', Or.inl rfl, CapPolicyOk.nullCap _ _, CleanupOk.null⟩
  unfold finaliseCap archFinaliseCap at g
  cases hfin : decide (isFinalCap' (.archObjectCap (.vcpuCap v)) σ) with
  | false =>
    rw [hfin] at g
    exact done s (pure_mem g) (Integrity.refl _ _) P1
  | true =>
    rw [hfin] at g
    obtain ⟨⟨u2, s2⟩, h2, g2⟩ := bind_mem g
    obtain ⟨I2, P2⟩ := vcpuFinalise_fin P1 hv h2
    exact done s2 (pure_mem g2) I2 P2

end

end Fl4ProofsA64.P4
