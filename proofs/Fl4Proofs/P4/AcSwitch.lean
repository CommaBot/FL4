/-
P4 (DESIGN.md §9), X1s, x86: **the FPU context switch keeps `Integrity` and `PasRefined`** (`switchLocalFpuOwner`,
`lazyFpuRestore`), then `archSwitchToThread`, `switchToThread`, `chooseThread`, `schedule`.

The switch saves the hardware FPU image into the previous owner's TCB and loads the new owner's saved image, so it
writes TCBs of threads outside the subject. `Integrity` still holds because `fpuOfState` (the effective FPU state,
`IntegrityFpu`) of every thread is kept: the previous owner's effective state moves from the hardware to its TCB, the
new owner's from its TCB to the hardware, and the two images are equal at that moment (`Sync`).

* `FF σ σ'`: the integrity-visible fields are kept, except that TCBs may change in their arch part (registers kept) and
  the effective FPU state is not asked (`Integrity.of_FF`, which takes it as a premise).
* The only premise kind is `FpuBankP`.
-/
import Fl4Proofs.P4.AcTcbFpu
import Fl4Proofs.P4.AcVsDel
import Fl4Proofs.P4.AcFCOps
import Fl4Proofs.P4.AcSchedIV
import Fl4Proofs.P4.AcUtReset1
import Fl4Proofs.P4.AcIpcXfer

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- A TCB changed in its arch part only, the registers kept. -/
def TcbArchUpd (ko ko' : Option KernelObject) : Prop :=
  ∃ t a', ko = some (.tcb t) ∧ ko' = some (.tcb { t with tcbArch := a' }) ∧
    a'.tcbContext.userRegs = t.tcbArch.tcbContext.userRegs

/-- Everything `Integrity` sees but the effective FPU state is kept; TCBs may change in their arch part. -/
structure FF (σ σ' : State Z) : Prop where
  kheap : ∀ x, σ'.kheap x = σ.kheap x ∨ TcbArchUpd (σ.kheap x) (σ'.kheap x)
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
  irqNode : σ'.interruptIrqNode = σ.interruptIrqNode
  irqState : σ'.interruptStates = σ.interruptStates
  rq : σ'.readyQueues = σ.readyQueues
  relq : σ'.releaseQueue = σ.releaseQueue
  mem : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory
  dev : σ'.machineState.deviceState = σ.machineState.deviceState
  asid : σ'.archState.x64AsidTable = σ.archState.x64AsidTable
  io : σ'.archState.x64AllocatedIoPorts = σ.archState.x64AllocatedIoPorts

theorem FF.refl (σ : State Z) : FF σ σ := ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem FF.trans {σ σ' σ'' : State Z} (h1 : FF σ σ') (h2 : FF σ' σ'') : FF σ σ'' := by
  refine ⟨fun x => ?_, h2.cdt.trans h1.cdt, h2.orig.trans h1.orig, h2.irqNode.trans h1.irqNode,
    h2.irqState.trans h1.irqState, h2.rq.trans h1.rq, h2.relq.trans h1.relq, h2.mem.trans h1.mem,
    h2.dev.trans h1.dev, h2.asid.trans h1.asid, h2.io.trans h1.io⟩
  rcases h1.kheap x with e1 | ⟨t, a', a1, b1, c1⟩
  · rcases h2.kheap x with e2 | u2
    · exact Or.inl (e2.trans e1)
    · rw [e1] at u2; exact Or.inr u2
  · rcases h2.kheap x with e2 | ⟨t2, a2, a2', b2, c2⟩
    · exact Or.inr ⟨t, a', a1, by rw [e2]; exact b1, c1⟩
    · rw [b1] at a2'
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at a2'
      subst a2'
      exact Or.inr ⟨t, a2, a1, b2, by simpa [c1] using c2⟩

theorem FF.vcpuAt_eq {σ σ' : State Z} (h : FF σ σ') (x : ObjRef) : vcpuAt σ' x = vcpuAt σ x := by
  unfold vcpuAt
  rcases h.kheap x with e | ⟨t, a', a, b, c⟩
  · rw [e]
  · rw [a, b]

theorem FF.pool {σ σ' : State Z} (h : FF σ σ') {x : ObjRef} {pool : BitVec 9 → Option ObjRef}
    (hy : σ.kheap x = some (.archObj (.asidPool pool))) : σ'.kheap x = some (.archObj (.asidPool pool)) := by
  rcases h.kheap x with e | ⟨t, a', a, b, c⟩
  · rw [e]; exact hy
  · rw [hy] at a; cases a

/-- **`Integrity` from an `FF` step whose effective FPU state is kept.** -/
theorem Integrity.of_FF {σ σ' : State Z} (h : FF σ σ') (hfpu : ∀ x, fpuOfState σ x = fpuOfState σ' x) :
    Integrity aag σ σ' where
  obj x := by
    rcases h.kheap x with e | ⟨t, a', a, b, c⟩
    · rw [e] <;> exact IntegrityObj.refl _ _
    · rw [a, b]
      exact Relation.ReflTransGen.single
        (IntegrityAtomic.tcbFpu (aag := aag) (activate := aag.mayActivate) (subjects := {aag.subject})
          (l := aag.objAbs x) t a' c)
  cdt q := Or.inl (by simp [cdtView, h.cdt, h.orig])
  irq i := by rw [h.irqNode, h.irqState] <;> exact IntegrityIrq.refl _ _ _ _
  rq d p := by rw [h.rq] <;> exact IntegrityRq.refl _ _ _ _
  relq := by rw [h.relq] <;> exact IntegrityRelQ.refl _ _ _ _
  mem x := .orefl (by rw [h.mem])
  dev x := .orefl (by rw [h.dev])
  asids x a := by
    unfold IntegrityAsids
    rw [h.asid]
    refine ⟨fun hh => absurd rfl hh, fun _ pool hy => ?_⟩
    have hk' := h.pool hy
    exact ⟨⟨pool, hk'⟩, fun pool' hh hne => by
      rw [hk'] at hh
      simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at hh
      exact absurd hh hne⟩
  hyp x := fun _ v hv => by rw [h.vcpuAt_eq]; exact Or.inl hv
  fpu x := fun _ => hfpu x
  io q := Or.inl (by rw [h.io])

/-! ### The hardware image, the saved image, and `Sync` -/

/-- The hardware FPU image. -/
def hwFpu (σ : State Z) : FpuState := readFpuStateVal σ.machineState.machineStateRest

/-- A thread's saved FPU image. -/
def savedFpu (σ : State Z) (t : ObjRef) : Option FpuState :=
  (tcbOf σ t).map fun x => x.tcbArch.tcbContext.userFpuState

/-- The current owner's saved image is the hardware image. -/
def Sync (σ : State Z) : Prop :=
  ∀ o, σ.archState.x64CurrentFpuOwner = some o → ∀ t, tcbOf σ o = some t →
    t.tcbArch.tcbContext.userFpuState = hwFpu σ

theorem fpuOfState_def (σ : State Z) (t : ObjRef) :
    fpuOfState σ t = (tcbOf σ t).map (fun x =>
      if σ.archState.x64CurrentFpuOwner = some t then hwFpu σ else x.tcbArch.tcbContext.userFpuState) := rfl

/-- **The effective FPU state of every thread is kept** across a change of the FPU owner from `o` to `n`: the saved images
of the threads other than the old owner are kept, the old owner's saved image is the old hardware image (when it is not
the new owner), the new owner's saved image is the new hardware image (when it is not the old owner). -/
theorem fpuOfState_final {σ σ' : State Z} (o n : Option ObjRef) (ho : σ.archState.x64CurrentFpuOwner = o)
    (hn : σ'.archState.x64CurrentFpuOwner = n)
    (H1 : ∀ t, tcbOf σ' t = none ↔ tcbOf σ t = none)
    (H2 : ∀ t, o ≠ some t → savedFpu σ' t = savedFpu σ t)
    (H3 : ∀ a, o = some a → n = some a → hwFpu σ' = hwFpu σ)
    (H4 : ∀ a, o = some a → n ≠ some a → ∀ t', tcbOf σ' a = some t' → t'.tcbArch.tcbContext.userFpuState = hwFpu σ)
    (H5 : ∀ b, n = some b → o ≠ some b → ∀ t, tcbOf σ b = some t → t.tcbArch.tcbContext.userFpuState = hwFpu σ')
    (x : ObjRef) : fpuOfState σ x = fpuOfState σ' x := by
  rw [fpuOfState_def, fpuOfState_def, ho, hn]
  cases h1 : tcbOf σ x with
  | none => have : tcbOf σ' x = none := (H1 x).2 h1; rw [this]; rfl
  | some t =>
    cases h2 : tcbOf σ' x with
    | none => exact absurd ((H1 x).1 h2) (by rw [h1]; simp)
    | some t' =>
      simp only [Option.map_some, Option.some.injEq]
      by_cases hox : o = some x
      · rw [if_pos hox]
        by_cases hnx : n = some x
        · rw [if_pos hnx]; exact (H3 x hox hnx).symm
        · rw [if_neg hnx]; exact (H4 x hox hnx t' h2).symm
      · rw [if_neg hox]
        have hs := H2 x hox
        unfold savedFpu at hs
        rw [h1, h2] at hs
        simp only [Option.map_some, Option.some.injEq] at hs
        by_cases hnx : n = some x
        · rw [if_pos hnx]; exact H5 x hnx hox t h1
        · rw [if_neg hnx]; exact hs.symm

theorem FF.tcbOf_none {σ σ' : State Z} (h : FF σ σ') (t : ObjRef) : tcbOf σ' t = none ↔ tcbOf σ t = none := by
  unfold tcbOf
  rcases h.kheap t with e | ⟨x, a', h1, h2, h3⟩
  · rw [e]
  · rw [h1, h2]; simp

/-- A step in which the integrity-visible fields are kept (TCBs may change in their arch part), `PasRefined` is kept,
and no saved image changes. -/
structure FS (aag : PASX L) (σ σ' : State Z) : Prop where
  ff : FF σ σ'
  pr : PasRefined aag σ → PasRefined aag σ'
  saved : ∀ t, savedFpu σ' t = savedFpu σ t

theorem FS.refl (aag : PASX L) (σ : State Z) : FS aag σ σ := ⟨FF.refl σ, id, fun _ => rfl⟩

theorem FS.trans {σ σ' σ'' : State Z} (h1 : FS aag σ σ') (h2 : FS aag σ' σ'') : FS aag σ σ'' :=
  ⟨h1.ff.trans h2.ff, fun h => h2.pr (h1.pr h), fun t => (h2.saved t).trans (h1.saved t)⟩

theorem FF.of_updTcb {σ : State Z} {t : ObjRef} {x : Tcb} {a' : ArchTcb}
    (hk : σ.kheap t = some (.tcb x)) (hr : a'.tcbContext.userRegs = x.tcbArch.tcbContext.userRegs) :
    FF σ (updHeap σ t (.tcb { x with tcbArch := a' })) := by
  refine ⟨fun y => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases h : y = t
  · subst h; exact Or.inr ⟨x, a', hk, by simp [updHeap], hr⟩
  · exact Or.inl (by simp [updHeap, Function.update_of_ne h])

theorem PasRefined.of_updTcbArch {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} {x : Tcb} {a' : ArchTcb}
    (hk : σ.kheap t = some (.tcb x)) : PasRefined aag (updHeap σ t (.tcb { x with tcbArch := a' })) :=
  hp.of_tcbPol hk (TcbPolEq.sub (x := x) (x' := { x with tcbArch := a' }) ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- A write of the arch part of one TCB that keeps its user context. -/
theorem FS.of_updTcb {σ : State Z} {t : ObjRef} {x : Tcb} {a' : ArchTcb}
    (hk : σ.kheap t = some (.tcb x)) (hc : a'.tcbContext = x.tcbArch.tcbContext) :
    FS aag σ (updHeap σ t (.tcb { x with tcbArch := a' })) := by
  refine ⟨FF.of_updTcb hk (by rw [hc]), fun hp => hp.of_updTcbArch hk, fun y => ?_⟩
  unfold savedFpu
  by_cases h : y = t
  · subst h; simp [tcbOf, updHeap, hk, hc]
  · rw [tcbOf_updHeap_ne σ _ h]

theorem archThreadSet_spec {f : ArchTcb → ArchTcb} {t : ObjRef} {σ : State Z} {y : Unit × State Z}
    (hy : y ∈ ((archThreadSet f t : SMonad Z Unit) σ).1) :
    ∃ x, σ.kheap t = some (.tcb x) ∧ y.2 = updHeap σ t (.tcb { x with tcbArch := f x.tcbArch }) := by
  have : (archThreadSet f t : SMonad Z Unit) = threadSet (fun x => { x with tcbArch := f x.tcbArch }) t := rfl
  rw [this] at hy
  obtain ⟨x, hk, e⟩ := threadSet_memT hy
  exact ⟨x, hk, by rw [e]⟩

/-- `FS` with the machine state kept. -/
structure FSM (aag : PASX L) (σ σ' : State Z) : Prop where
  fs : FS aag σ σ'
  mach : σ'.machineState = σ.machineState

theorem FSM.refl (aag : PASX L) (σ : State Z) : FSM aag σ σ := ⟨FS.refl _ _, rfl⟩

theorem FSM.trans {σ σ' σ'' : State Z} (h1 : FSM aag σ σ') (h2 : FSM aag σ' σ'') : FSM aag σ σ'' :=
  ⟨h1.fs.trans h2.fs, h2.mach.trans h1.mach⟩

theorem archThreadSet_FSM {f : ArchTcb → ArchTcb} (hf : ∀ a, (f a).tcbContext = a.tcbContext) {t : ObjRef}
    (σ : State Z) (y : Unit × State Z) (hy : y ∈ ((archThreadSet f t : SMonad Z Unit) σ).1) :
    FSM aag σ y.2 := by
  obtain ⟨x, hk, e⟩ := archThreadSet_spec hy
  rw [e]
  exact ⟨FS.of_updTcb hk (hf _), rfl⟩

theorem maybeM_FSM {α : Type} {g : α → SMonad Z Unit} {o : Option α}
    (h : ∀ a, o = some a → ∀ σ y, y ∈ (g a σ).1 → FSM aag σ y.2) (σ : State Z) (y : Unit × State Z)
    (hy : y ∈ ((NonDet.maybeM g o : SMonad Z Unit) σ).1) : FSM aag σ y.2 := by
  cases o with
  | none =>
    have : y = ((), σ) := hy
    subst this; exact FSM.refl _ _
  | some a => exact h a rfl σ y hy

theorem ownerModify_FSM (σ : State Z) (new : Option ObjRef) :
    FSM aag σ { σ with archState := { σ.archState with x64CurrentFpuOwner := new } } :=
  ⟨⟨⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun hp => PasRefined.of_same hp rfl rfl rfl rfl, fun _ => rfl⟩, rfl⟩

theorem maybeM_archThreadSet_arch {f : ArchTcb → ArchTcb} {o : Option ObjRef} (σ : State Z) (y : Unit × State Z)
    (hy : y ∈ ((NonDet.maybeM (archThreadSet f) o : SMonad Z Unit) σ).1) : y.2.archState = σ.archState := by
  cases o with
  | none =>
    have : y = ((), σ) := hy
    rw [this]
  | some a => exact archThreadSet_arch σ y hy

/-- **`setX64CurrentFpuOwner`**: the integrity-visible fields are kept, the owner is the new one. -/
theorem setX64CurrentFpuOwner_FSM (new : Option ObjRef) (σ : State Z) (y : Unit × State Z)
    (hy : y ∈ ((setX64CurrentFpuOwner new : SMonad Z Unit) σ).1) :
    FSM aag σ y.2 ∧ y.2.archState.x64CurrentFpuOwner = new := by
  unfold setX64CurrentFpuOwner at hy
  obtain ⟨⟨cur, s1⟩, h1, h2⟩ := bind_mem hy
  have e1 := (show (cur, s1) = (σ.archState.x64CurrentFpuOwner, σ) from h1)
  have hs1 : s1 = σ := (Prod.mk.inj e1).2
  rw [hs1] at h2
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  have F2 : FSM aag σ s2 := maybeM_FSM (aag := aag) (g := archThreadSet fun t => { t with tcbCurFpu := false })
    (fun a _ σ y hy => archThreadSet_FSM (f := fun t => { t with tcbCurFpu := false }) (t := a)
      (fun _ => rfl) σ y hy) σ (u2, s2) h3
  obtain ⟨⟨u3, s3⟩, h5, h6⟩ := bind_mem h4
  have e3 := (show (u3, s3) = ((), { s2 with archState := { s2.archState with x64CurrentFpuOwner := new } }) from h5)
  have hs3 : s3 = { s2 with archState := { s2.archState with x64CurrentFpuOwner := new } } := (Prod.mk.inj e3).2
  rw [hs3] at h6
  have F3 := ownerModify_FSM (aag := aag) s2 new
  have F4 : FSM aag { s2 with archState := { s2.archState with x64CurrentFpuOwner := new } } y.2 :=
    maybeM_FSM (aag := aag) (g := archThreadSet fun t => { t with tcbCurFpu := true })
      (fun a _ σ y hy => archThreadSet_FSM (f := fun t => { t with tcbCurFpu := true }) (t := a)
        (fun _ => rfl) σ y hy) _ y h6
  have A4 := maybeM_archThreadSet_arch (f := fun t => { t with tcbCurFpu := true }) _ y h6
  exact ⟨F2.trans (F3.trans F4), by rw [A4]⟩

/-! ### The machine operations -/

theorem machineRestLift_mem {α : Type} {f : MachineRestMonad α} {ms ms' : MachineState} {b : α}
    (hy : (b, ms') ∈ (machineRestLift f ms).1) :
    ∃ mr, (b, mr) ∈ (f ms.machineStateRest).1 ∧ ms' = { ms with machineStateRest := mr } := by
  unfold Fl4Spec.machineRestLift at hy
  simp only [Bind.bind, Pure.pure, NonDet.bind, NonDet.pure, NonDet.modify, NonDet.gets, NonDet.selectF] at hy
  simp at hy
  obtain ⟨u, hu, e⟩ := hy
  first | exact ⟨u, hu, e⟩ | exact ⟨u, hu, e.symm⟩

theorem readFpuState_val {ms : MachineState} {y : FpuState × MachineState} (h : y ∈ (readFpuState ms).1) :
    y.1 = readFpuStateVal ms.machineStateRest := by
  unfold readFpuState at h
  obtain ⟨z, hz, hy⟩ := nbind_mem h
  obtain ⟨-, e⟩ := hz
  have e' : z = ((), ms) := e
  subst e'
  obtain ⟨mr, hm, -⟩ := machineRestLift_mem (b := y.1) (ms' := y.2) hy
  have : (y.1, mr) = (readFpuStateVal ms.machineStateRest, ms.machineStateRest) := hm
  exact (Prod.mk.inj this).1

theorem writeFpuState_spec [FpuBankP] (v : FpuState) {ms : MachineState} {y : Unit × MachineState}
    (h : y ∈ (writeFpuState v ms).1) :
    y.2.underlyingMemory = ms.underlyingMemory ∧ y.2.deviceState = ms.deviceState ∧
      readFpuStateVal y.2.machineStateRest = v := by
  unfold writeFpuState at h
  obtain ⟨z, hz, hy⟩ := nbind_mem h
  obtain ⟨-, e⟩ := hz
  have e' : z = ((), ms) := e
  subst e'
  unfold machineOpLift at hy
  obtain ⟨mr, hm, e2⟩ := machineRestLift_mem (b := y.1) (ms' := y.2) hy
  have e3 : y.2 = { ms with machineStateRest := mr } := e2
  unfold ignoreFailure at hm
  split at hm
  · rename_i hE
    obtain ⟨w, hw⟩ := (FpuBankP.write v ms.machineStateRest).1
    rw [hE] at hw
    exact absurd hw (Set.notMem_empty _)
  · exact ⟨by rw [e3], by rw [e3], by rw [e3]; exact (FpuBankP.write v ms.machineStateRest).2 _ hm⟩

/-! ### Saving the hardware image into the owner's TCB -/

theorem saveFpuState_spec (o : ObjRef) (σ : State Z) (y : Unit × State Z)
    (hy : y ∈ ((saveFpuState o : SMonad Z Unit) σ).1) :
    ∃ ms' x, MachineKeep σ.machineState ms' ∧ σ.kheap o = some (.tcb x) ∧
      y.2 = { updHeap σ o (.tcb { x with tcbArch := { x.tcbArch with
        tcbContext := ⟨hwFpu σ, x.tcbArch.tcbContext.userRegs⟩ } }) with machineState := ms' } := by
  unfold saveFpuState at hy
  obtain ⟨⟨fs, s1⟩, h1, h2⟩ := bind_mem hy
  obtain ⟨ms', e1, hr⟩ := doMachineOp_mem h1
  have hfs : fs = hwFpu σ := readFpuState_val hr
  have hK : MachineKeep σ.machineState ms' := readFpuState_mkp σ.machineState (fs, ms') hr
  simp only at e1
  have hs1 : s1 = { σ with machineState := ms' } := e1
  subst hs1
  obtain ⟨x, uc', hk, hu, hk2, e2⟩ := asUser_memX h2
  have hu' : uc' = ⟨fs, (archTcbContextGet x.tcbArch).userRegs⟩ :=
    (Prod.mk.inj (show (y.1, uc') = ((), (⟨fs, (archTcbContextGet x.tcbArch).userRegs⟩ : UserContext)) from hu)).2
  subst hfs
  refine ⟨ms', x, hK, hk, ?_⟩
  rw [e2, hk2, hu']
  rfl

/-- What `saveFpuState o` does, for the proofs of the switch. -/
theorem saveFpuState_facts (hp : PasRefined aag σ) (o : ObjRef) (y : Unit × State Z)
    (hy : y ∈ ((saveFpuState o : SMonad Z Unit) σ).1) :
    (∃ x, tcbOf σ o = some x) ∧ FF σ y.2 ∧ PasRefined aag y.2 ∧ y.2.archState = σ.archState ∧
      hwFpu y.2 = hwFpu σ ∧ savedFpu y.2 o = some (hwFpu σ) ∧ (∀ t, t ≠ o → savedFpu y.2 t = savedFpu σ t) := by
  obtain ⟨ms', x, hK, hk, e⟩ := saveFpuState_spec o σ y hy
  rw [e]
  have F1 := FF.of_updTcb (σ := σ) (t := o) (x := x)
    (a' := { x.tcbArch with tcbContext := ⟨hwFpu σ, x.tcbArch.tcbContext.userRegs⟩ }) hk rfl
  have P1 := hp.of_updTcbArch (t := o) (x := x)
    (a' := { x.tcbArch with tcbContext := ⟨hwFpu σ, x.tcbArch.tcbContext.userRegs⟩ }) hk
  refine ⟨⟨x, by simp [tcbOf, hk]⟩, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · exact F1.trans ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, hK.mem, hK.dev, rfl, rfl⟩
  · exact P1.of_same rfl rfl rfl rfl
  · exact hK.fpu
  · simp [savedFpu, tcbOf, updHeap]
  · intro t ht
    unfold savedFpu
    simp [tcbOf, updHeap, Function.update_of_ne ht]


/-! ### Reading the saved image -/

theorem asUser_getFPU_spec (n : ObjRef) (σ : State Z) (y : FpuState × State Z)
    (hy : y ∈ ((asUser n getFPUState : SMonad Z FpuState) σ).1) :
    ∃ t, tcbOf σ n = some t ∧ y.1 = t.tcbArch.tcbContext.userFpuState ∧ y.2 = σ := by
  obtain ⟨t, uc', hk, hu, hk2, e2⟩ := asUser_memX hy
  have hu' : (y.1, uc') = (t.tcbArch.tcbContext.userFpuState, t.tcbArch.tcbContext) := hu
  obtain ⟨h1, h2⟩ := Prod.mk.inj hu'
  refine ⟨t, by simp [tcbOf, hk], h1, ?_⟩
  have : y.2.kheap = σ.kheap := by
    rw [hk2, h2]
    funext z
    by_cases hz : z = n
    · subst hz; simp [hk, archTcbContextSet]
    · simp [Function.update_of_ne hz]
  rw [e2, this]

/-- A machine-only step. -/
structure MK (σ σ' : State Z) : Prop where
  ms : ∃ ms', σ' = { σ with machineState := ms' }

theorem FF.of_machine {σ : State Z} {ms' : MachineState}
    (hm : ms'.underlyingMemory = σ.machineState.underlyingMemory) (hd : ms'.deviceState = σ.machineState.deviceState) :
    FF σ { σ with machineState := ms' } :=
  ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm, hd, rfl, rfl⟩

theorem tcbOf_machine (σ : State Z) (ms' : MachineState) (t : ObjRef) :
    tcbOf { σ with machineState := ms' } t = tcbOf σ t := rfl

/-! ### `switchLocalFpuOwner` -/

/-- The common prefix: enable the FPU, save the hardware image into the current owner's TCB. -/
theorem enableSave_spec [FpuBankP] {σ : State Z} (hp : PasRefined aag σ) {cur : Option ObjRef}
    (hcur : cur = σ.archState.x64CurrentFpuOwner) {u1 : Unit} {s1 : State Z}
    (h3 : (u1, s1) ∈ ((doMachineOp enableFpu : SMonad Z Unit) σ).1) {u2 : Unit} {s2 : State Z}
    (h5 : (u2, s2) ∈ ((NonDet.maybeM saveFpuState cur : SMonad Z Unit) s1).1) :
    FF σ s2 ∧ PasRefined aag s2 ∧ s2.archState = σ.archState ∧ hwFpu s2 = hwFpu σ ∧
      (∀ t, cur ≠ some t → savedFpu s2 t = savedFpu σ t) ∧ (∀ a, cur = some a → savedFpu s2 a = some (hwFpu σ)) := by
  obtain ⟨ms1, e3, hr3⟩ := doMachineOp_mem h3
  have K1 : MachineKeep σ.machineState ms1 := enableFpu_mkp σ.machineState ((u1, s1).1, ms1) hr3
  have hs1 : s1 = { σ with machineState := ms1 } := e3
  subst hs1
  have F1 : FF σ { σ with machineState := ms1 } := FF.of_machine K1.mem K1.dev
  have P1 : PasRefined aag { σ with machineState := ms1 } := PasRefined.of_same hp rfl rfl rfl rfl
  have hw1 : hwFpu ({ σ with machineState := ms1 } : State Z) = hwFpu σ := K1.fpu
  cases cur with
  | none =>
    have : (u2, s2) = ((), ({ σ with machineState := ms1 } : State Z)) := h5
    have hs2 : s2 = { σ with machineState := ms1 } := (Prod.mk.inj this).2
    subst hs2
    exact ⟨F1, P1, rfl, hw1, fun t _ => rfl, fun a ha => absurd ha (by simp)⟩
  | some a =>
    obtain ⟨hx, F2, P2, A2, W2, Sa, So⟩ := saveFpuState_facts P1 a (u2, s2) h5
    refine ⟨F1.trans F2, P2, A2, W2.trans hw1, fun t ht => ?_, fun b hb => ?_⟩
    · have hta : t ≠ a := fun e => ht (by rw [e])
      rw [So t hta]
      unfold savedFpu
      rfl
    · have : b = a := (Option.some.inj hb).symm
      subst this
      rw [Sa, hw1]

theorem savedFpu_val {σ : State Z} {a : ObjRef} {v : FpuState} (h : savedFpu σ a = some v) {t : Tcb}
    (ht : tcbOf σ a = some t) : t.tcbArch.tcbContext.userFpuState = v := by
  unfold savedFpu at h
  rw [ht] at h
  exact Option.some.inj h

set_option maxHeartbeats 800000 in
/-- **`switchLocalFpuOwner` keeps `Integrity` and `PasRefined`**: the integrity-visible fields are kept (`FF`), and the
effective FPU state of every thread is kept. -/
theorem switchLocalFpuOwner_spec [FpuBankP] (new : Option ObjRef) (σ : State Z) (hp : PasRefined aag σ)
    (y : Unit × State Z) (hy : y ∈ ((switchLocalFpuOwner new : SMonad Z Unit) σ).1) :
    FF σ y.2 ∧ PasRefined aag y.2 ∧ ∀ x, fpuOfState σ x = fpuOfState y.2 x := by
  unfold switchLocalFpuOwner at hy
  obtain ⟨⟨cur, s0⟩, h1, h2⟩ := bind_mem hy
  have e1 := (show (cur, s0) = (σ.archState.x64CurrentFpuOwner, σ) from h1)
  have hs0 : s0 = σ := (Prod.mk.inj e1).2
  have hcur : cur = σ.archState.x64CurrentFpuOwner := (Prod.mk.inj e1).1
  rw [hs0] at h2
  obtain ⟨⟨u1, s1⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨⟨u2, s2⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨F2, P2, A2, W2, Sx, Sa⟩ := enableSave_spec hp hcur h3 h5
  cases new with
  | none =>
    have h6' : y ∈ ((doMachineOp disableFpu >>= fun _ => setX64CurrentFpuOwner none : SMonad Z Unit) s2).1 := h6
    obtain ⟨⟨u3, s3⟩, h7, h8⟩ := bind_mem h6'
    have h7' : (u3, s3) ∈ ((doMachineOp disableFpu : SMonad Z Unit) s2).1 := h7
    obtain ⟨ms3, e7, hr7⟩ := doMachineOp_mem h7'
    have K3 : MachineKeep s2.machineState ms3 := disableFpu_mkp s2.machineState ((u3, s3).1, ms3) hr7
    have hs3 : s3 = { s2 with machineState := ms3 } := e7
    subst hs3
    have F3 : FF s2 { s2 with machineState := ms3 } := FF.of_machine K3.mem K3.dev
    have P3 : PasRefined aag { s2 with machineState := ms3 } := PasRefined.of_same P2 rfl rfl rfl rfl
    obtain ⟨⟨⟨F4, P4, S4⟩, M4⟩, O4⟩ := setX64CurrentFpuOwner_FSM (aag := aag) none _ y h8
    have FF' : FF σ y.2 := F2.trans (F3.trans F4)
    refine ⟨FF', P4 P3, ?_⟩
    refine fpuOfState_final (σ := σ) (σ' := y.2) cur none hcur.symm O4 (FF'.tcbOf_none) ?_ ?_ ?_ ?_
    · intro t ht
      rw [S4 t]
      show savedFpu s2 t = savedFpu σ t
      exact Sx t ht
    · intro a _ h; simp at h
    · intro a ha _ t' ht'
      have : savedFpu y.2 a = some (hwFpu σ) := by
        rw [S4 a]; exact Sa a ha
      exact savedFpu_val this ht'
    · intro b hb; simp at hb
  | some n =>
    have h6' : y ∈ ((loadFpuState n >>= fun _ => setX64CurrentFpuOwner (some n) : SMonad Z Unit) s2).1 := h6
    obtain ⟨⟨u3, s3⟩, h7, h8⟩ := bind_mem h6'
    have h7' : (u3, s3) ∈ ((loadFpuState n : SMonad Z Unit) s2).1 := h7
    unfold loadFpuState at h7'
    obtain ⟨⟨fs, s3a⟩, h9, h10⟩ := bind_mem h7'
    obtain ⟨tn, htn, hfs0, hs3a⟩ := asUser_getFPU_spec n s2 (fs, s3a) h9
    have hfs : fs = tn.tcbArch.tcbContext.userFpuState := hfs0
    have hs3a' : s3a = s2 := hs3a
    rw [hs3a'] at h10
    obtain ⟨ms4, e10, hr10⟩ := doMachineOp_mem h10
    obtain ⟨Wm, Wd, Wh⟩ := writeFpuState_spec fs (ms := s2.machineState) (y := ((u3, s3).1, ms4)) hr10
    have hs3 : s3 = { s2 with machineState := ms4 } := e10
    subst hs3
    have F3 : FF s2 { s2 with machineState := ms4 } := FF.of_machine Wm Wd
    have P3 : PasRefined aag { s2 with machineState := ms4 } := PasRefined.of_same P2 rfl rfl rfl rfl
    obtain ⟨⟨⟨F4, P4, S4⟩, M4⟩, O4⟩ := setX64CurrentFpuOwner_FSM (aag := aag) (some n) _ y h8
    have FF' : FF σ y.2 := F2.trans (F3.trans F4)
    refine ⟨FF', P4 P3, ?_⟩
    have hsv : ∀ t, savedFpu y.2 t = savedFpu s2 t := fun t => S4 t
    have hwy : hwFpu y.2 = fs := by
      have : hwFpu y.2 = hwFpu ({ s2 with machineState := ms4 } : State Z) := by
        unfold hwFpu; rw [M4]
      rw [this]; exact Wh
    refine fpuOfState_final (σ := σ) (σ' := y.2) cur (some n) hcur.symm O4 (FF'.tcbOf_none) ?_ ?_ ?_ ?_
    · intro t ht
      rw [hsv t]
      exact Sx t ht
    · intro a ha hna
      have hn : n = a := Option.some.inj hna
      subst hn
      have e1 := Sa n ha
      have : tn.tcbArch.tcbContext.userFpuState = hwFpu σ := savedFpu_val e1 htn
      rw [hwy, hfs, this]
    · intro a ha hna t' ht'
      have : savedFpu y.2 a = some (hwFpu σ) := by rw [hsv a]; exact Sa a ha
      exact savedFpu_val this ht'
    · intro b hb hob t0 ht0
      have hn : n = b := Option.some.inj hb
      subst hn
      have e1 : savedFpu s2 n = savedFpu σ n := Sx n hob
      have e2 : savedFpu s2 n = some tn.tcbArch.tcbContext.userFpuState := by
        unfold savedFpu; rw [htn]; rfl
      have e3 : savedFpu σ n = some t0.tcbArch.tcbContext.userFpuState := by
        unfold savedFpu; rw [ht0]; rfl
      rw [hwy, hfs]
      have := e2.symm.trans (e1.trans e3)
      exact (Option.some.inj this).symm

theorem PIV.ofIsFC (hm : aag.mayEditReadyQueues) {α : Type} (m : SMonad Z α) [h : IsFC m] : PIV aag m :=
  IV.ofFC hm h.fc

theorem switchLocalFpuOwner_piv [FpuBankP] (new : Option ObjRef) : PIV aag (switchLocalFpuOwner new : SMonad Z Unit) := by
  intro σ hp y hy
  obtain ⟨F, P, E⟩ := switchLocalFpuOwner_spec new σ hp y hy
  exact ⟨Integrity.of_FF F E, P⟩

theorem lazyFpuRestore_piv [FpuBankP] (t : ObjRef) : PIV aag (lazyFpuRestore t : SMonad Z Unit) := by
  unfold lazyFpuRestore
  refine PIV.bind (PIV.threadGet _ _) fun flags => ?_
  refine PIV.ite _ (fun _ => PIV.doMachineOp disableFpu_mkp) fun _ => ?_
  refine PIV.bind (PIV.gets _) fun cur => ?_
  exact PIV.ite _ (fun _ => PIV.doMachineOp enableFpu_mkp) fun _ => switchLocalFpuOwner_piv _

theorem archSwitchToThread_piv [FpuBankP] (t : ObjRef) : PIV aag (archSwitchToThread t : SMonad Z Unit) := by
  unfold archSwitchToThread
  exact PIV.bind (setVmRoot_piv t) fun _ => lazyFpuRestore_piv t

theorem archSwitchToIdleThread_piv : PIV aag (archSwitchToIdleThread : SMonad Z Unit) := by
  unfold archSwitchToIdleThread
  exact PIV.bind (PIV.gets _) fun _ => setVmRoot_piv _

theorem archPrepareNextDomain_piv [FpuBankP] : PIV aag (archPrepareNextDomain : SMonad Z Unit) :=
  switchLocalFpuOwner_piv none

theorem switchToThread_piv [FpuBankP] (hm : aag.mayEditReadyQueues) (t : ObjRef) :
    PIV aag (switchToThread t : SMonad Z Unit) := by
  unfold switchToThread
  refine PIV.bind (PIV.ofIsFC hm _) fun _ => PIV.bind (PIV.assert _) fun _ => PIV.bind (archSwitchToThread_piv t) fun _ => ?_
  exact PIV.bind (PIV.ofIsFC hm _) fun _ => PIV.ofIsFC hm _

theorem switchToIdleThread_piv (hm : aag.mayEditReadyQueues) : PIV aag (switchToIdleThread : SMonad Z Unit) := by
  unfold switchToIdleThread
  refine PIV.bind (PIV.gets _) fun _ => PIV.bind archSwitchToIdleThread_piv fun _ => PIV.ofIsFC hm _

theorem guardedSwitchTo_piv [FpuBankP] (hm : aag.mayEditReadyQueues) (t : ObjRef) :
    PIV aag (guardedSwitchTo t : SMonad Z Unit) := by
  unfold guardedSwitchTo
  refine PIV.bind (PIV.threadGet _ _) fun _ => PIV.bind (PIV.assertOpt _) fun _ => PIV.bind (PIV.gets _) fun _ => ?_
  refine PIV.bind (PIV.assert _) fun _ => PIV.bind (PIV.gets _) fun _ => PIV.bind (PIV.threadGet _ _) fun _ => ?_
  exact PIV.bind (PIV.assert _) fun _ => switchToThread_piv hm t

theorem chooseThread_piv [FpuBankP] (hm : aag.mayEditReadyQueues) : PIV aag (chooseThread : SMonad Z Unit) := by
  unfold chooseThread
  refine PIV.bind (PIV.gets _) fun _ => PIV.bind (PIV.gets _) fun _ => ?_
  exact PIV.ite _ (fun _ => switchToIdleThread_piv hm) fun _ => guardedSwitchTo_piv hm _

theorem scheduleChooseNewThread_piv [FpuBankP] (hm : aag.mayEditReadyQueues) :
    PIV aag (scheduleChooseNewThread : SMonad Z Unit) := by
  unfold scheduleChooseNewThread
  refine PIV.bind (PIV.gets _) fun _ => PIV.bind ?_ fun _ => PIV.bind (chooseThread_piv hm) fun _ => PIV.ofIsFC hm _
  exact PIV.when _ fun _ => PIV.bind archPrepareNextDomain_piv fun _ => PIV.ofIsFC hm _

theorem scheduleSwitchThreadFastfail_piv (ct it : ObjRef) (a b : Priority) :
    PIV aag (scheduleSwitchThreadFastfail ct it a b : SMonad Z Bool) := by
  unfold scheduleSwitchThreadFastfail
  exact PIV.pure _

theorem switchTail_piv [FpuBankP] (hm : aag.mayEditReadyQueues) (candidate ct it : ObjRef) (ctSchdble : Bool)
    (ctPrio targetPrio : Priority) :
    PIV aag (do
      let fastfail ← scheduleSwitchThreadFastfail ct it ctPrio targetPrio
      let curDom ← NonDet.gets fun s : State Z => s.curDomain
      let highest ← NonDet.gets fun s => decide (isHighestPrio curDom targetPrio s)
      if fastfail ∧ ¬highest then do
        tcbSchedAction tcbSchedEnqueue candidate
        setSchedulerAction .chooseNewThread
        scheduleChooseNewThread
      else if ctSchdble ∧ ctPrio = targetPrio then do
        tcbSchedAction tcbSchedAppend candidate
        setSchedulerAction .chooseNewThread
        scheduleChooseNewThread
      else do
        guardedSwitchTo candidate
        setSchedulerAction .resumeCurThread : SMonad Z Unit) := by
  refine PIV.bind (scheduleSwitchThreadFastfail_piv (aag := aag) (Z := Z) _ _ _ _) fun fastfail =>
    PIV.bind (PIV.gets _) fun curDom => PIV.bind (PIV.gets _) fun highest => ?_
  refine PIV.ite _ (fun _ => ?_) fun _ => PIV.ite _ (fun _ => ?_) fun _ => ?_
  · exact PIV.bind (PIV.ofIsFC hm _) fun _ => PIV.bind (PIV.ofIsFC hm _) fun _ => scheduleChooseNewThread_piv hm
  · exact PIV.bind (PIV.ofIsFC hm _) fun _ => PIV.bind (PIV.ofIsFC hm _) fun _ => scheduleChooseNewThread_piv hm
  · exact PIV.bind (guardedSwitchTo_piv hm _) fun _ => PIV.ofIsFC hm _

theorem scheduleSwitchThreadBranch_piv [FpuBankP] (hm : aag.mayEditReadyQueues) (candidate ct : ObjRef) (ctSchdble : Bool) :
    PIV aag (scheduleSwitchThreadBranch candidate ct ctSchdble : SMonad Z Unit) := by
  unfold scheduleSwitchThreadBranch
  refine PIV.bind (PIV.ofIsFC hm _) fun _ => PIV.bind (PIV.gets _) fun it => PIV.bind (PIV.threadGet _ _) fun tp => ?_
  refine PIV.ite _ (fun _ => PIV.bind (PIV.threadGet _ _) fun ctPrio => switchTail_piv hm candidate ct it ctSchdble ctPrio tp)
    fun _ => PIV.bind (PIV.pure _) fun ctPrio => switchTail_piv hm candidate ct it ctSchdble ctPrio tp

/-- **`schedule` keeps `Integrity` and `PasRefined`** under `mayEditReadyQueues` and `FpuBankP`. -/
theorem schedule_piv [FpuBankP] (hm : aag.mayEditReadyQueues) : PIV aag (schedule : SMonad Z Unit) := by
  unfold schedule
  refine PIV.bind (PIV.ofIsFC hm _) fun _ => PIV.bind (PIV.ofIsFC hm _) fun _ => PIV.bind (PIV.gets _) fun ct => ?_
  refine PIV.bind (PIV.gets _) fun ctSchdble => PIV.bind (PIV.gets _) fun action => ?_
  cases action with
  | resumeCurThread => exact PIV.ofIsFC hm _
  | chooseNewThread =>
    exact PIV.bind (PIV.ofIsFC hm _) fun _ => PIV.bind (scheduleChooseNewThread_piv hm) fun _ => PIV.ofIsFC hm _
  | switchThread cand =>
    exact PIV.bind (scheduleSwitchThreadBranch_piv hm cand ct ctSchdble) fun _ => PIV.ofIsFC hm _

end

end Fl4Proofs.P4
