/-
P4 (DESIGN.md §9), S3b, AArch64: **`vcpuFlushIfCurrent`** keeps `Integrity ∧ PasRefined` (S2c's `hFlush` hook; l4v
`vcpu_flush_if_current` is not in l4v's access-control proofs, whose `vcpu_switch` argument is `integrity_hyp`).

The flush of a thread's VCPU `v` (current on this CPU) saves the hardware registers into `v`, turns the VCPU off on
the hardware (`vcpuDisable`) and clears `armCurrentVcpu`. Relative to the entry state:
* only the object `v` changes: still a VCPU, with the same TCB link and run-caller (`vcpuUpdate` rewrites registers and
  the GIC interface), so `StateObjsToPolicy` is unchanged (`PasRefined.of_vcpuKeep`) and `v` is the subject's (the TCB's
  `hrefTcb` edge to `v` plus `PolicyWf.1`), so the change is an owned-object write;
* `armCurrentVcpu` becomes `none` (it was `v`) and the machine's `vcpuState` changes, which `IntegrityHyp` hides for a
  non-subject VCPU `x ≠ v`: `curVcpuOf _ x = none` before and after (`vcpuOfState _ none` ignores the hardware state);
* memory, device and FPU state are kept (every hardware op used keeps them).
`FlushRel v` captures this; `FRm v` is the Hoare-style triple used to chain the VCPU functions.
-/
import Fl4ProofsA64.P4.AcUtVcpu
import Fl4ProofsA64.P4.AcUtIVE
import Fl4ProofsA64.P4.AcTcbFpu

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- `armCurrentVcpu` is none or `v`. -/
def CurIn (v : ObjRef) (σ : State Z) : Prop :=
  σ.archState.armCurrentVcpu = none ∨ ∃ b, σ.archState.armCurrentVcpu = some (v, b)

/-- What a VCPU flush may do to the state (module docstring). -/
structure FlushRel (v : ObjRef) (σ σ' : State Z) : Prop where
  kheap : ∀ x, x ≠ v → σ'.kheap x = σ.kheap x
  vcpu : σ'.kheap v = σ.kheap v ∨ ∃ vc vc', σ.kheap v = some (.archObj (.vcpu vc)) ∧
    σ'.kheap v = some (.archObj (.vcpu vc')) ∧ vc'.vcpuTcb = vc.vcpuTcb ∧ vc'.vcpuExt.runCaller = vc.vcpuExt.runCaller
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
  irqNode : σ'.interruptIrqNode = σ.interruptIrqNode
  irqState : σ'.interruptStates = σ.interruptStates
  rq : σ'.readyQueues = σ.readyQueues
  relq : σ'.releaseQueue = σ.releaseQueue
  arch : ∃ c, σ'.archState = { σ.archState with armCurrentVcpu := c }
  mem : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory
  dev : σ'.machineState.deviceState = σ.machineState.deviceState
  fpu : σ'.machineState.fpuState = σ.machineState.fpuState
  /-- the current VCPU and the hardware VCPU state: unchanged, or the hardware state changes while the current VCPU is
  none / `v`, or the current VCPU `v` is released. -/
  cur : (σ'.archState.armCurrentVcpu = σ.archState.armCurrentVcpu ∧
      (σ'.machineState.vcpuState = σ.machineState.vcpuState ∨ CurIn v σ)) ∨
    (∃ b, σ.archState.armCurrentVcpu = some (v, b) ∧
      (σ'.archState.armCurrentVcpu = none ∨ ∃ b', σ'.archState.armCurrentVcpu = some (v, b')))

theorem FlushRel.refl (v : ObjRef) (σ : State Z) : FlushRel v σ σ :=
  ⟨fun _ _ => rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨σ.archState.armCurrentVcpu, rfl⟩, rfl, rfl, rfl,
    Or.inl ⟨rfl, Or.inl rfl⟩⟩

theorem FlushRel.trans {v : ObjRef} {σ σ' σ'' : State Z} (h1 : FlushRel v σ σ') (h2 : FlushRel v σ' σ'') :
    FlushRel v σ σ'' := by
  refine ⟨fun x hx => (h2.kheap x hx).trans (h1.kheap x hx), ?_, h2.cdt.trans h1.cdt, h2.orig.trans h1.orig,
    h2.irqNode.trans h1.irqNode, h2.irqState.trans h1.irqState, h2.rq.trans h1.rq, h2.relq.trans h1.relq, ?_,
    h2.mem.trans h1.mem, h2.dev.trans h1.dev, h2.fpu.trans h1.fpu, ?_⟩
  · rcases h1.vcpu with e1 | ⟨a, b, h1a, h1b, t1, r1⟩
    · rcases h2.vcpu with e2 | ⟨c, d, h2a, h2b, t2, r2⟩
      · exact Or.inl (e2.trans e1)
      · exact Or.inr ⟨c, d, by rw [← e1]; exact h2a, h2b, t2, r2⟩
    · rcases h2.vcpu with e2 | ⟨c, d, h2a, h2b, t2, r2⟩
      · exact Or.inr ⟨a, b, h1a, by rw [e2]; exact h1b, t1, r1⟩
      · have hcb : c = b := by
          have := h2a.symm.trans h1b
          simpa only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.vcpu.injEq] using this
        subst hcb
        exact Or.inr ⟨a, d, h1a, h2b, t2.trans t1, r2.trans r1⟩
  · obtain ⟨c1, e1⟩ := h1.arch
    obtain ⟨c2, e2⟩ := h2.arch
    exact ⟨c2, by rw [e2, e1]⟩
  · rcases h1.cur with ⟨c1, hv1⟩ | ⟨b, hb, hb'⟩
    · rcases h2.cur with ⟨c2, hv2⟩ | ⟨b2, hb2, hb2'⟩
      · refine Or.inl ⟨c2.trans c1, ?_⟩
        rcases hv1 with hv1 | hci
        · rcases hv2 with hv2 | hci2
          · exact Or.inl (hv2.trans hv1)
          · right; unfold CurIn at hci2 ⊢; rw [← c1]; exact hci2
        · exact Or.inr hci
      · right
        exact ⟨b2, by rw [← c1]; exact hb2, hb2'⟩
    · rcases h2.cur with ⟨c2, hv2⟩ | ⟨b2, hb2, hb2'⟩
      · right
        refine ⟨b, hb, ?_⟩
        rw [c2]; exact hb'
      · right
        refine ⟨b, hb, ?_⟩
        exact hb2'

/-- A flush triple: from a state where the current VCPU is none / `v`, every outcome is a `FlushRel` step ending in such
a state. -/
def FRm (v : ObjRef) {α : Type} (m : SMonad Z α) : Prop :=
  ∀ σ : State Z, CurIn v σ → ∀ y ∈ (m σ).1, FlushRel v σ y.2 ∧ CurIn v y.2

theorem FRm.pure {v : ObjRef} {α : Type} (a : α) : FRm v (Pure.pure a : SMonad Z α) := by
  intro σ hc y hy
  have : y = (a, σ) := hy
  subst this
  exact ⟨FlushRel.refl _ _, hc⟩

theorem FRm.gets {v : ObjRef} {α : Type} (f : State Z → α) : FRm v (NonDet.gets f : SMonad Z α) := by
  intro σ hc y hy
  have : y = (f σ, σ) := hy
  subst this
  exact ⟨FlushRel.refl _ _, hc⟩

theorem FRm.fail {v : ObjRef} {α : Type} : FRm v (NonDet.fail : SMonad Z α) :=
  fun _ _ x hx => absurd hx (by simp [NonDet.fail])

theorem FRm.bind {v : ObjRef} {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (h1 : FRm v m)
    (h2 : ∀ a, FRm v (f a)) : FRm v (m >>= f) := by
  intro σ hc y hy
  obtain ⟨z, hz, hy'⟩ := hy
  obtain ⟨r1, c1⟩ := h1 σ hc z hz
  obtain ⟨r2, c2⟩ := h2 z.1 z.2 c1 y hy'
  exact ⟨r1.trans r2, c2⟩

theorem FRm.ite {v : ObjRef} {α : Type} (c : Prop) [Decidable c] {m1 m2 : SMonad Z α} (h1 : c → FRm v m1)
    (h2 : ¬ c → FRm v m2) : FRm v (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

theorem FRm.when {v : ObjRef} (c : Prop) [Decidable c] {m : SMonad Z Unit} (h : c → FRm v m) :
    FRm v (NonDet.when c m : SMonad Z Unit) := by
  unfold NonDet.when
  exact FRm.ite c h fun _ => FRm.pure _

theorem FRm.mapMx {v : ObjRef} {α β : Type} {f : α → SMonad Z β} (h : ∀ a, FRm v (f a)) :
    ∀ l : List α, FRm v (NonDet.mapMx f l : SMonad Z Unit)
  | [] => FRm.pure _
  | a :: rest => FRm.bind (h a) fun _ => FRm.mapMx h rest

theorem FRm.mapM {v : ObjRef} {α β : Type} {f : α → SMonad Z β} (h : ∀ a, FRm v (f a)) :
    ∀ l : List α, FRm v (NonDet.mapM f l : SMonad Z (List β))
  | [] => FRm.pure _
  | a :: rest => FRm.bind (h a) fun _ => FRm.bind (FRm.mapM h rest) fun _ => FRm.pure _

/-- A machine operation that keeps memory, device and FPU state. -/
def MK3 {α : Type} (m : NonDet MachineState α) : Prop :=
  ∀ ms y, y ∈ (m ms).1 → y.2.underlyingMemory = ms.underlyingMemory ∧ y.2.deviceState = ms.deviceState ∧
    y.2.fpuState = ms.fpuState

theorem MK3.of_MKp {α : Type} {m : NonDet MachineState α} (h : MKp m) : MK3 m :=
  fun ms y hy => ⟨(h ms y hy).mem, (h ms y hy).dev, (h ms y hy).fpu⟩

theorem MK3.bind {α β : Type} {m : NonDet MachineState α} {f : α → NonDet MachineState β} (h1 : MK3 m)
    (h2 : ∀ a, MK3 (f a)) : MK3 (m >>= f) := by
  intro ms y hy
  obtain ⟨z, hz, hy'⟩ := hy
  obtain ⟨a1, b1, c1⟩ := h1 ms z hz
  obtain ⟨a2, b2, c2⟩ := h2 z.1 z.2 y hy'
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩

theorem MK3.modify (f : MachineState → MachineState)
    (h : ∀ s, (f s).underlyingMemory = s.underlyingMemory ∧ (f s).deviceState = s.deviceState ∧
      (f s).fpuState = s.fpuState) : MK3 (NonDet.modify f) := by
  intro ms y hy
  have : y = ((), f ms) := hy
  subst this
  exact h ms

theorem FRm.doMachineOp {v : ObjRef} {α : Type} {mop : NonDet MachineState α} (hk : MK3 mop) :
    FRm v (doMachineOp mop : SMonad Z α) := by
  intro s hc x hx
  obtain ⟨y, hy, hx1⟩ := hx
  have hy' : y = (s.machineState, s) := hy
  subst hy'
  obtain ⟨z, hz, hx2⟩ := hx1
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨w, hw, hx3⟩ := hx2
  have hw' : w = ((), { s with machineState := z.1.2 }) := by
    have : z.2 = s := hz2
    simpa [NonDet.modify, this] using hw
  subst hw'
  have hx3' : x = (z.1.1, { s with machineState := z.1.2 }) := hx3
  subst hx3'
  obtain ⟨hm, hd, hf⟩ := hk s.machineState (z.1.1, z.1.2) hz1
  refine ⟨⟨fun _ _ => rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨s.archState.armCurrentVcpu, rfl⟩, hm, hd, hf,
    Or.inl ⟨rfl, Or.inr hc⟩⟩, hc⟩

theorem FRm.modifyCurNone {v : ObjRef} :
    FRm v (NonDet.modify (fun s : State Z => { s with archState := { s.archState with armCurrentVcpu := none } }) :
      SMonad Z Unit) := by
  intro s hc x hx
  have : x = ((), { s with archState := { s.archState with armCurrentVcpu := none } }) := hx
  subst this
  refine ⟨⟨fun _ _ => rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨none, rfl⟩, rfl, rfl, rfl, ?_⟩, Or.inl rfl⟩
  rcases hc with h | ⟨b, h⟩
  · exact Or.inl ⟨h.symm, Or.inl rfl⟩
  · exact Or.inr ⟨b, h, Or.inl rfl⟩

/-- Rewriting registers / the GIC interface of `v` (TCB link and run-caller kept). -/
theorem FRm.update {v : ObjRef} (f : Vcpu → Vcpu)
    (hf : ∀ vc, (f vc).vcpuTcb = vc.vcpuTcb ∧ (f vc).vcpuExt.runCaller = vc.vcpuExt.runCaller) :
    FRm v (vcpuUpdate v f : SMonad Z Unit) := by
  intro σ hc y hy
  unfold vcpuUpdate at hy
  obtain ⟨⟨vc, s1⟩, hy1, h1⟩ := bind_mem hy
  obtain ⟨hk1, e1⟩ := getVcpu_mem hy1
  simp only at hk1 e1
  have e1' := e1.symm
  subst e1'
  unfold setVcpu at h1
  obtain ⟨old, hold, rfl⟩ := setObject_memC h1
  refine ⟨⟨fun x hx => ?_, Or.inr ⟨vc, f vc, hk1, ?_, (hf vc).1, (hf vc).2⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨σ.archState.armCurrentVcpu, rfl⟩, rfl, rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩, hc⟩
  · simp [updHeap, Function.update_of_ne hx]
  · simp [updHeap]

/-! ## `FlushRel` ⇒ `PasRefined` -/

/-- Objects other than VCPUs are unchanged by a flush. -/
theorem FlushRel.back {v : ObjRef} {σ σ' : State Z} (h : FlushRel v σ σ') {x : ObjRef} {ko : KernelObject}
    (hk : σ'.kheap x = some ko) (hn : ∀ vc, ko ≠ .archObj (.vcpu vc)) : σ.kheap x = some ko := by
  by_cases hx : x = v
  · subst hx
    rcases h.vcpu with e | ⟨a, b, h1, h2, -, -⟩
    · rw [← e]; exact hk
    · rw [hk] at h2
      exact absurd (Option.some.inj h2) (hn b)
  · rw [← h.kheap x hx]; exact hk

theorem FlushRel.fwd {v : ObjRef} {σ σ' : State Z} (h : FlushRel v σ σ') {x : ObjRef} {ko : KernelObject}
    (hk : σ.kheap x = some ko) (hn : ∀ vc, ko ≠ .archObj (.vcpu vc)) : σ'.kheap x = some ko := by
  by_cases hx : x = v
  · subst hx
    rcases h.vcpu with e | ⟨a, b, h1, h2, -, -⟩
    · rw [e]; exact hk
    · rw [hk] at h1
      exact absurd (Option.some.inj h1) (hn a)
  · rw [h.kheap x hx]; exact hk

theorem FlushRel.capsOf_eq {v : ObjRef} {σ σ' : State Z} (h : FlushRel v σ σ') (p : CslotPtr) :
    capsOfState σ' p = capsOfState σ p := by
  unfold capsOfState
  by_cases hx : p.1 = v
  · rw [hx]
    rcases h.vcpu with e | ⟨a, b, h1, h2, -, -⟩
    · rw [e]
    · rw [h1, h2]; simp [capOf]
  · rw [h.kheap _ hx]

theorem FlushRel.tcbOf_eq {v : ObjRef} {σ σ' : State Z} (h : FlushRel v σ σ') (p : ObjRef) :
    tcbOf σ' p = tcbOf σ p := by
  unfold tcbOf
  by_cases hx : p = v
  · rw [hx]
    rcases h.vcpu with e | ⟨a, b, h1, h2, -, -⟩
    · rw [e]
    · rw [h1, h2]
  · rw [h.kheap _ hx]

theorem PasRefined.of_flushRel {v : ObjRef} {σ σ' : State Z} (hp : PasRefined aag σ) (h : FlushRel v σ σ') :
    PasRefined aag σ' := by
  have hasid : σ'.archState.armAsidTable = σ.archState.armAsidTable := by
    obtain ⟨c, e⟩ := h.arch; rw [e]
  have caps := h.capsOf_eq
  have tcbs := h.tcbOf_eq
  have ts : tcbStates σ' = tcbStates σ := by funext p; simp [tcbStates, tcbs]
  refine
  { wf := hp.wf
    irqMap := fun i => by rw [h.irqNode]; exact hp.irqMap i
    domMap := fun p t hk => hp.domMap p t (h.back hk (by intro vc e; cases e))
    objs := fun x a y hs => hp.objs x a y ?_
    asids := fun l a l' hs => hp.asids l a l' (by
      cases hs with
      | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by rw [← caps]; exact h1) h2
      | pool asid pp h1 h2 => exact .pool asid pp (by rw [← hasid]; exact h1) h2)
    irqs := fun l a l' hs => hp.irqs l a l' (by
      cases hs with
      | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by rw [← caps]; exact h1) h2) }
  cases hs with
  | caps ptr cap _ _ h1 h2 h3 => exact .caps ptr cap y a (by rw [← caps]; exact h1) h2 h3
  | untyped ptr cap _ h1 h2 => exact .untyped ptr cap y (by rw [← caps]; exact h1) h2
  | threadSt _ _ st _ h1 h2 => exact .threadSt x y st a (by rw [← ts]; exact h1) h2
  | bound _ _ _ h1 h2 =>
    obtain ⟨t0, ht0, hb⟩ := h1
    exact .bound x y a ⟨t0, by rw [← tcbs]; exact ht0, hb⟩ h2
  | cdt slot slot' h1 => exact .cdt slot slot' (h.cdt ▸ h1)
  | cdtDel slot slot' h1 => exact .cdtDel slot slot' (h.cdt ▸ h1)
  | hrefTcb _ _ h1 =>
    obtain ⟨x', hx, hv⟩ := h1
    exact .hrefTcb x y ⟨x', by rw [← tcbs]; exact hx, hv⟩
  | hrefVcpu _ _ h1 =>
    obtain ⟨vc, hvc, ht⟩ := h1
    by_cases hxv : x = v
    · subst hxv
      rcases h.vcpu with e | ⟨a0, b0, h1', h2', t0, r0⟩
      · exact .hrefVcpu x y ⟨vc, by rw [← e]; exact hvc, ht⟩
      · rw [hvc] at h2'
        have hv' : vc = b0 := by
          simpa only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.vcpu.injEq] using h2'
        subst hv'
        exact .hrefVcpu x y ⟨a0, h1', by rw [← t0]; exact ht⟩
    · exact .hrefVcpu x y ⟨vc, by rw [← h.kheap x hxv]; exact hvc, ht⟩
  | runTcb _ _ h1 =>
    obtain ⟨x', hx, hv⟩ := h1
    exact .runTcb x y ⟨x', by rw [← tcbs]; exact hx, hv⟩
  | runVcpu _ _ h1 =>
    obtain ⟨vc, hvc, ht⟩ := h1
    by_cases hxv : x = v
    · subst hxv
      rcases h.vcpu with e | ⟨a0, b0, h1', h2', t0, r0⟩
      · exact .runVcpu x y ⟨vc, by rw [← e]; exact hvc, ht⟩
      · rw [hvc] at h2'
        have hv' : vc = b0 := by
          simpa only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.vcpu.injEq] using h2'
        subst hv'
        exact .runVcpu x y ⟨a0, h1', by rw [← r0]; exact ht⟩
    · exact .runVcpu x y ⟨vc, by rw [← h.kheap x hxv]; exact hvc, ht⟩
  | scTcb _ _ h1 =>
    obtain ⟨s0, n, hs0, ht⟩ := h1
    exact .scTcb x y ⟨s0, n, h.back hs0 (by intro vc e; cases e), ht⟩
  | tcbSc _ _ h1 =>
    obtain ⟨x', hx, hv⟩ := h1
    exact .tcbSc y x ⟨x', by rw [← tcbs]; exact hx, hv⟩
  | ntfnSc _ _ h1 =>
    obtain ⟨x', hx, hv⟩ := h1
    exact .ntfnSc x y ⟨x', h.back hx (by intro vc e; cases e), hv⟩
  | replyCapTcb ptr r _ h1 =>
    obtain ⟨r', hcap, rep, hkk, ht⟩ := h1
    exact .replyCapTcb ptr r _ ⟨r', by rw [← caps]; exact hcap, rep, h.back hkk (by intro vc e; cases e), ht⟩

/-! ## `FlushRel` ⇒ `Integrity` -/

theorem vcpuOfState_none (vst vst' : VcpuState) (n : Nat) (o : Option Vcpu) :
    vcpuOfState vst none n o = vcpuOfState vst' none n o := by
  cases o <;> rfl

theorem FlushRel.integrity {v : ObjRef} {σ σ' : State Z} (hv : aag.objAbs v = aag.subject) (h : FlushRel v σ σ') :
    Integrity aag σ σ' where
  obj x := by
    by_cases he : σ'.kheap x = σ.kheap x
    · rw [he] <;> exact IntegrityObj.refl _ _
    · refine Relation.ReflTransGen.single (IntegrityAtomic.lrefl _ _ (show aag.objAbs x ∈ ({aag.subject} : Set L) from ?_))
      have : x = v := by
        by_contra hxv; exact he (h.kheap x hxv)
      rw [this, hv]; rfl
  cdt q := Or.inl (by simp only [cdtView, h.cdt, h.orig])
  irq i := by rw [h.irqNode, h.irqState] <;> exact IntegrityIrq.refl _ _ _ _
  rq d p := by rw [h.rq] <;> exact IntegrityRq.refl _ _ _ _
  relq := by rw [h.relq] <;> exact IntegrityRelQ.refl _ _ _ _
  mem x := .orefl (by rw [h.mem])
  dev x := .orefl (by rw [h.dev])
  asids x a := by
    obtain ⟨c, ea⟩ := h.arch
    have hat : σ'.archState.armAsidTable = σ.archState.armAsidTable := by rw [ea]
    refine ⟨fun hne => absurd (by rw [hat]) hne, fun hn pool hy => ?_⟩
    have hxv : x ≠ v := fun e => hn (show aag.objAbs x ∈ ({aag.subject} : Set L) by rw [e, hv]; rfl)
    have heq : σ'.kheap x = σ.kheap x := h.kheap x hxv
    refine ⟨⟨pool, by rw [heq]; exact hy⟩, fun pool' hh hne => ?_⟩
    rw [heq, hy] at hh
    simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at hh
    exact absurd hh hne
  hyp x := by
    obtain ⟨c, ea⟩ := h.arch
    have hnum : σ.archState.armGicvcpuNumlistregs = σ'.archState.armGicvcpuNumlistregs := by rw [ea]
    refine ⟨hnum, fun hn => ?_⟩
    have hxv : x ≠ v := fun e => hn (show aag.objAbs x ∈ ({aag.subject} : Set L) by rw [e, hv]; rfl)
    have heq : σ'.kheap x = σ.kheap x := h.kheap x hxv
    have hva : vcpuAt σ' x = vcpuAt σ x := by simp [vcpuAt, heq]
    refine ⟨by rw [hva, ← hnum], ?_⟩
    rw [hva, ← hnum]
    rcases h.cur with ⟨hcu, hvs⟩ | ⟨b, hb, hb'⟩
    · rw [hcu]
      rcases hvs with hvs | hci
      · rw [hvs]
      · have hn0 : curVcpuOf σ.archState.armCurrentVcpu x = none := by
          rcases hci with h0 | ⟨b, h0⟩
          · rw [h0]; rfl
          · rw [h0]; simp [curVcpuOf, hxv]
        rw [hn0]
        exact vcpuOfState_none _ _ _ _
    · have hn0 : curVcpuOf σ.archState.armCurrentVcpu x = none := by rw [hb]; simp [curVcpuOf, hxv]
      have hn1 : curVcpuOf σ'.archState.armCurrentVcpu x = none := by
        rcases hb' with h0 | ⟨b', h0⟩
        · rw [h0]; rfl
        · rw [h0]; simp [curVcpuOf, hxv]
      rw [hn0, hn1]
      exact vcpuOfState_none _ _ _ _
  fpu x := fun hn => by
    have hxv : x ≠ v := fun e => hn (show aag.objAbs x ∈ ({aag.subject} : Set L) by rw [e, hv]; rfl)
    have : tcbOf σ' x = tcbOf σ x := h.tcbOf_eq x
    simp [fpuOfState, this, h.fpu]

end

end Fl4ProofsA64.P4
