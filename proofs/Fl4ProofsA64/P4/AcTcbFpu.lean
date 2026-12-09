/-
P4 (DESIGN.md §9), S2c, AArch64: **`fpuRelease` of a subject's thread keeps `Integrity` and `PasRefined`**
(l4v `ArchTcb_AC`: `fpu_release` in `arch_prepare_set_domain` / `arch_post_set_flags`).

`fpuRelease t` with `t` owned by the subject saves the FPU registers into `t`'s user context (an owned TCB write),
clears `tcbCurFpu` of the current FPU owner (which is `t`) and sets `armCurrentFpuOwner := none`.  The FPU owner field
is not an integrity-visible part of the state (`IntegrityFpu` only looks at `fpuOfState`, the hardware FPU words or
the stored context), so the existing `Integrity.of_ownedChange` (which keeps `archState`) is generalised by
`Integrity.of_ownerSet` for exactly that field.

No premises beyond `aag.objAbs t = aag.subject` (from `ThreadCap` and `PolicyWf.1`).
-/
import Fl4ProofsA64.P4.AcTcbSched
import Fl4ProofsA64.P4.AcUtMach

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem MKp.stateAssert (P : MachineState → Prop) : MKp (NonDet.stateAssert P) := by
  intro ms y hy
  obtain ⟨-, e⟩ := hy
  subst e
  exact MachineKeep.refl _

theorem MKp.machineOpLift (f : MachineRestMonad Unit) : MKp (machineOpLift f) :=
  fun ms y hy => machineOpLift_keep f ms y.1 y.2 hy

theorem enableFpu_mkp : MKp enableFpu := by
  unfold enableFpu
  exact MKp.bind (MKp.machineOpLift _) fun _ => MKp.modify _ fun _ => ⟨rfl, rfl, rfl, rfl⟩

theorem disableFpu_mkp : MKp disableFpu := by
  unfold disableFpu
  exact MKp.bind (MKp.machineOpLift _) fun _ => MKp.modify _ fun _ => ⟨rfl, rfl, rfl, rfl⟩

theorem readFpuState_mkp : MKp readFpuState := by
  unfold readFpuState
  exact MKp.bind (MKp.stateAssert _) fun _ => MKp.gets _

/-- Only the FPU-owner field of the architecture state changes (it is not integrity-visible). -/
theorem Integrity.of_ownerSet (σ : State Z) (o : Option ObjRef) :
    Integrity aag σ { σ with archState := { σ.archState with armCurrentFpuOwner := o } } :=
  let h := Integrity.of_frame (aag := aag) (Frame.refl σ)
  { obj := h.obj, cdt := h.cdt, irq := h.irq, rq := h.rq, relq := h.relq, mem := h.mem, dev := h.dev,
    asids := fun x a => h.asids x a, hyp := fun x => h.hyp x, fpu := fun x => h.fpu x }

/-- Invariant on the architecture state, carried together with `PasRefined`. -/
abbrev PA (aag : PASA L) (Φ : ArchState → Prop) : State Z → Prop := fun s => PasRefined aag s ∧ Φ s.archState

theorem iv_machine {α : Type} {m : NonDet MachineState α} (hk : MKp m) (Φ : ArchState → Prop) :
    IV aag (PA aag Φ) (doMachineOp m : SMonad Z α) (fun _ s => PA aag Φ s) := by
  intro σ hσ x hx
  obtain ⟨ms', e, hkeep⟩ := doMachineOp_MOnly (fun ms a ms' h => hk ms (a, ms') h) hx
  obtain ⟨I, P, -⟩ := MOnly.step hσ.1 ⟨ms', e, hkeep⟩
  refine ⟨I, P, ?_⟩
  rw [e]
  exact hσ.2

theorem iv_of_piv {α : Type} {m : SMonad Z α} (h : PIV aag m) (Φ : ArchState → Prop)
    (ha : ∀ s y, y ∈ (m s).1 → y.2.archState = s.archState) : IV aag (PA aag Φ) m (fun _ s => PA aag Φ s) := by
  intro σ hσ x hx
  obtain ⟨I, P⟩ := h σ hσ.1 x hx
  refine ⟨I, P, ?_⟩
  rw [ha σ x hx]
  exact hσ.2

theorem saveFpuState_iv {o : ObjRef} (ho : aag.objAbs o = aag.subject) (Φ : ArchState → Prop) :
    IV aag (PA aag Φ) (saveFpuState o : SMonad Z Unit) (fun _ s => PA aag Φ s) := by
  unfold saveFpuState
  refine IV.bind (iv_machine readFpuState_mkp Φ) fun fs => iv_of_piv (PIV.asUser ho) Φ ?_
  intro s y hy
  obtain ⟨x, uc', hk, e⟩ := asUser_mem hy
  rw [e]

theorem archThreadSet_piv {f : ArchTcb → ArchTcb} (hf : ∀ a, (f a).tcbVcpu = a.tcbVcpu) {t : ObjRef}
    (hown : aag.objAbs t = aag.subject) : PIV aag (archThreadSet f t : SMonad Z Unit) := by
  have : (archThreadSet f t : SMonad Z Unit) = threadSet (fun x => { x with tcbArch := f x.tcbArch }) t := rfl
  rw [this]
  exact PIV.threadSet hown fun x => ⟨rfl, rfl, rfl, hf _, rfl, rfl, rfl⟩

theorem archThreadSet_arch {f : ArchTcb → ArchTcb} {t : ObjRef} (s : State Z) (y : Unit × State Z)
    (hy : y ∈ ((archThreadSet f t : SMonad Z Unit) s).1) : y.2.archState = s.archState := by
  have : (archThreadSet f t : SMonad Z Unit) = threadSet (fun x => { x with tcbArch := f x.tcbArch }) t := rfl
  rw [this] at hy
  obtain ⟨x, hk, rfl⟩ := threadSet_memT hy
  rfl

/-- The invariant: the current FPU owner is `c`, and it is owned by the subject if it exists. -/
def FpuOwnedA (aag : PASA L) (c : Option ObjRef) (a : ArchState) : Prop :=
  a.armCurrentFpuOwner = c ∧ ∀ o, c = some o → aag.objAbs o = aag.subject

theorem setArmCurrentFpuOwner_none_iv (c : Option ObjRef) :
    IV aag (PA aag (FpuOwnedA aag c)) (setArmCurrentFpuOwner none : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  unfold setArmCurrentFpuOwner
  refine IV.bind (Q' := fun cur s => PA aag (FpuOwnedA aag c) s ∧ cur = c) (IV.gets _ fun s hs => ⟨hs, hs.2.1⟩) ?_
  intro cur
  refine IV.bind (Q' := fun _ s => PA aag (FpuOwnedA aag c) s ∧ cur = c) ?_ ?_
  · cases cur with
    | none =>
      exact IV.pure () fun s hs => hs
    | some o =>
      intro σ hσ x hx
      have hc : c = some o := hσ.2.symm
      have ho : aag.objAbs o = aag.subject := hσ.1.2.2 o hc
      obtain ⟨I, P⟩ := (archThreadSet_piv (f := fun a => { a with tcbCurFpu := false }) (fun _ => rfl) ho)
        σ hσ.1.1 x hx
      refine ⟨I, ⟨P, ?_⟩, hσ.2⟩
      have hA := archThreadSet_arch (f := fun a => { a with tcbCurFpu := false }) (t := o) σ x hx
      show FpuOwnedA aag c x.2.archState
      rw [hA]
      exact hσ.1.2
  · intro _
    refine IV.bind (Q' := fun _ s => PasRefined aag s) ?_ fun _ => ?_
    · intro σ hσ x hx
      have e : x = ((), { σ with archState := { σ.archState with armCurrentFpuOwner := none } }) := hx
      subst e
      refine ⟨Integrity.of_ownerSet σ none, ?_⟩
      exact PasRefined.of_same hσ.1.1 rfl rfl rfl rfl
    · exact IV.pure () fun s hs => hs

theorem iv_keep {α : Type} {P : State Z → Prop} {m : SMonad Z α} (K : Prop)
    (h : IV aag P m (fun _ s => P s)) : IV aag (fun s => P s ∧ K) m (fun _ s => P s ∧ K) :=
  fun s hs x hx => ⟨(h s hs.1 x hx).1, (h s hs.1 x hx).2, hs.2⟩

theorem switchLocalFpuOwner_none_iv (c : Option ObjRef) :
    IV aag (PA aag (FpuOwnedA aag c)) (switchLocalFpuOwner none : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  unfold switchLocalFpuOwner
  refine IV.bind (Q' := fun cur s => PA aag (FpuOwnedA aag c) s ∧ cur = c) (IV.gets _ fun s hs => ⟨hs, hs.2.1⟩) ?_
  intro cur
  refine IV.bind (Q' := fun _ s => PA aag (FpuOwnedA aag c) s ∧ cur = c)
    (iv_keep (cur = c) (IV.conseq (iv_machine enableFpu_mkp (FpuOwnedA aag c)) (fun s hs => hs) (fun _ s hs => hs)))
    fun _ => ?_
  refine IV.bind (Q' := fun _ s => PA aag (FpuOwnedA aag c) s ∧ cur = c) ?_ fun _ => ?_
  · cases cur with
    | none => exact IV.pure () fun s hs => hs
    | some o =>
      intro σ hσ x hx
      have hc : some o = c := hσ.2
      have ho : aag.objAbs o = aag.subject := hσ.1.2.2 o hc.symm
      exact iv_keep _ (saveFpuState_iv ho (FpuOwnedA aag c)) σ hσ x hx
  · refine IV.bind (Q' := fun _ s => PA aag (FpuOwnedA aag c) s ∧ cur = c) ?_ fun _ => ?_
    · exact iv_keep _ (iv_machine disableFpu_mkp (FpuOwnedA aag c))
    · exact IV.conseq (setArmCurrentFpuOwner_none_iv c) (fun s hs => hs.1) (fun _ s hs => hs)

theorem fpuRelease_piv {t : ObjRef} (ho : aag.objAbs t = aag.subject) : PIV aag (fpuRelease t : SMonad Z Unit) := by
  unfold fpuRelease
  refine IV.bind (Q' := fun cur s => PasRefined aag s ∧ s.archState.armCurrentFpuOwner = cur) (IV.gets _ fun s hs => ⟨hs, rfl⟩) ?_
  intro cur
  refine IV.when (cur = some t) (fun hc => ?_) fun s hs _ => hs.1
  subst hc
  exact IV.conseq (switchLocalFpuOwner_none_iv (some t))
    (fun s hs => ⟨hs.1, hs.2, fun o ho' => by cases ho'; exact ho⟩) (fun _ s hs => hs)

end

end Fl4ProofsA64.P4
