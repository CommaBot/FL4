/-
P4 (DESIGN.md §9), S1, AArch64: **history-relative rules for object updates** (continuing `P4/AcHist`): `IVH` rules for
a charge frame, `getsThe`, `assert`, `setObject`, `threadSet` and `asUser`. The object clause of an update is an
`IntegrityObj` chain from the object in the *initial* state `σ0`, which covers a thread written three times in a row
(wake-up). No premises beyond `mayEditReadyQueues`.
-/
import Fl4ProofsA64.P4.AcNtfn

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem Hold.frameC {σ0 σ σ' : State Z} (h : Hold aag σ0 σ) (hf : FrameC σ σ') (hm : aag.mayEditReadyQueues) :
    Hold aag σ0 σ' :=
  ⟨Integrity.trans h.int (Integrity.of_frameC hf hm), h.mach.trans hf.machine⟩

theorem IVH.ofFC (hm : aag.mayEditReadyQueues) {σ0 : State Z} {α : Type} {m : SMonad Z α} (h : FCOp m)
    {P : State Z → Prop} {Q : α → State Z → Prop} (hP : ∀ σ, P σ → Hold aag σ0 σ)
    (hQ : ∀ σ x, P σ → x ∈ (m σ).1 → Q x.1 x.2) : IVH aag σ0 P m Q :=
  fun σ hs x hx => ⟨(hP σ hs).frameC (h σ x hx) hm, hQ σ x hs hx⟩

theorem IVH.getsThe' {σ0 : State Z} {α : Type} {P : State Z → Prop} {Q : α → State Z → Prop}
    (f : State Z → Option α) (hP : ∀ σ, P σ → Hold aag σ0 σ) (hQ : ∀ σ a, P σ → f σ = some a → Q a σ) :
    IVH aag σ0 P (NonDet.getsThe f : SMonad Z α) Q := by
  intro s hs x hx
  unfold NonDet.getsThe at hx
  cases hf : f s with
  | none => simp [hf, NonDet.assertOpt, NonDet.fail] at hx
  | some a =>
    simp only [hf, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hP s hs, hQ s a hs hf⟩

theorem IVH.assert' {σ0 : State Z} {P : State Z → Prop} {Q : Unit → State Z → Prop} (c : Prop)
    (hP : ∀ σ, P σ → Hold aag σ0 σ) (hQ : ∀ s, P s → c → Q () s) :
    IVH aag σ0 P (NonDet.assert c : SMonad Z Unit) Q := by
  intro s hs x hx
  obtain ⟨hc, rfl⟩ := hx
  exact ⟨hP s hs, hQ s hs hc⟩

theorem IVH.setObject_rule (hm : aag.mayEditReadyQueues) (σ0 : State Z) (p : ObjRef) (new : KernelObject)
    {P : State Z → Prop} {Q : Unit → State Z → Prop}
    (hold : ∀ σ, P σ → Hold aag σ0 σ ∧ ∃ old, σ.kheap p = some old ∧ NonArchObj old ∧ NonArchObj new ∧
      (∀ hw, objFpu hw old = objFpu hw new) ∧
      IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p)) (σ0.kheap p) (some new))
    (hQ : ∀ σ, P σ → Q () { σ with kheap := Function.update σ.kheap p (some new) }) :
    IVH aag σ0 P (setObject p new : SMonad Z Unit) Q := by
  intro σ hs x hx
  obtain ⟨_, e⟩ := setObject_mem hx
  subst e
  obtain ⟨hh, old, h1, ho, hn, hf, hobj⟩ := hold σ hs
  exact ⟨Integrity.update_obj hm hh h1 rfl rfl rfl rfl rfl (MachineKeep.refl _) rfl ho hn hf hobj, hQ σ hs⟩

theorem IVH.threadSet_obj (hm : aag.mayEditReadyQueues) (σ0 : State Z) (f : Tcb → Tcb) (p : ObjRef)
    {P : State Z → Prop} {Q : Unit → State Z → Prop} (hP : ∀ σ, P σ → Hold aag σ0 σ)
    (hstep : ∀ σ t, P σ → σ.kheap p = some (.tcb t) →
      IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p)) (σ0.kheap p)
        (some (.tcb (f t))) ∧ ∀ hw, objFpu hw (.tcb t) = objFpu hw (.tcb (f t)))
    (hQ : ∀ σ t, P σ → σ.kheap p = some (.tcb t) →
      Q () { σ with kheap := Function.update σ.kheap p (some (.tcb (f t))) }) :
    IVH aag σ0 P (threadSet f p : SMonad Z Unit) Q := by
  unfold threadSet
  refine IVH.bind (Q' := fun t σ => P σ ∧ σ.kheap p = some (.tcb t))
    (IVH.getsThe' (getTcb p) hP fun σ t hs h => ⟨hs, getTcb_eq.mp h⟩) fun t => ?_
  exact IVH.setObject_rule hm σ0 p _ (fun σ hs => ⟨hs.1, _, hs.2.2, trivial, trivial, (hstep σ t hs.2.1 hs.2.2).2,
    (hstep σ t hs.2.1 hs.2.2).1⟩) fun σ hs => hQ σ t hs.2.1 hs.2.2

theorem IVH.asUser_ctx (hm : aag.mayEditReadyQueues) (σ0 : State Z) (t : ObjRef) {α : Type} (f : UserMonad α)
    {P : State Z → Prop} {Q : α → State Z → Prop} (hP : ∀ σ, P σ → Hold aag σ0 σ)
    (hstep : ∀ σ tcb a uc', P σ → σ.kheap t = some (.tcb tcb) → (a, uc') ∈ (f tcb.tcbArch.tcbContext).1 →
      IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs t)) (σ0.kheap t)
        (some (.tcb { tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch })) ∧
      (∀ hw, objFpu hw (.tcb tcb) = objFpu hw (.tcb { tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch })) ∧
      Q a { σ with kheap := Function.update σ.kheap t (some (.tcb { tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch })) }) :
    IVH aag σ0 P (asUser t f : SMonad Z α) Q := by
  unfold asUser
  refine IVH.bind (Q' := fun tcb σ => P σ ∧ σ.kheap t = some (.tcb tcb))
    (IVH.getsThe' (getTcb t) hP fun σ tcb hs h => ⟨hs, getTcb_eq.mp h⟩) fun tcb => ?_
  refine IVH.bind (Q' := fun uc σ => P σ ∧ σ.kheap t = some (.tcb tcb) ∧ uc = archTcbContextGet tcb.tcbArch)
    (IVH.pure _ fun σ hs => ⟨hs.1, hs.2.1, hs.2.2, rfl⟩) fun uc => ?_
  refine IVH.bind (Q' := fun p σ => P σ ∧ σ.kheap t = some (.tcb tcb) ∧ uc = archTcbContextGet tcb.tcbArch ∧
      p ∈ (f uc).1) ?_ fun p => ?_
  · intro σ hs x hx
    obtain ⟨hc, e⟩ := hx
    have : x = (x.1, σ) := by rw [← e]
    rw [this]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hc⟩
  obtain ⟨a, uc'⟩ := p
  refine IVH.bind (Q' := fun nt σ => P σ ∧ σ.kheap t = some (.tcb tcb) ∧
      nt = { tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch } ∧ (a, uc') ∈ (f uc).1 ∧
      uc = archTcbContextGet tcb.tcbArch)
    (IVH.pure _ fun σ hs => ⟨hs.1, hs.2.1, hs.2.2.1, rfl, hs.2.2.2.2, hs.2.2.2.1⟩) fun nt => ?_
  refine IVH.bind (Q' := fun _ σ => Q a σ) ?_ fun _ => IVH.pure a fun σ hs => hs
  refine IVH.setObject_rule hm σ0 t _ (fun σ hs => ?_) fun σ hs => ?_
  · obtain ⟨hh, hP', hk, rfl, hmem, hu⟩ := hs
    subst hu
    obtain ⟨hi, hf, _⟩ := hstep σ tcb a uc' hP' hk hmem
    exact ⟨hh, _, hk, trivial, trivial, hf, hi⟩
  · obtain ⟨hh, hP', hk, rfl, hmem, hu⟩ := hs
    subst hu
    exact (hstep σ tcb a uc' hP' hk hmem).2.2

end

end Fl4ProofsA64.P4
