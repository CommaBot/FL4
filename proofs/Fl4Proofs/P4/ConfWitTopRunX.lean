/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: one-run facts for the `callKernel` witness**: non-emptiness of `updateTimeStamp`,
`checkBudget` and the spurious interrupt (all lines masked), and `scAndTimer` with nothing to do. No premises.
-/
import Fl4Proofs.P4.ConfTopBudgetX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-! ### Non-emptiness of runs -/

theorem xne_bind {σ α β : Type} {m : NonDet σ α} {f : α → NonDet σ β} {s : σ} (h : ∃ y, y ∈ (m s).1)
    (k : ∀ y ∈ (m s).1, ∃ z, z ∈ (f y.1 y.2).1) : ∃ z, z ∈ ((m >>= f) s).1 := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, hz⟩ := k y hy
  exact ⟨z, y, hy, hz⟩

theorem xne_gets {σ α : Type} (g : σ → α) (s : σ) : ∃ y, y ∈ ((NonDet.gets g : NonDet σ α) s).1 := ⟨(g s, s), rfl⟩
theorem xne_modify {σ : Type} (g : σ → σ) (s : σ) : ∃ y, y ∈ ((NonDet.modify g : NonDet σ Unit) s).1 := ⟨((), g s), rfl⟩
theorem xne_pure {σ α : Type} (a : α) (s : σ) : ∃ y, y ∈ ((Pure.pure a : NonDet σ α) s).1 := ⟨(a, s), rfl⟩

theorem xne_dmo {α : Type} {mop : NonDet MachineState α} (h : ∀ ms, ∃ y, y ∈ (mop ms).1) (σ : State DetExt) :
    ∃ z, z ∈ ((doMachineOp mop : SMonad DetExt α) σ).1 := by
  unfold doMachineOp
  refine xne_bind (xne_gets _ _) fun a _ => xne_bind ?_ fun b _ => ?_
  · obtain ⟨w, hw⟩ := h a.1
    exact ⟨(w, a.2), hw, rfl⟩
  · obtain ⟨⟨r, ms'⟩, s'⟩ := b
    exact xne_bind (xne_modify _ _) fun _ _ => xne_pure _ _

theorem xne_gct (ms : MachineState) : ∃ y, y ∈ (getCurrentTime ms).1 := by
  unfold getCurrentTime
  exact xne_bind (xne_modify _ _) fun _ _ => xne_bind (xne_gets _ _) fun _ _ => xne_bind (xne_gets _ _) fun _ _ =>
    xne_bind (xne_pure _ _) fun _ _ => xne_bind (xne_pure _ _) fun _ _ => xne_bind (xne_modify _ _) fun _ _ => xne_pure _ _

theorem xne_uts (σ : State DetExt) : ((), tsF σ) ∈ ((updateTimeStamp : SMonad DetExt Unit) σ).1 := by
  have h : ∃ y, y ∈ ((updateTimeStamp : SMonad DetExt Unit) σ).1 := by
    unfold updateTimeStamp
    refine xne_bind (xne_gets _ _) fun _ _ => xne_bind (xne_dmo xne_gct _) fun _ _ => xne_bind (xne_pure _ _) fun _ _ =>
      xne_bind (xne_modify _ _) fun _ _ => xne_bind (xne_modify _ _) fun _ _ => xne_bind (xne_gets _ _) fun _ _ => ?_
    unfold NonDet.when
    split_ifs
    · exact xne_modify _ _
    · exact xne_modify _ _
    · exact xne_pure _ _
  obtain ⟨y, hy⟩ := h
  rw [uts_mem hy] at hy
  exact hy

theorem xne_checkBudget {σ : State DetExt} (h : readScRefillSufficient σ.curSc σ.consumedTime σ = some true) :
    (!isCurDomainExpired σ, σ) ∈ ((checkBudget : SMonad DetExt Bool) σ).1 := by
  have e : ∃ y, y ∈ ((checkBudget : SMonad DetExt Bool) σ).1 := by
    unfold checkBudget
    refine xne_bind (xne_gets _ _) fun a ha => ?_
    rw [show a = (σ.curSc, σ) from ha]
    refine xne_bind (xne_gets _ _) fun b hb => ?_
    rw [show b = (σ.consumedTime, σ) from hb]
    have g : (getScRefillSufficient σ.curSc σ.consumedTime : SMonad DetExt Bool) σ = (NonDet.assertOpt (some true) : SMonad DetExt Bool) σ := by
      show (NonDet.assertOpt (readScRefillSufficient σ.curSc σ.consumedTime σ) : SMonad DetExt Bool) σ = _
      rw [h]
    refine xne_bind ⟨(true, σ), by rw [g]; exact rfl⟩ fun c hc => ?_
    rw [g] at hc
    rw [show c = (true, σ) from hc]
    simp only [↓reduceIte]
    exact xne_bind (xne_gets _ _) fun _ _ => xne_pure _ _
  obtain ⟨y, hy⟩ := e
  rw [checkBudget_suffX h hy] at hy
  exact hy

/-! ### The spurious interrupt -/

theorem xtw_masked (ms : MachineState) (h : ms.irqMasks = fun _ => true) : gaiRes ms = none := by
  unfold gaiRes
  exact if_pos (Or.inl (by rw [h]))

theorem xtw_mhi {σ : State DetExt} (h : σ.machineState.irqMasks = fun _ => true) :
    (∀ x ∈ ((maybeHandleInterrupt false : SMonad DetExt Unit) σ).1, x.2 = irqSet σ (σ.machineState.irqState + 1)) ∧
    ((), irqSet σ (σ.machineState.irqState + 1)) ∈ ((maybeHandleInterrupt false : SMonad DetExt Unit) σ).1 := by
  have u : ∀ x ∈ ((maybeHandleInterrupt false : SMonad DetExt Unit) σ).1, x = ((), irqSet σ (σ.machineState.irqState + 1)) := by
    intro x hx
    unfold maybeHandleInterrupt at hx
    obtain ⟨⟨a1, a2⟩, ha, hx1⟩ := bind_mem hx
    obtain ⟨ms4, hm4, hs4⟩ := xcb_mop_mem ha
    obtain ⟨hms4, hga⟩ := gai_anyX hm4
    dsimp only at hs4 hga hx1
    rw [hga, xtw_masked _ h] at hx1
    have ex : x = ((), a2) := hx1
    rw [ex, hs4, hms4]; rfl
  have ne : ∃ y, y ∈ ((maybeHandleInterrupt false : SMonad DetExt Unit) σ).1 := by
    unfold maybeHandleInterrupt
    refine xne_bind (xne_dmo (fun ms => ?_) _) fun a ha => ?_
    · unfold getActiveIRQ
      refine xne_bind (xne_gets _ _) fun _ _ => xne_bind (xne_modify _ _) fun _ _ => xne_bind (xne_gets _ _) fun _ _ => ?_
      split_ifs <;> exact xne_pure _ _
    · obtain ⟨a1, a2⟩ := a
      obtain ⟨ms4, hm4, -⟩ := xcb_mop_mem ha
      obtain ⟨-, hga⟩ := gai_anyX hm4
      dsimp only at hga ⊢
      rw [hga, xtw_masked _ h]
      exact xne_pure _ _
  refine ⟨fun x hx => by rw [u x hx], ?_⟩
  obtain ⟨y, hy⟩ := ne
  rw [u y hy] at hy
  exact hy

/-! ### `scAndTimer` with the right context and no timer to set -/

theorem xtw_scAndTimer {σ : State DetExt} {x : Tcb} {c : SchedContext} {n : Nat} (hk : σ.kheap σ.curThread = some (.tcb x))
    (hx : x.tcbSchedContext = some σ.curSc) (hc : σ.kheap σ.curSc = some (.schedContext c n)) (hr : σ.reprogramTimer = false) :
    (scAndTimer : SMonad DetExt Unit) σ = ({((), σ)}, False) := by
  have g : (getSchedContext σ.curSc : SMonad DetExt SchedContext) σ = ({(c, σ)}, False) := by
    unfold getSchedContext
    rw [nd_bind_one (getObject_eq hc)]; rfl
  have w : ∀ (P : Prop) [Decidable P] (m : SMonad DetExt Unit), ¬ P → (NonDet.when P m : SMonad DetExt Unit) σ = ({((), σ)}, False) :=
    fun P _ m h => by unfold NonDet.when; rw [if_neg h]; rfl
  have sw : (switchSchedContext : SMonad DetExt Unit) σ = ({((), σ)}, False) := by
    unfold switchSchedContext getTcbObjRef
    rw [nd_gets_bind, nd_gets_bind, nd_bind_one (threadGet_eq _ hk), hx,
      nd_bind_one (show (NonDet.assertOpt (some σ.curSc) : SMonad DetExt ObjRef) σ = ({(σ.curSc, σ)}, False) from rfl),
      nd_bind_one g, nd_bind_one (w _ _ (fun h => h rfl)), nd_gets_bind, nd_bind_one (w _ _ (by rw [hr]; simp))]
    rfl
  unfold scAndTimer
  rw [nd_bind_one sw, nd_gets_bind]
  exact w _ _ (by rw [hr]; simp)

end

end Fl4Proofs.P4
