/-
P3 (aarch64, A64-P3 Stage 3, D8 step 3): **TCB BindNotification / UnbindNotification are F0** (no cap or VSpace
write): their two Store words are Stage-3 write-set words and the spec step is a `SchedFrameA` step. No premise.
-/
import Fl4ProofsA64.P3.TcbInvokeNtfnPostA
import Fl4ProofsA64.P3.Stage3McsFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched
noncomputable section

/-- The spec step of Bind/Unbind: one notification replaced, one TCB replaced keeping its slot map: a scheduler frame. -/
theorem tcbNtfnPair_frameA {σ : State Unit} {n t : ObjRef} {x x' : Notification} {y y' : Tcb}
    (hk : σ.kheap n = some (.notification x)) (hy : σ.kheap t = some (.tcb y)) (hy' : TcbSlotKeepA y y') :
    SchedFrameA σ (updKSc (updKSc σ n (.notification x')) t (.tcb y')) := by
  have hnt : t ≠ n := fun e => by subst e; rw [hk] at hy; cases hy
  have key : ∀ p, (updKSc (updKSc σ n (.notification x')) t (.tcb y')).kheap p =
      if p = t then some (.tcb y') else if p = n then some (.notification x') else σ.kheap p := by
    intro p
    simp only [updKSc_kheap, Function.update_apply]
  refine ⟨⟨fun p => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun p z k hp => ?_, rfl⟩
  · rw [key p]
    by_cases e1 : p = t
    · subst e1
      exact Or.inr (Or.inl ⟨y, y', hy, by simp, hy'⟩)
    · by_cases e2 : p = n
      · subst e2
        exact Or.inr (Or.inr ⟨_, _, hk, by simp [e1], Or.inr (Or.inl ⟨x, x', rfl, rfl⟩)⟩)
      · exact Or.inl (by simp [e1, e2])
  · rw [key p] at hp
    by_cases e1 : p = t
    · rw [if_pos e1] at hp; cases hp
    · by_cases e2 : p = n
      · rw [if_neg e1, if_pos e2] at hp; cases hp
      · rw [if_neg e1, if_neg e2] at hp; exact ⟨z, hp⟩

section conc
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem ntfnBtA_stepNA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {σ : State Unit} {s : S}
    {n : U64} (hn : n ∈ N) (hfit : n.val + 64 ≤ 2 ^ 64) : SchedStepNWA (st := st) N E Rp Z m σ s (ntfnBtA n) := by
  refine Or.inr (Or.inl ⟨n, hn, ?_, ?_⟩) <;> unfold ntfnBtA <;> rw [wa_valm] <;>
    (have : (layout.ntfn.BOUND_TCB).val < 64 := by unfold layout.ntfn.BOUND_TCB; decide) <;> omega

theorem boundA_stepNA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {σ : State Unit} {s : S}
    (hP : TcbPlaced Z.T) {t : U64} (ht : t ∈ Z.T) : SchedStepNWA (st := st) N E Rp Z m σ s (boundA t) :=
  tcbWord_stepNA hP ht 3368#u64 (by decide) (by decide) (by decide) (by decide)

/-- **`PartFrA` of BindNotification / UnbindNotification** from the two-word write footprint of
`tcbBindNotification_performA` / `tcbUnbindNotification_performA` and the spec post state. -/
theorem tcbNtfn_partA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {s s' : S} {σ : State Unit}
    {n t : U64} {x x' : Notification} {y y' : Tcb}
    (hP : TcbPlaced Z.T) (ht : t ∈ Z.T) (hn : n ∈ N) (hfit : n.val + 64 ≤ 2 ^ 64)
    (w : WritesIn st s s' (fun w => w = ntfnBtA n ∨ w = boundA t))
    (hk : σ.kheap (specPtr n) = some (.notification x)) (hy : σ.kheap (specPtr t) = some (.tcb y))
    (hy' : TcbSlotKeepA y y') :
    PartFrA (st := st) N E Rp Z m s s' σ (updKSc (updKSc σ (specPtr n) (.notification x')) (specPtr t) (.tcb y')) :=
  ⟨w.mono fun b hb => hb.elim (fun e => e ▸ ntfnBtA_stepNA hn hfit) (fun e => e ▸ boundA_stepNA hP ht),
    tcbNtfnPair_frameA hk hy hy'⟩

end conc
end
end Fl4ProofsA64.P3
