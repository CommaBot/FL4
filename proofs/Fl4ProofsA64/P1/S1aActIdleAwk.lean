import Fl4ProofsA64.P1.S1aActIdleBud
import Fl4ProofsA64.P1.S1aActAwaken

/-!
P1 (aarch64, Wave 33 slot 2): **`IdleInv` through the release-queue loop of `awaken`.**

* **`sched.awaken.idleInv`**: `awaken` from the timer firing keeping `IdleInv` (premise `hfire`, see its docstring) and the loop.
* **`sched.awaken_loop.idleInv`**: each round removes the head of the release queue (a member of the queue is not the idle thread: `IdleInv0` has no
  `Q_RELEASE` bit, a queued thread has it) and calls `possible_switch_to` on it (the head is runnable, hence not the idle thread).
  The proof is `sched.awaken_loop.schedAct`'s with the `IdleInv` of the two steps (`release_remove.idleInv`, `possible_switch_to.idleInv`) alongside.

Named premises: none. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Ac : Set U64}

/-- **The release-queue loop of `awaken` keeps `IdleInv`.** -/
theorem sched.awaken_loop.idleInv (s : S) (fuel : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) (hI : IdleInv st s) :
    sched.awaken_loop st s fuel ⦃ s' => IdleInv st s' ⦄ := by
  unfold sched.awaken_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.val)
    (inv := fun x => Post st T Cs Ω H Sg Ac s x.1 ∧ IdleInv st x.1)
  · rintro ⟨s1, fu⟩ ⟨⟨⟨Q1, R1, h1⟩, hB1, f1⟩, hI1⟩
    have hS1 := hS.fr f1
    dsimp only
    unfold sched.awaken_loop.body
    split
    swap
    · exact (WP.spec_ok _).2 ⟨⟨⟨Q1, R1, h1⟩, hB1, f1⟩, hI1⟩
    step as ⟨fuel1, ef1⟩
    step with LawfulStore.cur_cpu_spec as ⟨c, ec⟩
    step with obj.node_get.spec as ⟨i1, ei1⟩
    step with obj.Tcb.is_null.spec as ⟨b, b_post⟩
    split
    · exact (WP.spec_ok _).2 ⟨⟨⟨Q1, R1, h1⟩, hB1, f1⟩, hI1⟩
    rename_i hb
    step with obj.Tcb.sc.spec as ⟨i2, ei2⟩
    step with sporadic.ready.spec as ⟨b1, eb1⟩
    split <;> try (exact (WP.spec_ok _).2 ⟨⟨⟨Q1, R1, h1⟩, hB1, f1⟩, hI1⟩)
    have hR := h1.release _ h1.cur
    have hhead : i1 = (L.relQ s1 (L.cpu s1)).head := by subst_vars; rfl
    have hne : i1 ≠ 0#u64 := by simpa [b_post] using hb
    have hmem : i1 ∈ R1 (L.cpu s1) := by
      rw [hhead, hR.head] at hne ⊢
      cases hR' : R1 (L.cpu s1) with
      | nil => rw [hR'] at hne; exact absurd rfl hne
      | cons x xs => simp
    have hT1 : i1 ∈ T := h1.memTR h1.cur hmem
    have hrel : (L.mem s1 (inqA i1) &&& sched.Q_RELEASE) ≠ 0#u64 :=
      (h1.released i1 hT1).2 (by rw [h1.inR _ h1.cur i1 hmem]; exact hmem)
    have hnei : L.idleW s1 ≠ i1 := fun e => hrel (by have := hI1.1.2.2; rw [e] at this; exact this)
    refine WP.spec_bind (WP.spec_and (sched.release_remove.sch s1 i1 Q1 R1 h1 hB1 hS1 hT1)
      (sched.release_remove.idleInv s1 i1 Q1 R1 h1 hS1 hT1 hI1 hnei)) ?_
    rintro s2 ⟨⟨⟨⟨Q2, R2, h2⟩, hB2, f2⟩, ea2, ec2, hst2⟩, hI2⟩
    have hrun : Runnable (L.mem s2 (stA i1)) := by
      rw [hst2 i1 hT1]; exact h1.runR _ h1.cur i1 hmem
    have hta : L.mem s2 (scA i1) ≠ 0#u64 → L.mem s2 (scA i1) ∈ Ac := fun h0 => by
      rw [f2.sc i1 hT1] at h0 ⊢; exact hB1.sact i1 hT1 (Or.inr (Or.inl hrel)) h0
    refine WP.spec_bind (WP.spec_and (sched.possible_switch_to.sch s2 i1 Q2 R2 h2 hB2 (hS1.fr f2) hT1 hrun hta)
      (sched.possible_switch_to.idleInv s2 i1 Q2 R2 h2 hB2 (hS1.fr f2) hT1 hrun hta hI2)) ?_
    rintro s3 ⟨⟨⟨hi3, hB3, f3⟩, ec3, -⟩, hI3⟩
    simp only [WP.spec_ok]
    exact ⟨⟨hi3, hB3, f1.trans (f2.trans f3)⟩, hI3, by omega⟩
  · exact ⟨⟨⟨Q, R, h⟩, hB, Fr.refl _ _⟩, hI⟩

/-- **`awaken` keeps `IdleInv`, given that the timer firing does** (`hfire`: at a state with no due timer, `timer::fire` writes nothing; in general it is the
idle-thread-not-in-a-timer-tree fact). -/
theorem sched.awaken.idleInv {Rp Scs Nt : Set U64} {Z : U64 → Nat} {A : Type _} {ar : machine.Arch A} (s : S) (a : A)
    (hfire : timer.fire st ar s a ⦃ s1 _ => Good st T Cs Ω H Sg Rp Scs Nt Z Ac s1 ∧ IdleInv st s1 ⦄) :
    sched.awaken st ar s a ⦃ s' _ => IdleInv st s' ⦄ := by
  unfold sched.awaken
  refine WP.spec_bind hfire ?_
  rintro ⟨s1, a1⟩ ⟨⟨⟨Q1, R1, h1⟩, hB1, hS1, hX1⟩, hI1⟩
  try simp only [WP.uncurry'_pair]
  refine WP.spec_bind (sched.awaken_loop.idleInv s1 _ Q1 R1 h1 hB1 hS1.sg hI1) ?_
  intro s2 hI2
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact hI2

end
end Fl4ProofsA64.P1
