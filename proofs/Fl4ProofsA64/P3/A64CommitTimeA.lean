import Fl4ProofsA64.P3.A64Wit2EntryA
import Fl4ProofsA64.P1.QueueSc
import Fl4ProofsA64.P1.S1aBudgetSuff

/-!
P3 (aarch64, Wave 35 slot 1): **`sched.commit_time` at `consumed = 0` leaves the state unchanged** (`commit_time_zero`).

`commit_time` reads the current SC and, if it is active and not the idle SC, adds the node's `CONSUMED` word `c` to the SC's `consumed` word (after a refill update when `c > 0`);
it ends with `CONSUMED := 0`. When the node's `CONSUMED` word is already `0`, every branch is a self-write: the `c > 0` arm is skipped, the SC's `consumed` is rewritten with
`consumed + 0`, and the final write stores `0` over `0`. So **`commit_time bst ar s a = ok s`** for any arch `ar` and arch state `a`, with no premise on the SC, the ring or the arch
(no `budget_check`, no `is_round_robin`, no `ArchTotal`).

Premises: none beyond the hypothesis `CONSUMED word = 0`. No [S]/[J]/[W]/[V?].

`switch_sched_context_same`: switching to the SC that is already current, at `CONSUMED = 0`, is the identity on the state (and on the arch state).
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **`commit_time` at `CONSUMED = 0` is the identity** (module docstring). -/
theorem commit_time_zero {A : Type _} {ar : machine.Arch A} (s : BS) (a : A)
    (hc : bL.mem s (bL.nodeA s layout.node.CONSUMED) = 0#u64) : sched.commit_time bst ar s a = ok s := by
  have fin : sched.set_consumed bst s 0#u64 = ok s := by
    rw [eq_of_spec_fd (sched.set_consumed.spec (L := bL) s 0#u64)]
    have := bwr_self s (bL.nodeA s layout.node.CONSUMED)
    rw [hc] at this
    rw [this]
  have hcons : sched.consumed bst s = ok 0#u64 := by
    unfold sched.consumed
    rw [LawfulStore.cur_cpu_eq]
    simp only [bind_ok]
    rw [node_get_ok]
    exact congrArg ok hc
  unfold sched.commit_time
  obtain ⟨sc, hsc, -⟩ := specEx (sched.cur_sc.spec (L := bL) s)
  rw [hsc, bind_ok]
  obtain ⟨b, hb, -⟩ := specEx (sporadic.sc_active.spec (L := bL) s sc)
  rw [hb, bind_ok]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact fin
  · simp only [↓reduceIte]
    obtain ⟨s2, h2, -⟩ := specEx (sched.idle_sc.spec (L := bL) s)
    rw [h2, bind_ok]
    obtain ⟨b1, h3, -⟩ := specEx (sc_ne.spec sc s2)
    rw [h3, bind_ok]
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      exact fin
    · simp only [↓reduceIte]
      rw [hcons, bind_ok]
      have hn : ¬ ((0#u64 : U64) > 0#u64) := by decide
      rw [if_neg hn, bind_ok]
      have hi : obj.Sc.consumed bst sc s = ok (bL.mem s (wa sc layout.sc.CONSUMED)) := by
        unfold obj.Sc.consumed
        simp only [lift, bind_ok, LawfulStore.read_eq]
      rw [hi, bind_ok]
      have hy : (bL.mem s (wa sc layout.sc.CONSUMED)).val < 2 ^ 64 := by
        have := (bL.mem s (wa sc layout.sc.CONSUMED)).hBounds
        simpa [U64.size_def, U64.numBits] using this
      have z2 : wa (bL.mem s (wa sc layout.sc.CONSUMED)) 0#u64 = bL.mem s (wa sc layout.sc.CONSUMED) := by
        apply UScalar.eq_of_val_eq
        rw [core.num.U64.wrapping_add_val_eq]
        simp [U64.size_def, U64.numBits]
        try omega
      simp only [lift, bind_ok, z2]
      rw [eq_of_spec_fd (obj.Sc.set_consumed.spec (L := bL) s sc _), bwr_self]
      simp only [bind_ok]
      exact fin

/-- **`switch_sched_context` onto the SC that is already current, at `CONSUMED = 0`, is the identity** (`REPROGRAM` is not touched): the `ne` test is `false`, so the
reprogram and unblock arms are skipped; if `REPROGRAM ≠ 0` then `commit_time` runs and is the identity (`commit_time_zero`); the last write stores the current SC over itself. -/
theorem switch_sched_context_same {A : Type _} {ar : machine.Arch A} (s : BS) (a : A) {sc : U64}
    (hc : bL.mem s (bL.nodeA s layout.node.CONSUMED) = 0#u64)
    (hcur : bL.mem s (bL.nodeA s layout.node.CUR_SC) = sc)
    (hsc : obj.Tcb.sc bst (bL.curW s) s = ok sc) :
    sched.switch_sched_context bst ar s a = ok (s, a) := by
  unfold sched.switch_sched_context
  rw [cur_thread_ok, bind_ok, hsc, bind_ok]
  obtain ⟨c0, hc0, hv⟩ := specEx (sched.cur_sc.spec (L := bL) s)
  rw [hc0, bind_ok]
  have e0 : c0 = sc := hv.trans hcur
  subst e0
  have hne : core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc c0 c0 = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    simp [obj.Sc.Insts.CoreCmpPartialEqSc.eq]
  rw [hne, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  rw [LawfulStore.cur_cpu_eq]
  simp only [bind_ok]
  rw [node_get_ok]
  simp only [bind_ok]
  have hct : ∀ v : U64, (if v != 0#u64 then sched.commit_time bst ar s a else ok s) = ok s := fun v => by
    by_cases h : (v != 0#u64) = true
    · rw [if_pos h]
      exact commit_time_zero s a hc
    · rw [if_neg h]
  rw [hct, bind_ok, LawfulStore.cur_cpu_eq]
  simp only [bind_ok]
  rw [eq_of_spec_fd (obj.node_set.spec (L := bL) s _ _ _)]
  simp only [bind_ok]
  have := bwr_self s (bL.nodeAt s (bL.cpu s) layout.node.CUR_SC)
  have hcur' : bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CUR_SC) = c0 := hcur
  rw [hcur'] at this
  rw [this]

end

end Fl4ProofsA64.P3.Wit
