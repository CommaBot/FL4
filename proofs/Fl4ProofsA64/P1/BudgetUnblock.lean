/-
# W35 S4 (3/5): `refill_unblock_check` keeps `BudgetOK`

`sporadic.unblock_check.sum`: for a well-formed ring (and the usual placement of the current core's `REPROGRAM` word
outside the SC), `refill_unblock_check` keeps the ring well formed, its sum modulo `2 ^ 64` and its period, and a
round-robin SC is returned unchanged (the function returns at once for `period = 0`). So `BudgetOK` is preserved
(`BudgetOK.unblock`). One lemma serves every caller: the schedcontext, ipc, endpoint, notification (×4) and the two
fast-path call sites all run this function on one SC.

The function sets the head's time to `now` and then merges the head into the next refill while they overlap
(`unblock_check_loop`): both are transfers, so only the sum modulo `2 ^ 64` matters; no ordering or overflow side
conditions are needed (an exhausted merge fuel simply ends the loop).

Premises: `hrep` (the `REPROGRAM` word is aligned and outside the SC), the same as `sporadic.unblock_check.wf`. No
`[S]`/`[J]`/`[P]`/`[W]`/`[V?]`. New file only. Not covered: the call sites' own programs.
-/
import Fl4ProofsA64.P1.BudgetCharge
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
variable {s : S} {sc : obj.Sc} {sb : Nat}

theorem sporadic.unblock_check_loop.sum (fuel : U64) (hW : RefillsWF st s sc sb) :
    sporadic.unblock_check_loop st s sc fuel ⦃ s' => SumRel st s s' sc sb ⦄ := by
  unfold sporadic.unblock_check_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.val)
    (inv := fun x => RefillsWF st x.1 sc sb ∧ L.amtSum x.1 sc ≡ L.amtSum s sc [MOD 2 ^ 64] ∧
      L.rperiod x.1 sc = L.rperiod s sc)
  · rintro ⟨x0, x1⟩ ⟨hW, hS, hP⟩
    dsimp only at hW hS hP
    unfold sporadic.unblock_check_loop.body
    step
    split
    · split
      · -- merge the head with the next refill
        have hov : L.headOverlapping x0 sc = true := by simp_all
        have hne : L.rhead x0 sc ≠ L.rtail x0 sc := by
          intro e; simp [LawfulStore.headOverlapping, e] at hov
        have h2 := hW.size_two hne
        have hle := hW.size_le
        step
        step with sporadic.pop_head.eq
        step; step; step with sporadic.set_head.eq
        obtain ⟨hW2, hn2, hp2, hh1, hrf⟩ := hW.pop_set hne s1_post s2_post
        have e0 : old = L.rf x0 sc 0 := by rw [old_post, LawfulStore.rf, hW.ix_zero]
        have e1 : h = L.rf x0 sc 1 := by rw [h_post, hh1]
        have hR : ∀ k, k < L.size x0 sc - 1 → L.rf s2 sc k =
            if k = 0 then ({ old with amount := i } : sporadic.Refill) else L.rf x0 sc (k + 1) :=
          fun k hk => hrf k (by omega)
        have hsum := amtSum_pop_set (L := L) (s := x0) (s' := s2) (r := { old with amount := i }) h2 hn2 hR
        have hmod : i.val ≡ (L.rf x0 sc 0).amount.val + (L.rf x0 sc 1).amount.val [MOD 2 ^ 64] := by
          rw [i_post, e1, e0, Nat.add_comm]; exact wadd_mod _ _
        refine ⟨hW2, ?_, by rw [hp2, hP], by omega⟩
        have hs2 : L.amtSum s2 sc ≡ L.amtSum x0 sc [MOD 2 ^ 64] :=
          modeq_cancel (x := (L.rf x0 sc 0).amount.val + (L.rf x0 sc 1).amount.val) (y := i.val)
            (by dsimp only at hsum; omega) hmod
        exact hs2.trans hS
      · -- out of merge fuel: the loop ends here
        simp only [WP.spec_ok]; exact ⟨hW, hS, hP⟩
    · simp only [WP.spec_ok]; exact ⟨hW, hS, hP⟩
  · exact ⟨hW, Nat.ModEq.refl _, rfl⟩

/-- **`refill_unblock_check` keeps the ring sum (modulo `2 ^ 64`) and the period**, and does not move a round-robin SC's
head and tail. -/
theorem sporadic.unblock_check.sum (hW : RefillsWF st s sc sb)
    (hrep : Aligned (L.nodeA s layout.node.REPROGRAM) ∧ Outside (L.nodeA s layout.node.REPROGRAM) sc sb) :
    sporadic.unblock_check st s sc ⦃ s' => SumRel st s s' sc sb ∧
      (L.rperiod s sc = 0#u64 → L.rhead s sc = L.rhead s' sc ∧ L.rtail s sc = L.rtail s' sc) ⦄ := by
  unfold sporadic.unblock_check
  step
  split
  · simp only [WP.spec_ok]
    exact ⟨⟨hW, Nat.ModEq.refl _, rfl⟩, by simp⟩
  have hnrr : L.rperiod s sc ≠ 0#u64 := by intro h0; simp_all
  step
  split
  · rename_i hready
    step; step
    step with sporadic.set_head.eq
    step; step; step; step
    have e0 : L.refill s sc (L.rhead s sc) = L.rf s sc 0 := by rw [LawfulStore.rf, hW.ix_zero]
    obtain ⟨-, -, -, -, hp1', -, hsum1⟩ := hW.sumHead s1_post
    have hW1 : RefillsWF st s1 sc sb := by rw [s1_post]; exact hW.putS hW.head_lt
    have hS1 : L.amtSum s1 sc = L.amtSum s sc := by
      have hh : h.amount.val = (L.rf s sc 0).amount.val := by rw [h_post, e0]
      dsimp only at hsum1; omega
    have ea : L.nodeAt s1 cpu layout.node.REPROGRAM = L.nodeA s layout.node.REPROGRAM := by
      rw [cpu_post, s1_post]; simp [LawfulStore.putS, LawfulStore.nodeA]
    rw [ea] at s2_post
    obtain ⟨hn2, hp2, hrf2⟩ := hW1.wr_out_view (v := 1#u64) hrep.1 hrep.2
    rw [← s2_post] at hn2 hp2 hrf2
    have hW2 : RefillsWF st s2 sc sb := by rw [s2_post]; exact hW1.wr_out hrep.1 hrep.2
    have hS2 : L.amtSum s2 sc = L.amtSum s1 sc := by
      unfold LawfulStore.amtSum; rw [hn2]
      exact Finset.sum_congr rfl (fun k _ => by rw [hrf2 k])
    refine WP.spec_mono (sporadic.unblock_check_loop.sum fuel hW2) ?_
    rintro s3 ⟨h3, hS3, hP3⟩
    exact ⟨⟨h3, hS3.trans (by rw [hS2, hS1]), hP3.trans (hp2.trans hp1')⟩, fun h0 => absurd h0 hnrr⟩
  · simp only [WP.spec_ok]
    exact ⟨⟨hW, Nat.ModEq.refl _, rfl⟩, by simp_all⟩

/-- **`BudgetOK` is preserved by `refill_unblock_check`.** -/
theorem BudgetOK.unblock {s s' : S} (hB : BudgetOK st s sc)
    (h : SumRel st s s' sc sb ∧
      (L.rperiod s sc = 0#u64 → L.rhead s sc = L.rhead s' sc ∧ L.rtail s sc = L.rtail s' sc)) :
    BudgetOK st s' sc :=
  hB.of_modeq h.1.2.1 h.1.2.2 h.2

end

end Fl4ProofsA64.P1
