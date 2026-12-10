/-
# W35 S4 (7/7): `commit_time` keeps `BudgetOK`

The function-level glue for the refill writers of `sched.rs`: `sched.commit_time.budget`. The ring part is
`sporadic.budget_check.sum` (periodic SC) or the round-robin transfer `BudgetOK.rrCommit` (head `−= c`, tail `+= c`,
state-level in BudgetCharge); the rest of the program writes the SC's `CONSUMED` word and the current core's `CONSUMED`
word, which leave `size`, `period`, head, tail and every refill alone (`BudgetOK.wr_cons`, `BudgetOK.wr_out`).

The SC at `sc` is the current SC; for the idle SC and for an inactive SC (`rmax = 0`) the function writes no ring.

Premises: as `sched.commit_time.fr` (`hcur`, `hcons`, `hconsO`) plus `h0` (an active SC is well formed), and `hB` (an active
SC has `BudgetOK` before). No `[S]`/`[J]`/`[P]`/`[W]`/`[V?]`. New file only.
Not covered: `charge_budget` (its ring part is the same two lemmas; the surrounding `end_timeslice` / reschedule program is
not walked here).
-/
import Fl4ProofsA64.P1.BudgetCfg
import Fl4ProofsA64.P1.QueueSc
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
variable {s : S} {sc : obj.Sc} {sb : Nat}

/-- `BudgetOK` depends on the ring view only. -/
theorem BudgetOK.of_view {s s' : S} (h : BudgetOK st s sc) (hn : L.size s' sc = L.size s sc)
    (hp : L.rperiod s' sc = L.rperiod s sc) (hh : L.rhead s' sc = L.rhead s sc)
    (ht : L.rtail s' sc = L.rtail s sc) (hrf : ∀ k, L.rf s' sc k = L.rf s sc k) : BudgetOK st s' sc := by
  have hsum : L.amtSum s' sc = L.amtSum s sc := by
    unfold LawfulStore.amtSum; rw [hn]; exact Finset.sum_congr rfl (fun k _ => by rw [hrf k])
  refine ⟨by rw [hsum]; exact h.1, fun h0 => ?_⟩
  rw [hh, ht]; exact h.2 (hp ▸ h0)

/-- Writing the SC's `CONSUMED` word leaves the ring view alone. -/
theorem RefillsWF.wr_cons_view {s : S} {sc : obj.Sc} {sb : Nat} {v : U64} (hW : RefillsWF st s sc sb) :
    L.size (L.wr s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) v) sc = L.size s sc ∧
    L.rperiod (L.wr s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) v) sc = L.rperiod s sc ∧
    L.rhead (L.wr s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) v) sc = L.rhead s sc ∧
    L.rtail (L.wr s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) v) sc = L.rtail s sc ∧
    ∀ k, L.rf (L.wr s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) v) sc k = L.rf s sc k := by
  obtain ⟨h8, hm, hfit⟩ := hW.bounds
  have := hW.min_le; simp at this
  have hcv : (core.num.U64.wrapping_add sc layout.sc.CONSUMED).val = sc.val + 8 := by
    simp [layout.sc.CONSUMED, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have ha : Aligned (core.num.U64.wrapping_add sc layout.sc.CONSUMED) := by unfold Aligned; rw [hcv]; omega
  have e : ∀ b, Aligned b → (b.val = sc.val ∨ sc.val + 72 ≤ b.val) → b.val < sc.val + 2 ^ sb →
      L.mem (L.wr s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) v) b = L.mem s b :=
    fun b hb h1 h2 => L.mem_wr_ne ha hb (by rcases h1 with h1 | h1 <;> omega)
  have em : L.rmax (L.wr s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) v) sc = L.rmax s sc :=
    e _ (by addr) (Or.inr (by addr)) (by addr)
  have eh : L.rhead (L.wr s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) v) sc = L.rhead s sc :=
    e _ (by addr) (Or.inr (by addr)) (by addr)
  have et : L.rtail (L.wr s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) v) sc = L.rtail s sc :=
    e _ (by addr) (Or.inr (by addr)) (by addr)
  have ep : L.rperiod (L.wr s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) v) sc = L.rperiod s sc :=
    e _ (by addr) (Or.inl (by addr)) (by addr)
  refine ⟨by simp only [LawfulStore.size, em, eh, et], ep, eh, et, fun k => ?_⟩
  have hix : L.ix (L.wr s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) v) sc k = L.ix s sc k := by
    simp only [LawfulStore.ix, em, eh]
  have hk := hW.ix_lt k
  unfold LawfulStore.rf LawfulStore.refill
  rw [hix, e _ (by addr) (Or.inr (by addr)) (by addr), e _ (by addr) (Or.inr (by addr)) (by addr)]

theorem BudgetOK.wr_cons {s : S} {v : U64} (hW : RefillsWF st s sc sb) (h : BudgetOK st s sc) :
    BudgetOK st (L.wr s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) v) sc := by
  obtain ⟨hn, hp, hh, ht, hrf⟩ := hW.wr_cons_view (v := v)
  exact h.of_view hn hp hh ht hrf

theorem BudgetOK.wr_out {s : S} {a v : U64} (hW : RefillsWF st s sc sb) (h : BudgetOK st s sc)
    (ha : Aligned a) (hout : Outside a sc sb) : BudgetOK st (L.wr s a v) sc := by
  obtain ⟨hn, hp, hrf⟩ := hW.wr_out_view (v := v) ha hout
  have ht : L.rtail (L.wr s a v) sc = L.rtail s sc ∧ L.rhead (L.wr s a v) sc = L.rhead s sc := by
    obtain ⟨h8, hm, hfit⟩ := hW.bounds
    have := hW.min_le; simp at this
    unfold Outside at hout
    have e : ∀ b, Aligned b → sc.val ≤ b.val → b.val < sc.val + 2 ^ sb → L.mem (L.wr s a v) b = L.mem s b :=
      fun b hb h1 h2 => L.mem_wr_ne ha hb (by omega)
    exact ⟨e _ (by addr) (by addr) (by addr), e _ (by addr) (by addr) (by addr)⟩
  exact h.of_view hn hp ht.2 ht.1 hrf


/-! ## The round-robin transfers, in the shape of the program's `get` / `put` sequence -/

/-- `commit_time`'s round-robin branch as the program runs it: `hh` and `tt` are the two `get`s, `i` and `i1` the two
wrapping arithmetic results, `s2` the state after the two `put`s. -/
theorem BudgetOK.rrCommit' {s s2 : S} (hW : RefillsWF st s sc sb) (hB : BudgetOK st s sc) (c : U64)
    {hh tt : sporadic.Refill} {i i1 : U64} (hh_eq : hh = L.refill s sc (L.rhead s sc))
    (i_eq : i = core.num.U64.wrapping_sub hh.amount c)
    (tt_eq : tt = L.refill (L.putS s sc (L.rhead s sc) { hh with amount := i }) sc (L.rtail s sc))
    (i1_eq : i1 = core.num.U64.wrapping_add tt.amount c)
    (hs2 : s2 = L.putS (L.putS s sc (L.rhead s sc) { hh with amount := i }) sc (L.rtail s sc)
      { tt with amount := i1 }) :
    RefillsWF st s2 sc sb ∧ BudgetOK st s2 sc := by
  have e0 : L.refill s sc (L.rhead s sc) = L.rf s sc 0 := by rw [LawfulStore.rf, hW.ix_zero]
  have ht1 : L.rtail (L.putS s sc (L.rhead s sc) { hh with amount := i }) sc = L.rtail s sc :=
    (hW.sumHead (r := { hh with amount := i }) rfl).2.2.2.1
  obtain ⟨hW2, hS, hP, hh', ht'⟩ := hW.sumTwo (s1 := L.putS s sc (L.rhead s sc) { hh with amount := i })
    (r1 := { hh with amount := i }) (r2 := { tt with amount := i1 }) rfl hs2 (p := c.val) (q := 0)
    (by dsimp only; rw [i_eq, hh_eq, e0, Nat.add_zero]; exact wsub_mod _ _)
    (by dsimp only; rw [i1_eq, tt_eq, ht1, Nat.add_zero]; exact wadd_mod _ _)
  exact ⟨hW2, hB.of_modeq hS hP fun _ => ⟨hh'.symm, ht'.symm⟩⟩  -- audit:anon-ok conjunction

/-- `charge_budget`'s round-robin branch as the program runs it. -/
theorem BudgetOK.rrCharge' {s s2 : S} (hW : RefillsWF st s sc sb) (hB : BudgetOK st s sc)
    (hrr : L.rperiod s sc = 0#u64) {hh tt : sporadic.Refill} {i : U64}
    (hh_eq : hh = L.refill s sc (L.rhead s sc)) (tt_eq : tt = L.refill s sc (L.rtail s sc))
    (i_eq : i = core.num.U64.wrapping_add hh.amount tt.amount)
    (hs2 : s2 = L.putS (L.putS s sc (L.rhead s sc) { hh with amount := i }) sc (L.rtail s sc)
      { tt with amount := 0#u64 }) :
    RefillsWF st s2 sc sb ∧ BudgetOK st s2 sc := by
  have hne : L.rhead s sc ≠ L.rtail s sc := hB.2 hrr
  have hv : ¬ (L.rtail s sc).val = (L.rhead s sc).val := fun e => hne (UScalar.eq_of_val_eq e).symm
  have e0 : L.refill s sc (L.rhead s sc) = L.rf s sc 0 := by rw [LawfulStore.rf, hW.ix_zero]
  have ht1 : L.rtail (L.putS s sc (L.rhead s sc) { hh with amount := i }) sc = L.rtail s sc :=
    (hW.sumHead (r := { hh with amount := i }) rfl).2.2.2.1
  have hy : L.refill (L.putS s sc (L.rhead s sc) { hh with amount := i }) sc (L.rtail s sc) =
      L.refill s sc (L.rtail s sc) := by
    rw [hW.refill_putS hW.tail_lt hW.head_lt, if_neg hv]
  obtain ⟨hW2, hS, hP, hh', ht'⟩ := hW.sumTwo (s1 := L.putS s sc (L.rhead s sc) { hh with amount := i })
    (r1 := { hh with amount := i }) (r2 := { tt with amount := 0#u64 }) rfl hs2 (p := 0) (q := tt.amount.val)
    (by dsimp only; rw [i_eq, hh_eq, tt_eq, e0, Nat.add_zero]; exact wadd_mod _ _)
    (by dsimp only; rw [ht1, hy, tt_eq]; simp [Nat.ModEq])
  exact ⟨hW2, hB.of_modeq hS hP fun _ => ⟨hh'.symm, ht'.symm⟩⟩  -- audit:anon-ok conjunction

/-! ## `commit_time` -/

/-- **`commit_time` keeps `BudgetOK`** of the current SC (when active). -/
theorem sched.commit_time.budget {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (a : A)
    (h0 : L.rmax s sc ≠ 0#u64 → RefillsWF st s sc sb) (hB : L.rmax s sc ≠ 0#u64 → BudgetOK st s sc)
    (hcur : L.mem s (L.nodeA s layout.node.CUR_SC) = sc)
    (hcons : Aligned (L.nodeA s layout.node.CONSUMED)) (hconsO : Outside (L.nodeA s layout.node.CONSUMED) sc sb) :
    sched.commit_time st ar s a ⦃ s' =>
      L.rmax s sc ≠ 0#u64 → RefillsWF st s' sc sb ∧ BudgetOK st s' sc ⦄ := by
  unfold sched.commit_time
  step with sched.cur_sc.spec as ⟨c0, c0_post⟩
  rw [hcur] at c0_post
  subst c0
  step with sporadic.sc_active.val as ⟨b, b_post⟩
  refine WP.spec_bind (Pₘ := fun s1 => L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
      (L.rmax s sc ≠ 0#u64 → RefillsWF st s1 sc sb ∧ BudgetOK st s1 sc)) ?_ ?_
  · split
    · have h := h0 (b_post ‹_›)
      have hBk := hB (b_post ‹_›)
      step with sched.idle_sc.spec as ⟨s2, _⟩
      step with sc_ne.spec as ⟨b1, _⟩
      split
      · step with sched.consumed.spec as ⟨c, _⟩
        refine WP.spec_bind (Pₘ := fun s3 => L.ksb s3 = L.ksb s ∧ L.cpu s3 = L.cpu s ∧
            RefillsWF st s3 sc sb ∧ BudgetOK st s3 sc) ?_ ?_
        · split
          · step with sporadic.is_round_robin.spec as ⟨b2, b2_post⟩
            split
            · rename_i hb2
              have hr0 : L.rperiod s sc = 0#u64 := by rw [b2_post] at hb2; simpa using hb2
              step with obj.Sc.refill_head.spec as ⟨hi, hi_post⟩
              step with obj.Sc.refill_tail.spec as ⟨ti, ti_post⟩
              step with sporadic.get.spec as ⟨hh, hh_post⟩
              step as ⟨i, i_post⟩
              step with sporadic.put.spec as ⟨s4, s4_post⟩
              subst hi_post ti_post s4_post
              step with sporadic.get.spec as ⟨tt, tt_post⟩
              step as ⟨i1, i1_post⟩
              step with sporadic.put.spec as ⟨s5, s5_post⟩
              obtain ⟨h5, hB5⟩ := BudgetOK.rrCommit' h hBk c hh_post i_post tt_post i1_post s5_post
              subst s5_post
              exact ⟨by simp [LawfulStore.putS], by simp [LawfulStore.putS], h5, hB5⟩
            · rename_i hb2
              have hnr : L.rperiod s sc ≠ 0#u64 := by intro h0'; apply hb2; rw [b2_post]; simp [h0']
              refine WP.spec_mono (WP.spec_and (sporadic.budget_check.sum hA a c h hcur)
                (sporadic.budget_check.fr hA a c h hcur)) ?_
              rintro s3 ⟨⟨h3, hS3, hP3⟩, w3⟩
              exact ⟨w3.1, w3.2.1, h3, hBk.of_modeq hS3 hP3 fun h0' => absurd h0' hnr⟩
          · rw [WP.spec_ok]; exact ⟨rfl, rfl, h, hBk⟩
        · rintro s3 ⟨k3, p3, h3, hB3⟩
          step with obj.Sc.consumed.spec as ⟨i, _⟩
          step as ⟨used, _⟩
          step with obj.Sc.set_consumed.spec as ⟨s4, s4_post⟩
          subst s4_post
          exact ⟨by simpa using k3, by simpa using p3, fun _ => ⟨h3.wr_cons, BudgetOK.wr_cons h3 hB3⟩⟩
      · rw [WP.spec_ok]; exact ⟨rfl, rfl, fun _ => ⟨h, hBk⟩⟩
    · rw [WP.spec_ok]; exact ⟨rfl, rfl, fun hne => ⟨h0 hne, hB hne⟩⟩
  · rintro s1 ⟨k1, p1, hs1⟩
    step with sched.set_consumed.spec as ⟨s2, s2_post⟩
    subst s2_post
    have e : L.nodeA s1 layout.node.CONSUMED = L.nodeA s layout.node.CONSUMED := by
      simp [LawfulStore.nodeA, LawfulStore.nodeAt, k1, p1]
    rw [e]
    rename_i hne
    exact ⟨(hs1 hne).1.wr_out hcons hconsO, BudgetOK.wr_out (hs1 hne).1 (hs1 hne).2 hcons hconsO⟩  -- audit:anon-ok conjunction

end

end Fl4ProofsA64.P1
