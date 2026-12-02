import Fl4ProofsA64.P3.ScBudgetTopA
import Fl4SpecA64.Ext.SchedTail

/-!
Local next-domain writes and silent IPI dispatch. [J] `NdOKA` relates
the concrete array, limit, running index and start index to the spec's
domain schedule. The zero-duration marker applies after the bounds
check. [S] The silent tail requires both IPI words to be zero.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4ProofsA64.P1

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

def domIndexWordA (s : S) : U64 :=
  L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOM_SCHED_IDX)

def domStartWordA (s : S) : U64 :=
  L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOM_SCHED_START)

private def domainWriteA (s : S) (off value : U64) : S :=
  L.wr s (core.num.U64.wrapping_add (L.ksb s) off) value

def nextDomainPrefixA (s : S) (index : U64) : S :=
  let s1 := domainWriteA (st := st) s layout.ks.DOM_SCHED_IDX index
  let s2 := L.wr s1 (L.nodeA s1 layout.node.REPROGRAM) 1#u64
  domainWriteA (st := st) s2 layout.ks.WORK_UNITS 0#u64

/-- [J] The finite concrete schedule words match the abstract entries.
The prefix writes preserve the selected domain entry. -/
structure NdOKA (s : S) (σ : State Unit) where
  index : (domIndexWordA (st := st) s).val = σ.domainIndex
  start : (domStartWordA (st := st) s).val = σ.domainStartIndex
  table : ∀ i : U64, i < layout.NUM_DOMAIN_SCHEDULES →
    ∃ (p : Domain × DomainDuration) (d w : U64), σ.domainList[i.val]? = some p ∧
      d.bv = ucast 64 p.1 ∧ w.bv = ucast 64 p.2 ∧
      sched.dom_sched_duration st s i = ok w ∧
      sched.dom_sched_domain st (nextDomainPrefixA (st := st) s i) i = ok d ∧
      sched.dom_sched_duration st (nextDomainPrefixA (st := st) s i) i = ok w
  startBound : domStartWordA (st := st) s < layout.NUM_DOMAIN_SCHEDULES

set_option maxHeartbeats 600000 in
private theorem domainAdvanceA {s : S} {σ : State Unit} (H : NdOKA (st := st) s σ) :
    let i := core.num.U64.wrapping_add (domIndexWordA (st := st) s) 1#u64
    (if i ≥ layout.NUM_DOMAIN_SCHEDULES then ok (domStartWordA (st := st) s) else do
      let dur ← sched.dom_sched_duration st s i
      if dur = 0#u64 then ok (domStartWordA (st := st) s) else ok i) ⦃ k =>
      k < layout.NUM_DOMAIN_SCHEDULES ∧
      k.val = fl4NextDomainIndex layout.NUM_DOMAIN_SCHEDULES.val σ.domainIndex σ.domainStartIndex σ.domainList ⦄ := by
  let i := core.num.U64.wrapping_add (domIndexWordA (st := st) s) 1#u64
  have hi : i.val = (σ.domainIndex + 1) % 2^64 := by
    simp [i, core.num.U64.wrapping_add_val_eq, H.index, U64.size_def, U64.numBits]
  have eq : i ≥ layout.NUM_DOMAIN_SCHEDULES ↔ layout.NUM_DOMAIN_SCHEDULES.val ≤ i.val := Iff.rfl
  change (if i ≥ layout.NUM_DOMAIN_SCHEDULES then _ else _) ⦃ _ ⦄
  unfold fl4NextDomainIndex
  rw [← hi]
  dsimp only
  by_cases b : i ≥ layout.NUM_DOMAIN_SCHEDULES
  · simpa only [if_pos b, if_pos (eq.1 b), WP.spec_ok] using And.intro H.startBound H.start
  · have ib : i < layout.NUM_DOMAIN_SCHEDULES := by
      change ¬layout.NUM_DOMAIN_SCHEDULES.val ≤ i.val at b
      exact Nat.lt_of_not_ge b
    obtain ⟨p, d, w, hp, _, hv, hd, _, _⟩ := H.table i ib
    have z : w = 0#u64 ↔ p.2 = 0 := by
      constructor
      · intro e
        have e' := congrArg BitVec.toNat hv
        rw [e] at e'
        have lt : p.2.toNat < 2 ^ 64 :=
          Nat.lt_of_lt_of_le p.2.isLt (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth] at e'
        change 0 = p.2.toNat % 2^64 at e'
        rw [Nat.mod_eq_of_lt lt] at e'
        exact e'.symm
      · intro e
        apply eq_of_bv
        simpa [e] using hv
    rw [if_neg b, if_neg (fun h => b (eq.2 h)), hd, bind_ok, hp]
    change (if w = 0#u64 then _ else _) ⦃ k => _ ∧ UScalar.val k = (if p.2 = 0 then _ else _) ⦄
    by_cases h0 : w = 0#u64
    · simp only [if_pos h0, if_pos (z.1 h0), WP.spec_ok]
      exact ⟨H.startBound, H.start⟩
    · simp only [if_neg h0, if_neg (fun e => h0 (z.2 e)), WP.spec_ok]
      exact ⟨ib, rfl⟩

set_option maxHeartbeats 600000 in
/-- The five concrete next-domain writes and the matching choice in the
abstract domain list, including the zero-duration sentinel. -/
theorem next_domain_wordsA {s : S} {σ : State Unit} (H : NdOKA (st := st) s σ) :
    sched.next_domain st s ⦃ s' => ∃ k d w : U64,
      let i := fl4NextDomainIndex layout.NUM_DOMAIN_SCHEDULES.val σ.domainIndex σ.domainStartIndex σ.domainList
      k.val = i ∧
      (∃ p, σ.domainList[i]? = some p ∧ d.bv = ucast 64 p.1 ∧ w.bv = ucast 64 p.2) ∧
      s' = domainWriteA (st := st) (domainWriteA (st := st) (nextDomainPrefixA (st := st) s k) layout.ks.CUR_DOMAIN d)
        layout.ks.DOMAIN_TIME w ⦄ := by
  unfold sched.next_domain
  rw [eq_of_spec_fd (obj.ks_get.spec s _), bind_ok]
  simp only [lift, bind_ok, eq_of_spec_fd (obj.ks_get.spec s layout.ks.DOM_SCHED_START)]
  refine WP.spec_bind (domainAdvanceA H) ?_
  rintro i ⟨hi, hIndex⟩
  obtain ⟨p, d, w, hp, hd, hw, _, frD, frW⟩ := H.table i hi
  rw [eq_of_spec_fd (obj.ks_set.spec s _ _), bind_ok, eq_of_spec_fd (sched.set_reprogram.spec _), bind_ok,
    eq_of_spec_fd (obj.ks_set.spec _ _ _), bind_ok]
  change (do
    let d ← sched.dom_sched_domain st (nextDomainPrefixA (st := st) s i) i
    let t ← sched.dom_sched_duration st (nextDomainPrefixA (st := st) s i) i
    let s4 ← obj.ks_set st (nextDomainPrefixA (st := st) s i) layout.ks.CUR_DOMAIN d
    obj.ks_set st s4 layout.ks.DOMAIN_TIME t) ⦃ _ ⦄
  rw [frD, bind_ok, frW, bind_ok, eq_of_spec_fd (obj.ks_set.spec _ _ _), bind_ok,
    eq_of_spec_fd (obj.ks_set.spec _ _ _), WP.spec_ok]
  exact ⟨i, d, w, hIndex, ⟨p, hIndex ▸ hp, hd, hw⟩, rfl⟩

theorem send_pending_silentA (s : S) (a : A)
    (lo : L.mem s (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING) = 0#u64)
    (hi : L.mem s (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING_HI) = 0#u64) :
    smp.send_pending st ar s a = ok (s, a) := by
  unfold smp.send_pending
  rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _), bind_ok,
    eq_of_spec_fd (obj.node_get.spec s _ _), bind_ok, lo, hi]
  simp only [lift, bind_ok, show (0#u64 ||| 0#u64) = 0#u64 from by decide, show (0#u64 != 0#u64) = false from by decide, Bool.false_eq_true, ↓reduceIte]

end

end Fl4ProofsA64.P3.Sched
