/-
P3 (AArch64): reply-stack premises at the IPC and MCS join.

IPC supplies the links and reply references. MCS supplies the SC name and owns
the SC's REPLY word. The SC unlink leaves the caller's TCB available for the
donation test. No named premises.
-/
import Fl4ProofsA64.P3.EpReplyStackA
import Fl4ProofsA64.P3.ScPopA
import Fl4ProofsA64.P1.QueueIpc

open Aeneas Aeneas.Std

namespace Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P1 Fl4SpecA64 Sched

/-- Supply the reply heap object and the four list and ownership facts used by `reply_pop_scA`. -/
theorem ReplyStackRelA.popFacts {T R C E : Set U64} {Bf : Set (U64 × Word)} {mem : U64 → U64} {σ : State Unit}
    {scRef : U64 → ObjRef} {stack : U64 → List U64} {sc r : U64}
    (hP : EPlaced T E R Bf) (hEp : EpStateRel T E R Bf mem σ)
    (h : ReplyStackRelA mem R C σ scRef stack) (hc : sc ∈ C) (hh : (stack sc).head? = some r) :
    ∃ xr, σ.kheap (specPtr r) = some (.reply xr) ∧ xr.replySc = some (scRef sc) ∧
      (∀ x n, σ.kheap (scRef sc) = some (.schedContext x n) → x.scReplies.head? = some (specPtr r)) ∧
      (∀ x n, σ.kheap (scRef sc) = some (.schedContext x n) →
        x.scReplies.tail.head? = optRefS (mem (rPrevA r) &&& ~~~1#u64)) ∧
      (∀ x n p, σ.kheap (scRef sc) = some (.schedContext x n) → x.scReplies.tail.head? = some p →
        ∃ xp, σ.kheap p = some (.reply xp)) := by
  obtain ⟨⟨x, n, hk, hL⟩, hmem, _, hwords⟩ := h.stackRel sc hc
  obtain ⟨rs, hr⟩ : ∃ rs, stack sc = r :: rs := by
    cases e : stack sc with
    | nil => simp [e] at hh
    | cons a tail =>
      simp [e] at hh
      exact ⟨tail, by rw [hh]⟩
  have hrR : r ∈ R := hmem r (by simp [hr])
  obtain ⟨xr, hkr, _⟩ := hEp.reply r hrR
  have hList : ∀ y k, σ.kheap (scRef sc) = some (.schedContext y k) → y.scReplies = specPtr r :: rs.map specPtr := by
    intro y k hy
    rw [hk] at hy
    cases hy
    simpa [hr] using hL
  have hprev : mem (rPrevA r) = rs.headD 0#u64 := by
    have hv := (hwords 0 (by simp [hr])).1
    cases rs <;> simpa [hr, List.headD] using hv
  refine ⟨xr, hkr, (h.owner r hrR xr hkr _).2 ⟨sc, hc, rfl, hh⟩, ?_, ?_, ?_⟩
  · intro y k hy
    rw [hList y k hy]
    rfl
  · intro y k hy
    rw [hList y k hy, hprev]
    cases rs with
    | nil => simp [optRefS]
    | cons p ps =>
      have hpR : p ∈ R := hmem p (by simp [hr])
      have ha := (hP.rep p hpR).1
      have hn : p ≠ 0#u64 := fun e => (hP.rep p hpR).2.1 (by rw [e]; rfl)
      rw [List.headD_cons, mask1_of_even (by omega), optRefS_ne hn]
      rfl
  · intro y k p hy hp
    rw [hList y k hy] at hp
    cases rs with
    | nil => simp at hp
    | cons q qs =>
      have hqR : q ∈ R := hmem q (by simp [hr])
      have eq : specPtr q = p := by simpa using hp
      obtain ⟨xp, hkp, _⟩ := hEp.reply q hqR
      exact ⟨xp, eq ▸ hkp⟩

private theorem replyScKeepsTcb {σ : State Unit} {r t : ObjRef} {xt : Tcb}
    (ht : σ.kheap t = some (.tcb xt)) (v : Option ObjRef) :
    (rscA σ r v).kheap t = some (.tcb xt) := by
  rcases rscA_kheap σ r v t with h | ⟨rfl, x, hx, _⟩
  · exact h.trans ht
  · rw [ht] at hx
    cases hx

/-- Unlinking the SC's reply head preserves the caller's TCB. -/
theorem popStA_keepsTcb {σ : State Unit} {sc r t : ObjRef} {xs : SchedContext} {n : Nat} {xt : Tcb}
    (hs : σ.kheap sc = some (.schedContext xs n)) (ht : σ.kheap t = some (.tcb xt)) :
    (popStA σ sc xs n r).kheap t = some (.tcb xt) := by
  have hne : t ≠ sc := by intro e; rw [e, hs] at ht; cases ht
  have ht' : (repStA σ sc xs n xs.scReplies.tail).kheap t = some (.tcb xt) := (repStA_ne hne).trans ht
  apply replyScKeepsTcb
  cases e : xs.scReplies.tail with
  | nil => simpa only [e, fixHdA_nil] using ht'
  | cons h _ => simpa only [e, fixHdA_cons] using replyScKeepsTcb (r := h) ht' (some sc)

/-- The spec's pre-unlink caller-SC test reads the same value at the post-unlink state. -/
theorem callerScAfterUnlinkA {σ : State Unit} {sc r t : ObjRef} {xs : SchedContext} {n : Nat} {xt : Tcb}
    (hs : σ.kheap sc = some (.schedContext xs n)) (ht : σ.kheap t = some (.tcb xt)) :
    getTcbObjRef Tcb.tcbSchedContext t (popStA σ sc xs n r) =
      ({(xt.tcbSchedContext, popStA σ sc xs n r)}, False) :=
  threadGet_eqSc _ (popStA_keepsTcb hs ht)

/-- Every spec SC has a concrete name in the joint SC set. -/
def ScCovA (C : Set U64) (m : McState) (σ : State Unit) : Prop :=
  ∀ p x n, σ.kheap p = some (.schedContext x n) → ∃ c ∈ C, p = scNameA m c

/-- The coverage needed by `reply_remove` for the reply it removes. -/
def ScReplyCovA (C : Set U64) (m : McState) (σ : State Unit) (r : ObjRef) : Prop :=
  ∀ p x n, σ.kheap p = some (.schedContext x n) → r ∈ x.scReplies → ∃ c ∈ C, p = scNameA m c

theorem ScCovA.reply {C : Set U64} {m : McState} {σ : State Unit} (h : ScCovA C m σ) (r : ObjRef) :
    ScReplyCovA C m σ r := fun p x n hk _ => h p x n hk

private theorem scWithReplyOfUnique {σ : State Unit} {r p : ObjRef}
    (h : ∀ q, (∃ y n, σ.kheap q = some (.schedContext y n) ∧ r ∈ y.scReplies) ↔ q = p) :
    scWithReply r σ = some p := by
  classical
  have hu : ∃! q, decide (∃ y n, σ.kheap q = some (.schedContext y n) ∧ r ∈ y.scReplies) = true :=
    ⟨p, decide_eq_true ((h p).2 rfl), fun q hq => (h q).1 (of_decide_eq_true hq)⟩
  unfold scWithReply partialInv
  rw [if_pos hu]
  congr 1
  apply (h _).1
  apply of_decide_eq_true
  unfold The
  rw [dif_pos hu]
  exact (Classical.choose_spec hu).1

/-- Whole-heap lookup of a reply on a tracked SC, using the caller's coverage. -/
theorem ReplyStackRelA.scWithReply_some {R C : Set U64} {mem : U64 → U64} {σ : State Unit}
    {m : McState} {stack : U64 → List U64} (H : ReplyStackRelA mem R C σ (scNameA m) stack)
    {sc r : U64} (hc : sc ∈ C) (hr : r ∈ stack sc) (cov : ScReplyCovA C m σ (specPtr r)) :
    scWithReply (specPtr r) σ = some (scNameA m sc) := by
  apply scWithReplyOfUnique
  intro p
  constructor
  · rintro ⟨x, n, hk, hx⟩
    obtain ⟨q, hq, rfl⟩ := cov p x n hk hx
    obtain ⟨⟨y, k, hy, hl⟩, _⟩ := H.stackRel q hq
    rw [hk] at hy
    cases hy
    rw [hl, List.mem_map] at hx
    obtain ⟨d, hd, hEq⟩ := hx
    have e := H.unique q hq sc hc r (specPtr_inj hEq ▸ hd) hr
    rw [e]
  · rintro rfl
    obtain ⟨⟨x, n, hk, hl⟩, _⟩ := H.stackRel sc hc
    exact ⟨x, n, hk, by rw [hl]; exact List.mem_map_of_mem hr⟩

/-- The whole-heap search returns none for a detached reply. -/
theorem ReplyStackRelA.scWithReply_none {R C : Set U64} {mem : U64 → U64} {σ : State Unit}
    {m : McState} {stack : U64 → List U64} (H : ReplyStackRelA mem R C σ (scNameA m) stack)
    {r : U64} (hr : ∀ sc ∈ C, r ∉ stack sc) (cov : ScReplyCovA C m σ (specPtr r)) :
    scWithReply (specPtr r) σ = none := by
  classical
  unfold scWithReply partialInv
  rw [if_neg]
  rintro ⟨p, hp, _⟩
  obtain ⟨x, n, hk, hx⟩ := of_decide_eq_true hp
  obtain ⟨c, hc, rfl⟩ := cov p x n hk hx
  obtain ⟨⟨y, k, hy, hl⟩, _⟩ := H.stackRel c hc
  rw [hk] at hy
  cases hy
  rw [hl, List.mem_map] at hx
  obtain ⟨d, hd, hEq⟩ := hx
  exact hr c hc (specPtr_inj hEq ▸ hd)

end Fl4ProofsA64.P3.Endp
