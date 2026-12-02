/-
P1 (aarch64): raw Stage-2 reachability and typing across ASIDPool Assign.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AssignCaps
import Fl4ProofsA64.P1.S1aR2MapReach

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {pool x root tag asid index off : U64}

/-- The Stage-2 witnesses grow only for a Stage-2 root publication. -/
def s1aAssignEpt (tag root : U64) (Te : Set U64) : Set U64 :=
  if tag = 1#u64 then insert root Te else Te

def s1aAssignRe (tag root n : U64) (Re : U64 → Nat) : U64 → Nat :=
  if tag = 1#u64 then Function.update Re root (s2lv n - 1) else Re

def s1aAssignBits (tag root : U64) (bits : U64 → Nat) : U64 → Nat :=
  if tag = 1#u64 then Function.update bits root 13 else bits

theorem S1aAssignWrite.unmappedStage2
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off) (tg : tag = 1#u64) :
    UnmCap (capA st s x) root 8192 := by
  rcases ev.before with ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨_, a, va, cap⟩
  · rw [tg] at eq
    cases eq
  · rw [tg] at eq
    cases eq
  · exact Or.inr ⟨rfl, a, va, cap⟩

theorem S1aAssignWrite.stage2KeepType
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {p : U64} (old : S2Reach st (PoolSet st Pp s) Re bits s p) :
    p ∈ s1aAssignEpt tag root Te ∧ s1aAssignRe tag root n Re p = Re p ∧
      s1aAssignBits tag root bits p = bits p := by
  have prior := h.core.stage2.reachableMember old
  by_cases tg : tag = 1#u64
  · have different : p ≠ root := by
      rintro rfl
      exact h.core.lookup.unmR2 ev.rootSlot (ev.unmappedStage2 tg) ⟨prior, old⟩
    simp [s1aAssignEpt, s1aAssignRe, s1aAssignBits, tg, Function.update_of_ne different, prior]
  · simp [s1aAssignEpt, s1aAssignRe, s1aAssignBits, tg, prior]

private theorem S1aAssignWrite.stage2RootNoEdge
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (tg : tag = 1#u64) {o : U64} (width : o.val < 2 ^ s1aAssignBits tag root bits root)
    (al : o.val % 8 = 0) (edge : L.mem q (wa root o) &&& 3#u64 = 3#u64) : False := by
  have size : s1aAssignBits tag root bits root = 13 := by simp [s1aAssignBits, tg]
  rw [size] at width
  have cap := ev.unmappedStage2 tg
  obtain ⟨_, a, va, eq⟩ := cap.resolve_left (by rintro ⟨bad, _⟩; omega)
  have loc := ptw_mono (h.eptRoots x ev.rootSlot root 0#u64 false a va eq).2
    (ptwb_gran (fun _ _ => Or.inr rfl)
      (show PtWb {root} (fun _ => 13) (wa root o) from ⟨root, Set.mem_singleton root, o, width, al, rfl⟩))
  rw [ev.edgeKept h heap loc edge, h.core.lookup.zr x ev.rootSlot root 8192 cap o width al] at edge
  cases edge

set_option maxHeartbeats 2900000 in
/-- Raw IPA reach can gain only the assigned root, whose words were zero. -/
theorem S1aAssignWrite.rawStage2
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (table : TabKeep st s q)
    {p : U64} (reach : S2Reach st (PoolSet st Pp q) (s1aAssignRe tag root n Re) (s1aAssignBits tag root bits) q p) :
    S2Reach st (PoolSet st Pp s) Re bits s p ∨ tag = 1#u64 ∧ p = root := by
  have ⟨value, low⟩ := ev.value h heap
  induction reach with
  | @root p o live width al kind =>
    rw [table.poolSet_eq] at live
    rcases ev.poolWord h heap live width al with old | added
    · rw [old] at kind ⊢
      exact Or.inl (.root live width al kind)
    · rw [added, value]
      rw [added, low] at kind
      exact Or.inr ⟨kind, rfl⟩
  | @step p o _ level width al edge ih =>
    rcases ih with old | ⟨tg, rfl⟩
    · obtain ⟨_, depth, size⟩ := ev.stage2KeepType h old
      rw [depth] at level
      rw [size] at width
      have loc := ptw_mono h.place.granules
        (ptwb_gran h.place.stage2.sz ⟨p, h.core.stage2.reachableMember old, o, width, al, rfl⟩)
      have kept := ev.edgeKept h heap loc edge
      rw [kept] at edge ⊢
      exact Or.inl (.step old level width al edge)
    · exact (ev.stage2RootNoEdge h heap tg width al edge).elim

private theorem S1aAssignWrite.stage2RootTyping
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    {p o : U64} (live : p ∈ PoolSet st Pp s) (width : o.val < 4096) (al : o.val % 8 = 0)
    (nz : L.mem q (wa p o) ≠ 0#u64) :
    ((L.mem q (wa p o) &&& 3#u64) = 0#u64 ∧ L.mem q (wa p o) ∉ Hr) ∨
    ((L.mem q (wa p o) &&& 3#u64) = 2#u64 ∧ (L.mem q (wa p o) &&& ~~~3#u64) ∈ Hr) ∨
    ((L.mem q (wa p o) &&& 3#u64) = 1#u64 ∧
      (L.mem q (wa p o) &&& ~~~3#u64) ∈ s1aAssignEpt tag root Te ∧
      s1aAssignRe tag root n Re (L.mem q (wa p o) &&& ~~~3#u64) + 1 = s2lv n ∧
      s2rb n ≤ s1aAssignBits tag root bits (L.mem q (wa p o) &&& ~~~3#u64)) := by
  rcases ev.poolWord h heap live width al with old | added
  · rw [old] at nz ⊢
    rcases h.core.stage2.tag p live o width al nz with native | high | ⟨stage, _, depth, size⟩
    · exact Or.inl native
    · exact Or.inr (Or.inl high)
    · obtain ⟨member, sameDepth, sameSize⟩ := ev.stage2KeepType h (.root live width al stage)
      exact Or.inr (Or.inr ⟨stage, member, by rw [sameDepth]; exact depth, by simpa only [sameSize] using size⟩)
  · have ⟨value, low⟩ := ev.value h heap
    rw [added, value, low]
    rcases ev.before with ⟨tg, a, cap⟩ | ⟨tg, a, cap⟩ | ⟨tg, a, va, cap⟩
    · refine Or.inl ⟨tg, fun member => ?_⟩
      have zeroTag : root ||| tag = root := by rw [tg]; apply UScalar.eq_of_val_eq; simp [UScalar.val_or]
      rw [zeroTag] at member
      have native := (h.nativeRoots x ev.rootSlot root false a cap).1
      rw [h.highRoots] at member
      obtain ⟨y, hy, m, a', cp⟩ := member
      have high := h.highObjects y hy root m a' cp
      rw [native] at high
      cases high
    · refine Or.inr (Or.inl ⟨tg, ?_⟩)
      rw [h.highRoots]
      exact ⟨x, ev.rootSlot, false, a, cap⟩
    · refine Or.inr (Or.inr ⟨tg, ?_, ?_, ?_⟩)
      · simp [s1aAssignEpt, tg]
      · simp [s1aAssignRe, tg]
        have bound := s2lv_ge n
        omega
      · simp [s1aAssignBits, tg, s2rb]
        split <;> decide

set_option maxHeartbeats 3100000 in
/-- The narrowed Stage-2 typing at the same post state as the exact Assign write. -/
theorem S1aAssignWrite.stage2Typing
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (kinds : KindA st OS s) (table : TabKeep st s q) :
    S2TyR st n (PoolSet st Pp q) Hr (s1aAssignEpt tag root Te)
      (s1aAssignRe tag root n Re) (s1aAssignBits tag root bits) q := by
  refine ⟨?_, ?_, ?_⟩
  · intro p live o width al nz
    rw [table.poolSet_eq] at live
    exact ev.stage2RootTyping h heap live width al nz
  · intro r live
    rw [ev.highHeader h heap kinds r live 4088#u64 (by decide) (by decide)]
    exact h.core.stage2.hi r live
  · intro p _ path deep o width al edge
    rcases ev.rawStage2 h heap table path with prior | ⟨tg, rfl⟩
    · obtain ⟨_, depth, size⟩ := ev.stage2KeepType h prior
      rw [depth] at deep ⊢
      rw [size] at width
      have placed := h.core.stage2.reachableMember prior
      have loc := ptw_mono h.place.granules (ptwb_gran h.place.stage2.sz ⟨p, placed, o, width, al, rfl⟩)
      have kept := ev.edgeKept h heap loc edge
      rw [kept] at edge ⊢
      obtain ⟨member, childDepth, _⟩ := ev.stage2KeepType h (.step prior deep width al edge)
      exact ⟨member, by rw [childDepth]; exact (h.core.stage2.desc p placed prior deep o width al edge).2⟩
    · exact (ev.stage2RootNoEdge h heap tg width al edge).elim

end Fl4ProofsA64.P1.W7.R.ST
