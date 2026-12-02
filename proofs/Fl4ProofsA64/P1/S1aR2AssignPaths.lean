/-
P1 (aarch64): Assign adds one empty active user root.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AssignRoot
import Fl4ProofsA64.P1.S1aR2Transport

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {pool x root tag asid index off : U64}

private theorem S1aAssignWrite.offObject
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    {y p delta : U64} {size : Nat} (live : y ∈ OS) (object : H p = some (.other size))
    (key : RngKeyA (capA st s y)) (ptr : ptrA (capA st s y) = p)
    (notPool : kindA (capA st s y) ≠ 21) (bound : delta.val < 2 ^ size) :
    wa p delta ≠ wa pool off := by
  obtain ⟨_, _, poolObj, slot, member, base, cap, _⟩ :=
    h.poolCaps.present index event.poolIndex pool event.poolLink event.poolNonzero
  have distinct : p ≠ pool := by
    intro eq
    apply notPool
    have kind := kinds.kind y live slot member key (cap ▸ RngKeyA.ap _ _)
      (by rw [ptr, cap, ptrA_ap, eq])
    simpa only [cap, kindA] using kind
  exact tableWordsNe heap object poolObj distinct bound event.offBound

/-- Every live HighVSpace header word is disjoint from the selected pool write. -/
theorem S1aAssignWrite.highHeader
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    (r : U64) (live : r ∈ Hr) (o : U64) (bound : o.val < 4096) (al : o.val % 8 = 0) :
    L.mem q (wa r o) = L.mem s (wa r o) := by
  have loc : PtW Pt (wa r o) := ⟨r, h.place.tables (h.place.high.sub live), o, bound, al, rfl⟩
  rw [h.highRoots] at live
  obtain ⟨y, hy, m, a, cap⟩ := live
  exact event.write.memory _ (Or.inl loc) (event.offObject h heap kinds hy (h.highObjects y hy r m a cap)
    (cap ▸ RngKeyA.hv _ _ _) (by rw [cap, ptrA_hv]) (by simp [cap, kindA]) (by omega))

/-- Every previously active user descriptor is disjoint from the Assign pool write. -/
theorem S1aAssignWrite.oldPathWord
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    {k a t o : U64} {sh b : Nat} (path : S1aPath st Pp n s k a sh b t)
    (bound : o.val < s1aTableWidth k n sh) (al : o.val % 8 = 0) :
    L.mem q (wa t o) = L.mem s (wa t o) :=
  event.write.memory _ (Or.inl (h.pathWord path bound al))
    (h.pathWordOffPool heap kinds path bound event.poolLive event.offBound)

/-- The Assign word has a root tag. Any table edge at an aligned VSpace word is kept. -/
theorem S1aAssignWrite.edgeKept
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    {addr : U64} (loc : PtW Pt addr) (edge : L.mem q addr &&& 3#u64 = 3#u64) :
    L.mem q addr = L.mem s addr := by
  refine event.write.memory addr (Or.inl loc) fun same => ?_
  rw [same, event.write.descriptor, (event.value h heap).2] at edge
  rcases event.before with ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩ <;> rw [eq] at edge <;> cases edge

/-- The new entry and the old entries partition all post-Assign pool reads. -/
theorem S1aAssignWrite.poolWord
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    {p o : U64} (live : p ∈ PoolSet st Pp s) (bound : o.val < 4096) (al : o.val % 8 = 0) :
    L.mem q (wa p o) = L.mem s (wa p o) ∨ L.mem q (wa p o) = root ||| tag := by
  by_cases base : p = pool
  · by_cases delta : o = off
    · rw [base, delta]
      exact Or.inr event.write.descriptor
    · exact Or.inl (event.poolFrame h heap p live o bound al (Or.inr delta))
  · exact Or.inl (event.poolFrame h heap p live o bound al (Or.inl base))

/-- The new root's exact user address and table base, as used by the executable walk. -/
def S1aAssignedPath (n root tag asid k a : U64) (sh b : Nat) (t : U64) : Prop :=
  k = tag ∧ a = asid ∧ sh = s1aTopShift tag n ∧ b = (if tag = 2#u64 then 2 ^ 64 - 2 ^ 39 else 0) ∧
    t = (if tag = 2#u64 then wa root 4096#u64 else root)

/-- Assign publishes an empty table at the newly selected user root. -/
theorem S1aAssignWrite.assignedEmpty
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    {k a t o : U64} {sh b : Nat} (fresh : S1aAssignedPath n root tag asid k a sh b t)
    (bound : o.val < s1aTableWidth k n sh) (al : o.val % 8 = 0) :
    L.mem q (wa t o) = 0#u64 := by
  obtain ⟨stage, id, level, _, base⟩ := fresh
  subst k a sh t
  have extent := lt_of_lt_of_le bound (s1aTableWidth.leStorage tag n (s1aTopShift tag n))
  have key := event.before.rangeKey
  rcases event.before with ⟨rfl, id, cap⟩ | ⟨rfl, id, cap⟩ | ⟨rfl, id, va, cap⟩
  · have inside : o.val < 4096 := by simpa [s1aTableStorage] using extent
    have nroot := h.nativeRoots x event.rootSlot root false id cap
    have loc : PtW Pt (wa root o) := ⟨root, nroot.2, o, inside, al, rfl⟩
    have diff := event.offObject h heap kinds (delta := o) event.rootSlot nroot.1 key.1 key.2 (by simp [cap, kindA]) (by omega)
    have old := h.capRefs.nativeEmpty x event.rootSlot root id cap o inside al
    simpa only [show (0#u64 : U64) ≠ 2#u64 by decide, ite_false] using
      (event.write.memory _ (Or.inl loc) diff).trans old
  · have inside : o.val < 4096 := by simpa [s1aTableStorage] using extent
    have live : root ∈ Hr := by rw [h.highRoots]; exact ⟨x, event.rootSlot, false, id, cap⟩
    have fits : (4096#u64 : U64).val + o.val < 2 ^ 64 := by change 4096 + o.val < 2 ^ 64; omega
    have offset : (wa 4096#u64 o).val < 2 ^ 13 := by rw [wadd_val fits]; change 4096 + o.val < 2 ^ 13; omega
    have loc : PtW Pt (wa (wa root 4096#u64) o) :=
      ⟨_, h.highFootprint ⟨root, live, Or.inr ⟨rfl, rfl⟩⟩, o, inside, al, rfl⟩
    have diff : wa (wa root 4096#u64) o ≠ wa pool off := by
      rw [waddA_assoc root 4096#u64 o fits]
      exact event.offObject h heap kinds event.rootSlot (h.highObjects x event.rootSlot root false id cap)
        key.1 key.2 (by simp [cap, kindA]) offset
    have old := h.capRefs.highEmpty x event.rootSlot root id cap o inside al
    change L.mem q (wa (wa root 4096#u64) o) = 0#u64
    exact (event.write.memory _ (Or.inl loc) diff).trans old
  · have inside : o.val < 8192 := by simpa [s1aTableStorage] using extent
    obtain ⟨obj, granules⟩ := h.eptRoots x event.rootSlot root 0#u64 false id va cap
    have loc := ptw_mono granules (ptwb_gran (fun _ _ => Or.inr rfl)
      (show PtWb {root} (fun _ => 13) (wa root o) from ⟨root, Set.mem_singleton root, o, inside, al, rfl⟩))
    have diff := event.offObject h heap kinds (delta := o) event.rootSlot obj key.1 key.2 (by simp [cap, kindA]) (by omega)
    have old := h.core.lookup.zr x event.rootSlot root 8192 (Or.inr ⟨rfl, id, va, cap⟩) o inside al
    simpa only [show (1#u64 : U64) ≠ 2#u64 by decide, ite_false] using
      (event.write.memory _ (Or.inl loc) diff).trans old

set_option maxHeartbeats 3000000 in
/-- A post-Assign active path is an old path or the newly assigned user root.
The new root has no child edge. -/
theorem S1aAssignWrite.pathCases
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (named : PoolNamed st OS s) (kinds : KindA st OS s) (table : TabKeep st s q)
    {k a t : U64} {sh b : Nat} (path : S1aPath st Pp n q k a sh b t) :
    S1aPath st Pp n s k a sh b t ∨ S1aAssignedPath n root tag asid k a sh b t := by
  obtain ⟨rootValue, tagValue⟩ := event.value h heap
  have header (r : U64) (live : r ∈ Hr) :=
    event.highHeader h heap kinds r live 4088#u64 (by decide) (by decide)
  induction path with
  | @native a raw entry kind =>
    rcases event.entry h heap named table entry with prior | ⟨ids, rfl⟩
    · exact Or.inl (.native prior kind)
    · have stage : tag = 0#u64 := tagValue.symm.trans kind
      subst tag
      rw [show (root ||| 0#u64) = root by apply UScalar.eq_of_val_eq; simp [UScalar.val_or]]
      exact Or.inr ⟨rfl, ids, rfl, rfl, rfl⟩
  | @high a raw entry kind valid =>
    rcases event.entry h heap named table entry with prior | ⟨ids, rfl⟩
    · obtain ⟨y, hy, cap⟩ := h.core.root.backed a raw prior
      rw [kind] at cap
      rcases cap with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
      · cases bad
      · cases bad
      have live : raw &&& ~~~3#u64 ∈ Hr := by rw [h.highRoots]; exact ⟨y, hy, true, a, cap⟩
      rw [header _ live] at valid ⊢
      exact Or.inl (.high prior kind valid)
    · have stage : tag = 2#u64 := tagValue.symm.trans kind
      subst tag
      have live : root ∈ Hr := by
        rw [h.highRoots]
        rcases event.before with ⟨bad, _⟩ | ⟨_, id, cap⟩ | ⟨bad, _⟩
        · cases bad
        · exact ⟨x, event.rootSlot, false, id, cap⟩
        · cases bad
      rw [rootValue, header _ live, h.highLink root live]
      exact Or.inr ⟨rfl, ids, rfl, rfl, rfl⟩
  | @stage2 a raw entry kind =>
    rcases event.entry h heap named table entry with prior | ⟨ids, rfl⟩
    · exact Or.inl (.stage2 prior kind)
    · have stage : tag = 1#u64 := tagValue.symm.trans kind
      subst tag
      rw [rootValue]
      exact Or.inr ⟨rfl, ids, rfl, rfl, rfl⟩
  | child _ depth width al range edge ih =>
    rcases ih with prior | added
    · rw [event.oldPathWord h heap kinds prior width al] at edge ⊢
      exact Or.inl (.child prior depth width al range edge)
    · rw [event.assignedEmpty h heap kinds added width al] at edge
      cases edge

end Fl4ProofsA64.P1.W7.R.ST
