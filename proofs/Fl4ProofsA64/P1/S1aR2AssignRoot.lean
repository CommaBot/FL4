/-
P1 (aarch64): ASID-pool and cap agreement through the exact Assign write.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AssignWrite
import Fl4ProofsA64.P1.S1aR2UnmapRoute

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {pool x root tag asid index off : U64}

private theorem assignNativeKey (p : U64) (m : Bool) (a : U64) :
    RngKeyA (.Pml4 p m a) ∧ ptrA (.Pml4 p m a) = p :=
  ⟨⟨(okinj (physA_eq (.Pml4 p m a))).symm, rfl, rfl⟩, (okinj (ptrA_eq (.Pml4 p m a))).symm⟩

private theorem S1aUnassignedRoot.rangeKey {c : capability.Cap} {p k : U64}
    (h : S1aUnassignedRoot c p k) : RngKeyA c ∧ ptrA c = p := by
  rcases h with ⟨_, a, rfl⟩ | ⟨_, a, rfl⟩ | ⟨_, a, v, rfl⟩
  · exact assignNativeKey p false a
  · exact ⟨RngKeyA.hv p false a, ptrA_hv p false a⟩
  · exact ⟨RngKeyA.ept p 0#u64 false a v, ptrA_ept p 0#u64 false a v⟩

private theorem MappedAsidRoot.assignRangeKey {c : capability.Cap} {p a k : U64}
    (h : MappedAsidRoot c p a k) : RngKeyA c ∧ ptrA c = p := by
  rcases h with ⟨_, rfl⟩ | ⟨_, v, rfl⟩ | ⟨_, rfl⟩
  · exact assignNativeKey p true a
  · exact ⟨RngKeyA.ept p 0#u64 true a v, ptrA_ept p 0#u64 true a v⟩
  · exact ⟨RngKeyA.hv p true a, ptrA_hv p true a⟩

/-- An unassigned root cannot have a live mapped peer at its physical base. -/
theorem S1aAssignWrite.fresh (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (refs : S1aTableCaps st OS s) (kinds : KindA st OS s) :
    ∀ y ∈ OS, ∀ a k, ¬ MappedAsidRoot (capA st s y) root a k := by
  intro y hy a k candidate
  have left := event.before.rangeKey
  have right := candidate.assignRangeKey
  have kind := kinds.kind x event.rootSlot y hy left.1 right.1 (left.2.trans right.2.symm)
  rcases event.before with ⟨_, i, hx⟩ | ⟨_, i, hx⟩ | ⟨_, i, v, hx⟩ <;>
    rcases candidate with ⟨_, eq⟩ | ⟨_, va, eq⟩ | ⟨_, eq⟩ <;>
    simp only [hx, eq, kindA] at kind
  all_goals try omega
  all_goals
    have linked := refs.references x event.rootSlot y hy _
      (by rw [hx]; rfl) (by rw [eq]; rfl)
    rw [hx, eq] at linked
    cases linked

theorem S1aAssignWrite.value (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) :
    (root ||| tag) &&& ~~~3#u64 = root ∧ (root ||| tag) &&& 3#u64 = tag := by
  have rootAl : root.val % 4 = 0 := by
    have big : root.val % 4096 = 0 := by
      rcases event.before with ⟨_, a, cap⟩ | ⟨_, a, cap⟩ | ⟨_, a, v, cap⟩
      · exact (h.footprint root (h.nativeRoots x event.rootSlot root false a cap).2).1
      · have exactHeap := h.highObjects x event.rootSlot root false a cap
        have aligned := heap.align root _ exactHeap
        simp only [HKind.bits] at aligned
        omega
      · have exactHeap := (h.eptRoots x event.rootSlot root 0#u64 false a v cap).1
        have aligned := heap.align root _ exactHeap
        simp only [HKind.bits] at aligned
        omega
    omega
  have low : tag &&& 3#u64 = tag := by
    rcases event.before with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have baseClear := mask_of_aligned rootAl
  exact ⟨by simpa only [baseClear, low] using ts_end root tag,
    by simpa only [baseClear, low] using ts_state root tag⟩

theorem S1aAssignWrite.table (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) : TabKeep st s q := by
  have loc : PtW Pt (wa pool off) :=
    ⟨pool, h.place.pools event.poolLive, off, event.offBound, event.offAligned, rfl⟩
  refine ⟨event.write.base, fun i => ?_⟩
  rw [event.write.base]
  exact event.write.memory _ (Or.inr (asW_at _ i)) (fun eq => ptKs _ loc (eq ▸ asW_at _ i))

/-- Every other pool word agrees with its old value, including a different
offset of the assigned pool. -/
theorem S1aAssignWrite.poolFrame (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (p : U64) (live : p ∈ PoolSet st Pp s) (o : U64) (bound : o.val < 4096)
    (aligned : o.val % 8 = 0) (different : p ≠ pool ∨ o ≠ off) :
    L.mem q (wa p o) = L.mem s (wa p o) := by
  have pPt := h.place.pools live
  have poolPt := h.place.pools event.poolLive
  refine event.write.memory _ (Or.inl ⟨p, pPt, o, bound, aligned, rfl⟩) fun eq => ?_
  have pFine := (h.footprint p pPt).1
  have poolFine := (h.footprint pool poolPt).1
  have pFit := h.footprint.fit heap p pPt
  have poolFit := h.footprint.fit heap pool poolPt
  have offFits := event.offBound
  have values := congrArg UScalar.val eq
  rw [wadd_val (by omega : p.val + o.val < 2 ^ 64),
    wadd_val (by omega : pool.val + off.val < 2 ^ 64)] at values
  have hNat : p.val = pool.val ∧ o.val = off.val := by omega
  exact different.elim (fun h => h (UScalar.eq_of_val_eq hNat.1)) (fun h => h (UScalar.eq_of_val_eq hNat.2))

/-- The exact successor either retains a previous active entry or selects the
newly assigned ASID and root. -/
theorem S1aAssignWrite.entry (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (named : PoolNamed st OS s)
    (table : TabKeep st s q) {a raw : U64} (next : ActiveAsidRoot st Pp q a raw) :
    ActiveAsidRoot st Pp s a raw ∨ a = asid ∧ raw = root ||| tag := by
  rcases next.replaceWord h.poolCaps.toIdx named table event.poolIndex event.poolNonzero event.poolLink
      event.write.descriptor (event.poolFrame h heap) with keep | ⟨address, raw⟩
  · exact Or.inl keep
  · exact Or.inr ⟨UScalar.eq_of_val_eq (address.trans event.asidValue.symm), raw⟩

theorem S1aAssignWrite.rootAgreement (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (named : PoolNamed st OS s)
    (kinds : KindA st OS s) (table : TabKeep st s q) : RootAgreement st OS Pp q := by
  have ⟨rootValue, tagValue⟩ := event.value h heap
  refine h.core.root.assignWord h.poolCaps.toIdx named table event.rootSlot event.poolIndex
    event.poolNonzero event.poolLink event.asidValue event.write.descriptor (event.poolFrame h heap) event.write.other
    ?_ ?_ ?_
  · intro p a k candidate
    rcases event.before with ⟨_, id, cap⟩ | ⟨_, id, cap⟩ | ⟨_, id, v, cap⟩ <;>
      rw [cap] at candidate <;> rcases candidate with ⟨_, bad⟩ | ⟨_, _, bad⟩ | ⟨_, bad⟩ <;> cases bad
  · rw [rootValue]
    exact event.fresh h.capRefs kinds
  · rw [rootValue, tagValue]
    exact event.after

end Fl4ProofsA64.P1.W7.R.ST
