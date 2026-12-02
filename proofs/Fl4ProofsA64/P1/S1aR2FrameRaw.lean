/-
P1 (aarch64): raw reachability and typing after an exact frame-descriptor write.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FramePaths
import Fl4ProofsA64.P1.S1aR2MapReach

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {slot addr word tag asid : U64} {level va : Nat} {cap : capability.Cap}

set_option maxHeartbeats 2300000 in
/-- An exact frame write leaves the narrowed Stage-1 typing valid on the
same tables and permits no new raw reachable table. -/
theorem S1aMapWrite.frameRawStage1
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (atSlot : S1aSlotAt st Pp n s tag asid va level addr)
    (leaf : word = 0#u64 ∨ s1aLeafValid word level)
    (write : S1aMapWrite st OS Pt s q slot addr word cap) :
    VsTyR st (L.ksb q) (PoolSet st Pp q) ∅ Tb Lv q ∧
      ∀ p, VsReach st (PoolSet st Pp q) ∅ Lv q p → VsReach st (PoolSet st Pp s) ∅ Lv s p := by
  obtain ⟨tab, pools⟩ := write.keepAsid h heap kinds ptKs atSlot
  have edge {p o : U64} (prior : VsReach st (PoolSet st Pp s) ∅ Lv s p) (depth : Lv p < 3)
      (width : o.val < 4096) (al : o.val % 8 = 0)
      (valid : L.mem q (wa p o) &&& 3#u64 = 3#u64) : L.mem q (wa p o) = L.mem s (wa p o) := by
    have different : wa p o ≠ addr := by
      intro eq
      have levelEq := (h.mapStage1Source heap kinds atSlot prior width eq).2
      rw [eq, write.descriptor] at valid
      exact s1aLeafNotTable leaf (by omega) valid
    have placed := h.core.stage1.reachableMember prior
    exact write.memory _ (Or.inl ⟨p, h.place.tables placed, o, width, al, rfl⟩) different
  have back : ∀ p, VsReach st (PoolSet st Pp q) ∅ Lv q p → VsReach st (PoolSet st Pp s) ∅ Lv s p := by
    rw [tab.poolSet_eq]
    intro p reached
    induction reached with
    | hr live => exact live.elim
    | root0 live bound al nz tagged =>
      rw [pools _ live _ bound al] at nz tagged ⊢
      exact .root0 live bound al nz tagged
    | root2 live bound al tagged =>
      rw [pools _ live _ bound al] at tagged ⊢
      exact .root2 live bound al tagged
    | step _ depth width al tagged prior =>
      have kept := edge prior depth width al tagged
      rw [kept] at tagged ⊢
      exact .step prior depth width al tagged
  refine ⟨⟨?_, ?_, ?_⟩, back⟩
  · intro o lo hi al nz
    rw [tab.off lo hi al] at nz ⊢
    rw [tab.poolSet_eq]
    exact h.core.stage1.tbl o lo hi al nz
  · intro p hp o bound al nz
    have old : p ∈ PoolSet st Pp s := tab.poolSet_eq ▸ hp
    rw [pools p old o bound al] at nz ⊢
    exact h.core.stage1.pool p old o bound al nz
  · intro p hp reached depth o bound al tagged
    have prior := back p reached
    have kept := edge prior depth bound al tagged
    rw [kept] at tagged ⊢
    exact h.core.stage1.desc p hp prior depth o bound al tagged

set_option maxHeartbeats 2300000 in
/-- An exact frame write leaves Stage-2 table layout and typing valid and
permits no new raw reachable table. -/
theorem S1aMapWrite.frameRawStage2
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (atSlot : S1aSlotAt st Pp n s tag asid va level addr)
    (leaf : word = 0#u64 ∨ s1aLeafValid word level)
    (write : S1aMapWrite st OS Pt s q slot addr word cap) :
    S2TyR st n (PoolSet st Pp q) Hr Te Re bits q ∧
      ∀ p, S2Reach st (PoolSet st Pp q) Re bits q p → S2Reach st (PoolSet st Pp s) Re bits s p := by
  obtain ⟨tab, pools⟩ := write.keepAsid h heap kinds ptKs atSlot
  have edge {p o : U64} (prior : S2Reach st (PoolSet st Pp s) Re bits s p) (depth : 0 < Re p)
      (width : o.val < 2 ^ bits p) (al : o.val % 8 = 0)
      (valid : L.mem q (wa p o) &&& 3#u64 = 3#u64) : L.mem q (wa p o) = L.mem s (wa p o) := by
    have different : wa p o ≠ addr := by
      intro eq
      have levelEq := (h.mapStage2Source heap kinds atSlot prior width eq).2
      rw [eq, write.descriptor] at valid
      exact s1aLeafNotTable leaf (by omega) valid
    have placed := h.core.stage2.reachableMember prior
    have loc := ptw_mono h.place.granules (ptwb_gran h.place.stage2.sz ⟨p, placed, o, width, al, rfl⟩)
    exact write.memory _ (Or.inl loc) different
  have back : ∀ p, S2Reach st (PoolSet st Pp q) Re bits q p → S2Reach st (PoolSet st Pp s) Re bits s p := by
    rw [tab.poolSet_eq]
    intro p reached
    induction reached with
    | root live bound al tagged =>
      rw [pools _ live _ bound al] at tagged ⊢
      exact .root live bound al tagged
    | step _ depth width al tagged prior =>
      have kept := edge prior depth width al tagged
      rw [kept] at tagged ⊢
      exact .step prior depth width al tagged
  refine ⟨⟨?_, ?_, ?_⟩, back⟩
  · intro p hp o bound al nz
    have old : p ∈ PoolSet st Pp s := tab.poolSet_eq ▸ hp
    rw [pools p old o bound al] at nz ⊢
    exact h.core.stage2.tag p old o bound al nz
  · intro root live
    rw [write.highHeader h heap kinds atSlot live 4088#u64 (by decide) (by decide)]
    exact h.core.stage2.hi root live
  · intro p hp reached depth o bound al tagged
    have prior := back p reached
    have kept := edge prior depth bound al tagged
    rw [kept] at tagged ⊢
    exact h.core.stage2.desc p hp prior depth o bound al tagged

end Fl4ProofsA64.P1.W7.R.ST
