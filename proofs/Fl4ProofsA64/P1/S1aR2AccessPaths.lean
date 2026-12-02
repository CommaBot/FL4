/-
P1 (aarch64): active paths and raw table typing after access-flag clearing.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AccessBits
import Fl4ProofsA64.P1.S1aR2Transport

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {s q : S} {n : U64}

private theorem S1aAccessWrite.stage1Back (edit : S1aAccessWrite st OS Pt Hr s q)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {t : U64} (path : VsReach st (PoolSet st Pp q) ∅ Lv q t) :
    VsReach st (PoolSet st Pp s) ∅ Lv s t := by
  induction path with
  | hr empty => exact (Set.notMem_empty _ empty).elim
  | @root0 p o live width al nz tag =>
    have pool := edit.table.toDel.poolSet live
    rw [edit.pool h p pool o width al] at nz tag ⊢
    exact .root0 pool width al nz tag
  | @root2 p o live width al tag =>
    have pool := edit.table.toDel.poolSet live
    rw [edit.pool h p pool o width al] at tag ⊢
    exact .root2 pool width al tag
  | @step p o _ depth width al tag ih =>
    have member := (h.core.stage1.sub.reach (hr_rt (by simp)) ih).1
    have loc : PtW Pt (wa p o) := ⟨p, h.place.tables member, o, width, al, rfl⟩
    rw [edit.mask loc 3#u64 (by decide)] at tag
    rw [edit.mask loc vspace.ADDR_MASK s1aAccessMaskStage1]
    exact .step ih depth width al tag

private theorem S1aAccessWrite.stage2Back (edit : S1aAccessWrite st OS Pt Hr s q)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {t : U64} (path : S2Reach st (PoolSet st Pp q) Re bits q t) :
    S2Reach st (PoolSet st Pp s) Re bits s t := by
  induction path with
  | @root p o live width al tag =>
    have pool := edit.table.toDel.poolSet live
    rw [edit.pool h p pool o width al] at tag ⊢
    exact .root pool width al tag
  | @step p o _ depth width al tag ih =>
    have member := (h.core.stage2.sub.reach ih).1
    have loc : PtW Pt (wa p o) := ptw_mono h.place.granules
      (ptwb_gran h.place.stage2.sz ⟨p, member, o, width, al, rfl⟩)
    rw [edit.mask loc 3#u64 (by decide)] at tag
    rw [edit.mask loc ept.ADDR_MASK s1aAccessMaskStage2]
    exact .step ih depth width al tag

private theorem tab_of_asW (table : TabKeep st s q) {b : U64} (loc : AsW (L.ksb s) b) :
    L.mem q b = L.mem s b := by
  obtain ⟨o, lo, hi, al, rfl⟩ := loc
  obtain ⟨i, offset⟩ := atOff_of_off lo hi al
  simpa only [table.1, offset] using table.2 i

theorem S1aAccessWrite.raw (edit : S1aAccessWrite st OS Pt Hr s q)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) :
    VsLk st H OS Pp Tb Te Kt Lv Re bits q ∧
      VsTyR st (L.ksb q) (PoolSet st Pp q) ∅ Tb Lv q ∧ S2TyR st n (PoolSet st Pp q) Hr Te Re bits q := by
  have unmapped := h.eptRoots.unmZ h.core heap h.pageTables
  have zero x (hx : x ∈ OS) p size (cap : UnmCap (capA st s x) p size) o (bound : o.val < size) (al : o.val % 8 = 0) :
      L.mem q (wa p o) = L.mem s (wa p o) := by
    obtain ⟨loc, _, wasZero⟩ := unmapped.words (kb := L.ksb s) hx cap.toSlot bound al
    rcases loc with word | table
    · exact (edit.zero word wasZero).trans wasZero.symm
    · exact tab_of_asW edit.table table
  refine ⟨h.core.lookup.keepImageOfReach (R2CapImage.keep edit.caps) (fun _ => edit.stage1Back h)
    (fun _ => edit.stage2Back h) zero, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro o lo hi al nz
      rw [edit.table.poolSet_eq, edit.table.1] at *
      have off : AsW (L.ksb s) (wa (L.ksb s) o) := ⟨o, lo, hi, al, rfl⟩
      rw [tab_of_asW edit.table off] at nz ⊢
      exact h.core.stage1.tbl o lo hi al nz
    · intro p live o width al nz
      have pool := edit.table.toDel.poolSet live
      rw [edit.pool h p pool o width al] at nz ⊢
      exact h.core.stage1.pool p pool o width al nz
    · intro p hp reach depth o width al tag
      have loc : PtW Pt (wa p o) := ⟨p, h.place.tables hp, o, width, al, rfl⟩
      rw [edit.mask loc 3#u64 (by decide)] at tag
      rw [edit.mask loc vspace.ADDR_MASK s1aAccessMaskStage1]
      exact h.core.stage1.desc p hp (edit.stage1Back h reach) depth o width al tag
  · refine ⟨?_, ?_, ?_⟩
    · intro p live o width al nz
      have pool := edit.table.toDel.poolSet live
      rw [edit.pool h p pool o width al] at nz ⊢
      exact h.core.stage2.tag p pool o width al nz
    · intro r live
      rw [edit.headers r live]
      exact h.core.stage2.hi r live
    · intro p hp reach depth o width al tag
      have loc : PtW Pt (wa p o) := ptw_mono h.place.granules (ptwb_gran h.place.stage2.sz ⟨p, hp, o, width, al, rfl⟩)
      rw [edit.mask loc 3#u64 (by decide)] at tag
      rw [edit.mask loc ept.ADDR_MASK s1aAccessMaskStage2]
      exact h.core.stage2.desc p hp (edit.stage2Back h reach) depth o width al tag

private theorem S1aAccessWrite.pathBack (edit : S1aAccessWrite st OS Pt Hr s q)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {tag asid t : U64} {sh base : Nat} (path : S1aPath st Pp n q tag asid sh base t) :
    S1aPath st Pp n s tag asid sh base t := by
  have active {a raw : U64} (entry : ActiveAsidRoot st Pp q a raw) : ActiveAsidRoot st Pp s a raw :=
    entry.back edit.table.toDel (fun p hp o ho al => Or.inl (edit.pool h p hp o ho al))
  induction path with
  | native entry kind => exact .native (active entry) kind
  | @high a raw entry kind valid =>
    have old := active entry
    obtain ⟨x, hx, cap⟩ := h.core.root.backed a raw old
    rw [kind] at cap
    rcases cap with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
    · cases bad
    · cases bad
    have live : raw &&& ~~~3#u64 ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, true, a, cap⟩
    rw [edit.headers _ live] at valid ⊢
    exact .high old kind valid
  | stage2 entry kind => exact .stage2 (active entry) kind
  | child _ depth width al range table ih =>
    have loc := h.pathWord ih width al
    rw [edit.mask loc 3#u64 (by decide)] at table
    rw [edit.mask loc vspace.ADDR_MASK s1aAccessMaskStage1]
    exact .child ih depth width al range table

theorem S1aAccessWrite.backing (edit : S1aAccessWrite st OS Pt Hr s q)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) : S1aPathBacking st H OS Pp Tb Te Lv Re bits n q where
  tables k a sh b p path := h.paths.tables k a sh b p (edit.pathBack h path)
  children k a sh b p path lo := by
    obtain ⟨x, hx, va, cap, ref⟩ := h.paths.children k a sh b p (edit.pathBack h path) lo
    exact ⟨x, hx, va, (edit.caps x hx).trans cap, ref⟩
  leaves k a sh b p path o width al range leaf := by
    have prior := edit.pathBack h path
    obtain ⟨tag, target⟩ := edit.leaf (h.pathWord prior width al) sh
    dsimp only
    rw [target]
    obtain ⟨x, hx, sz, rights, dev, va, size, cap, ref, allocation⟩ :=
      h.paths.leaves k a sh b p prior o width al range (tag.1 leaf)
    exact ⟨x, hx, sz, rights, dev, va, size, (edit.caps x hx).trans cap, ref, allocation⟩

end Fl4ProofsA64.P1.W7.R.ST
