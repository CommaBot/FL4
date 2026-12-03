/-
P1 (aarch64): raw Stage-1 and Stage-2 reachability after PageTable Map.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapBacking

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {slot addr word tag asid ptr : U64} {level va : Nat} {cap : capability.Cap}

/-- The active Stage-1 typing includes every raw reachable table. -/
theorem VsTyR.reachableMember
    (ty : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s)
    {p : U64} (path : VsReach st (PoolSet st Pp s) ∅ Lv s p) : p ∈ Tb := by
  induction path with
  | hr live => exact False.elim live
  | root0 live bound al nz tag => exact ((ty.pool _ live _ bound al nz).1 tag).1
  | @root2 p o live bound al tag =>
    have nz : L.mem s (wa p o) ≠ 0#u64 := by
      intro zero
      rw [zero] at tag
      cases tag
    exact ((ty.pool _ live _ bound al nz).2 tag).1
  | step _ level bound al tag ih => exact (ty.desc _ ih ‹_› level _ bound al tag).1

/-- The active Stage-2 typing includes every raw reachable table. -/
theorem S2TyR.reachableMember (ty : S2TyR st n (PoolSet st Pp s) Hr Te Re bits s)
    {p : U64} (path : S2Reach st (PoolSet st Pp s) Re bits s p) : p ∈ Te := by
  induction path with
  | @root p o live bound al tag =>
    have nz : L.mem s (wa p o) ≠ 0#u64 := by
      intro zero
      rw [zero] at tag
      cases tag
    rcases ty.tag _ live _ bound al nz with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, member, _⟩
    · rw [tag] at bad
      cases bad
    · rw [tag] at bad
      cases bad
    · exact member
  | step _ level bound al tag ih => exact (ty.desc _ ih ‹_› level _ bound al tag).1

theorem DescTo.tableTargets (target : DescTo word ptr) :
    wa (word &&& vspace.ADDR_MASK) layout.PPTR_BASE = ptr ∧
      wa (word &&& ept.ADDR_MASK) layout.PPTR_BASE = ptr := by
  have masks : ept.ADDR_MASK = vspace.ADDR_MASK :=
    UScalar.eq_of_val_eq (by simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
  unfold DescTo at target
  rw [masks] at target ⊢
  exact ⟨target.elim id id, target.elim id id⟩

set_option maxHeartbeats 3000000 in
/-- A PageTable Map adds only the published child to raw Stage-1 reachability. -/
theorem S1aMapWrite.rawStage1 {ad oldVa : U64}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (member : slot ∈ OS) (before : capA st s slot = .PageTable ptr false ad oldVa)
    (selected : S1aSlotAt st Pp n s tag asid va level addr) (target : DescTo word ptr)
    (write : S1aMapWrite st OS Pt s q slot addr word cap)
    (empty : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa ptr o) = 0#u64) :
    let Lv' := if tag = 1#u64 then Lv else Function.update Lv ptr ((39 - level) / 9 + 1)
    ∀ p, VsReach st (PoolSet st Pp q) ∅ Lv' q p →
      VsReach st (PoolSet st Pp s) ∅ Lv s p ∨ (tag ≠ 1#u64 ∧ p = ptr) := by
  obtain ⟨tab, pools⟩ := write.keepAsid h heap kinds ptKs selected
  have samePools : PoolSet st Pp q = PoolSet st Pp s := tab.poolSet_eq
  have unmapped : UnmCap (capA st s slot) ptr 4096 := Or.inl ⟨rfl, ad, oldVa, before⟩
  let Lv' := if tag = 1#u64 then Lv else Function.update Lv ptr ((39 - level) / 9 + 1)
  change ∀ p, VsReach st (PoolSet st Pp q) ∅ Lv' q p → _
  rw [samePools]
  intro p reach
  induction reach with
  | hr live => exact False.elim live
  | root0 live bound al nz tg =>
    rw [pools _ live _ bound al] at nz tg ⊢
    exact Or.inl (.root0 live bound al nz tg)
  | root2 live bound al tg =>
    rw [pools _ live _ bound al] at tg ⊢
    exact Or.inl (.root2 live bound al tg)
  | @step p o _ below width al tagged ih =>
    rcases ih with old | ⟨stage, same⟩
    · have placed := h.core.stage1.reachableMember old
      have diff : p ≠ ptr := fun eq => h.core.lookup.unmR1 member unmapped (eq ▸ ⟨placed, old⟩)
      have depth : Lv' p = Lv p := by
        dsimp [Lv']
        split <;> simp only [Function.update_of_ne diff]
      rw [depth] at below
      by_cases atEdit : wa p o = addr
      · rw [atEdit, write.descriptor, target.tableTargets.1]
        exact Or.inr ⟨(h.mapStage1Source heap kinds selected old width atEdit).1, rfl⟩
      · rw [write.memory _ (Or.inl ⟨p, h.place.tables placed, o, width, al, rfl⟩) atEdit] at tagged ⊢
        exact Or.inl (.step old below width al tagged)
    · rw [same, empty o width al] at tagged
      exact ((by decide : (0#u64 &&& 3#u64) ≠ 3#u64) tagged).elim

set_option maxHeartbeats 3000000 in
/-- A PageTable Map adds only the published child to raw Stage-2 reachability. -/
theorem S1aMapWrite.rawStage2 {ad oldVa : U64}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (member : slot ∈ OS) (before : capA st s slot = .PageTable ptr false ad oldVa)
    (selected : S1aSlotAt st Pp n s tag asid va level addr) (target : DescTo word ptr)
    (write : S1aMapWrite st OS Pt s q slot addr word cap)
    (empty : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa ptr o) = 0#u64) :
    let Re' := if tag = 1#u64 then Function.update Re ptr ((level - 12) / 9 - 1) else Re
    let bits' := if tag = 1#u64 then Function.update bits ptr 12 else bits
    ∀ p, S2Reach st (PoolSet st Pp q) Re' bits' q p →
      S2Reach st (PoolSet st Pp s) Re bits s p ∨ (tag = 1#u64 ∧ p = ptr) := by
  obtain ⟨tab, pools⟩ := write.keepAsid h heap kinds ptKs selected
  have samePools : PoolSet st Pp q = PoolSet st Pp s := tab.poolSet_eq
  have unmapped : UnmCap (capA st s slot) ptr 4096 := Or.inl ⟨rfl, ad, oldVa, before⟩
  let Re' := if tag = 1#u64 then Function.update Re ptr ((level - 12) / 9 - 1) else Re
  let bits' := if tag = 1#u64 then Function.update bits ptr 12 else bits
  change ∀ p, S2Reach st (PoolSet st Pp q) Re' bits' q p → _
  rw [samePools]
  intro p reach
  induction reach with
  | root live bound al tg =>
    rw [pools _ live _ bound al] at tg ⊢
    exact Or.inl (.root live bound al tg)
  | @step p o _ below width al tagged ih =>
    rcases ih with old | ⟨stage, same⟩
    · have placed := h.core.stage2.reachableMember old
      have diff : p ≠ ptr := fun eq => h.core.lookup.unmR2 member unmapped (eq ▸ ⟨placed, old⟩)
      have depth : Re' p = Re p := by
        dsimp [Re']
        split <;> simp only [Function.update_of_ne diff]
      have bitEq : bits' p = bits p := by
        dsimp [bits']
        split <;> simp only [Function.update_of_ne diff]
      rw [depth] at below
      rw [bitEq] at width
      by_cases atEdit : wa p o = addr
      · rw [atEdit, write.descriptor, target.tableTargets.2]
        exact Or.inr ⟨(h.mapStage2Source heap kinds selected old width atEdit).1, rfl⟩
      · have loc := ptw_mono h.place.granules (ptwb_gran h.place.stage2.sz ⟨p, placed, o, width, al, rfl⟩)
        rw [write.memory _ (Or.inl loc) atEdit] at tagged ⊢
        exact Or.inl (.step old below width al tagged)
    · rw [same] at width tagged
      have limit : bits' ptr = 12 := by simp [bits', stage]
      rw [limit] at width
      rw [empty o width al] at tagged
      exact ((by decide : (0#u64 &&& 3#u64) ≠ 3#u64) tagged).elim

end Fl4ProofsA64.P1.W7.R.ST
