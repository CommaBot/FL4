/-
P1 (aarch64): active VSpace typing after the PageTable descriptor write.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapReach

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {slot addr word tag asid ptr : U64} {level va : Nat} {cap : capability.Cap}

set_option maxHeartbeats 3500000 in
/-- The Stage-1 typing changes depth only at the newly mapped PageTable. -/
theorem S1aMapWrite.stage1Typed {ad oldVa : U64}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (member : slot ∈ OS) (before : capA st s slot = .PageTable ptr false ad oldVa)
    (walk : S1aSlotAt st Pp n s tag asid va level addr) (target : DescTo word ptr)
    (write : S1aMapWrite st OS Pt s q slot addr word cap)
    (empty : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa ptr o) = 0#u64) :
    let Tb' := if tag = 1#u64 then Tb else insert ptr Tb
    let Lv' := if tag = 1#u64 then Lv else Function.update Lv ptr ((39 - level) / 9 + 1)
    VsTyR st (L.ksb q) (PoolSet st Pp q) ∅ Tb' Lv' q := by
  let Tb' := if tag = 1#u64 then Tb else insert ptr Tb
  let Lv' := if tag = 1#u64 then Lv else Function.update Lv ptr ((39 - level) / 9 + 1)
  change VsTyR st (L.ksb q) (PoolSet st Pp q) ∅ Tb' Lv' q
  obtain ⟨tab, pools⟩ := write.keepAsid h heap kinds ptKs walk
  have unmapped : UnmCap (capA st s slot) ptr 4096 := Or.inl ⟨rfl, ad, oldVa, before⟩
  have keepLevel (p : U64) (reach : VsReach st (PoolSet st Pp s) ∅ Lv s p) : Lv' p = Lv p := by
    have diff : p ≠ ptr := fun e => h.core.lookup.unmR1 member unmapped
      (e ▸ ⟨h.core.stage1.reachableMember reach, reach⟩)
    dsimp [Lv']
    split <;> simp only [Function.update_of_ne diff]
  have embed : Tb ⊆ Tb' := by
    intro p hp
    dsimp [Tb']
    split
    · exact hp
    · exact Set.mem_insert_of_mem _ hp
  have raw := write.rawStage1 h heap kinds ptKs member before walk target empty
  refine ⟨?_, ?_, ?_⟩
  · intro o lo hi al nz
    rw [tab.off lo hi al] at nz ⊢
    have p := h.core.stage1.tbl o lo hi al nz
    rw [tab.poolSet_eq]
    exact p
  · intro p hp o bound al nz
    have hp' : p ∈ PoolSet st Pp s := tab.poolSet_eq ▸ hp
    rw [pools p hp' o bound al] at nz ⊢
    have flags := h.core.stage1.pool p hp' o bound al nz
    constructor
    · intro tagged
      have root : VsReach st (PoolSet st Pp s) ∅ Lv s (L.mem s (wa p o)) :=
        .root0 hp' bound al nz tagged
      obtain ⟨inTables, depth⟩ := flags.1 tagged
      exact ⟨embed inTables, (keepLevel _ root).trans depth⟩
    · intro tagged
      have root : VsReach st (PoolSet st Pp s) ∅ Lv s (L.mem s (wa p o) &&& ~~~3#u64) :=
        .root2 hp' bound al tagged
      obtain ⟨inTables, depth⟩ := flags.2 tagged
      exact ⟨embed inTables, (keepLevel _ root).trans depth⟩
  · intro p _ reach depth o bound al tagged
    rcases raw p reach with prior | ⟨_, rfl⟩
    · have atParent := keepLevel p prior
      rw [atParent] at depth ⊢
      have placed := h.core.stage1.reachableMember prior
      by_cases changed : wa p o = addr
      · obtain ⟨stage, selectedLevel⟩ := h.mapStage1Source heap kinds walk prior bound changed
        rw [changed, write.descriptor, target.tableTargets.1]
        have lv : (39 - level) / 9 = Lv p := by omega
        simp [Tb', Lv', stage, lv]
      · have location : PtW Pt (wa p o) := ⟨p, h.place.tables placed, o, bound, al, rfl⟩
        rw [write.memory _ (Or.inl location) changed] at tagged ⊢
        obtain ⟨child, childDepth⟩ := h.core.stage1.desc p placed prior depth o bound al tagged
        have oldChild := VsReach.step prior depth bound al tagged
        exact ⟨embed child, (keepLevel _ oldChild).trans childDepth⟩
    · rw [empty o bound al] at tagged
      exact ((by decide : (0#u64 &&& 3#u64) ≠ 3#u64) tagged).elim

set_option maxHeartbeats 3500000 in
/-- The Stage-2 typing adds the published child at the selected IPA level. -/
theorem S1aMapWrite.stage2Typed {ad oldVa : U64}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (member : slot ∈ OS) (before : capA st s slot = .PageTable ptr false ad oldVa)
    (walk : S1aSlotAt st Pp n s tag asid va level addr) (target : DescTo word ptr)
    (write : S1aMapWrite st OS Pt s q slot addr word cap)
    (empty : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa ptr o) = 0#u64) :
    let Te' := if tag = 1#u64 then insert ptr Te else Te
    let Re' := if tag = 1#u64 then Function.update Re ptr ((level - 12) / 9 - 1) else Re
    let bits' := if tag = 1#u64 then Function.update bits ptr 12 else bits
    S2TyR st n (PoolSet st Pp q) Hr Te' Re' bits' q := by
  let Te' := if tag = 1#u64 then insert ptr Te else Te
  let Re' := if tag = 1#u64 then Function.update Re ptr ((level - 12) / 9 - 1) else Re
  let bits' := if tag = 1#u64 then Function.update bits ptr 12 else bits
  change S2TyR st n (PoolSet st Pp q) Hr Te' Re' bits' q
  obtain ⟨tab, pools⟩ := write.keepAsid h heap kinds ptKs walk
  have unmapped : UnmCap (capA st s slot) ptr 4096 := Or.inl ⟨rfl, ad, oldVa, before⟩
  have keepLevel (p : U64) (reach : S2Reach st (PoolSet st Pp s) Re bits s p) :
      Re' p = Re p ∧ bits' p = bits p := by
    have diff : p ≠ ptr := fun e => h.core.lookup.unmR2 member unmapped
      (e ▸ ⟨h.core.stage2.reachableMember reach, reach⟩)
    dsimp [Re', bits']
    split <;> simp only [Function.update_of_ne diff, and_self]
  have embed : Te ⊆ Te' := by
    intro p hp
    dsimp [Te']
    split
    · exact Set.mem_insert_of_mem _ hp
    · exact hp
  have raw := write.rawStage2 h heap kinds ptKs member before walk target empty
  refine ⟨?_, ?_, ?_⟩
  · intro p hp o bound al nz
    have hp' : p ∈ PoolSet st Pp s := tab.poolSet_eq ▸ hp
    rw [pools p hp' o bound al] at nz ⊢
    rcases h.core.stage2.tag p hp' o bound al nz with one | other | ⟨tagged, inTables, depth, span⟩
    · exact Or.inl one
    · exact Or.inr (Or.inl other)
    · have root : S2Reach st (PoolSet st Pp s) Re bits s (L.mem s (wa p o) &&& ~~~3#u64) :=
        .root hp' bound al tagged
      obtain ⟨levelEq, bitsEq⟩ := keepLevel _ root
      exact Or.inr (Or.inr ⟨tagged, embed inTables, by rwa [levelEq], by rwa [bitsEq]⟩)
  · intro root live
    rw [write.highHeader h heap kinds walk live 4088#u64 (by decide) (by decide)]
    exact h.core.stage2.hi root live
  · intro p _ reach depth o bound al tagged
    rcases raw p reach with prior | ⟨stage, same⟩
    · obtain ⟨atParent, bitEq⟩ := keepLevel p prior
      rw [atParent] at depth ⊢
      rw [bitEq] at bound
      have placed := h.core.stage2.reachableMember prior
      by_cases changed : wa p o = addr
      · obtain ⟨stage, selectedLevel⟩ := h.mapStage2Source heap kinds walk prior bound changed
        rw [changed, write.descriptor, target.tableTargets.2]
        have re : (level - 12) / 9 = Re p := by omega
        simp only [Te', Re', stage, if_true, Set.mem_insert_iff, true_or, true_and, Function.update_self, re]
        omega
      · have location := ptw_mono h.place.granules (ptwb_gran h.place.stage2.sz ⟨p, placed, o, bound, al, rfl⟩)
        rw [write.memory _ (Or.inl location) changed] at tagged ⊢
        obtain ⟨child, childDepth⟩ := h.core.stage2.desc p placed prior depth o bound al tagged
        have oldChild := S2Reach.step prior depth bound al tagged
        exact ⟨embed child, by rw [(keepLevel _ oldChild).1]; exact childDepth⟩
    · have span : bits' ptr = 12 := by simp [bits', stage]
      rw [same, span] at bound
      rw [same, empty o bound al] at tagged
      exact ((by decide : (0#u64 &&& 3#u64) ≠ 3#u64) tagged).elim

end Fl4ProofsA64.P1.W7.R.ST
