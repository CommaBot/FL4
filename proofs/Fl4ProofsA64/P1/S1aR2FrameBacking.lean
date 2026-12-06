/-
P1 (aarch64): active leaf backing through a Frame Map capability rewrite.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FrameMapWrite
import Fl4ProofsA64.P1.S1aR2SlotUnique

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {s q : S} {n tag slot : U64}

private theorem frameShiftWord {shift : U64} {size : capability.FrameSize} (sz : size.bits = ok shift) :
    (⟨BitVec.ofNat 64 shift.val⟩ : U64) = shift := by
  have levels := s1aFrameShift sz
  apply UScalar.eq_of_val_eq
  change shift.val % 2 ^ 64 = shift.val
  exact Nat.mod_eq_of_lt (by omega)

private theorem s1aLeafNonzero {word : U64} {level : Nat} (valid : s1aLeafValid word level) :
    word ≠ 0#u64 := by
  rintro rfl
  rcases valid with ⟨_, page⟩ | ⟨_, block⟩
  · exact (by decide : (0#u64 &&& 3#u64) ≠ 3#u64) page
  · exact (by decide : (0#u64 &&& 3#u64) ≠ 1#u64) block

set_option maxHeartbeats 3500000 in
/-- The rewritten cap can have backed an old leaf only at the selected slot.
All other leaves keep their witness, and the published leaf has the new cap. -/
theorem S1aFrameMap.backing {f : vspace.FrameCap} (effect : S1aFrameMap st OS Pt Pp n tag s q slot f)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (ram : FrameOK st H OS s) (member : slot ∈ OS)
    (old : capA st s slot = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) :
    S1aPathBacking st H OS Pp Tb Te Lv Re bits n q := by
  obtain ⟨asid, va, addr, word, shift, size, selected, aligned, stop, remap, leaf, write⟩ := effect.edit
  have encodedSize := frameShiftWord size
  have wordShape : word = 0#u64 ∨ s1aLeafValid word shift.val :=
    leaf.imp And.left And.left
  have paths := write.framePaths h heap kinds ptKs selected stop wordShape
  obtain ⟨t, b, offset, route, width, offsetAl, position, first, range⟩ := selected.alignedAddress
  have selectedBase : s1aCapAddress tag n va = b + offset.val / 8 * 2 ^ shift.val := by
    rw [← first, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)]
  refine ⟨fun k a sh base p path => h.paths.tables k a sh base p ((paths k a sh base p).1 path), ?_, ?_⟩
  · intro k a sh base p path child
    obtain ⟨x, hx, saved, cap, ref⟩ := h.paths.children k a sh base p ((paths k a sh base p).1 path) child
    have different : x ≠ slot := by
      rintro rfl
      rw [old] at cap
      cases cap
    exact ⟨x, hx, saved, (write.other x hx different).trans cap, ref⟩
  · intro k a sh base p path o bound al inRange valid
    have prior := (paths k a sh base p).1 path
    dsimp only
    by_cases selectedWord : wa p o = addr
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
        h.samePathWord heap kinds prior route bound width (selectedWord.trans position)
      rw [selectedWord, write.descriptor] at valid ⊢
      obtain ⟨_, target⟩ := leaf.resolve_left (fun e => s1aLeafNonzero valid e.1)
      have cap := write.cap
      rw [if_neg (s1aLeafNonzero valid)] at cap
      rw [target]
      refine ⟨slot, member, f.size, f.rights, f.is_device, va, by rw [encodedSize]; exact size,
        cap, selectedBase, ?_⟩
      cases isDevice : f.is_device
      · have object := ram slot member f.ptr f.size f.rights f.mapped f.is_ept f.asid f.vaddr
          (by simpa only [isDevice] using old) shift size
        obtain ⟨pq, pz, pH, -, p1, p2⟩ := object.obj
        exact Or.inr ⟨pq, pz, pH, p1, p2⟩
      · exact Or.inl rfl
    · have keep := write.memory _ (Or.inl (h.pathWord prior bound al)) selectedWord
      rw [keep] at valid ⊢
      obtain ⟨x, hx, sz, rights, dev, saved, szOk, cap, savedRef, object⟩ :=
        h.paths.leaves k a sh base p prior o bound al inRange valid
      have different : x ≠ slot := by
        rintro rfl
        rw [old] at cap
        injection cap with _ sameSize _ _ _ _ sameId sameSaved
        have nonzero : f.asid ≠ 0#u64 := by
          rw [sameId]
          obtain ⟨raw, active, _⟩ := prior.rootEntry
          rintro rfl
          exact h.poolCaps.noZero raw active
        obtain ⟨_, idEq, vaEq⟩ := remap nonzero
        have sameAsid : a = asid := sameId.symm.trans idEq
        rw [sameAsid] at prior
        have sameStage := prior.sameTag route
        subst k
        have scalar : shift = (⟨BitVec.ofNat 64 sh⟩ : U64) := okinj (size.symm.trans (sameSize ▸ szOk))
        have hsh : sh < 64 := by rcases prior.geometry.1 with x | x | x | x <;> omega
        have sameLevel : sh = shift.val := by
          have eq := congrArg UScalar.val scalar
          change shift.val = sh % 2 ^ 64 at eq
          rw [Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)] at eq
          exact eq.symm
        rw [← sameSaved, vaEq] at savedRef
        have oldSlot : S1aSlotAt st Pp n s tag asid (s1aCapAddress tag n va) sh (wa p o) := by
          refine ⟨p, base, o, prior, bound, al, rfl, Nat.mod_eq_zero_of_dvd prior.baseAligned, ?_, ?_, inRange⟩
          · rw [savedRef]
          · rw [savedRef]
            exact Nat.lt_add_of_pos_right (by positivity)
        have atDepth : S1aSlotAt st Pp n s tag asid (s1aCapAddress tag n va) shift.val (wa p o) :=
          sameLevel ▸ oldSlot
        exact selectedWord (atDepth.unique selected)
      exact ⟨x, hx, sz, rights, dev, saved, szOk, (write.other x hx different).trans cap, savedRef, object⟩

end Fl4ProofsA64.P1.W7.R.ST
