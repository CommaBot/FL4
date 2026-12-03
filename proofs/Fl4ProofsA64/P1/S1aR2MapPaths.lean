/-
P1 (aarch64): exact active paths after a PageTable Map.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapPlacement

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {n : U64} {s q : S} {slot addr word tag asid ptr t : U64} {level base : Nat}

private theorem notTableWord {w : U64} (invalid : w &&& 1#u64 = 0#u64)
    (table : w &&& 3#u64 = 3#u64) : False := by
  have bits := congrArg (fun x : U64 => x.bv &&& 1#64) table
  have clear := congrArg UScalar.bv invalid
  change (w.bv &&& 3#64) &&& 1#64 = 3#64 &&& 1#64 at bits
  change w.bv &&& 1#64 = 0#64 at clear
  rw [BitVec.and_assoc, show 3#64 &&& 1#64 = 1#64 by decide, clear] at bits
  exact (by decide : (0#64 : BitVec 64) ≠ 1#64) bits

private theorem mapDescriptorTarget (desc : DescTo word ptr) :
    wa (word &&& vspace.ADDR_MASK) layout.PPTR_BASE = ptr := by
  have maskEq : ept.ADDR_MASK = vspace.ADDR_MASK :=
    UScalar.eq_of_val_eq (by simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
  exact desc.elim id (fun e => by rwa [maskEq] at e)

/-- A table publication keeps all previous active paths and adds only the selected child. -/
structure S1aTablePaths (st : machine.Store S) [L : LawfulStore st] (Pp : Set U64)
    (n : U64) (s q : S) (tag asid : U64) (sh base : Nat) (ptr : U64) : Prop where
  kept : ∀ k a ℓ b p, S1aPath st Pp n s k a ℓ b p → S1aPath st Pp n q k a ℓ b p
  added : S1aPath st Pp n q tag asid sh base ptr
  classify : ∀ k a ℓ b p, S1aPath st Pp n q k a ℓ b p →
    S1aPath st Pp n s k a ℓ b p ∨ (k = tag ∧ a = asid ∧ ℓ = sh ∧ b = base ∧ p = ptr)
  empty : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa ptr o) = 0#u64

set_option maxHeartbeats 3300000 in
/-- Exact Map publication extends the active walks by the newly mapped empty table. -/
theorem S1aMapWrite.tablePaths {off ad oldVa saved : U64} {va : Nat}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (member : slot ∈ OS) (before : capA st s slot = .PageTable ptr false ad oldVa)
    (atSlot : S1aSlotAt st Pp n s tag asid va level addr)
    (parent : S1aPath st Pp n s tag asid level base t)
    (chosenWidth : off.val < s1aTableWidth tag n level) (aligned : off.val % 8 = 0)
    (position : addr = wa t off) (range : s1aUserRange tag n (base + off.val / 8 * 2 ^ level) (2 ^ level))
    (deep : 12 < level) (invalid : L.mem s addr &&& 1#u64 = 0#u64)
    (tagged : word &&& 3#u64 = 3#u64) (names : DescTo word ptr)
    (write : S1aMapWrite st OS Pt s q slot addr word (.PageTable ptr true asid saved)) :
    S1aTablePaths st Pp n s q tag asid (level - 9) (base + off.val / 8 * 2 ^ level) ptr := by
  have active (a raw : U64) := write.activeAsid h heap kinds ptKs atSlot (a := a) (raw := raw)
  have high (a raw : U64) (e : ActiveAsidRoot st Pp s a raw) (k : raw &&& 3#u64 = 2#u64) :
      L.mem q (wa (raw &&& ~~~3#u64) 4088#u64) = L.mem s (wa (raw &&& ~~~3#u64) 4088#u64) := by
    obtain ⟨x, hx, cap⟩ := h.core.root.backed a raw e
    rw [k] at cap
    rcases cap with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
    · cases bad
    · cases bad
    have live : raw &&& ~~~3#u64 ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, true, a, cap⟩
    exact write.highHeader h heap kinds atSlot live 4088#u64 (by decide) (by decide)
  have keep : ∀ k a ℓ b p, S1aPath st Pp n s k a ℓ b p → S1aPath st Pp n q k a ℓ b p := by
    intro k a ℓ b p path
    induction path with
    | native e tag => exact .native ((active _ _).2 e) tag
    | stage2 e tag => exact .stage2 ((active _ _).2 e) tag
    | high e tag valid =>
      rw [← high _ _ e tag] at valid ⊢
      exact .high ((active _ _).2 e) tag valid
    | @child k a p o sh b prior deep width al range valid ih =>
      have different : wa p o ≠ addr := by
        intro eq
        rw [eq] at valid
        exact notTableWord invalid valid
      rw [← write.memory _ (Or.inl (h.pathWord prior width al)) different] at valid ⊢
      exact .child ih deep width al range valid
  have target := mapDescriptorTarget names
  have new : S1aPath st Pp n q tag asid (level - 9) (base + off.val / 8 * 2 ^ level) ptr := by
    have eq : L.mem q (wa t off) = word := position ▸ write.descriptor
    have atWord : L.mem q (wa t off) &&& 3#u64 = 3#u64 := eq.symm ▸ tagged
    have path := S1aPath.child (keep _ _ _ _ _ parent) deep chosenWidth aligned range atWord
    rwa [eq, target] at path
  have unmapped : UnmCap (capA st s slot) ptr 4096 := Or.inl ⟨rfl, ad, oldVa, before⟩
  have empty : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa ptr o) = 0#u64 := by
    obtain ⟨x, hx, p, d, z, obj, _, limit, address, mapped, _⟩ := h.pathWordObject parent chosenWidth
    have absent : p ≠ ptr := fun eq => h.core.lookup.ex slot member x hx ptr 4096 unmapped (eq ▸ mapped)
    intro o bound al
    have different := tableWordsNe heap obj (h.pageObjects slot member ptr false ad oldVa before)
      absent limit bound
    have slotNe : addr ≠ wa ptr o := by rw [position, address]; exact different
    have loc : PtW Pt (wa ptr o) := ⟨ptr, h.pageTables slot member ptr false ad oldVa before, o, bound, al, rfl⟩
    exact (write.memory _ (Or.inl loc) slotNe.symm).trans (h.core.lookup.zr slot member ptr 4096 unmapped o bound al)
  have limit : level - 9 < s1aTopShift tag n := by
    have height := parent.geometry.2.elim (fun e => e.1.le) (fun e => e.1.le)
    omega
  refine ⟨keep, new, ?_, empty⟩
  intro k a ℓ b p path
  induction path with
  | native e tag => exact Or.inl (.native ((active _ _).1 e) tag)
  | stage2 e tag => exact Or.inl (.stage2 ((active _ _).1 e) tag)
  | high e tag valid =>
    have beforeRoot := (active _ _).1 e
    rw [high _ _ beforeRoot tag] at valid ⊢
    exact Or.inl (.high beforeRoot tag valid)
  | @child k a p o sh b _ deep width al range valid ih =>
    rcases ih with prior | ⟨kind, id, height, first, pointer⟩
    · by_cases atWrite : wa p o = addr
      · obtain ⟨kind, id, height, first, table, delta⟩ :=
          h.samePathWord heap kinds prior parent width chosenWidth (atWrite.trans position)
        rw [atWrite, write.descriptor, target]
        exact Or.inr ⟨kind, id, congrArg (· - 9) height, by rw [first, delta, height], rfl⟩
      · rw [write.memory _ (Or.inl (h.pathWord prior width al)) atWrite] at valid ⊢
        exact Or.inl (.child prior deep width al range valid)
    · have bound : o.val < 4096 := by
        rw [kind, height, s1aTableWidth, if_neg (Nat.ne_of_lt limit)] at width
        exact width
      rw [pointer, empty o bound al] at valid
      exact ((by decide : (0#u64 &&& 3#u64) ≠ 3#u64) valid).elim

/-- The concrete PageTable Map post supplies the path transition with the
saved address of the newly reachable child. -/
theorem S1aTableMap.activePaths {ad oldVa : U64}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (member : slot ∈ OS) (before : capA st s slot = .PageTable ptr false ad oldVa)
    (edit : S1aTableMap st OS Pt Pp n tag s q slot ptr) :
    ∃ asid saved : U64, ∃ level : Nat,
      S1aTablePaths st Pp n s q tag asid (level - 9) (s1aCapAddress tag n saved) ptr ∧
      capA st q slot = .PageTable ptr true asid saved := by
  obtain ⟨a, va, saved, addr, word, shift, path, deep, invalid, tagged, target, savedBase, write⟩ := edit.edit
  obtain ⟨p, b, o, parent, width, aligned, position, base, range⟩ := path.alignedAddress
  have transition := write.tablePaths h heap kinds ptKs member before path parent width aligned position range
    deep invalid tagged target
  rw [← base, ← savedBase] at transition
  exact ⟨a, saved, shift, transition, write.cap⟩

end Fl4ProofsA64.P1.W7.R.ST
