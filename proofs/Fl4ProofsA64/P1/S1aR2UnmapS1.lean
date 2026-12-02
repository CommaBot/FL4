/-
P1 (aarch64): execute a native or HighVSpace PageTable Unmap along an exact path.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2UnmapWalk
import Fl4ProofsA64.P1.S1aR2UnmapAddress

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add
local notation "ws" => core.num.U64.wrapping_sub

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {s : S}
  {Pp : Set U64} {Lv : U64 → Nat} {n tag asid table ptr va : U64} {sh base target : Nat}

/-- The parameters with which Stage-1 Unmap starts for an active ASID. -/
def S1aUnmapStart1 (st : machine.Store S) [L : LawfulStore st]
    (Pp : Set U64) (s : S) (asid raw table shift depth : U64) : Prop :=
  ActiveAsidRoot st Pp s asid raw ∧
    (((raw &&& 3#u64) = 2#u64 ∧
      table = wa (L.mem s (wa (raw &&& ~~~3#u64) 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∧
      shift = 30#u64 ∧ depth = 1#u64) ∨
    ((raw &&& 3#u64) = 0#u64 ∧ table = raw ∧ shift = 39#u64 ∧ depth = 0#u64))

private theorem stage1Width {tag n : U64} (notStage2 : tag ≠ 1#u64) (sh : Nat) :
    s1aTableWidth tag n sh ≤ 4096 := by
  simp only [s1aTableWidth, ite_eq_right notStage2]
  split
  · split <;> decide
  · decide

private theorem slotEnd {v o k : Nat} (bound : o < 4096) :
    v + o / 8 * 2 ^ k + 2 ^ k ≤ v + 2 ^ (k + 9) := by
  have le := Nat.mul_le_mul_right (2 ^ k) (show o / 8 + 1 ≤ 512 by omega)
  rw [Nat.add_mul, Nat.one_mul] at le
  rw [pow_add, Nat.mul_comm (2 ^ k) (2 ^ 9)]
  simpa only [← Nat.add_assoc, show (2 : Nat) ^ 9 = 512 from rfl] using Nat.add_le_add_left le v

set_option maxHeartbeats 2000000 in
/-- Stop the abstract trace at an ancestor of the wanted table. The actual
unmap loop has the same continuation at that ancestor. -/
theorem S1aPath.unmapContinue1 (p : S1aPath st Pp n s tag asid sh base table)
    (stage : tag ≠ 1#u64)
    (typed : ∀ k b t, S1aPath st Pp n s tag asid k b t → k + 9 * Lv t = 39)
    (targetLevel : target + 9 * Lv ptr = 39) (below : target < sh)
    (lo : base ≤ va.val) (hi : va.val < base + 2 ^ (sh + 9))
    {shift level : U64} (shiftEq : shift.val = sh) (levelEq : shift.val + 9 * level.val = 39) :
    ∃ raw first top start, S1aUnmapStart1 st Pp s asid raw first top start ∧
      vspace.unmap_page_table_loop st s va ptr first top start =
        vspace.unmap_page_table_loop st s va ptr table shift level := by
  induction p generalizing shift level with
  | native entry kind =>
    have hsh : shift = 39#u64 := UScalar.eq_of_val_eq shiftEq
    have hlv : level = 0#u64 := UScalar.eq_of_val_eq (by change level.val = 0; omega)
    exact ⟨_, _, _, _, ⟨entry, Or.inr ⟨kind, rfl, hsh, hlv⟩⟩, rfl⟩
  | high entry kind _ =>
    have hsh : shift = 30#u64 := UScalar.eq_of_val_eq shiftEq
    have hlv : level = 1#u64 := UScalar.eq_of_val_eq (by change level.val = 1; omega)
    exact ⟨_, _, _, _, ⟨entry, Or.inl ⟨kind, rfl, hsh, hlv⟩⟩, rfl⟩
  | stage2 => exact (stage rfl).elim
  | @child taskTag a t o parentSh parentBase parent deeper range align user valid ih =>
    let slot := wa t o
    let next := wa (L.mem s slot &&& vspace.ADDR_MASK) layout.PPTR_BASE
    have wanted : next ≠ ptr := by
      intro eq
      have here := typed _ _ _ (S1aPath.child parent deeper range align user valid)
      change parentSh - 9 + 9 * Lv next = 39 at here
      rw [eq] at here
      omega
    let parentShift := s1aWalkWord parentSh
    let parentLevel := s1aWalkWord (level.val - 1)
    have ps : parentShift.val = parentSh := s1aWalkWord.val (by omega)
    have pl : parentLevel.val = level.val - 1 := s1aWalkWord.val (by omega)
    have parentBound := typed _ _ _ parent
    have parentDepth : parentShift.val + 9 * parentLevel.val = 39 := by omega
    have live : parentLevel < 3#u64 := by change parentLevel.val < 3; omega
    have shiftBack : ws parentShift 9#u64 = shift := UScalar.eq_of_val_eq (by
      simp [core.num.U64.wrapping_sub_val_eq, ps, U64.size_def, U64.numBits]
      omega)
    obtain ⟨lv, step, lvEq⟩ := spec_exA (U64.add_spec (x := parentLevel) (y := 1#u64) (by scalar_tac))
    have lvSame : lv = level := UScalar.eq_of_val_eq (by
      change lv.val = parentLevel.val + 1 at lvEq
      omega)
    subst lv
    have childEnd : parentSh - 9 + 9 = parentSh := by omega
    rw [childEnd] at hi
    have limit := lt_of_lt_of_le range (stage1Width stage parentSh)
    have entry : vspace.entry_addr t va parentShift = ok slot := by
      exact vspace.entry_addr.ofInterval (base := parentBase) (by omega)
        (by simpa only [ps] using parent.baseAligned) limit align
        (by simpa only [ps] using lo) (by simpa only [ps] using hi)
    obtain ⟨r, t0, top, l0, start, pre⟩ := ih stage typed (by omega) (by omega)
      (lt_of_lt_of_le hi (slotEnd (k := parentSh) limit)) ps parentDepth
    have one := vspace.unmap_page_table_loop.routeStep (s := s) (ptr := ptr) live
      (by omega : 12 < parentShift.val) entry valid step
    dsimp only at one
    rw [ite_eq_right wanted, shiftBack] at one
    exact ⟨r, t0, top, l0, start, pre.trans one⟩

/-- Following the saved Stage-1 reference reaches the exact parent word. -/
theorem S1aPath.unmapFind1 (p : S1aPath st Pp n s tag asid sh base table)
    (stage : tag ≠ 1#u64)
    (typed : ∀ k b t, S1aPath st Pp n s tag asid k b t → k + 9 * Lv t = 39)
    {o : U64} (deep : 12 < sh) (width : o.val < s1aTableWidth tag n sh) (align : o.val % 8 = 0)
    (range : s1aUserRange tag n (base + o.val / 8 * 2 ^ sh) (2 ^ sh))
    (valid : L.mem s (wa table o) &&& 3#u64 = 3#u64)
    (next : wa (L.mem s (wa table o) &&& vspace.ADDR_MASK) layout.PPTR_BASE = ptr)
    (saved : va.val = base + o.val / 8 * 2 ^ sh) :
    ∃ raw first top start, S1aUnmapStart1 st Pp s asid raw first top start ∧
      vspace.unmap_page_table_loop st s va ptr first top start = ok (some (wa table o)) := by
  have child := p.child deep width align range valid
  have targetDepth := typed _ _ _ child
  rw [next] at targetDepth
  have depth := typed _ _ _ p
  let level := s1aWalkWord (Lv table)
  let shift := s1aWalkWord sh
  have val : level.val = Lv table := s1aWalkWord.val (by omega)
  have shiftVal : shift.val = sh := s1aWalkWord.val (by omega)
  have live : level < 3#u64 := by change level.val < 3; omega
  have bound := lt_of_lt_of_le width (stage1Width stage sh)
  have pos : 0 < (2 : Nat) ^ sh := by positivity
  have large : va.val < base + o.val / 8 * 2 ^ sh + 2 ^ sh := by omega
  obtain ⟨r, t0, sh0, l0, start, walk⟩ := p.unmapContinue1 (level := level) stage typed
    targetDepth (by omega : sh - 9 < sh) (by omega)
    (lt_of_lt_of_le large (slotEnd (k := sh) bound)) shiftVal (by omega)
  have entry : vspace.entry_addr table va shift = ok (wa table o) :=
    vspace.entry_addr.ofInterval (base := base) (by omega)
      (by simpa only [shiftVal] using p.baseAligned) bound align
      (by rw [shiftVal, saved]) (by simpa only [shiftVal] using large)
  obtain ⟨_, advance, _⟩ := spec_exA (U64.add_spec (x := level) (y := 1#u64) (by scalar_tac))
  have found := vspace.unmap_page_table_loop.routeStep (s := s) (ptr := ptr) live
    (by omega : 12 < shift.val) entry valid advance
  dsimp only at found
  rw [ite_eq_left next] at found
  exact ⟨r, t0, sh0, l0, start, walk.trans found⟩

/-- Every native or HighVSpace user path is also a raw Stage-1 reach. -/
theorem S1aPath.toStage1 (p : S1aPath st Pp n s tag asid sh base table)
    (stage : tag ≠ 1#u64)
    (typed : ∀ k b t, S1aPath st Pp n s tag asid k b t → k + 9 * Lv t = 39)
    (highLevel : ∀ a raw, ActiveAsidRoot st Pp s a raw → (raw &&& 3#u64) = 2#u64 →
      Lv (raw &&& ~~~3#u64) = 0) :
    VsReach st (PoolSet st Pp s) ∅ Lv s table := by
  induction p with
  | native entry kind =>
    obtain ⟨_, o, _, ho, al, _, pool, hp, _, word, nz⟩ := entry
    subst_vars
    exact .root0 hp ho al nz kind
  | @high a raw entry kind valid =>
    have rootLevel := highLevel a raw entry kind
    obtain ⟨_, o, _, ho, al, _, pool, hp, _, word, _⟩ := entry
    subst_vars
    exact .step (.root2 hp ho al kind) (by omega) (by decide) (by decide) valid
  | stage2 => exact (stage rfl).elim
  | @child k a t o sh base path deep width aligned range edge ih =>
    have depth := typed _ _ _ path
    have bound := lt_of_lt_of_le width (stage1Width stage sh)
    exact .step (ih stage typed) (by omega) bound aligned edge

end Fl4ProofsA64.P1.W7.R.ST
