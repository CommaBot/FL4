/-
P1 (aarch64): the uniqueness of a descriptor selected by an active ASID and address.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapReference
import Fl4ProofsA64.P1.S1aR2UnmapAddress

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {Pp : Set U64} {n tag asid : U64} {s : S}
  {level base base' : Nat} {t t' o o' : U64}

private theorem slotBaseOffset {level b b' : Nat} {o o' : U64}
    (bAlign : 2 ^ (level + 9) ∣ b) (bAlign' : 2 ^ (level + 9) ∣ b')
    (width : o.val < 4096) (width' : o'.val < 4096)
    (same : b + o.val / 8 * 2 ^ level = b' + o'.val / 8 * 2 ^ level) : b = b' := by
  let span : Nat := 2 ^ (level + 9)
  let unit : Nat := 2 ^ level
  have spanPos : 0 < span := by dsimp [span]; positivity
  have scale : span = 512 * unit := by dsimp [span, unit]; rw [pow_add]; ring
  have lo : o.val / 8 * unit < span := by
    rw [scale]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by dsimp [unit]; positivity)
  have hi : o'.val / 8 * unit < span := by
    rw [scale]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by dsimp [unit]; positivity)
  obtain ⟨i, bi⟩ := bAlign
  obtain ⟨j, bj⟩ := bAlign'
  change b = span * i at bi
  change b' = span * j at bj
  change b + o.val / 8 * unit = b' + o'.val / 8 * unit at same
  have divEq := congrArg (fun a : Nat => a / span) same
  rw [bi, bj, Nat.add_comm (span * i),
    Nat.add_comm (span * j), Nat.add_mul_div_left _ _ spanPos, Nat.add_mul_div_left _ _ spanPos,
    Nat.div_eq_of_lt lo, Nat.div_eq_of_lt hi, Nat.zero_add, Nat.zero_add] at divEq
  rw [bi, bj, divEq]

private theorem S1aPath.sameParentBase (p : S1aPath st Pp n s tag asid level base t)
    (q : S1aPath st Pp n s tag asid level base' t')
    (width : o.val < s1aTableWidth tag n level) (width' : o'.val < s1aTableWidth tag n level)
    (atAddr : base + o.val / 8 * 2 ^ level = base' + o'.val / 8 * 2 ^ level) : base = base' := by
  by_cases top : level = s1aTopShift tag n
  · exact ((p.geometry.2.resolve_right (fun e => e.1.ne top)).2).trans
      (q.geometry.2.resolve_right (fun e => e.1.ne top)).2.symm
  · simp only [s1aTableWidth, if_neg top] at width width'
    exact slotBaseOffset p.baseAligned q.baseAligned width width' atAddr

set_option maxHeartbeats 2700000 in
/-- The ASID, stage, level and prefix identify the table on an active path. -/
theorem S1aPath.sameTable (p : S1aPath st Pp n s tag asid level base t)
    {level' : Nat} (q : S1aPath st Pp n s tag asid level' base' t')
    (levelEq : level = level') (baseEq : base = base') : t = t' := by
  induction p generalizing level' base' t' with
  | native e kind =>
    cases q with
    | native e' _ => exact core.result.Result.Ok.inj (okinj (e.find.symm.trans e'.find))
    | child prior depth _ _ _ _ =>
      have above := prior.geometry.2.elim (fun k => k.1.le) (fun k => k.1.le)
      have top : s1aTopShift 0#u64 n = 39 := rfl
      omega
  | high e kind _ =>
    cases q with
    | high e' _ _ =>
      rw [core.result.Result.Ok.inj (okinj (e.find.symm.trans e'.find))]
    | child prior depth _ _ _ _ =>
      have above := prior.geometry.2.elim (fun k => k.1.le) (fun k => k.1.le)
      have top : s1aTopShift 2#u64 n = 30 := rfl
      omega
  | stage2 e kind =>
    cases q with
    | stage2 e' _ =>
      rw [core.result.Result.Ok.inj (okinj (e.find.symm.trans e'.find))]
    | child prior depth _ _ _ _ =>
      have above := prior.geometry.2.elim (fun k => k.1.le) (fun k => k.1.le)
      omega
  | @child k a p off sh b prior depth width al range entry ih =>
    have above := prior.geometry.2.elim (fun k => k.1.le) (fun k => k.1.le)
    cases q with
    | native =>
      have top : s1aTopShift 0#u64 n = 39 := rfl
      omega
    | high =>
      have top : s1aTopShift 2#u64 n = 30 := rfl
      omega
    | stage2 => omega
    | @child _ _ p' off' sh' b' prior' depth' width' al' range' entry' =>
      have heights : sh = sh' := by omega
      subst sh'
      have parents := prior.sameParentBase prior' width width' baseEq
      have positions : off = off' := UScalar.eq_of_val_eq (by
        rw [parents] at baseEq
        have products : off.val / 8 * 2 ^ sh = off'.val / 8 * 2 ^ sh := Nat.add_left_cancel baseEq
        have divided := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2 : Nat) ^ sh) products
        omega)
      rw [ih prior' rfl parents, positions]

/-- At a given level two walks for the same active ASID and effective address
return the same descriptor address. -/
theorem S1aSlotAt.unique {address : Nat} {addr addr' : U64}
    (p : S1aSlotAt st Pp n s tag asid address level addr)
    (q : S1aSlotAt st Pp n s tag asid address level addr') : addr = addr' := by
  obtain ⟨t, b, o, path, width, al, position, first, _⟩ := p.alignedAddress
  obtain ⟨t', b', o', path', width', al', position', first', _⟩ := q.alignedAddress
  have edit := first.symm.trans first'
  have parent := path.sameParentBase path' width width' edit
  have table := path.sameTable path' rfl parent
  have off : o = o' := UScalar.eq_of_val_eq (by
    rw [parent] at edit
    have products := Nat.add_left_cancel edit
    have slots := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2 : Nat) ^ level) products
    omega)
  rw [position, position', table, off]

end Fl4ProofsA64.P1.W7.R.ST
