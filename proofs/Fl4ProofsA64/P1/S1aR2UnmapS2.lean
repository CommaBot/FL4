/-
P1 (aarch64): execute a Stage-2 PageTable Unmap along an exact IPA path.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2UnmapWalk
import Fl4ProofsA64.P1.S1aR2UnmapAddress
import Fl4ProofsA64.P1.S1aR2MapStage2

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add
local notation "ws" => core.num.U64.wrapping_sub

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {s : S}
  {Pp : Set U64} {Re : U64 → Nat} {n asid table ptr va : U64} {sh base target : Nat}

private def indexBits (n : U64) (sh : Nat) :=
  if sh = s1aTopShift 1#u64 n then s1aIpaWidth n - sh else 9

private theorem stage2Width (n : U64) (sh : Nat) :
    s1aTableWidth 1#u64 n sh = 8 * 2 ^ indexBits n sh := by
  unfold indexBits s1aTableWidth
  split <;> rfl

private theorem stage2Bounds (n : U64) :
    40 ≤ s1aIpaWidth n ∧ s1aTopShift 1#u64 n ≤ 39 ∧
      s1aTopShift 1#u64 n ≤ s1aIpaWidth n ∧ s1aIpaWidth n - s1aTopShift 1#u64 n ≤ 10 := by
  simp only [s1aIpaWidth, s1aTopShift, show (1#u64 : U64) ≠ 0#u64 by decide,
    show (1#u64 : U64) ≠ 2#u64 by decide, ite_false]
  split
  · decide
  · split <;> decide

private theorem S1aPath.ipaInterval (p : S1aPath st Pp n s 1#u64 asid sh base table) :
    sh + indexBits n sh ≤ s1aIpaWidth n ∧ indexBits n sh ≤ 10 ∧ 2 ^ (sh + indexBits n sh) ∣ base := by
  have ⟨ipaMin, topMax, topFit, topWidth⟩ := stage2Bounds n
  rcases p.geometry with ⟨levels, ⟨top, origin⟩ | ⟨below, _⟩⟩
  · simp only [indexBits, top, ite_true]
    simp only [show (1#u64 : U64) ≠ 2#u64 by decide, ite_false] at origin
    exact ⟨by omega, topWidth, origin ▸ dvd_zero _⟩
  · have max : sh ≤ 30 := by rcases levels with e | e | e | e <;> omega
    rw [indexBits, ite_eq_right below.ne]
    exact ⟨by omega, by decide, p.baseAligned⟩

private theorem maskVal (n : U64) (sh : Nat) (small : indexBits n sh ≤ 10) :
    (s1aWalkWord (2 ^ indexBits n sh - 1)).val = 2 ^ indexBits n sh - 1 := by
  apply s1aWalkWord.val
  have bound : (2 : Nat) ^ indexBits n sh ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) small
  omega

/-- Stage-2 Unmap's starting geometry and ASID lookup. -/
def S1aUnmapStart2 (st : machine.Store S) [L : LawfulStore st]
    (Pp : Set U64) (s : S) (n asid raw table : U64) (g : ept.S2Geom) : Prop :=
  ActiveAsidRoot st Pp s asid raw ∧ raw &&& 3#u64 = 1#u64 ∧
    ept.find st s asid = ok (.Ok table) ∧ ept.geom n = ok g

private theorem find2 {raw : U64} (entry : ActiveAsidRoot st Pp s asid raw) (kind : raw &&& 3#u64 = 1#u64) :
    ept.find st s asid = ok (.Ok (raw &&& ~~~3#u64)) := by
  unfold ept.find
  rw [entry.find, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, vspace.ROOT_TAG, vspace.ROOT_S2, kind]
  rfl

private theorem routeWidth {p : S1aPath st Pp n s 1#u64 asid sh base table} {o : U64}
    (bound : o.val < s1aTableWidth 1#u64 n sh)
    (sub : sh < s1aTopShift 1#u64 n) :
    base + o.val / 8 * 2 ^ sh + 2 ^ sh ≤ base + 2 ^ (sh + 9) := by
  rw [stage2Width, indexBits, ite_eq_right sub.ne] at bound
  have scaled := Nat.mul_le_mul_right (2 ^ sh) (show o.val / 8 + 1 ≤ 512 by omega)
  rw [Nat.add_mul, Nat.one_mul] at scaled
  rw [pow_add, Nat.mul_comm (2 ^ sh) (2 ^ 9)]
  simpa only [← Nat.add_assoc, show (2 : Nat) ^ 9 = 512 from rfl] using Nat.add_le_add_left scaled base

set_option maxHeartbeats 2500000 in
/-- The concrete Stage-2 unmap loop reaches the continuation at any ancestor
selected by the saved IPA. -/
theorem S1aPath.unmapContinue2 (p : S1aPath st Pp n s 1#u64 asid sh base table)
    (typed : ∀ k b t, S1aPath st Pp n s 1#u64 asid k b t → k = 12 + 9 * Re t)
    (targetLevel : target = 12 + 9 * Re ptr) (below : target < sh)
    (lo : base ≤ s1aCapAddress 1#u64 n va)
    (hi : sh < s1aTopShift 1#u64 n → s1aCapAddress 1#u64 n va < base + 2 ^ (sh + 9))
    {shift mask rem : U64} (shiftEq : shift.val = sh)
    (maskEq : mask.val = 2 ^ indexBits n sh - 1) (remEq : shift.val = 12 + 9 * rem.val) :
    ∃ raw first g, S1aUnmapStart2 st Pp s n asid raw first g ∧
      ept.unmap_table_loop st s va ptr first g.top_shift g.top_mask (ws g.levels 1#u64) =
        ept.unmap_table_loop st s va ptr table shift mask rem := by
  generalize stage : (1#u64 : U64) = k at p typed hi maskEq
  induction p generalizing shift mask rem with
  | native => cases stage
  | high => cases stage
  | @stage2 a raw entry kind =>
    obtain ⟨g, gOk, top, _, topMask, _, levels⟩ := spec_exists_u (ept.geom.exact n)
    have shEq : g.top_shift = shift := UScalar.eq_of_val_eq (top.trans (by simpa only [stage] using shiftEq.symm))
    have widthEq : g.top_mask = mask := UScalar.eq_of_val_eq (by
      rw [topMask, top, maskEq, indexBits]
      simp only [stage, ite_true])
    have remaining : ws g.levels 1#u64 = rem := UScalar.eq_of_val_eq (by
      rw [wsub1_le (by rcases levels with ⟨l, _⟩ | ⟨l, _⟩ <;> omega)]
      have eq := congrArg UScalar.val shEq
      rcases levels with ⟨l, t⟩ | ⟨l, t⟩ <;> omega)
    exact ⟨_, _, g, ⟨entry, kind, find2 entry kind, gOk⟩, by rw [shEq, widthEq, remaining]⟩
  | @child k a t o pSh pBase parent deep width aligned range valid ih =>
    subst k
    have here := S1aPath.child parent deep width aligned range valid
    have topLe := parent.geometry.2.elim (fun a => a.1.le) (fun a => a.1.le)
    have childBelow : pSh - 9 < s1aTopShift 1#u64 n := by omega
    have lo' := lo
    have hi' := hi childBelow
    rw [Nat.sub_add_cancel (by omega : 9 ≤ pSh)] at hi'
    let slot := wa t o
    let next := wa (L.mem s slot &&& vspace.ADDR_MASK) layout.PPTR_BASE
    have wanted : next ≠ ptr := by
      intro eq
      have d := typed _ _ _ here
      change pSh - 9 = 12 + 9 * Re next at d
      rw [eq] at d
      omega
    have P := typed _ _ _ parent
    have Q := typed _ _ _ here
    have ⟨fits, small, span⟩ := parent.ipaInterval
    let shift' := s1aWalkWord pSh
    let mask' := s1aWalkWord (2 ^ indexBits n pSh - 1)
    let rem' := s1aWalkWord (rem.val + 1)
    have sval : shift'.val = pSh := s1aWalkWord.val (by have := (stage2Bounds n).2.1; omega)
    have rval : rem'.val = rem.val + 1 := s1aWalkWord.val (by have := (stage2Bounds n).2.1; omega)
    have mval : mask'.val = 2 ^ indexBits n pSh - 1 := maskVal n pSh small
    have lower : (9#u64 : U64).val ≤ shift'.val := by change 9 ≤ shift'.val; omega
    have nextShift : ws shift' 9#u64 = shift := UScalar.eq_of_val_eq (by
      rw [wsub_val lower, sval, shiftEq] <;> rfl)
    have nextMask : 511#u64 = mask := UScalar.eq_of_val_eq (by
      rw [maskEq, indexBits, ite_eq_right childBelow.ne]; rfl)
    have live : rem' > 0#u64 := by change 0 < rem'.val; omega
    obtain ⟨nr, step, nrEq⟩ := spec_ex_fd (U64.sub_spec (x := rem') (y := 1#u64) (by scalar_tac))
    have nrSame : nr = rem := UScalar.eq_of_val_eq (by
      have e := nrEq.1
      change nr.val = rem'.val - 1 at e
      omega)
    subst nr
    have entry : ept.entry_addr t va shift' mask' = ok slot :=
      ept.entry_addr.ofIpaInterval (n := n) (base := pBase) (width := indexBits n pSh)
        (by have := (stage2Bounds n).2.1; omega) (by
          have b : (2 : Nat) ^ indexBits n pSh ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) small
          omega) mval (by rwa [sval]) (by rwa [sval])
        (by rwa [← stage2Width]) aligned (by rwa [sval]) (by rwa [sval])
    have hereRem : shift'.val = 12 + 9 * rem'.val := by omega
    obtain ⟨r, first, g, start, path⟩ := ih (by omega) (by omega) sval mval hereRem rfl typed
      (fun sub => lt_of_lt_of_le hi' (routeWidth (p := parent) width sub))
    have one := ept.unmap_table_loop.routeStep (s := s) (ptr := ptr) live
      (by omega : 12 < shift'.val) entry valid step
    have maskSame : ept.ADDR_MASK = vspace.ADDR_MASK := UScalar.eq_of_val_eq (by
      simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
    dsimp only at one
    rw [maskSame] at one
    have ne : wa (L.mem s (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ≠ ptr := wanted
    rw [ite_eq_right ne, nextShift, nextMask] at one
    exact ⟨r, first, g, start, path.trans one⟩

/-- The saved Stage-2 reference finds its parent word, including when the
decoded PageTable cap sign-extends bit 47. -/
theorem S1aPath.unmapFind2 (p : S1aPath st Pp n s 1#u64 asid sh base table)
    (typed : ∀ k b t, S1aPath st Pp n s 1#u64 asid k b t → k = 12 + 9 * Re t)
    {o : U64} (deep : 12 < sh) (width : o.val < s1aTableWidth 1#u64 n sh) (align : o.val % 8 = 0)
    (range : s1aUserRange 1#u64 n (base + o.val / 8 * 2 ^ sh) (2 ^ sh))
    (valid : L.mem s (wa table o) &&& 3#u64 = 3#u64)
    (next : wa (L.mem s (wa table o) &&& ept.ADDR_MASK) layout.PPTR_BASE = ptr)
    (saved : s1aCapAddress 1#u64 n va = base + o.val / 8 * 2 ^ sh) :
    ∃ raw first g, S1aUnmapStart2 st Pp s n asid raw first g ∧
      ept.unmap_table_loop st s va ptr first g.top_shift g.top_mask (ws g.levels 1#u64) =
        ok (some (wa table o)) := by
  have masks : ept.ADDR_MASK = vspace.ADDR_MASK := UScalar.eq_of_val_eq (by
    simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
  have child := p.child deep width align range valid
  have targetDepth := typed _ _ _ child
  rw [← masks, next] at targetDepth
  have depth := typed _ _ _ p
  have ⟨fits, small, span⟩ := p.ipaInterval
  have size : sh ≤ 39 := by
    rcases p.geometry.1 with e | e | e | e <;> omega
  let rem := s1aWalkWord (Re table)
  let shift := s1aWalkWord sh
  let mask := s1aWalkWord (2 ^ indexBits n sh - 1)
  have remVal : rem.val = Re table := s1aWalkWord.val (by omega)
  have shVal : shift.val = sh := s1aWalkWord.val (by omega)
  have mVal : mask.val = 2 ^ indexBits n sh - 1 := maskVal n sh small
  have live : rem > 0#u64 := by change 0 < rem.val; omega
  have pos : 0 < (2 : Nat) ^ sh := by positivity
  have large : s1aCapAddress 1#u64 n va < base + o.val / 8 * 2 ^ sh + 2 ^ sh := by omega
  obtain ⟨r, first, g, start, walk⟩ := p.unmapContinue2 (rem := rem) typed
    targetDepth (by omega : sh - 9 < sh) (by omega)
    (fun sub => lt_of_lt_of_le large (routeWidth (p := p) width sub)) shVal mVal (by omega)
  have entry : ept.entry_addr table va shift mask = ok (wa table o) :=
    ept.entry_addr.ofIpaInterval (n := n) (base := base) (width := indexBits n sh) (by omega)
      (by have b : (2 : Nat) ^ indexBits n sh ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) small; omega)
      mVal (by rwa [shVal]) (by rwa [shVal]) (by rwa [← stage2Width]) align
      (by rw [shVal, saved]) (by rwa [shVal])
  obtain ⟨_, advance, _⟩ := spec_ex_fd (U64.sub_spec (x := rem) (y := 1#u64) (by scalar_tac))
  have found := ept.unmap_table_loop.routeStep (s := s) (ptr := ptr) live
    (by omega : 12 < shift.val) entry valid advance
  dsimp only at found
  rw [ite_eq_left next] at found
  exact ⟨r, first, g, start, walk.trans found⟩

/-- Every exact IPA path is also a raw Stage-2 reach. -/
theorem S1aPath.toStage2 {bits : U64 → Nat} (p : S1aPath st Pp n s 1#u64 asid sh base table)
    (typed : ∀ k b t, S1aPath st Pp n s 1#u64 asid k b t →
      k = 12 + 9 * Re t ∧ s1aTableWidth 1#u64 n k ≤ 2 ^ bits t) :
    S2Reach st (PoolSet st Pp s) Re bits s table := by
  generalize stage : (1#u64 : U64) = k at p typed
  induction p with
  | native => cases stage
  | high => cases stage
  | @stage2 a raw entry kind =>
    obtain ⟨_, o, _, ho, al, _, pool, hp, _, word, _⟩ := entry
    subst_vars
    exact .root hp ho al kind
  | @child k a t o sh base path deep width aligned range edge ih =>
    subst k
    obtain ⟨depth, size⟩ := typed _ _ _ path
    have maskSame : ept.ADDR_MASK = vspace.ADDR_MASK := UScalar.eq_of_val_eq (by
      simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
    rw [← maskSame]
    exact .step (ih rfl typed) (by omega) (lt_of_lt_of_le width size) aligned edge

end Fl4ProofsA64.P1.W7.R.ST
