/-
P3 (aarch64, A64-P3 Stage 5, line witvs, step 3 part 1): **the state `w1vS`** — `w1v`'s memory (`P3/A64WitVsLayA`)
with five new caps in the first free root CNode slots `53 + nc … 57 + nc`:

* `0` the Stage-2 root cap (`Ept`, ASID 2), `1` the high-window cap (ASID 3), `2` the mapped Stage-2 table cap,
  `3` the unmapped page-table cap, `4` an unmapped `Large` frame cap on a 2 MiB block at `NB + 2^21` (for
  `frameMapS2`: `ept.map_frame` needs the walk to stop at the frame's own shift, here 21).

Each new slot is written as `write_slot` leaves one (`PREV = 0`, `NEXT = REVOCABLE | FIRST_BADGED`).

Proved: the cap readings of every slot of `w1OS` (**`capV_split`**: a slot holds its `w1` cap, or it is a new slot,
`Null` at `w1`), and `VsRelA` / `ExtVsRelA` at `w1vS`.

Hypotheses: `BootLay1`; `ExtVsRelA` also [P] `s2IpaBits = 40`. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitVsLayA
import Fl4ProofsA64.P1.BootMdb1
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

scoped notation "RRn" => (18446604435732824064 : Nat)
/-- The `Large` frame, `NB + 2^21`. -/
scoped notation "FRn" => (18446612132316315648 : Nat)

theorem vFR : (bwv FRn).val = FRn := bwv_val (by norm_num)

/-! ## The five new caps -/

/-- New cap `k`. -/
def newC (k : Nat) : capability.Cap :=
  if k = 0 then .Ept (bwv S2n) 0#u64 true 2#u64 0#u64 else
  if k = 1 then .HighVSpace (bwv HWn) true 3#u64 else
  if k = 2 then .PageTable (bwv T2n) true 2#u64 0#u64 else
  if k = 3 then .PageTable (bwv UPn) false 0#u64 0#u64 else
  .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64

/-- Its first cap word. -/
def newW0 (k : Nat) : Nat :=
  if k = 0 then 23 * TGn + P48n + S2n % P48n else if k = 1 then 25 * TGn + P48n + HWn % P48n else
  if k = 2 then 14 * TGn + P48n + T2n % P48n else if k = 3 then 14 * TGn + UPn % P48n else
  13 * TGn + P48n + 3 * 1125899906842624 + FRn % P48n

/-- Its second cap word. -/
def newW1 (k : Nat) : Nat := if k = 0 then 2 * P48n else if k = 1 then 3 else if k = 2 then 2 * P48n else 0

theorem new_dec {k : Nat} (hk : k < 5) :
    CapRt.decodeF (BitVec.ofNat 64 (newW0 k)) (BitVec.ofNat 64 (newW1 k)) = newC k := by
  interval_cases k <;> rfl

theorem new_nonnull {k : Nat} : newC k ≠ .Null := by
  unfold newC; split_ifs <;> exact fun e => by cases e

/-! ## The memory and the state -/

/-- Word `d` of the five new slots. -/
def newSlotW (d : Nat) : U64 :=
  if d % 32 = 0 then bwv (newW0 (d / 32)) else if d % 32 = 8 then bwv (newW1 (d / 32)) else
  if d % 32 = 24 then bwv (3 * P48n) else 0#u64

/-- The first byte of new slot `0`. -/
scoped notation:max "newLo " nc:max => (18446604435732824064 + 32 * (53 + nc) : Nat)

/-- **`w1vS`'s memory**: the new slots over `w1vM`. -/
def w1vFM (nc : Nat) (mem : U64 → U64) (b : U64) : U64 :=
  if newLo nc ≤ b.val ∧ b.val < newLo nc + 160 then newSlotW (b.val - newLo nc) else w1vM mem b

theorem w1vFM_out {nc : Nat} {mem : U64 → U64} {b : U64} (h : b.val < newLo nc ∨ newLo nc + 160 ≤ b.val) :
    w1vFM nc mem b = w1vM mem b := by
  unfold w1vFM; rw [if_neg (by omega)]

/-- **The witness state of the VS world.** -/
def w1vS (kb ib : U64) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) : BS :=
  BS.of (w1vFM nc (w1M kb ib nc r now mt sl uw)) kb 0#u64

section st
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "S1" => w1S kb ib nc r now mt sl uw
local notation "SV" => w1vS kb ib nc r now mt sl uw

/-- A word outside the new slots, the two pool words and the new block is `w1`'s. -/
theorem memV_keep {b : U64} (h0 : b.val < newLo nc ∨ newLo nc + 160 ≤ b.val) (h1 : b.val ≠ PLn + 16)
    (h2 : b.val ≠ PLn + 24) (h3 : b.val < S2n ∨ NEn ≤ b.val) : bL.mem SV b = bL.mem S1 b := by
  refine BS.of_m_congr _ (fun _ => ?_)
  show w1vFM nc _ b = w1M kb ib nc r now mt sl uw b
  rw [w1vFM_out h0, w1vM_keep h1 h2 h3]

/-- An aligned word outside the new slots is `w1vM`'s over `w1`'s memory. -/
theorem w1vS_mem {b : U64} (hal : Aligned b) (h0 : b.val < newLo nc ∨ newLo nc + 160 ≤ b.val) :
    bL.mem SV b = w1vM (w1M kb ib nc r now mt sl uw) b := by
  show (w1vS kb ib nc r now mt sl uw).m b = _
  unfold w1vS
  rw [BS.of_m _ _ _ hal]
  exact w1vFM_out h0

/-- The word at offset `o` of new slot `k`. -/
theorem memV_new {b : U64} {k o : Nat} (hk : k < 5) (ho : o < 32) (hb : b.val = newLo nc + (32 * k + o)) :
    bL.mem SV b = newSlotW (32 * k + o) := by
  by_cases hal : Aligned b
  · show (w1vS kb ib nc r now mt sl uw).m b = _
    unfold w1vS
    rw [BS.of_m _ _ _ hal]
    unfold w1vFM
    rw [if_pos (by omega), show b.val - newLo nc = 32 * k + o by omega]
  · refine (BS.m_un _ hal).trans ?_
    have hn : ¬ b.val % 8 = 0 := hal
    unfold newSlotW
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **A new slot's cap.** -/
theorem capV_new (h128 : nc ≤ 128) {x : U64} {k : Nat} (hk : k < 5) (hx : x.val = newLo nc + 32 * k) :
    capA bst SV x = newC k := by
  rw [capA_w]
  have e8 : (8#u64 : U64).val = 8 := by simp
  have h8 : (wa x 8#u64).val = newLo nc + (32 * k + 8) := by
    rw [wadd_val (by rw [e8]; omega), e8]; omega
  show CapRt.decodeF (bL.mem SV x).bv (bL.mem SV (wa x 8#u64)).bv = _
  rw [memV_new (k := k) (o := 0) hk (by omega) (by omega), memV_new (k := k) (o := 8) hk (by omega) h8]
  have w0 : newSlotW (32 * k + 0) = bwv (newW0 k) := by
    unfold newSlotW; rw [if_pos (by omega), show (32 * k + 0) / 32 = k by omega]
  have w1 : newSlotW (32 * k + 8) = bwv (newW1 k) := by
    unfold newSlotW; rw [if_neg (by omega), if_pos (by omega), show (32 * k + 8) / 32 = k by omega]
  rw [w0, w1]
  exact new_dec hk

/-- A 32-byte slot outside the new slots, the pool words and the new block reads its `w1` cap. -/
theorem capV_keep {x : U64} (h0 : x.val + 32 ≤ newLo nc ∨ newLo nc + 160 ≤ x.val)
    (h1 : x.val + 32 ≤ PLn + 16 ∨ PLn + 32 ≤ x.val) (h3 : x.val + 32 ≤ S2n ∨ NEn ≤ x.val)
    (hw : x.val + 32 ≤ 2 ^ 64) : capA bst SV x = capA bst S1 x := by
  have e8 : (8#u64 : U64).val = 8 := by simp
  have h8 : (wa x 8#u64).val = x.val + 8 := by rw [wadd_val (by rw [e8]; omega), e8]
  rw [capA_w, capA_w]
  show CapRt.decodeF (bL.mem SV x).bv (bL.mem SV (wa x 8#u64)).bv =
    CapRt.decodeF (bL.mem S1 x).bv (bL.mem S1 (wa x 8#u64)).bv
  rw [memV_keep (b := x) (by omega) (by omega) (by omega) (by omega),
    memV_keep (b := wa x 8#u64) (by omega) (by omega) (by omega) (by omega)]

/-- Where the slots of `w1OS` lie: below the root-server block, in the root TCB, or in the root CNode. -/
theorem osV_loc (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ w1OS kb ib nc) :
    x.val + 32 ≤ RRn ∨ (18446604435733233664 ≤ x.val ∧ x.val + 32 ≤ 18446604435733233664 + 224) ∨
      ∃ i, i < 8192 ∧ x.val = RRn + 32 * i := by
  have hib := P.ibR
  have hkb := P.kbR
  rcases w1OS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | h | ⟨j, hj, -, ex⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inl (by omega)

/-- **Every slot of `w1OS` keeps its `w1` cap, or is a new slot, `Null` at `w1`.** -/
theorem capV_split (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ w1OS kb ib nc) :
    capA bst SV x = capA bst S1 x ∨
      ∃ k, k < 5 ∧ x.val = newLo nc + 32 * k ∧ capA bst SV x = newC k ∧ capA bst S1 x = .Null := by
  have h128 : nc ≤ 128 := P.w0.nc128
  rcases osV_loc P hx with h | ⟨h1, h2⟩ | ⟨i, hi, e⟩
  · exact Or.inl (capV_keep (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (by omega))
  · exact Or.inl (capV_keep (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (by omega))
  by_cases hn : 53 + nc ≤ i ∧ i < 58 + nc
  · refine Or.inr ⟨i - (53 + nc), by omega, by omega, capV_new h128 (by omega) (by omega), ?_⟩
    rw [cap_root P hi e]
    unfold capOf
    rw [slotC_hi (by omega), tailC_big (by omega)]
  · exact Or.inl (capV_keep (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (by omega))

/-! ## The VSpace relations at `w1vS` -/

theorem w1v_vsRelA_st (P : BootLay1 kb ib nc) :
    VsRelA w1Pp w1Tb w1Lv w1vX w1vY (bL.mem SV) kb (w1vSA kb ib nc now mt sl) := by
  refine (w1v_vsRelA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).of_mem fun b hb => ?_
  have h128 : nc ≤ 128 := P.w0.nc128
  have hk := P.w0.kbw
  have hR := P.kbR
  have hk64 := P.w0.kb64
  cases hb with
  | asid hi hh =>
    refine w1vS_mem ?_ ?_ <;> (try unfold Aligned) <;> (rw [atAF_valA hk hh]; omega)
  | pool p lo hp hl =>
    have e : p.val = PLn := hp
    refine w1vS_mem ?_ ?_ <;> (try unfold Aligned) <;> (rw [peAF_valA (by omega) hl, e]; omega)
  | pt p i hp hi =>
    have e := w1Tb_val hp
    refine w1vS_mem ?_ ?_ <;> (try unfold Aligned) <;> (rw [peAF_valA (by omega) hi]; omega)
  | high y i hy hi =>
    obtain rfl : y = bwv HWn := hy
    refine w1vS_mem ?_ ?_ <;> (try unfold Aligned) <;>
      (rw [waHW, peAF_valA (by rw [vH1]; norm_num) hi, vH1]; omega)

theorem w1v_extVsRelA_st (P : BootLay1 kb ib nc) (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :
    ExtVsRelA w1Pp w1Tb w1vX w1vY w1vT2 w1vSh2 (bL.mem SV) (w1vSA kb ib nc now mt sl) := by
  refine (w1v_extVsRelA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hI).of_mem fun b hb => ?_
  have h128 : nc ≤ 128 := P.w0.nc128
  cases hb with
  | s2lo r i hr hi =>
    obtain rfl : r = bwv S2n := hr
    refine w1vS_mem ?_ (Or.inr ?_) <;> (try unfold Aligned) <;>
      (rw [peAF_valA (by rw [vS2]; norm_num) hi, vS2]; omega)
  | s2hi r i hr hi =>
    obtain rfl : r = bwv S2n := hr
    have e : (wa (bwv S2n) 4096#u64).val = S2n + 4096 := by rw [waWin_valA (by rw [vS2]; norm_num), vS2]
    refine w1vS_mem ?_ (Or.inr ?_) <;> (try unfold Aligned) <;> (rw [peAF_valA (by omega) hi, e]; omega)
  | s2pt t i ht hi =>
    obtain rfl : t = bwv T2n := ht
    refine w1vS_mem ?_ (Or.inr ?_) <;> (try unfold Aligned) <;>
      (rw [peAF_valA (by rw [vT2]; norm_num) hi, vT2]; omega)
  | wl0 y hy =>
    obtain rfl : y = bwv HWn := hy
    refine w1vS_mem ?_ (Or.inr ?_) <;> (try unfold Aligned) <;>
      (rw [peAF_valA (by rw [vHW]; norm_num) (by decide), vHW]; omega)
  | wlo y i hy hi =>
    obtain rfl : y = bwv HWn := hy
    refine w1vS_mem ?_ (Or.inr ?_) <;> (try unfold Aligned) <;>
      (rw [peAF_valA (by rw [vHW]; norm_num) (by omega), vHW]; omega)

end st

end

end Fl4ProofsA64.P3.Wit
