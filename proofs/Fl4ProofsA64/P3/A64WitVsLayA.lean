/-
P3 (aarch64, A64-P3 Stage 5, line witvs, spike S3.0): **`w1v`, the VS-world layout** over A64-Boot's `w1`.

`w1` has no Stage-2 or high-window object, which the arms `frameMapS2`, `ptMapHi`, `ptMapS2`, `ptUnmapT2` need.
`w1v` adds, in a fresh block `NB = PPTR_BASE + 2^43` (inside the kernel window, above `w1`'s root-server block,
untyped and image):

* a Stage-2 root (8 KiB, 1024 entries) at `NB`, whose entry 0 is a table descriptor naming
* a Stage-2 table (4 KiB, shift 21, all invalid) at `NB + 0x4000`;
* a high window (8 KiB) at `NB + 0x2000`: its level-0 page with entry 511 naming its level-1 page `NB + 0x3000`
  (all invalid);
* an unmapped page table (4 KiB, all invalid, in no ghost set) at `NB + 0x5000`, for the two table maps;
* the root ASID pool's entries 2 (the Stage-2 root, tag 1) and 3 (the window, tag 2);
* the two cap words of four new caps (`Ept`, `HighVSpace`, the mapped and the unmapped `PageTable`), as decodes.

Proved here: **`VsRelA` and `ExtVsRelA` at `w1v`** with `X = {S2}`, `Y = {HW}`, `T2 = {T2}`, the root and the window
active and the Stage-2 table reachable (so the relations' reachability-guarded clauses are not vacuous).

Not here (step 3): the cap words in root CNode slots, heap / typed heap / CDT, and the whole record
(`JStage3A`) at `w1v`. Hypotheses: `BootLay1`, and for `ExtVsRelA` the platform's Stage-2 IPA width 40 ([P]
`OpaqueWA.ipaBits`: `s2Geom` is read from the opaque platform). New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.JBootW1SA
import Fl4ProofsA64.P3.ExtVsDefA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-! ## Addresses -/

/-- The new block `NB = PPTR_BASE + 2^43`: the Stage-2 root. -/
scoped notation "S2n" => (18446612132314218496 : Nat)
/-- The high window (its level-0 page). -/
scoped notation "HWn" => (18446612132314226688 : Nat)
/-- The window's level-1 page, `HW + 4096`. -/
scoped notation "H1n" => (18446612132314230784 : Nat)
/-- The Stage-2 table below the root. -/
scoped notation "T2n" => (18446612132314234880 : Nat)
/-- The unmapped page table. -/
scoped notation "UPn" => (18446612132314238976 : Nat)
/-- The end of the new block. -/
scoped notation "NEn" => (18446612132314243072 : Nat)
scoped notation "PPn" => (18446603336221196288 : Nat)
scoped notation "VSn" => (18446604435733217280 : Nat)
scoped notation "PLn" => (18446604435733221376 : Nat)

theorem vS2 : (bwv S2n).val = S2n := bwv_val (by norm_num)
theorem vHW : (bwv HWn).val = HWn := bwv_val (by norm_num)
theorem vT2 : (bwv T2n).val = T2n := bwv_val (by norm_num)
theorem vUP : (bwv UPn).val = UPn := bwv_val (by norm_num)
theorem vH1 : (bwv H1n).val = H1n := bwv_val (by norm_num)

theorem waHW : wa (bwv HWn) 4096#u64 = bwv H1n := by
  apply UScalar.eq_of_val_eq
  rw [waWin_valA (by rw [vHW]; norm_num), vHW, vH1]

/-! ## The memory -/

/-- **`w1v`'s memory** over a base memory (module docstring). -/
def w1vM (mem : U64 → U64) (b : U64) : U64 :=
  if b.val = PLn + 16 then bwv (S2n + 1)
  else if b.val = PLn + 24 then bwv (HWn + 2)
  else if S2n ≤ b.val ∧ b.val < NEn then
    (if b.val = S2n then bwv (tabE T2n) else if b.val = HWn + 4088 then bwv (tabE H1n) else 0#u64)
  else mem b

theorem w1vM_keep {mem : U64 → U64} {b : U64} (h1 : b.val ≠ PLn + 16) (h2 : b.val ≠ PLn + 24)
    (h3 : b.val < S2n ∨ NEn ≤ b.val) : w1vM mem b = mem b := by
  unfold w1vM
  rw [if_neg h1, if_neg h2, if_neg (by omega)]

/-- A word of the new block other than the two descriptors is zero. -/
theorem w1vM_zero {mem : U64 → U64} {b : U64} (h1 : S2n ≤ b.val) (h2 : b.val < NEn) (h3 : b.val ≠ S2n)
    (h4 : b.val ≠ HWn + 4088) : w1vM mem b = 0#u64 := by
  unfold w1vM
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩, if_neg h3, if_neg h4]

theorem w1vM_s2e {mem : U64 → U64} {b : U64} (h : b.val = S2n) : w1vM mem b = bwv (tabE T2n) := by
  unfold w1vM
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos h]

theorem w1vM_wl {mem : U64 → U64} {b : U64} (h : b.val = HWn + 4088) : w1vM mem b = bwv (tabE H1n) := by
  unfold w1vM
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos h]

/-! ## The two table descriptors -/

/-- `tabE t` for a table of the new block is a table descriptor naming `t` (`tabE_okA`'s facts). -/
structure TabDescA (t : Nat) : Prop where
  b0 : dBitA (bwv (tabE t)) 0 = true
  b1 : dBitA (bwv (tabE t)) 1 = true
  lt : (dAddrA (bwv (tabE t))).val < 2 ^ 44
  tab : dTabA (bwv (tabE t)) = bwv t
  and3 : (bwv (tabE t) &&& 3#u64) = 3#u64

theorem tabDesc_of {t : Nat} (ht : t = T2n ∨ t = H1n) : TabDescA t := by
  have hb : tabE t < 2 ^ 64 := by unfold tabE; rcases ht with rfl | rfl <;> norm_num
  have ha : (dAddrA (bwv (tabE t))).val = t - PPn := by rcases ht with rfl | rfl <;> rfl
  refine ⟨?_, ?_, by rw [ha]; rcases ht with rfl | rfl <;> norm_num, ?_, by rcases ht with rfl | rfl <;> rfl⟩
  · rw [dBitA_bwv hb]; unfold tabE; rcases ht with rfl | rfl <;> decide
  · rw [dBitA_bwv hb]; unfold tabE; rcases ht with rfl | rfl <;> decide
  · apply UScalar.eq_of_val_eq
    unfold dTabA
    have e : (18446603336221196288#u64 : U64).val = PPn := rfl
    rw [wa_valP, ha, e, bwv_val (by rcases ht with rfl | rfl <;> norm_num)]
    rcases ht with rfl | rfl <;> norm_num

/-! ## The new cap words -/

/-- `2^59` (a cap's tag unit), `2^48`. -/
scoped notation "TGn" => (576460752303423488 : Nat)
scoped notation "P48n" => (281474976710656 : Nat)

/-- The Stage-2 root cap: mapped at ASID 2. -/
theorem dec_ept : CapRt.decodeF (BitVec.ofNat 64 (23 * TGn + P48n + S2n % P48n)) (BitVec.ofNat 64 (2 * P48n)) =
    .Ept (bwv S2n) 0#u64 true 2#u64 0#u64 := rfl

/-- The high-window cap: mapped at ASID 3. -/
theorem dec_hw : CapRt.decodeF (BitVec.ofNat 64 (25 * TGn + P48n + HWn % P48n)) (BitVec.ofNat 64 3) =
    .HighVSpace (bwv HWn) true 3#u64 := rfl

/-- The mapped Stage-2 table cap (`ptUnmapT2`): ASID 2, address 0. -/
theorem dec_t2 : CapRt.decodeF (BitVec.ofNat 64 (14 * TGn + P48n + T2n % P48n)) (BitVec.ofNat 64 (2 * P48n)) =
    .PageTable (bwv T2n) true 2#u64 0#u64 := rfl

/-- The unmapped page-table cap (`ptMapHi`, `ptMapS2`). -/
theorem dec_up : CapRt.decodeF (BitVec.ofNat 64 (14 * TGn + UPn % P48n)) (BitVec.ofNat 64 0) =
    .PageTable (bwv UPn) false 0#u64 0#u64 := rfl

/-! ## The spec objects -/

/-- The Stage-2 root's entries: entry 0 names the table. -/
def w1vEsA : Fin 1024 → Fl4SpecA64.PTE := fun i =>
  if i.val = 0 then .pageTablePTE (ppnA (bwv (tabE T2n))) else .invalidPTE

/-- An all-invalid normal page table. -/
def w1vPtA : Fl4SpecA64.PT := .normalPT fun _ => .invalidPTE

/-- The root ASID pool with the two new entries. -/
def w1vPoolA : Fl4SpecA64.AsidPool := fun lo =>
  if lo = 2 then some (.asidPoolVSpace (specPtr (bwv S2n)))
  else if lo = 3 then some (.asidPoolVSpace (specPtr (bwv HWn)))
  else w1PoolA lo

/-- **`w1v`'s heap**: `w1`'s with the new objects and the new pool. -/
def w1vKA (kb ib : U64) (nc : Nat) (now mt sl : U64) : Fl4SpecA64.KHeap := fun p =>
  if (fl4Ptr p).val = S2n then some (.archObj (.ext (.stage2Root w1vEsA)))
  else if (fl4Ptr p).val = HWn then some (.archObj (.ext (.highVSpace fun _ => .invalidPTE)))
  else if (fl4Ptr p).val = T2n then some (.archObj (.pageTable w1vPtA))
  else if (fl4Ptr p).val = UPn then some (.archObj (.pageTable w1vPtA))
  else if (fl4Ptr p).val = PLn then some (.archObj (.asidPool w1vPoolA))
  else w1KA kb ib nc now mt sl p

/-- **`w1v`'s abstract state** (heap only; the CSpace / CDT part is step 3's). -/
def w1vSA (kb ib : U64) (nc : Nat) (now mt sl : U64) : Fl4SpecA64.State Unit :=
  { w1SA kb ib nc now mt sl with kheap := w1vKA kb ib nc now mt sl }

def w1vX : Set U64 := {bwv S2n}
def w1vY : Set U64 := {bwv HWn}
def w1vT2 : Set U64 := {bwv T2n}
def w1vSh2 : U64 → Nat := fun _ => 21

section heap
variable {kb ib now mt sl : U64} {nc : Nat}

theorem w1vK_s2 : w1vKA kb ib nc now mt sl (specPtr (bwv S2n)) = some (.archObj (.ext (.stage2Root w1vEsA))) := by
  unfold w1vKA; rw [fl4Ptr_specPtr, vS2, if_pos rfl]

theorem w1vK_hw : w1vKA kb ib nc now mt sl (specPtr (bwv HWn)) =
    some (.archObj (.ext (.highVSpace fun _ => .invalidPTE))) := by
  unfold w1vKA; rw [fl4Ptr_specPtr, vHW, if_neg (by norm_num), if_pos rfl]

theorem w1vK_t2 : w1vKA kb ib nc now mt sl (specPtr (bwv T2n)) = some (.archObj (.pageTable w1vPtA)) := by
  unfold w1vKA; rw [fl4Ptr_specPtr, vT2, if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]

theorem w1vK_up : w1vKA kb ib nc now mt sl (specPtr (bwv UPn)) = some (.archObj (.pageTable w1vPtA)) := by
  unfold w1vKA; rw [fl4Ptr_specPtr, vUP, if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]

theorem w1vK_pl : w1vKA kb ib nc now mt sl (specPtr (bwv PLb)) = some (.archObj (.asidPool w1vPoolA)) := by
  unfold w1vKA
  rw [fl4Ptr_specPtr, vPL, if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num),
    if_pos rfl]

theorem w1vK_tb {p : U64} (hp : p ∈ w1Tb) :
    w1vKA kb ib nc now mt sl (specPtr p) = some (.archObj (.pageTable (ptOfA p))) := by
  have h := w1Tb_val hp
  unfold w1vKA
  rw [fl4Ptr_specPtr, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact w1KA_pt hp

end heap

/-! ## The relations -/

section rel
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "M1" => w1M kb ib nc r now mt sl uw
local notation "MV" => w1vM (w1M kb ib nc r now mt sl uw)
local notation "SV" => w1vSA kb ib nc now mt sl

theorem w1v_asidW (P : BootLay1 kb ib nc) {hi : U64} (hh : hi.val < 128) :
    MV (atAF kb hi) = if hi.val = 0 then bwv PLb else 0#u64 := by
  have hk := P.w0.kbw
  have hR := P.kbR
  have hv := atAF_valA (kb := kb) hk hh
  rw [w1vM_keep (by omega) (by omega) (Or.inl (by omega))]
  exact w1_asidW P hh

/-- The pool's words: entries 2 and 3 are new, the others `w1`'s. -/
theorem w1v_poolW (P : BootLay1 kb ib nc) {lo : U64} (hl : lo.val < 512) :
    MV (peAF (bwv PLb) lo) = if lo.val = 2 then bwv (S2n + 1) else if lo.val = 3 then bwv (HWn + 2)
      else if lo.val = 1 then bwv VSb else 0#u64 := by
  have hv := peAF_valA (p := bwv PLb) (by rw [vPL]; norm_num) hl
  rw [vPL] at hv
  by_cases h2 : lo.val = 2
  · rw [if_pos h2]; unfold w1vM; rw [if_pos (by omega)]
  by_cases h3 : lo.val = 3
  · rw [if_neg h2, if_pos h3]; unfold w1vM; rw [if_neg (by omega), if_pos (by omega)]
  rw [if_neg h2, if_neg h3, w1vM_keep (by omega) (by omega) (Or.inl (by omega))]
  exact w1_poolW P hl

theorem w1v_tbW (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ w1Tb) {i : U64} (hi : i.val < 512) :
    MV (peAF p i) = ptWA p.val (8 * i.val) := by
  have hb := w1Tb_val hp
  have hv := peAF_valA (p := p) (by omega) hi
  rw [w1vM_keep (by omega) (by omega) (Or.inl (by omega))]
  exact w1_ptMem P hp hi

theorem untag_s2 : untagA (bwv (S2n + 1)) = bwv S2n := by unfold untagA; rfl
theorem untag_hw : untagA (bwv (HWn + 2)) = bwv HWn := by unfold untagA; rfl
theorem tag_s2 : tagA (bwv (S2n + 1)) = 1 := by unfold tagA; rw [bwv_val (by norm_num)]
theorem tag_hw : tagA (bwv (HWn + 2)) = 2 := by unfold tagA; rw [bwv_val (by norm_num)]

theorem ofNat9_eqk {lo : U64} (hl : lo.val < 512) (k : Nat) (hk : k < 512) :
    BitVec.ofNat 9 lo.val = BitVec.ofNat 9 k ↔ lo.val = k := by
  constructor
  · intro e
    have h := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  · intro h; rw [h]

theorem w1v_peAF_s2 {i : U64} (hi : i.val < 512) : (peAF (bwv S2n) i).val = S2n + 8 * i.val := by
  rw [peAF_valA (by rw [vS2]; norm_num) hi, vS2]

/-- The window's level-1 page and the Stage-2 table are all zero. -/
theorem w1v_zeroPg {mem : U64 → U64} {t : Nat} (ht : t = H1n ∨ t = T2n ∨ t = UPn) {i : U64} (hi : i.val < 512) :
    w1vM mem (peAF (bwv t) i) = 0#u64 := by
  have hv : (peAF (bwv t) i).val = t + 8 * i.val := by
    have e : (bwv t).val = t := bwv_val (by rcases ht with rfl | rfl | rfl <;> norm_num)
    rw [peAF_valA (by rw [e]; rcases ht with rfl | rfl | rfl <;> norm_num) hi, e]
  exact w1vM_zero (by omega) (by omega) (by omega) (by omega)

/-- **`VsRelA` at `w1v`**, with the high window in `Y` and the Stage-2 root in `X`. -/
theorem w1v_vsRelA (P : BootLay1 kb ib nc) :
    VsRelA w1Pp w1Tb w1Lv w1vX w1vY MV kb SV := by
  have R := w1_vsRelA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have eM : ∀ hi : U64, hi.val < 128 → MV (atAF kb hi) = M1 (atAF kb hi) := fun hi hh => by
    rw [w1v_asidW P hh, w1_asidW P hh]
  have pl : ∀ p ∈ w1Pp, p = bwv PLb := fun p hp => UScalar.eq_of_val_eq (by rw [vPL]; exact hp)
  refine ⟨fun hi hh => ?_, fun hi hh h => ?_, fun p hp => ?_, fun p hp _ lo hl => ?_, fun _ => ?_,
    fun p hp => ?_, fun y hy => ?_, R.lv, R.al, R.pal, fun y hy => ?_, fun y hy => ?_⟩
  · rw [eM hi hh]; exact R.table hi hh
  · rw [eM hi hh] at h ⊢; exact R.tmem hi hh h
  · obtain rfl := pl p hp
    refine ⟨w1vPoolA, w1vK_pl, fun _ lo hl => ?_⟩
    rw [w1v_poolW P hl]
    unfold w1vPoolA
    have n2 : BitVec.ofNat 9 lo.val = 2 ↔ lo.val = 2 := ofNat9_eqk hl 2 (by omega)
    have n3 : BitVec.ofNat 9 lo.val = 3 ↔ lo.val = 3 := ofNat9_eqk hl 3 (by omega)
    by_cases h2 : lo.val = 2
    · rw [if_pos (n2.2 h2), if_pos h2]
      unfold poolEntA
      rw [if_neg (fun e => by have := congrArg UScalar.val e; rw [bwv_val (by norm_num)] at this; simp at this),
        untag_s2]
    by_cases h3 : lo.val = 3
    · rw [if_neg (_root_.mt n2.1 h2), if_pos (n3.2 h3), if_neg h2, if_pos h3]
      unfold poolEntA
      rw [if_neg (fun e => by have := congrArg UScalar.val e; rw [bwv_val (by norm_num)] at this; simp at this),
        untag_hw]
    rw [if_neg (_root_.mt n2.1 h2), if_neg (_root_.mt n3.1 h3), if_neg h2, if_neg h3]
    unfold w1PoolA
    by_cases h : lo.val = 1
    · rw [if_pos ((ofNat9_eq1 hl).2 h), if_pos h]
      unfold poolEntA; rw [if_neg (fun e => by have := congrArg UScalar.val e; rw [vVS] at this; simp at this)]
      rfl
    · rw [if_neg (fun e => h ((ofNat9_eq1 hl).1 e)), if_neg h, poolEntA_zero]
  · obtain rfl := pl p hp
    rw [w1v_poolW P hl]
    by_cases h2 : lo.val = 2
    · rw [if_pos h2]
      exact Or.inr (Or.inr (Or.inl ⟨tag_s2, by rw [untag_s2]; exact rfl⟩))
    by_cases h3 : lo.val = 3
    · rw [if_neg h2, if_pos h3]
      exact Or.inr (Or.inr (Or.inr ⟨tag_hw, by rw [untag_hw]; exact rfl⟩))
    rw [if_neg h2, if_neg h3]
    by_cases h : lo.val = 1
    · rw [if_pos h]
      have u : untagA (bwv VSb) = bwv VSb := by unfold untagA; rfl
      refine Or.inr (Or.inl ⟨by simp [tagA, vVS], ?_, ?_⟩) <;> rw [u]
      · exact Or.inl vVS
      · exact lv_vs
    · rw [if_neg h]; exact Or.inl rfl
  · rw [w1v_asidW P (hi := 0#u64) (by decide), if_pos (show (0#u64 : U64).val = 0 from rfl),
      w1v_poolW P (lo := 0#u64) (by decide), if_neg (show ¬ (0#u64 : U64).val = 2 by decide),
      if_neg (show ¬ (0#u64 : U64).val = 3 by decide), if_neg (show ¬ (0#u64 : U64).val = 1 by decide)]
  · refine ⟨ptOfA p, w1vK_tb hp, ptOfA_type hp, fun _ i hi => ?_⟩
    rw [w1v_tbW P hp hi, ptOfA_apply p hi]
    exact pteOfA_rel (ptWA_ok hp _)
  · obtain rfl : y = bwv HWn := hy
    refine ⟨_, w1vK_hw, fun _ i hi => ?_⟩
    show dBitA (MV (peAF (wa (bwv HWn) 4096#u64) i)) 0 = false
    rw [waHW, w1v_zeroPg (Or.inl rfl) hi]
    exact dBitA_zero 0
  · obtain rfl : y = bwv HWn := hy
    rw [vHW]; norm_num
  · obtain rfl : y = bwv HWn := hy
    rw [waHW]
    intro h
    have := w1Tb_val h
    rw [vH1] at this
    omega

/-! ## Reachability: the guarded clauses are not vacuous -/

/-- The Stage-2 root is installed at ASID 2. -/
theorem w1v_activeS2 : ActiveS2RootA w1Pp w1vX SV (bwv S2n) := by
  refine ⟨rfl, 2, bwv PLb, w1vPoolA, by decide, vPL, ?_, w1vK_pl, ?_⟩
  · show w1AsidA (Fl4SpecA64.asidHighBitsOf 2) = _
    unfold w1AsidA; rw [if_pos (by decide)]
  · show w1vPoolA (Fl4SpecA64.asidLowBitsOf 2) = _
    unfold w1vPoolA; rw [if_pos (by decide)]

/-- The window is installed at ASID 3. -/
theorem w1v_activeHigh (P : BootLay1 kb ib nc) : ActiveHighRootA MV kb w1Pp (bwv HWn) := by
  refine ⟨3#u64, bwv (HWn + 2), ⟨0#u64, 3#u64, by decide, by decide, by decide, bwv PLb, vPL,
    fun e => by have := congrArg UScalar.val e; rw [vPL] at this; simp at this, ?_, ?_, ?_⟩, tag_hw, untag_hw⟩
  · rw [w1v_asidW P (by decide), if_pos (show (0#u64 : U64).val = 0 from rfl)]
  · rw [w1v_poolW P (by decide), if_neg (show ¬ (3#u64 : U64).val = 2 by decide),
      if_pos (show (3#u64 : U64).val = 3 from rfl)]
  · exact fun e => by have := congrArg UScalar.val e; rw [bwv_val (by norm_num)] at this; simp at this

/-- The Stage-2 table is reachable from the active root through its entry 0. -/
theorem w1v_reachT2 : S2ReachA w1Pp w1vX w1vT2 w1vSh2 MV SV (bwv T2n) := by
  have e : MV (peAF (bwv S2n) 0#u64) = bwv (tabE T2n) :=
    w1vM_s2e (by rw [w1v_peAF_s2 (by decide)]; rfl)
  have d := tabDesc_of (t := T2n) (Or.inl rfl)
  have h := S2ReachA.stepRoot (T2 := w1vT2) (Sh2 := w1vSh2) (mem := MV) (i := 0#u64)
    (w1v_activeS2 (kb := kb) (ib := ib) (now := now) (mt := mt) (sl := sl) (nc := nc))
    (Nat.zero_le _ |>.trans_lt (Nat.succ_pos _)) (by rw [e]; exact d.and3) (by rw [e, d.tab]; exact rfl)
  rwa [e, d.tab] at h

/-- **`ExtVsRelA` at `w1v`** for one Stage-2 root, one table below it and one high window. -/
theorem w1v_extVsRelA (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :
    ExtVsRelA w1Pp w1Tb w1vX w1vY w1vT2 w1vSh2 MV SV := by
  have g : Fl4SpecA64.s2Geom.topShift = 30 := by unfold Fl4SpecA64.s2Geom; rw [hI]; rfl
  have hs2 : ∀ r ∈ w1vX, r = bwv S2n := fun r h => h
  have hhw : ∀ y ∈ w1vY, y = bwv HWn := fun y h => h
  have ht2 : ∀ t ∈ w1vT2, t = bwv T2n := fun t h => h
  have wlw : MV (peAF (bwv HWn) 511#u64) = bwv (tabE H1n) := by
    refine w1vM_wl ?_
    rw [peAF_valA (by rw [vHW]; norm_num) (by decide), vHW]; rfl
  have d1 := tabDesc_of (t := H1n) (Or.inr rfl)
  have notVs : ∀ q : U64, S2n ≤ q.val → q.val ≠ H1n → q ∉ VsPtA w1Pp w1Tb w1vY := by
    rintro q h1 h2 (h | h | ⟨y, hy, rfl⟩)
    · have : q.val = PLb := h; omega
    · have := w1Tb_val h; omega
    · obtain rfl := hhw y hy; rw [waHW, vH1] at h2; exact h2 rfl
  have pg : ∀ q ∈ S2PgE w1vX w1vT2, q.val = S2n ∨ q.val = S2n + 4096 ∨ q.val = T2n := by
    rintro q (h | ⟨r, hr, h | h⟩)
    · obtain rfl := ht2 q h; exact Or.inr (Or.inr vT2)
    · obtain rfl := hs2 r hr; rw [h]; exact Or.inl vS2
    · obtain rfl := hs2 r hr
      rw [h, waWin_valA (by rw [vS2]; norm_num), vS2]; exact Or.inr (Or.inl rfl)
  refine ⟨fun r hr => ?_, fun t ht => ?_, fun t _ => by unfold w1vSh2; omega, fun y hy => ?_, fun y hy i hi => ?_,
    fun r hr => ?_, fun t ht => ?_, fun q hq => ?_, fun t ht r hr => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · obtain rfl := hs2 r hr
    refine ⟨w1vEsA, w1vK_s2, fun _ i hi _ => ?_⟩
    unfold w1vEsA
    by_cases h0 : i.val = 0
    · rw [if_pos h0]
      have e : MV (peAF (bwv S2n) i) = bwv (tabE T2n) :=
        w1vM_s2e (by rw [w1v_peAF_s2 (by omega), h0])
      have d := tabDesc_of (t := T2n) (Or.inl rfl)
      rw [e, g]
      exact ⟨⟨by decide, d.b0, d.b1, d.lt, rfl, by rw [d.tab]; exact ⟨rfl, rfl⟩⟩, trivial⟩
    · rw [if_neg h0]
      have e : MV (peAF (bwv S2n) i) = 0#u64 := by
        have hv : (peAF (bwv S2n) i).val = S2n + 8 * i.val := by
          rw [peAF_val1kE (by rw [vS2]; norm_num) hi, vS2]
        exact w1vM_zero (by omega) (by omega) (by omega) (by omega)
      rw [e]; exact ⟨descRelE_zero _ _, trivial⟩
  · obtain rfl := ht2 t ht
    refine ⟨w1vPtA, w1vK_t2, rfl, fun _ i hi => ?_⟩
    rw [w1v_zeroPg (Or.inr (Or.inl rfl)) hi]
    exact ⟨descRelE_zero _ _, trivial⟩
  · obtain rfl := hhw y hy
    rw [wlw, waHW]; exact ⟨d1.b0, d1.b1, d1.tab⟩
  · obtain rfl := hhw y hy
    have hv : (peAF (bwv HWn) i).val = HWn + 8 * i.val := by
      rw [peAF_valA (by rw [vHW]; norm_num) (by omega), vHW]
    exact w1vM_zero (by omega) (by omega) (by omega) (by omega)
  · obtain rfl := hs2 r hr; rw [vS2]; norm_num
  · obtain rfl := ht2 t ht; rw [vT2]; norm_num
  · have h := pg q hq
    refine ⟨notVs q (by omega) (by omega), fun hy => ?_⟩
    obtain rfl := hhw q hy
    rw [vHW] at h; omega
  · obtain rfl := ht2 t ht
    obtain rfl := hs2 r hr
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := congrArg UScalar.val e; rw [vT2, vS2] at this; omega
    · have := congrArg UScalar.val e
      rw [vT2, waWin_valA (by rw [vS2]; norm_num), vS2] at this; omega
  · obtain rfl := hhw y hy
    exact notVs _ (by rw [vHW]; omega) (by rw [vHW]; omega)
  · obtain rfl := hhw y hy
    rw [waHW]
    intro h
    have : (bwv H1n).val = PLb := h
    rw [vH1] at this; omega

end rel

end

end Fl4ProofsA64.P3.Wit
