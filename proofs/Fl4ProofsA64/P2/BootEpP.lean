/-
P2 (aarch64, A64-Boot gen 5): **P2-A64X's epoch contract at `KLayoutP`, `EpochAP`, at the boot witnesses `w0` and
`w1`** (Architect ruling for gen 5, item 3). `EpochAP st K e` (`P2/E2EPTopA.lean`) is `EpochA K.toKLayoutV e` with
four rule-9 conjuncts: `RegionOKP K`, `UserOKP K`, `KsNoEA (· ∈ K.ptes) K`, `TabNoEA (· ∈ K.ptes) K.ksb e`.

* **`w0`** (`boot_epochAP`): the layout `bootKP` = `bootK` with `ptes = ∅` (X's `KLayoutV.noPte`: `w0` has no page table); each
  rule-9 conjunct by X's `*_empty` lemmas, `EpochA` by `boot_epochA`.
* **`w1`** (`w1_epochAP`): the layout `w1KP` = `w1K` with **`ptes = w1Pte`**, the 512 words of the level-3 table
  `l3` (the one table at level 3 that the root pool's `ROOT_S1` VSpace reaches: `pml4[0] → l1`, `l1[0] → l2`,
  `l2[2] → l3`; `KLayoutP`'s docstring: the 8-byte level-3 entries of the reachable user tables). Not vacuous:
  * `RegionOKP`: every `l3` word is region `.none` (`w1_pte_none`: off the nodes, the slots, the TCBs and the
    notification / endpoint / reply / SC objects; the table is a 4 KiB `other` page), in no VCPU (`Vc = ∅`);
  * `UserOKP`: aligned, off the user frames `w1Ub`;
  * `KsNoEA`: off the globals `[kb, kb + 223488)`;
  * `TabNoEA`: no ASID-table word is an `l3` word, and the one nonzero table entry (0, the root pool) names a pool
    whose 512 words are off `l3`.
* `boot_epochAP_ex` / `w1_epochAP_ex`: at the concrete layout (`kb = 2^30`, `ib = 2^31`, 128 cores).

(A64-Boot gen 6, P2-A64X gen 24's 7-conjunct `EpochAP`) The two last conjuncts from `BootVsL`: **`K.ptes = ptesR K e`**
(`w0`: `ptesR = ∅`, `boot_ptesR`; `w1`: `ptesR` = the `l3` entries = `w1Pte`, `w1_ptesR`, by a run of the walk) and
**`VsLayA`** with `0 ∉ Tb` at the witness state itself (`boot_vsLay`: no pool, no table; `w1_vsLay`: the root pool,
the four tables). Only the proofs of `boot_epochAP` / `w1_epochAP` changed (their statements are unchanged).

Named premises: none. Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P2.BootEpB
import Fl4ProofsA64.P2.E2EPTopA
import Fl4ProofsA64.P2.BootVsL
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.BootEpP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.BootEp (bootK boot_epochA boot_rok)
open Fl4ProofsA64.P2.BootEpB (w1K w1Pp w1_epochA w1_rok bootLay1_ex)
open Fl4ProofsA64.P2.E2EVA (EpochAP)
open Fl4ProofsA64.P2.AvoidWA (KsNoEA TabNoEA ksNoEA_empty)
open Fl4ProofsA64.P2.OwnMap (region InW InNode)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV InVcpu)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP UserOKP regionOKP_empty userOKP_empty)
open Fl4ProofsA64.P2.BootVsL (boot_vsLay boot_ptesR w1_vsLay w1_ptesR)

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-! ## `w0`: no PTE words -/

section w0
variable {kb ib r now mt : U64} {nc : Nat}

/-- The `w0` layout at `KLayoutP`: no PTE words. -/
abbrev bootKP (kb ib : U64) (nc : Nat) (r now mt : U64) : KLayoutP :=
  { toKLayoutV := bootK kb ib nc r now mt, ptes := ∅ }

/-- **`EpochAP` at `w0`.** -/
theorem boot_epochAP (P : BootLay kb ib nc) : EpochAP bst (bootKP kb ib nc r now mt) (bootS kb ib nc r now mt).m :=
  ⟨boot_epochA P, regionOKP_empty rfl (boot_rok P).1, userOKP_empty rfl (boot_rok P).2, ksNoEA_empty rfl,
    fun _ _ => ⟨fun h => Set.notMem_empty _ h, fun _ _ _ h => Set.notMem_empty _ h⟩, (boot_ptesR P ∅).symm,
    bootS kb ib nc r now mt, ∅, ∅, fun _ => 0, boot_vsLay P ∅, fun h => h, fun _ _ _ => rfl⟩

end w0

/-! ## `w1`: the level-3 table's entries -/

/-- **`w1`'s leaf PTE words**: the 512 entries of the level-3 table `l3`. -/
def w1Pte : Set U64 := {b | Aligned b ∧ L3b ≤ b.val ∧ b.val < L3b + 4096}

/-- The `w1` layout at `KLayoutP`: `w1K` with the `l3` entries. -/
abbrev w1KP (kb ib : U64) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) : KLayoutP :=
  { toKLayoutV := w1K kb ib nc r now mt sl uw, ptes := w1Pte }

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

/-- No object of `w1`'s heap overlaps the `l3` page except a 4 KiB `other` object (the page itself). -/
theorem w1_l3obj {q : U64} {k : HKind} (h : w1H kb ib nc q = some k) {b : U64} (h1 : L3b ≤ b.val)
    (h2 : b.val < L3b + 4096) (g1 : q.val ≤ b.val) (g2 : b.val < q.val + 2 ^ k.bits) : k = .other 12 := by
  rcases w1H_pos P h with ⟨-, e⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, j1, j2, j3, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exfalso; omega
  · exfalso; simp only [HKind.bits, bw_two18] at g2; omega
  · exfalso; simp only [HKind.bits, bw_two12] at g2; omega
  · rfl
  · exfalso; omega
  · rfl

/-- **Every `l3` word is region `.none`** of `w1K`. -/
theorem w1_pte_none {b : U64} (hb : b ∈ w1Pte) : region (w1K kb ib nc r now mt sl uw).toKLayout b = .none := by
  obtain ⟨-, h1, h2⟩ := hb
  have := P.kbR; have := P.ibR; have := P.w0.nc128; have hA := P.w0.apart; have := P.w0.kbw
  have hN : ¬ ∃ c, InNode (w1K kb ib nc r now mt sl uw).toKLayout c b := by
    rintro ⟨c, hc, g1, g2⟩
    have hc' : c.val < nc := hc
    have g1' : kb.val + 223488 + c.val * 4288 ≤ b.val := g1
    have g2' : b.val < kb.val + 223488 + c.val * 4288 + 4288 := g2
    omega
  have hS : ¬ ∃ p ∈ (w1K kb ib nc r now mt sl uw).toKLayout.slots, InW p 32 b := by
    rintro ⟨p, hp, g1, g2⟩
    rcases w1OS_val P hp with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ |
      ⟨j, hj, -, ex⟩ <;> omega
  have hT : ¬ ∃ t, (w1K kb ib nc r now mt sl uw).toKLayout.heap t = some .tcb ∧ InW t (2 ^ 12) b := by
    rintro ⟨p, hp, g1, g2⟩
    cases w1_l3obj P hp h1 h2 g1 (by simp only [HKind.bits]; exact g2)
  have hNt : ¬ ∃ p, (w1K kb ib nc r now mt sl uw).toKLayout.heap p = some .ntfn ∧ InW p (2 ^ 6) b := by
    rintro ⟨p, hp, g1, g2⟩
    cases w1_l3obj P hp h1 h2 g1 (by simp only [HKind.bits]; exact g2)
  have hO : ¬ ∃ p, ((w1K kb ib nc r now mt sl uw).toKLayout.heap p = some .ep ∧ InW p (2 ^ 4) b) ∨
      ((w1K kb ib nc r now mt sl uw).toKLayout.heap p = some .reply ∧ InW p (2 ^ 5) b) := by
    rintro ⟨p, ⟨hp, g1, g2⟩ | ⟨hp, g1, g2⟩⟩
    · cases w1_l3obj P hp h1 h2 g1 (by simp only [HKind.bits]; exact g2)
    · cases w1_l3obj P hp h1 h2 g1 (by simp only [HKind.bits]; exact g2)
  have hSc : ¬ ∃ p z, (w1K kb ib nc r now mt sl uw).toKLayout.heap p = some (.sc z) ∧ InW p (2 ^ z) b := by
    rintro ⟨p, z, hp, g1, g2⟩
    cases w1_l3obj P hp h1 h2 g1 (by simp only [HKind.bits]; exact g2)
  unfold region
  simp only [hN, hS, hT, hNt, hO, hSc, ↓reduceDIte]

/-- The ASID table's word `hi`, by value. -/
theorem atAF_v {hi : U64} (hh : hi.val < 128) : (atAF kb hi).val = kb.val + 772352 + 8 * hi.val := by
  have hk := P.w0.kbw
  have hkb := kb.hBounds
  have hib := hi.hBounds
  unfold atAF
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits,
    UScalar.size] at hkb hib ⊢
  omega

/-- The ASID table at `w1`: entry 0 the root pool, the others zero. -/
theorem w1_atM {hi : U64} (hh : hi.val < 128) :
    (w1S kb ib nc r now mt sl uw).m (atAF kb hi) = if hi.val = 0 then bwv PLb else 0#u64 := by
  have hk := P.w0.kbw
  have hv := atAF_v P hh
  have := P.w0.kb64
  refine (w1S_m_val hv (by omega)).trans ?_
  by_cases e : hi.val = 0
  · rw [if_pos e, w1M_ks P (o := 772352) (by omega) (by omega)]
    unfold ksW1; rw [if_neg (by omega), if_pos rfl]
  · have := P.w0.nc128
    rw [if_neg e, w1M_ksOld P (o := 772352 + 8 * hi.val) (by omega) (by omega) (by omega) (by omega) (by omega),
      bootM_ks hk (o := 772352 + 8 * hi.val) (by omega) (by omega)]
    unfold ksW
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **`EpochAP` at `w1`** (module docstring). -/
theorem w1_epochAP : EpochAP bst (w1KP kb ib nc r now mt sl uw) (w1S kb ib nc r now mt sl uw).m := by
  have := P.kbR; have hk := P.w0.kbw
  refine ⟨w1_epochA P, ⟨(w1_rok P).1, fun e he => w1_pte_none P he, fun e _ h => by obtain ⟨v, hv, -⟩ := h; exact Set.notMem_empty v hv⟩,
    ⟨(w1_rok P).2, fun e he => ⟨he.1, fun hu => ?_⟩⟩, fun o ho he => ?_, fun hi hh => ⟨fun he => ?_, ?_⟩,
    (w1_ptesR P w1Pte).symm, w1S kb ib nc r now mt sl uw, w1Pp kb ib nc r now mt sl uw, w1Tb, w1Lv, w1_vsLay P w1Pte,
    fun h => by rcases h with e | e | e | e <;> simp at e, fun _ _ _ => rfl⟩
  · obtain ⟨-, h1, h2⟩ := he
    obtain ⟨-, ⟨j, j1, j2, j3, g1, g2⟩ | ⟨g1, g2⟩⟩ := Fl4ProofsA64.P2.BootEpB.ub_pos (b := e) hu <;> omega
  · change wa kb o ∈ w1Pte at he
    obtain ⟨-, h1, h2⟩ := he
    have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    omega
  · change atAF kb hi ∈ w1Pte at he
    obtain ⟨-, h1, h2⟩ := he
    have := atAF_v P hh
    omega
  · intro lo hlo hne he
    change (w1S kb ib nc r now mt sl uw).m (atAF kb hi) ≠ 0#u64 at hne
    change peAF ((w1S kb ib nc r now mt sl uw).m (atAF kb hi)) lo ∈ w1Pte at he
    rw [w1_atM P hh] at hne he
    by_cases e : hi.val = 0
    · rw [if_pos e] at he
      obtain ⟨-, h1, h2⟩ := he
      have hl : (core.num.U64.wrapping_mul lo 8#u64).val = 8 * lo.val := by
        rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
      have hp : (peAF (bwv PLb) lo).val = PLb + 8 * lo.val := by
        unfold peAF
        rw [wadd_val (x := bwv PLb) (y := core.num.U64.wrapping_mul lo 8#u64) (by rw [hl, vPL]; omega), hl, vPL]
      omega
    · rw [if_neg e] at hne; exact hne rfl

end w1

/-! ## The concrete witnesses -/

/-- **`EpochAP` at the concrete `w0`.** -/
theorem boot_epochAP_ex :
    EpochAP bst (bootKP 1073741824#u64 2147483648#u64 128 4096#u64 0#u64 1048576#u64)
      (bootS 1073741824#u64 2147483648#u64 128 4096#u64 0#u64 1048576#u64).m :=
  boot_epochAP bootLay_ex

/-- **`EpochAP` at the concrete `w1`**, for any user-frame contents `uw` (its `ptes` nonempty: `l3`'s 512 words). -/
theorem w1_epochAP_ex (r now mt sl : U64) (uw : U64 → U64) :
    EpochAP bst (w1KP 1073741824#u64 2147483648#u64 128 r now mt sl uw)
      (w1S 1073741824#u64 2147483648#u64 128 r now mt sl uw).m ∧ bwv L3b ∈ w1Pte :=
  have hv : (bwv L3b).val = L3b := wv (by norm_num)
  ⟨w1_epochAP bootLay1_ex, show (bwv L3b).val % 8 = 0 by rw [hv] <;> norm_num, by rw [hv] <;> norm_num,
    by rw [hv] <;> norm_num⟩

end

end Fl4ProofsA64.P2.BootEpP
