/-
P1 (aarch64, A64-S1A gen 25): **the kernel TTBR1 tables at the boot witnesses** (Architect ruling on K0, F1 item 2;
S1aKTab). Over A64-Boot's `w0` / `w1` definitions only (BootWit, BootW1: not edited).

* **`Kt = ∅`** at the existing witnesses: **`w0_ktOutE`**, **`w1_ktOutE`** (`KtOut.empty`; `KtH H ∅ = H`, so the
  bundle at `w1` is unchanged), **`w1_ktE`** (with `KTab.empty` for an arch without kernel table entries).
* **`Kt ≠ ∅`, non-vacuous** (`w1` extended locally): one capless 4 KiB kernel table **`kt`** at `KT = IM + 4096` (the
  page after the image page, above every object, slot, untyped region and user frame of `w1`, all of whose words are
  `0` in `w1`'s memory: **`w1M_kt`**), named by the table descriptor `KTe = paddr(kt) | 3` that the arch
  **`w1Ar ar`** (`ar` with `kernel_ttbr1_entry a 0 256 = KTe`, every other entry `0`) returns as its TTBR1 L0[256]:
  **`w1Ar_ktab`** (`KTab (w1Ar ar) {kt} (fun _ => 1)`), **`w1Ar_l0`** (the entry is a non-zero table descriptor).
  * **`w1K_out`**: `KtOut` at `w1` for `{kt}` (no `w1` cap names `kt`: it lies off every object `w1`'s caps name);
  * **`w1K_bundle`**: `SysL`, `HeapKsOff`, `HeapOK`, the column `S1aPtCol` at `w1Pt ∪ {kt}` (`PtCap`, `PtHG`,
    `HiCap511`) and `VrOK` at `w1Pt ∪ {kt}` over `KtH (w1H …) {kt}`, with `kt` an `other 12` object; and, from
    `SymL` / `DelIn` at `w1` (not built on the base witness either: entry-layer work), `KtBundle` at the extension
    (**`w1K_bundleOf`**, S1aKTab's `KtBundle.addKt`);
  * **`w1K_vs`**: `VsTy` at `w1` over `insert kt w1Tb ⊆ w1Pt ∪ {kt}` with `kt` at level 1 (`VsTy.addZ`) — the kernel
    table is a `Tb` table inside `Pt ∪ Kt`, with `PtHG` and `VrOK` holding: B2's obstacle is gone;
  * **`w1K_assign2`**: `VsTy.assign2` at that witness with `KTab (w1Ar ar)`: the tag-2 pool write of a `HighVSpace`
    root whose entries are the kernel L0 copies (L0[256] → `kt`) keeps `VsTy` over `insert R (insert kt w1Tb)`.

Named premises: none new (S1aKTab's [P] `KTab` is instantiated here, at `w1Ar ar`). Case facts: none new.
-/
import Fl4ProofsA64.P1.S1aKTab
import Fl4ProofsA64.P1.S1aKtUt
import Fl4ProofsA64.P1.S1aBootW1
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
/-- Project the Untyped clause of the existing boot kernel-table placement witness. -/
theorem KtOut.s1aKtUt {S : Type _} {st : machine.Store S} [LawfulStore st]
    {H : Heap} {Cs OS Vc Ub Kt : Set U64} {s : S} (h : KtOut st H Cs OS Vc Ub Kt s) :
    S1aKtUt st OS Kt s := h.ut

namespace BootWit

/-- The kernel table `kt = IM + 4096`. -/
scoped notation "KTb" => (18446607734267711488 : Nat)
/-- Its TTBR1 L0 table descriptor `paddr(kt) | 3` (`paddr kt = 2^42 + 4096`). -/
scoped notation "KTe" => (4398046515203 : Nat)

noncomputable section

theorem vKT : (bwv KTb).val = KTb := wv (by norm_num)

theorem kte3 : (bwv KTe &&& 3#u64) = 3#u64 := rfl

theorem kteT : wa (bwv KTe &&& vspace.ADDR_MASK) layout.PPTR_BASE = bwv KTb := by
  unfold vspace.ADDR_MASK layout.PPTR_BASE; rfl

/-! ## The arch with one kernel table -/

/-- **`ar` with one non-zero kernel TTBR1 L0 entry**: `L0[256]` the table descriptor of `kt`. -/
def w1Ar {A : Type _} (ar : machine.Arch A) : machine.Arch A :=
  { ar with kernel_ttbr1_entry := fun _ l i => if l = 0#u64 ∧ i = 256#u64 then ok (bwv KTe) else ok 0#u64 }

theorem w1Ar_l0 {A : Type _} (ar : machine.Arch A) (a : A) :
    (w1Ar ar).kernel_ttbr1_entry a 0#u64 256#u64 = ok (bwv KTe) ∧ bwv KTe ≠ 0#u64 :=
  ⟨by
    show (if (0#u64 : U64) = 0#u64 ∧ (256#u64 : U64) = 256#u64 then ok (bwv KTe) else ok 0#u64) = ok (bwv KTe)
    rw [if_pos ⟨rfl, rfl⟩],
    fun h => and3z (h ▸ kte3)⟩

/-- **`KTab` at `w1Ar ar` with the one kernel table `kt` at level 1.** -/
theorem w1Ar_ktab {A : Type _} (ar : machine.Arch A) : KTab (w1Ar ar) {bwv KTb} (fun _ => 1) := by
  refine ⟨fun a i e hi he h3 => ?_⟩
  change (if (0#u64 : U64) = 0#u64 ∧ i = 256#u64 then ok (bwv KTe) else ok 0#u64) = ok e at he
  by_cases hc : (0#u64 : U64) = 0#u64 ∧ i = 256#u64
  · rw [if_pos hc] at he
    rw [← okinj he, kteT]
    exact ⟨rfl, rfl⟩
  · rw [if_neg hc] at he
    rw [← okinj he] at h3
    exact absurd h3 and3z

/-! ## `Kt = ∅` at the existing witnesses -/

section empty
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

theorem w0_ktOutE : KtOut bst (bootH kb ib nc) (bootCs nc) (bootOS kb ib nc) ∅ ∅ ∅ (bootS kb ib nc r now mt) :=
  KtOut.empty

theorem w1_ktOutE : KtOut bst (w1H kb ib nc) (bootCs nc) (w1OS kb ib nc) ∅ w1Ub ∅ (w1S kb ib nc r now mt sl uw) :=
  KtOut.empty

/-- **`w1` at `Kt = ∅`**: `KTab` (an arch without kernel table entries), the placement, and the heap unchanged. -/
theorem w1_ktE {A : Type _} {ar : machine.Arch A} (KLv : U64 → Nat)
    (h : ∀ (a : A) (i e : U64), i.val < 511 → ar.kernel_ttbr1_entry a 0#u64 i = ok e → (e &&& 3#u64) ≠ 3#u64) :
    KTab ar ∅ KLv ∧ KtOut bst (w1H kb ib nc) (bootCs nc) (w1OS kb ib nc) ∅ w1Ub ∅ (w1S kb ib nc r now mt sl uw) ∧
      KtH (w1H kb ib nc) ∅ = w1H kb ib nc :=
  ⟨KTab.empty KLv h, KtOut.empty, KtH.empty⟩

end empty

/-! ## `Kt = {kt}` at `w1` -/

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "H1" => w1H kb ib nc
set_option hygiene false in
local notation "OS1" => w1OS kb ib nc
set_option hygiene false in
local notation "HK" => KtH (w1H kb ib nc) {bwv KTb}

omit P in
theorem ktv {q : U64} (hq : q ∈ ({bwv KTb} : Set U64)) : q.val = KTb := by
  rw [Set.mem_singleton_iff.1 hq]; exact vKT

omit P in
theorem p18 : (2 : Nat) ^ (HKind.other 18).bits = 262144 := by simp [HKind.bits]
omit P in
theorem pT : (2 : Nat) ^ (HKind.tcb).bits = 4096 := by simp [HKind.bits]
omit P in
theorem p7 : (2 : Nat) ^ (HKind.sc 7).bits = 128 := by simp [HKind.bits]

/-- **`kt`'s words are `0` in `w1`'s memory.** -/
theorem w1M_kt {o : U64} (ho : o.val < 4096) : bL.mem S1 (wa (bwv KTb) o) = 0#u64 := by
  have hv : (wa (bwv KTb) o).val = KTb + o.val := by rw [wadd_val (by rw [vKT]; omega), vKT]
  have := P.kbR; have := P.ibR; have := P.w0.nc0
  by_cases hal : Aligned (wa (bwv KTb) o)
  swap; exact BS.m_un _ hal
  show (w1S kb ib nc r now mt sl uw).m (wa (bwv KTb) o) = 0#u64
  rw [w1S_m hal]
  unfold w1M bootM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

/-- **The kernel table's placement at `w1`** (module docstring). -/
theorem w1K_out : KtOut bst H1 (bootCs nc) OS1 ∅ w1Ub {bwv KTb} S1 where
  al q hq := by have := ktv hq; omega
  fits q hq := by have := ktv hq; omega
  nz q hq e := by have := ktv hq; rw [e] at this; simp at this
  fresh q hq p k hp := by
    have vq := ktv hq
    right
    rcases w1H_pos P hp with ⟨-, h⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨j, -, hj, -, h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · omega
    · rw [p18]; omega
    · rw [pT]; omega
    · rw [two12]; omega
    · rw [p7]; omega
    · rw [two12]; omega
  disj q hq q' hq' hne := absurd ((Set.mem_singleton_iff.1 hq).trans (Set.mem_singleton_iff.1 hq').symm) hne
  nodes q hq c hc := by
    have vq := ktv hq
    have hc' : c.val < nc := hc
    have := P.kbR; have := P.w0.nc128
    right
    show kb.val + 223488 + c.val * 4288 + 4288 ≤ q.val
    omega
  ks q hq := by
    have vq := ktv hq
    have := P.kbR
    right
    show kb.val + 788736 ≤ q.val
    omega
  ut q hq u hu p b i d h := by
    have vq := ktv hq
    obtain ⟨-, rfl, rfl, -, -⟩ := w1_ut P hu h
    have h20 : (20#u64 : U64).val = 20 := by simp
    right
    rw [vUT, h20, show (2 : Nat) ^ 20 = 1048576 by norm_num]
    omega
  os q hq y hy := by
    have vq := ktv hq
    have := P.kbR; have := P.ibR
    right
    rcases w1OS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩ <;>
      omega
  vc q hq v hv := absurd hv (by simp)
  ub q hq b hb := by
    have vq := ktv hq
    left
    rcases hb.2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- **The bundle at `w1` with the kernel table** (module docstring). -/
theorem w1K_bundle :
    SysL bst HK (bootCs nc) OS1 ib.val (ib.val + nc * 8192) S1 ∧ HeapOK HK ∧ HeapKsOff HK kb ∧
      S1aPtCol bst HK OS1 (w1Pt ∪ {bwv KTb}) S1 ∧
      VrOK (HK).omega (HK).frame (HK).scs (HK).scBits OS1 ∅ w1Ub kb (w1Pt ∪ {bwv KTb}) ∧
      HK (bwv KTb) = some (.other 12) :=
  have X := w1K_out (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  ⟨SysL.addKt X (w1_sysL P), X.heapOK (w1H_ok P), X.ksOff (w1H_ksOff P), S1aPtCol.addKt X (w1_s1aPtCol P),
    X.vrOK (fun _ h => absurd h (by simp)) P.w0.kbw (w1_vrOK P),
    Heap.add_of_mem (H := H1) (N := (· ∈ ({bwv KTb} : Set U64))) (kd := .other 12) rfl⟩

/-- **The audit's bundle at the extended `w1`**, from `SymL` / `DelIn` at `w1` (module docstring). -/
theorem w1K_bundleOf {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : BS → Prop}
    (Y : SymL bst H1 (bootCs nc) S1) (I : DelIn bst ar H1 (bootCs nc) OS1 ∅ w1Ub w1Pt K Ty S1) :
    KtBundle bst ar HK (bootCs nc) OS1 ∅ w1Ub (w1Pt ∪ {bwv KTb}) K Ty ib.val (ib.val + nc * 8192) S1 :=
  KtBundle.addKt ⟨w1_sysL P, Y, I, w1H_ksOff P, w1_s1aPtCol P⟩ (w1K_out P)

/-- **`VsTy` at `w1` with the kernel table at level 1** (module docstring). -/
theorem w1K_vs :
    VsTy bst kb (PoolSet bst Set.univ S1) (insert (bwv KTb) w1Tb) (Function.update w1Lv (bwv KTb) 1) S1 ∧
      insert (bwv KTb) w1Tb ⊆ w1Pt ∪ {bwv KTb} := by
  have hz : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (bL.mem S1 (wa (bwv KTb) o) &&& 3#u64) ≠ 3#u64 :=
    fun o ho _ => by rw [w1M_kt P ho]; exact and3z
  have hn : bwv KTb ∉ w1Tb := fun h => by rcases h with e | e | e | e <;> rw [vKT] at e <;> norm_num at e
  refine ⟨VsTy.addZ (w1_column P Set.univ).1.2.2.2.2.1 hn 1 hz, ?_⟩
  rintro x (rfl | h)
  · exact Or.inr rfl
  · rcases h with e | e | e | e
    · exact Or.inl (Or.inl e)
    · exact Or.inl (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr e))))

/-- **`VsTy.assign2` at the extended `w1`** (module docstring): the tag-2 pool write of a `HighVSpace` root `R` whose
entries are `w1Ar ar`'s kernel level-0 copies keeps `VsTy`, the kernel table `kt` typed at level 1. -/
theorem w1K_assign2 {A : Type _} (ar : machine.Arch A) {R w v : U64}
    (hroot : ∀ o : U64, o.val < 4088 → o.val % 8 = 0 → (bL.mem S1 (wa R o) &&& 3#u64) = 3#u64 →
      ∃ (a : A) (i : U64), i.val < 511 ∧ (w1Ar ar).kernel_ttbr1_entry a 0#u64 i = ok (bL.mem S1 (wa R o)))
    (h511 : (bL.mem S1 (wa R 4088#u64) &&& 3#u64) = 3#u64 →
      wa (bL.mem S1 (wa R 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ insert (bwv KTb) w1Tb ∧
        Function.update w1Lv (bwv KTb) 1 (wa (bL.mem S1 (wa R 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE) = 1)
    (hR : R ∈ insert (bwv KTb) w1Tb → Function.update w1Lv (bwv KTb) 1 R = 0)
    (hv2 : (v &&& 3#u64) = 2#u64) (hvR : (v &&& ~~~3#u64) = R)
    (hwA : ¬ AsW kb w) (hwT : ¬ PtW (insert R (insert (bwv KTb) w1Tb)) w) (hal : Aligned w)
    (hall : ∀ b, VsR kb (insert R (insert (bwv KTb) w1Tb) ∪ PoolSet bst Set.univ S1) b → Aligned b) :
    VsTy bst kb (PoolSet bst Set.univ S1) (insert R (insert (bwv KTb) w1Tb))
      (Function.update (Function.update w1Lv (bwv KTb) 1) R 0) (bL.wr S1 w v) :=
  VsTy.assign2 (w1K_vs P).1 (w1Ar_ktab ar)
    (fun t ht => by obtain rfl := Set.mem_singleton_iff.1 ht; exact ⟨Set.mem_insert _ _, by simp⟩)
    hroot h511 hR hv2 hvR hwA hwT hal hall

end w1

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
