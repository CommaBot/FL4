/-
P2 (aarch64, A64-Boot gen 3): **the epoch contract at the post-`create_root_task` witness `w1`** (P1 `BootW1`,
`BootW1Bxi`, `BootW1Items`), at `KLayoutV` (Architect note 06:17Z: `EpochA` first; X gen 18's `KLayoutP` conjuncts
and S1A gen 7's `VcOK` / `VcTy` in a follow-up pass), with non-vacuous user and pool fields:

* the user words `U` (`EntryInvA.user`, `PlaceA.userKs` / `userNt` / `poolU`) are the RAM untyped's words `w1U`;
* the pools `Pp = PoolSet bst univ s` (the root pool, `PlaceA.pool` / `poolNS` / `poolU`, `UbA.pool`);
* the user frames `Ub = w1Ub` (the image, IPC-buffer, BootInfo and extra-BootInfo pages, `K.user`), the tables
  `Tb = w1Tb` (`VsTy`), no VCPU (`Vc = ∅`).

* **`w1_entryInvA`** (`EntryInvA`: `HeapOK`, `BXI`, `OSOK`, `UserOK` at `U`, `VsTy` at the root pool and tables, `ksw`),
  **`w1_placeA`** (`PlaceA` [J]), **`w1_ubA`** (`UbA` [J] at `Ub`: `VcTy` / `VcOK` at `Vc = ∅` and the user frames
  proved at this state — S1A gen 7 owes the general boot form);
* **`w1_epochA`**: **`EpochA bst K1 (w1S …).m`** at `K1 = layoutVA H kb nc OS Ub ∅ (w1S …).m`; **`w1_rok`**:
  `RegionOKV K1 ∧ UserOKV K1`;
* **`w1_ex`**: one concrete instance (`kb = 2^30`, `ib = 2^31`, 128 cores): `BXI`, `BootItemsU`, `EntryInvA ∧ PlaceA ∧
  UbA`, `EpochA`, the root TCB a TCB, the user frames, the pool and the user words nonempty.

Named premises: none. Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P1.BootW1Items
import Fl4ProofsA64.P2.BootEpA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.BootEpB
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.S1b (EntryInvA PlaceA UbA layoutVA)
open Fl4ProofsA64.P2.E2EVA (EpochA)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV RegionOKV UserOKV)

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "H1" => w1H kb ib nc
set_option hygiene false in
local notation "OS1" => w1OS ib nc

/-- The root pools: the ASID table's nonzero entries. -/
abbrev w1Pp (kb ib : U64) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) : Set U64 :=
  PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw)

/-- A user word's page. -/
theorem ub_pos {b : U64} (hb : b ∈ w1Ub) : Aligned b ∧ ((∃ j, 64 ≤ j ∧ j < 104 ∧ (j < 96 ∨ j = 98 ∨ j = 99) ∧ RRb + 4096 * j ≤ b.val ∧
    b.val < RRb + 4096 * j + 4096) ∨ (IMb ≤ b.val ∧ b.val < IMb + 4096)) := by
  obtain ⟨hal, h | h | h⟩ := hb
  · exact ⟨hal, Or.inl ⟨(b.val - RRb) / 4096, by omega, by omega, by omega, by omega, by omega⟩⟩
  · exact ⟨hal, Or.inl ⟨(b.val - RRb) / 4096, by omega, by omega, by omega, by omega, by omega⟩⟩
  · exact ⟨hal, Or.inr h⟩

section
variable (P : BootLay1 kb ib nc)
include P

/-- A root pool is the root pool. -/
theorem w1_pp {p : U64} (hp : p ∈ w1Pp kb ib nc r now mt sl uw) : p = bwv PLb := by
  obtain ⟨-, o, h1, h2, h8, rfl, hne⟩ := hp
  exact w1_tab P _ ⟨o, h1, h2, h8, rfl⟩ hne

/-- **`UserOK` at the RAM untyped's words.** -/
theorem w1_userOK : Fl4ProofsA64.P1.UserOK bst (H1).tcbs (bootCs nc) (H1).omega H1 w1U S1 := by
  have := P.kbR; have := P.ibR; have := P.w0.nc128
  rintro b ⟨hal, h1, h2⟩
  refine ⟨⟨hal, fun t ht => ?_, fun c hc => ?_⟩, fun hb => ?_, fun e he => ?_⟩
  · rcases w1T P ht with h | rfl
    · obtain ⟨c, hc, e⟩ := bootH_tcbs h; rw [bw_two12]; omega
    · rw [vRT, bw_two12]; omega
  · have hc' : c.val < nc := hc
    show b.val < kb.val + 223488 + c.val * 4288 ∨ kb.val + 223488 + c.val * 4288 + 4288 ≤ b.val
    omega
  · obtain ⟨-, h | h | h⟩ := omega1_pos P hb
    · obtain ⟨-, h⟩ := omega_pos P.w0 h
      have := P.w0.apart
      rcases h with ⟨g1, g2⟩ | ⟨c, hc, g1, g2⟩ <;> omega
    · omega
    · omega
  · rcases he with h | h
    · exact (noK1 P h (Or.inl rfl)).elim
    · exact (noK1 P h (Or.inr rfl)).elim

/-- **`EntryInvA` at `w1`.** -/
theorem w1_entryInvA :
    EntryInvA bst H1 (bootCs nc) OS1 w1U (H1).scs (w1Pp kb ib nc r now mt sl uw) w1Tb w1Lv S1 where
  heap := w1H_ok P
  bxi := w1_bxi P
  os := w1_osOK P
  user := w1_userOK P
  vs := (w1_column P ∅).1.2.2.2.2.1
  ksw := P.w0.kbw

/-- **`PlaceA` at `w1`.** -/
theorem w1_placeA : PlaceA bst H1 OS1 w1U (w1Pp kb ib nc r now mt sl uw) S1 where
  ks := (w1H_ksOff P).1
  ksIn := (w1H_ksOff P).2
  slotKs := w1_slotKs P
  slot := w1_slotPlaced P
  tslot := fun t ht i hi => w1_tcbSlots P t ht i hi
  userKs := fun b hb => by
    have := P.kbR; obtain ⟨-, h1, -⟩ := hb
    show b.val < kb.val ∨ kb.val + 788736 ≤ b.val
    right; omega
  userNt := fun b _ p hp => (noNt1 P hp).elim
  pool := fun p hp => (PoolSet.bootG (w1_bootTab P) Set.univ p hp).obj
  poolNS := fun p hp x hx hin => by
    obtain ⟨g1, g2⟩ := hin
    rcases (PoolSet.bootG (w1_bootTab P) Set.univ p hp).os x hx with g | g <;> omega
  poolU := fun p hp b hb hin => by
    obtain ⟨g1, g2⟩ := hin
    rw [w1_pp P hp] at g1 g2; rw [vPL] at g1 g2; obtain ⟨-, h1, -⟩ := hb; omega

/-- **`UbA` at `w1`** (no VCPU; the user frames). -/
theorem w1_ubA : UbA bst H1 (bootCs nc) OS1 ∅ (w1Pp kb ib nc r now mt sl uw) w1Ub S1 where
  vty := {
    obj := fun v hv => absurd hv (Set.notMem_empty v)
    bnd := fun t ht => Or.inl (m1_vc P ht)
    run := fun t ht => Or.inl (m1_run P ht)
    usr := fun b hb => by
      have := P.kbR; have := P.ibR; have := P.w0.nc128
      obtain ⟨hal, hp⟩ := ub_pos hb
      have hR : RRb ≤ b.val ∧ (b.val < RTb ∨ RTb + 4096 ≤ b.val) ∧ (b.val < SCb ∨ SCb + 128 ≤ b.val) := by
        rcases hp with ⟨j, j1, j2, j3, g1, g2⟩ | ⟨g1, g2⟩ <;> omega
      refine ⟨⟨hal, fun t ht => ?_, fun c hc => ?_⟩, fun e he => ?_, fun hf => ?_, fun o ho _ e => ?_,
        fun c hc hin => ?_⟩
      · rcases w1T P ht with h | rfl
        · obtain ⟨c, hc, e⟩ := bootH_tcbs h; rw [bw_two12]; omega
        · rw [vRT, bw_two12]; omega
      · have hc' : c.val < nc := hc
        show b.val < kb.val + 223488 + c.val * 4288 ∨ kb.val + 223488 + c.val * 4288 + 4288 ≤ b.val
        omega
      · rcases he with h | h
        · exact (noK1 P h (Or.inl rfl)).elim
        · exact (noK1 P h (Or.inr rfl)).elim
      · rcases frame1_pos P hf with h | ⟨g1, g2⟩
        · obtain ⟨c, hc, g1, g2⟩ := frame_pos P.w0 h; omega
        · omega
      · have hk := P.w0.kbw
        have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
        have e' : wa kb o = b := e
        have := congrArg UScalar.val e'
        rw [hv] at this; omega
      · obtain ⟨g1, g2⟩ := hin
        rcases w1Sc P hc with ⟨h, hz⟩ | ⟨rfl, hz⟩
        · obtain ⟨c', hc', e, -⟩ := memS P.w0 h
          rw [hz, bw_two8] at g2; omega
        · rw [hz, bw_two7, vSC] at g2; rw [vSC] at g1; omega
    buf := fun t ht h => absurd (m1_run P ht) h
    ks := fun b hb => by obtain ⟨v, hv, -⟩ := hb; exact absurd hv (Set.notMem_empty v) }
  vc := {
    os := fun b hb => by obtain ⟨v, hv, -⟩ := hb; exact absurd hv (Set.notMem_empty v)
    sc := fun b hb => by obtain ⟨v, hv, -⟩ := hb; exact absurd hv (Set.notMem_empty v)
    ubos := fun b hb hin => by
      obtain ⟨y, hy, g1, g2⟩ := hin
      have := P.ibR; have := P.w0.apart
      obtain ⟨-, hp⟩ := ub_pos hb
      rcases w1OS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ <;>
        rcases hp with ⟨j, j1, j2, j3, h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    ubv := fun b _ hv => by obtain ⟨v, hv, -⟩ := hv; exact absurd hv (Set.notMem_empty v)
    bcov := w1_sbW P
    fit := fun v hv => absurd hv (Set.notMem_empty v)
    disj := fun v hv => absurd hv (Set.notMem_empty v) }
  ub := fun b hb => by
    obtain ⟨hal, ⟨j, j1, j2, j3, g1, g2⟩ | ⟨g1, g2⟩⟩ := ub_pos hb
    · have hv : (bwv (RRb + 4096 * j)).val = RRb + 4096 * j := wv (by omega)
      exact ⟨hal, _, _, w1H_pg j1 j2 (by omega) hv, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)),
        by rw [hv]; exact g1, by simp only [HKind.bits, bw_two12]; rw [hv]; omega⟩
    · exact ⟨hal, _, _, w1H_im vIM, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)),
        by rw [vIM]; exact g1, by simp only [HKind.bits, bw_two12]; rw [vIM]; omega⟩
  nt := fun b _ p hp => (noNt1 P hp).elim
  pool := fun p hp b hb hin => by
    obtain ⟨g1, g2⟩ := hin
    rw [w1_pp P hp] at g1 g2; rw [vPL] at g1 g2
    obtain ⟨-, hp'⟩ := ub_pos hb
    rcases hp' with ⟨j, j1, j2, j3, h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  ksU := fun b hb => w1_ksU P b hb

end

/-- The layout `K1`. -/
abbrev w1K (kb ib : U64) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) : KLayoutV :=
  layoutVA (w1H kb ib nc) kb nc (w1OS ib nc) w1Ub ∅ (w1S kb ib nc r now mt sl uw).m

/-- **`EpochA K1 s1.mem` at `w1`** (module docstring). -/
theorem w1_epochA (P : BootLay1 kb ib nc) : EpochA bst (w1K kb ib nc r now mt sl uw) (S1).m :=
  ⟨S1, H1, bootCs nc, OS1, w1U, (H1).scs, w1Pp kb ib nc r now mt sl uw, w1Tb, ∅, w1Ub, w1Lv, nc, (S1).m, rfl,
    w1_entryInvA P, w1_placeA P, w1_ubA P, fun _ => Iff.rfl, P.w0.nc128,
    fun v hv => absurd hv (Set.notMem_empty v), fun _ _ _ => rfl⟩

/-- **`RegionOKV K1 ∧ UserOKV K1`.** -/
theorem w1_rok (P : BootLay1 kb ib nc) :
    RegionOKV (w1K kb ib nc r now mt sl uw) ∧ UserOKV (w1K kb ib nc r now mt sl uw) :=
  Fl4ProofsA64.P2.E2EVA.EpochA.rok (w1_epochA P)

/-- **A concrete `w1` layout**: `kb = 2^30`, `ib = 2^31`, 128 cores. -/
theorem bootLay1_ex : BootLay1 (1073741824#u64) (2147483648#u64) 128 := by
  have hk : (1073741824#u64 : U64).val = 1073741824 := by simp
  have hi : (2147483648#u64 : U64).val = 2147483648 := by simp
  exact ⟨bootLay_ex, by rw [hk]; norm_num, by rw [hi]; norm_num⟩

/-- The root pool is a pool of the table (the pool fields are not vacuous). -/
theorem w1_ppNe (P : BootLay1 kb ib nc) : bwv PLb ∈ w1Pp kb ib nc r now mt sl uw := by
  have hk := P.w0.kbw
  have e7 : (772352#u64 : U64).val = 772352 := by simp
  have hv : (wa kb 772352#u64).val = kb.val + 772352 := by
    have := wadd_val (x := kb) (y := 772352#u64) (by rw [e7]; omega); rw [this, e7]
  have hm : bL.mem S1 (wa kb 772352#u64) = bwv PLb := by
    show w1M kb ib nc r now mt sl uw _ = _
    rw [w1M_ks P (o := 772352) (by omega) hv]
    unfold ksW1; rw [if_neg (by omega), if_pos rfl]
  refine ⟨Set.mem_univ _, 772352#u64, by simp, by simp, by simp, hm, ?_⟩
  intro h; have := congrArg UScalar.val h; rw [vPL] at this; simp at this

/-- **What `w1` shows jointly** (module docstring). -/
def W1All (kb ib : U64) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) : Prop :=
  BXI bst (w1H kb ib nc).tcbs (bootCs nc) (w1H kb ib nc).omega (w1H kb ib nc) (w1H kb ib nc).frame
      (w1H kb ib nc).replies (w1H kb ib nc).scs (w1H kb ib nc).ntfns (w1H kb ib nc).scBits (w1H kb ib nc).scs
      (w1S kb ib nc r now mt sl uw) ∧
    BootItemsU bst (w1H kb ib nc) (bootCs nc) (w1OS ib nc) w1Ub w1Tb w1Pt w1Lv (fun _ => True)
      (w1S kb ib nc r now mt sl uw) ∧
    EntryInvA bst (w1H kb ib nc) (bootCs nc) (w1OS ib nc) w1U (w1H kb ib nc).scs (w1Pp kb ib nc r now mt sl uw)
      w1Tb w1Lv (w1S kb ib nc r now mt sl uw) ∧
    PlaceA bst (w1H kb ib nc) (w1OS ib nc) w1U (w1Pp kb ib nc r now mt sl uw) (w1S kb ib nc r now mt sl uw) ∧
    UbA bst (w1H kb ib nc) (bootCs nc) (w1OS ib nc) ∅ (w1Pp kb ib nc r now mt sl uw) w1Ub
      (w1S kb ib nc r now mt sl uw) ∧
    EpochA bst (w1K kb ib nc r now mt sl uw) (w1S kb ib nc r now mt sl uw).m ∧
    RegionOKV (w1K kb ib nc r now mt sl uw) ∧ UserOKV (w1K kb ib nc r now mt sl uw) ∧
    bwv RTb ∈ (w1H kb ib nc).tcbs ∧ bL.actionW (w1S kb ib nc r now mt sl uw) = bwv RTb ∧ bwv IPb ∈ w1Ub ∧
    bwv PLb ∈ w1Pp kb ib nc r now mt sl uw ∧ bwv UTb ∈ w1U ∧ bwv VSb ∈ w1Pt

/-- **`w1` at every `BootLay1` layout.** -/
theorem w1_all (P : BootLay1 kb ib nc) : W1All kb ib nc r now mt sl uw :=
  ⟨w1_bxi P, w1_items P, w1_entryInvA P, w1_placeA P, w1_ubA P, w1_epochA P, (w1_rok P).1, (w1_rok P).2, w1_rtT,
    w1_act P, ⟨show (bwv IPb).val % 8 = 0 by rw [vIP], Or.inr (Or.inl (by rw [vIP]; omega))⟩, w1_ppNe P,
    ⟨show (bwv UTb).val % 8 = 0 by rw [vUT], by rw [vUT]; omega⟩, Or.inl vVS⟩

/-- **The concrete `w1`** (module docstring): `kb = 2^30`, `ib = 2^31`, 128 cores, `KERNEL_ROOT = 4096`, `now = 0`,
`mt = 2^20`, time slice 5000, any user-frame contents `uw`. -/
theorem w1_ex (uw : U64 → U64) :
    W1All (1073741824#u64) (2147483648#u64) 128 4096#u64 0#u64 1048576#u64 5000#u64 uw :=
  w1_all bootLay1_ex

end

end Fl4ProofsA64.P2.BootEpB
