/-
P2 (aarch64, A64-Boot gen 6, Architect ruling 11:25Z item 2): **the two `EpochAP` conjuncts of P2-A64X gen 24 at the
boot witnesses**: A64I's reachability convention `K.ptes = ptesR K e` and the VSpace layout `VsLayA` (with no table
at `0`), at `w0` and `w1`. Stated for any `ptes` field (`ptesR` and `VsLayA` do not read it), so `BootEpP`'s
`bootKP` / `w1KP` are instances.

* **`w0`**: `VsLayA` at `bootS` with no pool and no table (`boot_vsLay`; the ASID-table words are region `.none`,
  `boot_asNone`), hence **`ptesR = ∅`** (`boot_ptesR`: a convention word is a word of a level-3 table of `Tb = ∅`,
  P2-A64I's `ptesR_subT`).
* **`w1`**: `VsLayA` at `w1S` over the root pool (`w1Pp`), the four tables `w1Tb` and their levels `w1Lv`
  (`w1_vsLay`; the pages' and the ASID table's words are region `.none`: every object over them is an `other` one,
  `w1_cover`), and **`ptesR = ` the `l3` entries** (`w1_ptesR`):
  * `⊆`: `ptesR_subT` (a level-3 table of `w1Tb` is `l3`);
  * `⊇`: the run `unmap_root 1 = (VSb, S1)` (ASID-table entry 0 = the pool, pool entry 1 = the VSpace root,
    `run_unmap`) and `lookup_pt_slot VSb (2^22 + 4096 j) = (l3 + 8 j, PAGE_BITS)` (`pml4[0] → l1`, `l1[0] → l2`,
    `l2[2] → l3`, `run_lookup`), then P2-A64I's `ptesR_of_runT`.

Named premises: none. Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P2.BootEpB
import Fl4ProofsA64.P2.PteReachV
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.BootVsL
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.BootEp (bootK boot_entryInvA)
open Fl4ProofsA64.P2.BootEpB (w1K w1Pp w1_pp w1_entryInvA ub_pos)
open Fl4ProofsA64.P2.E2EP (ptesR VsLayA GateAgT ptesR_subT ptesR_of_runT atW atW_val asid_table_mem memSt
  memSt_read unmap_root_mem lookup_pt_slot_mem)
open Fl4ProofsA64.P2.OwnMap (KLayout region InW InNode)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV InVcpu)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP)

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-! ## Region `.none` -/

/-- **A word off the nodes and the slots, over which every object is an `other` one, is region `.none`.** -/
theorem region_none_of {K : KLayout} {b : U64} (hN : ¬ ∃ c, InNode K c b) (hS : ∀ p ∈ K.slots, ¬ InW p 32 b)
    (hO : ∀ q k, K.heap q = some k → q.val ≤ b.val → b.val < q.val + 2 ^ k.bits → ∃ z, k = .other z) :
    region K b = .none := by
  have hS' : ¬ ∃ p ∈ K.slots, InW p 32 b := fun ⟨p, hp, h⟩ => hS p hp h
  have hT : ¬ ∃ t, K.heap t = some .tcb ∧ InW t (2 ^ 12) b := by
    rintro ⟨p, hp, g1, g2⟩
    obtain ⟨z, e⟩ := hO p _ hp g1 (by simp only [HKind.bits]; exact g2)
    cases e
  have hNt : ¬ ∃ p, K.heap p = some .ntfn ∧ InW p (2 ^ 6) b := by
    rintro ⟨p, hp, g1, g2⟩
    obtain ⟨z, e⟩ := hO p _ hp g1 (by simp only [HKind.bits]; exact g2)
    cases e
  have hOb : ¬ ∃ p, (K.heap p = some .ep ∧ InW p (2 ^ 4) b) ∨ (K.heap p = some .reply ∧ InW p (2 ^ 5) b) := by
    rintro ⟨p, ⟨hp, g1, g2⟩ | ⟨hp, g1, g2⟩⟩
    · obtain ⟨z, e⟩ := hO p _ hp g1 (by simp only [HKind.bits]; exact g2)
      cases e
    · obtain ⟨z, e⟩ := hO p _ hp g1 (by simp only [HKind.bits]; exact g2)
      cases e
  have hSc : ¬ ∃ p z, K.heap p = some (.sc z) ∧ InW p (2 ^ z) b := by
    rintro ⟨p, z, hp, g1, g2⟩
    obtain ⟨z', e⟩ := hO p _ hp g1 (by simp only [HKind.bits]; exact g2)
    cases e
  unfold region
  simp only [hN, hS', hT, hNt, hOb, hSc, ↓reduceDIte]

/-! ## The walk at `w1`'s VSpace (memory-generic) -/

/-- **The ASID lookup of `IT_ASID` = 1**: table entry 0 the pool, pool entry 1 the VSpace root (tag `ROOT_S1`). -/
theorem run_unmap {m : U64 → U64} {k : U64} (h1 : m (atW k 0#u64) = bwv PLb)
    (h2 : m (wa (bwv PLb) 8#u64) = bwv VSb) :
    vspace.unmap_root memSt (m, k) 1#u64 = ok (some (bwv VSb, false)) := by
  unfold vspace.unmap_root vspace.find_asid_raw
  rw [show (1#u64 >>> vspace.ASID_BITS) = ok 0#u64 by unfold vspace.ASID_BITS; rfl,
    show (1#u64 >>> vspace.ASID_LOW_BITS) = ok 0#u64 by unfold vspace.ASID_LOW_BITS; rfl]
  simp only [bind_ok, asid_table_mem, h1]
  simp only [lift, bind_ok, memSt_read]
  rw [show core.num.U64.wrapping_mul (1#u64 &&& 511#u64) 8#u64 = 8#u64 by rfl, h2]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  simp only [bind_ok]
  rw [if_pos (by unfold vspace.ROOT_TAG vspace.ROOT_S1; rfl)]

/-- A loop step through a table descriptor. -/
theorem body_cont {m : U64 → U64} {k va sh sl lv t nl nt nsl : U64} (hl : lv > 0#u64) (hm : m sl = t)
    (ht : vspace.is_table t sh = ok true) (hlv : lv - 1#u64 = ok nl) (htab : vspace.table_of t = ok nt)
    (he : vspace.entry_addr nt va (core.num.U64.wrapping_sub sh 9#u64) = ok nsl) :
    vspace.lookup_pt_slot_loop.body memSt (m, k) va sh sl lv =
      ok (ControlFlow.cont (core.num.U64.wrapping_sub sh 9#u64, nsl, nl)) := by
  unfold vspace.lookup_pt_slot_loop.body
  rw [if_pos hl]
  simp only [memSt_read, bind_ok, hm, ht, ↓reduceIte, hlv, lift, htab, he]

/-- The loop stops at level 0. -/
theorem body_done {m : U64 → U64} {k va sh sl : U64} :
    vspace.lookup_pt_slot_loop.body memSt (m, k) va sh sl 0#u64 = ok (ControlFlow.done (sh, sl)) := by
  unfold vspace.lookup_pt_slot_loop.body
  rw [if_neg (by decide)]

/-- A valid table descriptor above the page level is a table. -/
theorem isT {e sh : U64} (hs : sh > vspace.PAGE_BITS) (he : (e &&& 3#u64) = 3#u64) :
    vspace.is_table e sh = ok true := by
  unfold vspace.is_table
  rw [if_pos hs, eq_of_spec_fd Fl4ProofsA64.P0.Consts.vspace.D_VALID.spec, eq_of_spec_fd Fl4ProofsA64.P0.Consts.vspace.D_TABLE_OR_PAGE.spec]
  simp only [lift, bind_ok]
  rw [show (1#u64 ||| 2#u64) = 3#u64 by decide, he]
  simp

/-- `entry_addr`'s value: the table plus 8 times the 9-bit index of `va` at `sh`. -/
theorem entry_val (t va sh : U64) (hsh : sh.val < 64) : ∃ o : U64,
    vspace.entry_addr t va sh = ok (wa t o) ∧ o.val = 8 * ((va.val >>> sh.val) % 512) := by
  unfold vspace.entry_addr
  simp only [lift, bind_ok]
  have h63 : (sh &&& 63#u64).val = sh.val := by
    rw [UScalar.val_and]
    have : (63#u64 : U64).val = 2 ^ 6 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
  obtain ⟨i1, he1, hv1⟩ := spec_exists_u (U64.ShiftRight_spec (x := va) (y := sh &&& 63#u64) (by rw [h63]; exact hsh))
  rw [he1, bind_ok]
  have h511 : (i1 &&& 511#u64).val = i1.val % 512 := by
    rw [UScalar.val_and]
    have : (511#u64 : U64).val = 2 ^ 9 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨_, rfl, ?_⟩
  rw [mul8_val (by rw [h511]; omega), h511]
  have : i1.val = va.val >>> sh.val := by rw [hv1.1, h63]
  rw [this]; omega

theorem shr_mod (v n : Nat) : v >>> n = v / 2 ^ n := Nat.shiftRight_eq_div_pow v n

theorem tl_shift : vspace.TOP_LEVEL_SHIFT = 39#u64 := by unfold vspace.TOP_LEVEL_SHIFT; rfl

/-- The three table descriptors name their tables. -/
theorem tL1 : vspace.table_of (bwv (tabE L1b)) = ok (bwv L1b) := by
  simp only [vspace.table_of, lift, bind_ok, layout.pptr]; unfold vspace.ADDR_MASK layout.PPTR_BASE; rfl

theorem tL2 : vspace.table_of (bwv (tabE L2b)) = ok (bwv L2b) := by
  simp only [vspace.table_of, lift, bind_ok, layout.pptr]; unfold vspace.ADDR_MASK layout.PPTR_BASE; rfl

theorem tL3 : vspace.table_of (bwv (tabE L3b)) = ok (bwv L3b) := by
  simp only [vspace.table_of, lift, bind_ok, layout.pptr]; unfold vspace.ADDR_MASK layout.PPTR_BASE; rfl

/-- **The walk from the VSpace root**: `pml4[0] → l1`, `l1[0] → l2`, `l2[2] → l3`, landing on `l3`'s entry `j` for
`va = 2^22 + 4096 j`. -/
theorem run_lookup {m : U64 → U64} {k : U64} (h0 : m (bwv VSb) = bwv (tabE L1b)) (h1 : m (bwv L1b) = bwv (tabE L2b))
    (h2 : m (bwv (L2b + 16)) = bwv (tabE L3b)) {j : Nat} (hj : j < 512) :
    vspace.lookup_pt_slot memSt (m, k) (bwv VSb) (bwv (4194304 + 4096 * j)) =
      ok { slot := bwv (L3b + 8 * j), shift := vspace.PAGE_BITS } := by
  have hva : (bwv (4194304 + 4096 * j)).val = 4194304 + 4096 * j := BootWit.wv (by omega)
  obtain ⟨o0, e0, v0⟩ := entry_val (bwv VSb) (bwv (4194304 + 4096 * j)) 39#u64 (by decide)
  obtain ⟨o1, e1, v1⟩ := entry_val (bwv L1b) (bwv (4194304 + 4096 * j)) (core.num.U64.wrapping_sub 39#u64 9#u64) (by decide)
  obtain ⟨o2, e2, v2⟩ := entry_val (bwv L2b) (bwv (4194304 + 4096 * j)) (core.num.U64.wrapping_sub 30#u64 9#u64) (by decide)
  obtain ⟨o3, e3, v3⟩ := entry_val (bwv L3b) (bwv (4194304 + 4096 * j)) (core.num.U64.wrapping_sub 21#u64 9#u64) (by decide)
  rw [hva, shr_mod] at v0 v1 v2 v3
  have s1 : (core.num.U64.wrapping_sub 39#u64 9#u64) = 30#u64 := rfl
  have s2 : (core.num.U64.wrapping_sub 30#u64 9#u64) = 21#u64 := rfl
  have s3 : (core.num.U64.wrapping_sub 21#u64 9#u64) = 12#u64 := rfl
  rw [s1] at v1; rw [s2] at v2; rw [s3] at v3
  norm_num at v0 v1 v2 v3
  have w0 : wa (bwv VSb) o0 = bwv VSb := UScalar.eq_of_val_eq (by
    rw [wadd_val (by rw [vVS]; omega), vVS]; omega)
  have w1 : wa (bwv L1b) o1 = bwv L1b := UScalar.eq_of_val_eq (by
    rw [wadd_val (by rw [BootWit.wv (by norm_num)]; omega), BootWit.wv (by norm_num)]; omega)
  have w2 : wa (bwv L2b) o2 = bwv (L2b + 16) := UScalar.eq_of_val_eq (by
    rw [wadd_val (by rw [BootWit.wv (by norm_num)]; omega), BootWit.wv (by norm_num), BootWit.wv (by norm_num)]; omega)
  have w3 : wa (bwv L3b) o3 = bwv (L3b + 8 * j) := UScalar.eq_of_val_eq (by
    rw [wadd_val (by rw [BootWit.wv (by norm_num)]; omega), BootWit.wv (by norm_num), BootWit.wv (by omega)]; omega)
  unfold vspace.lookup_pt_slot vspace.lookup_pt_slot_loop
  rw [tl_shift, e0, w0]
  simp only [bind_ok]
  rw [loop, body_cont (nl := 2#u64) (by decide) h0 (isT (by unfold vspace.PAGE_BITS; decide) (by decide)) rfl
    tL1 e1]
  simp only [bind_ok]
  rw [w1, loop, s1, body_cont (nl := 1#u64) (by decide) h1 (isT (by unfold vspace.PAGE_BITS; decide) (by decide)) rfl
    tL2 e2]
  simp only [bind_ok]
  rw [w2, loop, s2, body_cont (nl := 0#u64) (by decide) h2 (isT (by unfold vspace.PAGE_BITS; decide) (by decide)) rfl
    tL3 e3]
  simp only [bind_ok]
  rw [w3, loop, s3, body_done]
  simp only [bind_ok]
  unfold vspace.PAGE_BITS; rfl

/-! ## `w0` -/

section w0
variable {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc)
include P

/-- The `w0` layout with any `ptes`. -/
abbrev bK0 (kb ib : U64) (nc : Nat) (r now mt : U64) (X : Set U64) : KLayoutP :=
  { toKLayoutV := bootK kb ib nc r now mt, ptes := X }

/-- **An ASID-table word of `w0` is region `.none`.** -/
theorem boot_asNone (X : Set U64) {b : U64} (h1 : kb.val + 772352 ≤ b.val) (h2 : b.val < kb.val + 773376) :
    region (bK0 kb ib nc r now mt X).toKLayout b = .none := by
  have := P.nc128; have hA := P.apart; have := P.kbw; have := P.ibw
  refine region_none_of ?_ ?_ ?_
  · rintro ⟨c, hc, g1, g2⟩
    have hc' : c.val < nc := hc
    have g1' : kb.val + 223488 + c.val * 4288 ≤ b.val := g1
    have g2' : b.val < kb.val + 223488 + c.val * 4288 + 4288 := g2
    omega
  · intro p hp ⟨g1, g2⟩
    rcases bootOS_val P hp with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩ <;> omega
  · intro q k hq g1 g2
    rcases bootH_pos P hq with ⟨-, rfl, -⟩ | ⟨c, hc, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
    · exact ⟨6, rfl⟩
    · simp only [HKind.bits, bw_two12] at g2; omega
    · simp only [HKind.bits, bw_two8] at g2; omega

/-- **`VsLayA` at `w0`**: no pool, no table. -/
theorem boot_vsLay (X : Set U64) :
    VsLayA bst (bK0 kb ib nc r now mt X) ∅ ∅ (fun _ => 0) (bootS kb ib nc r now mt) where
  ty := (boot_entryInvA P (fun _ => 0)).vs
  ksb := rfl
  ksf := show kb.val % 8 = 0 ∧ kb.val + 773376 ≤ 2 ^ 64 from ⟨by have := P.kb64; omega, by have := P.kbw; omega⟩
  lv := fun _ h => h.elim
  al := fun _ h => by rcases h with h | h <;> exact h.elim
  pt := fun _ h => h.elim
  tab := fun b ⟨j, hj, e⟩ => by
    change b.val = kb.val + 772352 + 8 * j.val at e
    exact ⟨boot_asNone P X (by omega) (by omega), fun h => h⟩
  gate := fun _ ⟨_, hp, _⟩ => by rcases hp with h | h <;> exact h.elim
  ks := fun _ ⟨_, hp, _⟩ => hp.elim
  asw := fun _ ⟨_, hp, _⟩ => by rcases hp with h | h <;> exact h.elim

/-- **The convention at `w0` is empty** (no table). -/
theorem boot_ptesR (X : Set U64) : ptesR (bK0 kb ib nc r now mt X) (bootS kb ib nc r now mt).m = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨q, hq, -⟩ := ptesR_subT (boot_vsLay P X) ⟨fun _ _ _ => rfl, fun _ => rfl⟩ e he
  exact hq

end w0

/-! ## `w1` -/

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- The `w1` layout with any `ptes`. -/
abbrev bK1 (kb ib : U64) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) (X : Set U64) : KLayoutP :=
  { toKLayoutV := w1K kb ib nc r now mt sl uw, ptes := X }

/-- The VSpace pages: the VSpace root (page 96), the pool (97), the tables (101–103). -/
def VsPg (j : Nat) : Prop := j = 96 ∨ j = 97 ∨ j = 101 ∨ j = 102 ∨ j = 103

/-- **Over an ASID-table word or a VSpace page's word of `w1` lies only an `other` object.** -/
theorem w1_cover {b : U64}
    (hb : (kb.val + 772352 ≤ b.val ∧ b.val < kb.val + 773376) ∨
      ∃ j, VsPg j ∧ RRb + 4096 * j ≤ b.val ∧ b.val < RRb + 4096 * j + 4096)
    {q : U64} {k : HKind} (hq : w1H kb ib nc q = some k) (g1 : q.val ≤ b.val) (g2 : b.val < q.val + 2 ^ k.bits) :
    ∃ z, k = .other z := by
  have := P.kbR; have := P.ibR; have hA := P.w0.apart; have := P.w0.kbw
  rcases w1H_pos P hq with ⟨h0, hlt⟩ | ⟨-, rfl⟩ | ⟨e, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ | ⟨e, rfl⟩ | ⟨-, rfl⟩
  · rcases bootH_pos P.w0 h0 with ⟨-, rfl, -⟩ | ⟨c, hc, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
    · exact ⟨6, rfl⟩
    · simp only [HKind.bits, bw_two12] at g2 hlt
      rcases hb with ⟨h1, h2⟩ | ⟨j, -, h1, h2⟩ <;> omega
    · simp only [HKind.bits, bw_two8] at g2 hlt
      rcases hb with ⟨h1, h2⟩ | ⟨j, -, h1, h2⟩ <;> omega
  · exact ⟨18, rfl⟩
  · simp only [HKind.bits, bw_two12] at g2
    rcases hb with ⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩
    · omega
    · unfold VsPg at hj; omega
  · exact ⟨12, rfl⟩
  · simp only [HKind.bits, bw_two7] at g2
    rcases hb with ⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩
    · omega
    · unfold VsPg at hj; omega
  · exact ⟨12, rfl⟩

/-- **An ASID-table word or a VSpace page's word of `w1` is region `.none`.** -/
theorem w1_vsNone (X : Set U64) {b : U64}
    (hb : (kb.val + 772352 ≤ b.val ∧ b.val < kb.val + 773376) ∨
      ∃ j, VsPg j ∧ RRb + 4096 * j ≤ b.val ∧ b.val < RRb + 4096 * j + 4096) :
    region (bK1 kb ib nc r now mt sl uw X).toKLayout b = .none := by
  have := P.kbR; have := P.ibR; have hA := P.w0.apart; have := P.w0.kbw; have := P.w0.nc128
  refine region_none_of ?_ ?_ (fun q k hq g1 g2 => w1_cover P hb hq g1 g2)
  · rintro ⟨c, hc, g1, g2⟩
    have hc' : c.val < nc := hc
    have g1' : kb.val + 223488 + c.val * 4288 ≤ b.val := g1
    have g2' : b.val < kb.val + 223488 + c.val * 4288 + 4288 := g2
    rcases hb with ⟨h1, h2⟩ | ⟨j, -, h1, h2⟩ <;> omega
  · intro p hp ⟨g1, g2⟩
    rcases hb with ⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩ <;>
      rcases w1OS_val P hp with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ |
        ⟨j', hj', -, ex⟩ <;> (try unfold VsPg at hj) <;> omega

/-- A pool or table of `w1` is one of the five VSpace pages. -/
theorem w1_vsPg {p : U64} (hp : p ∈ w1Pp kb ib nc r now mt sl uw ∨ p ∈ w1Tb) :
    ∃ j, VsPg j ∧ p.val = RRb + 4096 * j := by
  rcases hp with hp | hp
  · rw [w1_pp P hp, vPL]; exact ⟨97, by unfold VsPg; omega, by omega⟩
  · rcases hp with e | e | e | e
    · exact ⟨96, by unfold VsPg; omega, by omega⟩
    · exact ⟨101, by unfold VsPg; omega, by omega⟩
    · exact ⟨102, by unfold VsPg; omega, by omega⟩
    · exact ⟨103, by unfold VsPg; omega, by omega⟩

/-- A word of a pool or table of `w1`, by value. -/
theorem w1_ptw {b : U64} (hb : PtW (w1Pp kb ib nc r now mt sl uw ∪ w1Tb) b) :
    ∃ j, VsPg j ∧ RRb + 4096 * j ≤ b.val ∧ b.val < RRb + 4096 * j + 4096 ∧ b.val % 8 = 0 := by
  obtain ⟨p, hp, o, ho, h8, rfl⟩ := hb
  obtain ⟨j, hj, e⟩ := w1_vsPg P hp
  have hv : (wa p o).val = p.val + o.val := wadd_val (by unfold VsPg at hj; omega)
  exact ⟨j, hj, by omega, by omega, by omega⟩

/-- **`VsLayA` at `w1`** over the root pool, the four tables and their levels. -/
theorem w1_vsLay (X : Set U64) :
    VsLayA bst (bK1 kb ib nc r now mt sl uw X) (w1Pp kb ib nc r now mt sl uw) w1Tb w1Lv S1 where
  ty := (w1_entryInvA P).vs
  ksb := rfl
  ksf := show kb.val % 8 = 0 ∧ kb.val + 773376 ≤ 2 ^ 64 from ⟨by have := P.w0.kb64; omega, by have := P.w0.kbw; omega⟩
  lv := fun p _ => by unfold w1Lv; split_ifs <;> omega
  al := fun p hp => by
    obtain ⟨j, hj, e⟩ := w1_vsPg P hp
    unfold VsPg at hj
    exact ⟨by omega, by omega⟩
  pt := fun p hp ht => by
    have e := w1_pp P hp
    rw [e] at ht
    rcases ht with h | h | h | h <;> rw [vPL] at h <;> omega
  tab := fun b ⟨j, hj, e⟩ => by
    change b.val = kb.val + 772352 + 8 * j.val at e
    have := P.kbR
    refine ⟨w1_vsNone P X (Or.inl ⟨by omega, by omega⟩), fun hu => ?_⟩
    obtain ⟨-, ⟨j', -, -, -, g1, g2⟩ | ⟨g1, g2⟩⟩ := ub_pos hu <;> omega
  gate := fun b hb => by
    obtain ⟨j, hj, h1, h2, -⟩ := w1_ptw P hb
    refine ⟨w1_vsNone P X (Or.inr ⟨j, hj, h1, h2⟩), fun hu => ?_, fun ⟨v, hv, _⟩ => hv⟩
    unfold VsPg at hj
    obtain ⟨-, ⟨j', g0, g3, g4, g1, g2⟩ | ⟨g1, g2⟩⟩ := ub_pos hu <;> omega
  ks := fun b hb o ho e => by
    have := P.kbR; have := P.w0.kbw
    obtain ⟨j, hj, h1, h2, -⟩ := w1_ptw P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (b := b) (by
      obtain ⟨p, hp, o', ho', h8, rfl⟩ := hb; exact ⟨p, Or.inr hp, o', ho', h8, rfl⟩)
    change b = wa kb o at e
    have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    rw [e] at h1
    unfold VsPg at hj; omega
  asw := fun b hb ⟨j', hj', e⟩ => by
    change b.val = kb.val + 772352 + 8 * j'.val at e
    have := P.kbR
    obtain ⟨j, hj, h1, h2, -⟩ := w1_ptw P hb
    unfold VsPg at hj; omega

/-- The VSpace words the walk of `IT_ASID` reads at `w1`. -/
theorem w1_walkW :
    (S1).m (atW kb 0#u64) = bwv PLb ∧ (S1).m (wa (bwv PLb) 8#u64) = bwv VSb ∧
    (S1).m (bwv VSb) = bwv (tabE L1b) ∧ (S1).m (bwv L1b) = bwv (tabE L2b) ∧
    (S1).m (bwv (L2b + 16)) = bwv (tabE L3b) := by
  have hk := P.w0.kbw
  have ha : (atW kb 0#u64).val = kb.val + 772352 := by rw [atW_val (by omega)]; simp
  have hp : (wa (bwv PLb) 8#u64).val = RRb + (397312 + 8) := by
    rw [wadd_val (by rw [vPL]; simp), vPL]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := P.w0.kb64
    refine (w1S_m_val ha (by omega)).trans ?_
    rw [w1M_ks P (o := 772352) (by omega) ha]
    unfold ksW1; rw [if_neg (by omega), if_pos rfl]
  · have := P.w0.kb64
    refine (w1S_m_val hp (by omega)).trans ?_
    rw [w1M_root P (o := 397312 + 8) (by omega) hp, rootW_pl (by omega), if_pos rfl]
  · have := P.w0.kb64
    refine (w1S_m_val vVS (by omega)).trans ?_
    rw [w1M_root P (o := 393216 + 0) (by omega) (by rw [vVS]), rootW_vs (by omega), if_pos rfl]
  · have := P.w0.kb64
    refine (w1S_m_val vL1 (by omega)).trans ?_
    rw [w1M_root P (o := 413696 + 0) (by omega) (by rw [vL1]), rootW_l1 (by omega), if_pos rfl]
  · have := P.w0.kb64
    refine (w1S_m_val (BootWit.wv (by norm_num)) (by omega)).trans ?_
    rw [w1M_root P (o := 417792 + 16) (by omega) (BootWit.wv (by norm_num)), rootW_l2 (by omega), if_pos rfl]

/-- **The convention at `w1` is the `l3` entries** (module docstring). -/
theorem w1_ptesR (X : Set U64) :
    ptesR (bK1 kb ib nc r now mt sl uw X) (S1).m = {b | Aligned b ∧ L3b ≤ b.val ∧ b.val < L3b + 4096} := by
  have hag : GateAgT bst (bK1 kb ib nc r now mt sl uw X) (w1Pp kb ib nc r now mt sl uw) w1Tb (S1).m S1 :=
    ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  ext e
  constructor
  · intro he
    obtain ⟨q, hq, h3, o, ho, h8, rfl⟩ := ptesR_subT (w1_vsLay P X) hag e he
    have hq3 : q.val = L3b := by
      unfold w1Lv at h3
      split_ifs at h3 <;> omega
    have hv : (wa q o).val = q.val + o.val := wadd_val (by omega)
    show (wa q o).val % 8 = 0 ∧ _
    omega
  · rintro ⟨hal, h1, h2⟩
    have hal' : e.val % 8 = 0 := hal
    obtain ⟨g0, g1, g2, g3, g4⟩ := w1_walkW (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < 512 ∧ e = bwv (L3b + 8 * j) :=
      ⟨(e.val - L3b) / 8, by omega, UScalar.eq_of_val_eq (by rw [BootWit.wv (by omega)]; omega)⟩
    have hf : vspace.unmap_root bst S1 1#u64 = ok (some (bwv VSb, false)) := by
      rw [unmap_root_mem]; exact run_unmap g0 g1
    have hl : vspace.lookup_pt_slot bst S1 (bwv VSb) (bwv (4194304 + 4096 * j)) =
        ok { slot := bwv (L3b + 8 * j), shift := vspace.PAGE_BITS } := by
      rw [lookup_pt_slot_mem]; exact run_lookup g2 g3 g4 hj
    exact ptesR_of_runT (w1_vsLay P X) hag hf hl

end w1

end

end Fl4ProofsA64.P2.BootVsL
