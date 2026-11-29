/-
P1 (aarch64, gen 69): **the untyped retype's arithmetic and heap growth from the decode's own checks** (Architect
ruling of 2026-11-28 11:09Z) — gen 68's `UtAr` (the retype's case hypotheses `hdev`, `hal`, `hfi`, `hA0`, `hAw`,
`hinj`, `hcan` and the grown heap `hH'` / `hHH'` / `hHn`), uniformly in the reset (free index
`if reset then 0 else fi`), from QueueDecUt's `UtArgs` and the untyped cap's validity.

* Space accounting: **`region_natA`** (x86 P3 `region_nat`, UntypedRetype, ported verbatim), **`alignUpA_toNat`**
  (x86 P3 `alignUp_toNat`, over the bit-vector form of `align_up`), **`align_up_valA`** (`align_up v z` on numbers,
  x86 P3 `align_up_eq` composed with `alignUp_toNat`).
* **`UtArgs.arithA`** (x86 P3 `retype_region` on the A64 decode): from `UtArgs` (`retype_size`, `retype_dest`,
  `align_up`, the window check `win ≤ (2^sb − fi') >> val`) and the cap's validity `p % 2^sb = 0`, `sb ≤ 47`,
  `fi ≤ 2^sb`: `hdev` (`is_frame_type`, **`objects.is_frame_type.neA`**), `hal` (`val ≥ 4`,
  **`untyped.retype_size.ge4`**), `hfi` / `hA0` / `hAw` (`region_natA`; `win ≥ 1` from
  **`untyped.retype_dest.win1`**), `hinj` (**`djA_inj`**: the window `off + win ≤ 2^r`, `r < 64`, and
  `win ≤ 2^47`), `hcan` (**`canon_reg`**: the decoded pointer is canonical, `CapRt.decodeF_encWf`, and an aligned
  region of at most 2^47 bytes from a canonical base stays canonical).
* The grown heap **`utGrow`** (the old heap with the new objects' kinds at `bjA aligned z j`, `j < win`, l4v
  `retype_region`'s `ptrs`; x86 P3 `extendTh`): **`utGrow.grow`** gives `hH'` / `hHH'` / `hHn` when no object of the
  heap meets `[p + fi', p + 2^sb)`.
* **`utGrow.inR`** (the hook for `RegionIn`'s retype preservation, gen 70): every object of the grown heap that is
  not an old one lies inside `[p + fi', p + 2^sb)`, hence inside the parent untyped's region.

No named premise; new definitions and theorems only. (gen 75) **`untyped.retype_size.sc7`**: a
checked SC retype has at least 7 bits (`MIN_SCHED_CONTEXT`); `ge4`'s SC case by it (proof only).
-/
import Fl4ProofsA64.P1.MdbUtC
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {Sg : Set U64}
variable {H : Heap} {Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## Space accounting (x86 P3 UntypedRetype, ported) -/

/-- The space accounting on numbers (x86 P3 `region_nat`, verbatim): `A` the aligned start, `k = 2^z` the object
size, `M = 2^sb` the region size. -/
theorem region_natA (P F M k win : Nat) (sb z : Nat) (hM : M = 2 ^ sb) (hk : k = 2 ^ z)
    (hP : P % M = 0) (hF : F ≤ M) (hw1 : 1 ≤ win) (hw : win ≤ (M - F) / k) :
    P + F ≤ (P + F + k - 1) / k * k ∧ (P + F + k - 1) / k * k % k = 0 ∧
      (P + F + k - 1) / k * k + win * k ≤ P + M := by
  have hkpos : 0 < k := by rw [hk]; exact Nat.two_pow_pos z
  have hwk : win * k ≤ M - F := by
    calc win * k ≤ (M - F) / k * k := Nat.mul_le_mul_right _ hw
      _ ≤ M - F := Nat.div_mul_le_self _ _
  have hkle : k ≤ M := by
    have : 1 * k ≤ win * k := Nat.mul_le_mul_right _ hw1
    omega
  have hzs : z ≤ sb := by
    by_contra h
    have : 2 ^ sb < 2 ^ z := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hkM : k ∣ M := by rw [hk, hM]; exact Nat.pow_dvd_pow 2 hzs
  have hkP : k ∣ P := Nat.dvd_trans hkM (Nat.dvd_of_mod_eq_zero hP)
  obtain ⟨m, rfl⟩ := hkM
  obtain ⟨q, rfl⟩ := hkP
  have hA : (k * q + F + k - 1) / k * k = k * q + (F + k - 1) / k * k := by
    rw [show k * q + F + k - 1 = (F + k - 1) + k * q by omega, Nat.add_mul_div_left _ _ hkpos, Nat.add_mul,
      Nat.mul_comm q k]
    omega
  rw [hA]
  have hd := Nat.div_add_mod (F + k - 1) k
  have hr := Nat.mod_lt (F + k - 1) hkpos
  generalize hc : (F + k - 1) / k = c at hd ⊢
  generalize (F + k - 1) % k = r at hd hr
  have hck : k * c = c * k := Nat.mul_comm _ _
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_right, Nat.mul_mod_right]
  · have hkm : k * m = m * k := Nat.mul_comm _ _
    have h1 : c * k + win * k < (m + 1) * k := by rw [Nat.add_mul]; omega
    rw [← Nat.add_mul] at h1
    have h2 : c + win < m + 1 := Nat.lt_of_mul_lt_mul_right h1
    have h3 : (c + win) * k ≤ m * k := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at h3
    omega

/-- `align_up`'s bit-vector form on numbers, no wrap-around (x86 P3 `alignUp_toNat`, the definition of
`Fl4Spec.alignUp` inlined). -/
theorem alignUpA_toNat (x : BitVec 64) (z : Nat) (hz : z < 64) (hx : x.toNat + 2 ^ z ≤ 2 ^ 64) :
    ((x + BitVec.ofNat 64 (2 ^ z) - 1) &&& ~~~(BitVec.ofNat 64 (2 ^ z) - 1)).toNat =
      (x.toNat + 2 ^ z - 1) / 2 ^ z * 2 ^ z := by
  have hpz : 2 ^ z < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hz
  have hp1 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  have hm : ~~~(BitVec.ofNat 64 (2 ^ z) - 1) = BitVec.allOnes 64 <<< z := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      BitVec.toNat_allOnes]
    rw [Nat.mod_eq_of_lt hpz, Nat.shiftLeft_eq]
    have h1 : (2 ^ 64 - 1 + 2 ^ z) % 2 ^ 64 = 2 ^ z - 1 := by omega
    have h2 : (2 ^ 64 - 1) * 2 ^ z = 2 ^ 64 * (2 ^ z - 1) + (2 ^ 64 - 2 ^ z) := by omega
    have e1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
    rw [e1, h1, h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hm, ← BitVec.shiftLeft_ushiftRight]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hpz]
  have hy : (2 ^ 64 - (1 : BitVec 64).toNat + (x.toNat + 2 ^ z) % 2 ^ 64) % 2 ^ 64 = x.toNat + 2 ^ z - 1 := by
    simp only [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
    rcases Nat.lt_or_ge (x.toNat + 2 ^ z) (2 ^ 64) with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · have : x.toNat + 2 ^ z = 2 ^ 64 := by omega
      rw [this, Nat.mod_self]; omega
  rw [hy, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega))]

/-- **`align_up v z` on numbers** (x86 P3 `align_up_eq` with `alignUp_toNat`). -/
theorem align_up_valA {v z a : U64} (hz : z.val < 64) (hv : v.val + 2 ^ z.val ≤ 2 ^ 64)
    (h : untyped.align_up v z = ok a) : a.val = (v.val + 2 ^ z.val - 1) / 2 ^ z.val * 2 ^ z.val := by
  obtain ⟨i1, e1, hi1⟩ := spec_exists_dut (shl1_val hz)
  unfold untyped.align_up at h
  simp only [lift, bind_ok] at h
  rw [e1, bind_ok] at h
  have ha := okinj h
  subst ha
  have e1' : i1.bv = BitVec.ofNat 64 (2 ^ z.val) := by
    apply BitVec.eq_of_toNat_eq
    show i1.val = _
    rw [hi1]
    show 2 ^ z.val = 2 ^ z.val % 2 ^ 64
    exact (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hz)).symm
  refine Eq.trans ?_ (alignUpA_toNat v.bv z.val hz hv)
  change BitVec.toNat _ = _
  simp only [UScalar.bv_and, UScalar.bv_not, core.num.U64.wrapping_add_bv_eq, core.num.U64.wrapping_sub_bv_eq, e1']
  congr 1
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-! ## Canonical regions -/

theorem canon_lt {x : U64} (h : CapRt.Canonical x) : x.val < 2 ^ 47 ∨ 2 ^ 64 - 2 ^ 47 ≤ x.val := by
  have lo : ∀ y : BitVec 64, (∀ j (hj : j < 64), 47 ≤ j → y[j] = false) → y.toNat < 2 ^ 47 := fun y hy => by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases h64 : i < 64
    · have := hy i h64 hi; rwa [BitVec.getElem_eq_testBit_toNat] at this
    · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rcases h with h | h
  · exact Or.inl (lo x.bv h)
  · right
    have hn := lo (~~~x.bv) fun j hj hj' => by rw [BitVec.getElem_not, h j hj hj']; rfl
    rw [BitVec.toNat_not] at hn
    have : x.bv.toNat = x.val := rfl
    have := x.bv.isLt
    omega

theorem canon_of_lt {x : U64} (h : x.val < 2 ^ 47 ∨ 2 ^ 64 - 2 ^ 47 ≤ x.val) : CapRt.Canonical x := by
  rcases h with h | h
  · exact Or.inl (CapRt.high_bits_false h)
  · right
    intro j hj hj'
    have hn : (~~~x.bv).toNat < 2 ^ 47 := by
      rw [BitVec.toNat_not]
      have : x.bv.toNat = x.val := rfl
      have := x.bv.isLt
      omega
    have := CapRt.high_bits_false hn j hj hj'
    rw [BitVec.getElem_not] at this
    simpa using this

/-- An aligned block below `2^k` ends at or below `2^k`. -/
theorem al_fit {a sb k : Nat} (hal : a % 2 ^ sb = 0) (hsb : sb ≤ k) (h : a < 2 ^ k) : a + 2 ^ sb ≤ 2 ^ k := by
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero hal
  have e : 2 ^ k = 2 ^ sb * 2 ^ (k - sb) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e] at h ⊢
  have hc : c < 2 ^ (k - sb) := Nat.lt_of_mul_lt_mul_left h
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hc

/-- **A region of at most `2^47` bytes, aligned to its size, from a canonical base is canonical.** -/
theorem canon_reg {p x : U64} {sb : Nat} (hp : CapRt.Canonical p) (hal : p.val % 2 ^ sb = 0) (hsb : sb ≤ 47)
    (h1 : p.val ≤ x.val) (h2 : x.val < p.val + 2 ^ sb) : CapRt.Canonical x := by
  apply canon_of_lt
  rcases canon_lt hp with h | h
  · have := al_fit hal hsb h
    omega
  · omega

/-! ## The decode's checks -/

theorem zA_ge4 {n : Nat} {us : U64} (hn : n < 15) (hus : us.val < 64) (h0 : n = 0 → 4 ≤ us.val)
    (h5 : n = 5 → 7 ≤ us.val) : 4 ≤ (zA n us).val := by
  have e5 : (wa us 5#u64).val = us.val + 5 := by
    rw [wa_val, show (5#u64 : U64).val = 5 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold zA
  interval_cases n <;> simp [e5] at h0 h5 ⊢ <;> omega

/-- (gen 75) **A checked SC retype has at least 7 bits** (`retype_size`'s `MIN_SCHED_CONTEXT` check). -/
theorem untyped.retype_size.sc7 {nt us val : U64} (h : untyped.retype_size nt us = ok (.Ok val)) (e5 : nt.val = 5) :
    7 ≤ us.val := by
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA h
  have c4 : ¬ nt >= fl4_abi.consts.object.Count := fun hc => by
    have : (fl4_abi.consts.object.Count).val ≤ nt.val := hc
    simp [fl4_abi.consts.object.Count] at this; omega
  have c1 : ¬ us >= 64#u64 := fun hc => by
    have : (64#u64 : U64).val ≤ us.val := hc
    simp at this; omega
  have c2 : us.val ≤ 47 → ¬ us > fl4_abi.consts.bits.MAX_UNTYPED := fun h47 hc => by
    have : (fl4_abi.consts.bits.MAX_UNTYPED).val < us.val := hc
    simp [fl4_abi.consts.bits.MAX_UNTYPED] at this; omega
  unfold untyped.retype_size at h
  rw [if_neg c4, object_size_eqA nt us hn, bind_ok] at h
  dsimp only at h
  rw [if_neg c1] at h
  by_contra hc
  have en : nt = fl4_abi.consts.object.SchedContext :=
    UScalar.eq_of_val_eq (by simp [fl4_abi.consts.object.SchedContext, e5])
  have c5 : ¬ nt = fl4_abi.consts.object.CapTable := fun e => by
    have := congrArg UScalar.val e; simp [fl4_abi.consts.object.CapTable, e5] at this
  have c6 : ¬ nt = fl4_abi.consts.object.Untyped := fun e => by
    have := congrArg UScalar.val e; simp [fl4_abi.consts.object.Untyped, e5] at this
  have c3 : us < fl4_abi.consts.bits.MIN_SCHED_CONTEXT := by
    show us.val < (fl4_abi.consts.bits.MIN_SCHED_CONTEXT).val
    simp [fl4_abi.consts.bits.MIN_SCHED_CONTEXT]; omega
  rw [show zA nt.val us = us by rw [e5]; rfl, if_neg (c2 (by omega)), if_neg c5, if_neg c6, if_pos en,
    if_pos c3] at h
  simp only [error.invalid_arg] at h
  exact absurd (okinj h) (by simp)

/-- **`retype_size`'s `Ok` is at least 4 bits** (`MIN_UNTYPED` = 4, `MIN_SCHED_CONTEXT` = 7, a CNode of one slot
is 5 bits); (gen 75) the SC case by `sc7`. -/
theorem untyped.retype_size.ge4 {nt us val : U64} (h : untyped.retype_size nt us = ok (.Ok val)) :
    4 ≤ val.val := by
  have h0 := h
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA h
  have c4 : ¬ nt >= fl4_abi.consts.object.Count := fun hc => by
    have : (fl4_abi.consts.object.Count).val ≤ nt.val := hc
    simp [fl4_abi.consts.object.Count] at this; omega
  have c1 : ¬ us >= 64#u64 := fun hc => by
    have : (64#u64 : U64).val ≤ us.val := hc
    simp at this; omega
  have c2 : us.val ≤ 47 → ¬ us > fl4_abi.consts.bits.MAX_UNTYPED := fun h47 hc => by
    have : (fl4_abi.consts.bits.MAX_UNTYPED).val < us.val := hc
    simp [fl4_abi.consts.bits.MAX_UNTYPED] at this; omega
  unfold untyped.retype_size at h
  rw [if_neg c4, object_size_eqA nt us hn, bind_ok] at h
  dsimp only at h
  rw [if_neg c1] at h
  rw [hval]
  refine zA_ge4 hn hus (fun e0 => ?_) (fun e5 => ?_)
  · by_contra hc
    have en : nt = fl4_abi.consts.object.Untyped := UScalar.eq_of_val_eq (by simp [fl4_abi.consts.object.Untyped, e0])
    have c5 : ¬ nt = fl4_abi.consts.object.CapTable := fun e => by
      have := congrArg UScalar.val e; simp [fl4_abi.consts.object.CapTable, e0] at this
    have c3 : us < fl4_abi.consts.bits.MIN_UNTYPED := by
      show us.val < (fl4_abi.consts.bits.MIN_UNTYPED).val
      simp [fl4_abi.consts.bits.MIN_UNTYPED]; omega
    rw [show zA nt.val us = us by rw [e0]; rfl, if_neg (c2 (by omega)), if_neg c5, if_pos en, if_pos c3] at h
    simp only [error.invalid_arg] at h
    exact absurd (okinj h) (by simp)
  · exact untyped.retype_size.sc7 h0 e5

/-- **A device untyped's frame types** (`is_frame_type`: ArmSmallPage 9, ArmLargePage 10, ArmHugePage 7). -/
theorem objects.is_frame_type.neA {nt : U64} (h : objects.is_frame_type nt = ok true) :
    nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14 := by
  unfold objects.is_frame_type at h
  split_ifs at h with h1 h2
  · subst h1; simp [fl4_abi.consts.object.ArmSmallPage]
  · subst h2; simp [fl4_abi.consts.object.ArmLargePage]
  · have e := okinj h
    simp only [decide_eq_true_eq] at e
    subst e; simp [fl4_abi.consts.object.ArmHugePage]

set_option hygiene false in
/-- `retype_dest`'s tail from the node cap `c`: an `Ok` passed the window check `1 ≤ win`. -/
local macro "rdwin" : tactic => `(tactic| (
  obtain ⟨o, ho⟩ := cnode_of_tot c
  rw [ho, bind_ok]
  rcases o with _ | ⟨dest, radix⟩
  · simp only [WP.spec_ok]; try (intro d h; cases h)
  try dsimp only
  try simp only [lift, bind_ok]
  refine WP.spec_bind (shl_and63u radix) fun ns _ => ?_
  try simp only [lift, bind_ok]
  split
  · simp only [error.range, lift, bind_ok, WP.spec_ok]; try (intro d h; cases h)
  split
  · simp only [error.range, WP.spec_ok]; try (intro d h; cases h)
  rename_i hw
  split
  · simp only [error.range, WP.spec_ok]; try (intro d h; cases h)
  try simp only [lift, bind_ok]
  split
  · simp only [error.range, lift, bind_ok, WP.spec_ok]; try (intro d h; cases h)
  simp only [WP.spec_ok]
  intro d _
  have hw' : ¬ win.val < (1#u64 : U64).val := hw
  simp at hw'
  omega))

/-- **`retype_dest`'s `Ok` has a non-empty window** (untyped.rs:44–60, the check `node_window < 1`). -/
theorem untyped.retype_dest.win1 (s : S) (x idx dep off win : U64) :
    untyped.retype_dest st s x idx dep off win ⦃ r => ∀ d, r = .Ok d → 1 ≤ win.val ⦄ := by
  unfold untyped.retype_dest
  split
  · rw [capA_eq, bind_ok]
    generalize capA st s x = c
    rdwin
  · rw [capA_eq, bind_ok]
    refine WP.spec_bind (P0.cspace.lookup_target_slot.p0 st s (capA st s x) idx dep L.total) fun r _ => ?_
    rcases r with v | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [capA_eq, bind_ok]
      generalize capA st s v = c
      rdwin
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
      first
      | exact (WP.spec_ok _).2 fun nc h => (by cases h)
      | (simp only [WP.spec_ok]; intro nc h; cases h)

/-- **The retype window's slots are distinct** (`off + win` inside a node of radix below 64, at most `2^47`
slots: the slot offsets `32 (off + j)` differ by less than `2^64`). -/
theorem djA_inj {dest off win : U64} (hw : off.val + win.val ≤ 2 ^ 63) (hw2 : win.val ≤ 2 ^ 47) :
    ∀ j l, j < win.val → l < win.val → djA dest off j = djA dest off l → j = l := by
  intro j l hj hl e
  have hv : ∀ i, i < win.val → (djA dest off i).val = (dest.val + ((off.val + i) * 32) % 2 ^ 64) % 2 ^ 64 :=
    fun i hi => by
      have hiv : (⟨BitVec.ofNat 64 i⟩ : U64).val = i := by
        show (BitVec.ofNat 64 i).toNat = i
        simp only [BitVec.toNat_ofNat]; omega
      have hk : (wa off ⟨BitVec.ofNat 64 i⟩).val = off.val + i := by
        rw [wa_val, hiv, Nat.mod_eq_of_lt (by omega)]
      unfold djA slotIdx
      rw [wa_val]
      simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hk]
  have := congrArg UScalar.val e
  rw [hv j hj, hv l hl] at this
  have := dest.bv.isLt
  have : dest.bv.toNat = dest.val := rfl
  omega

/-! ## The arithmetic of `UtAr` -/

/-- **The retype's arithmetic from the decode's checks** (module docstring; x86 P3 `retype_region`), for the free
index `fi'` the decode used (`if reset then 0 else fi`), and the region's fit. -/
theorem UtArgs.arithA {s0 : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s0) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) {slot p sb fi aligned nt us dest off win : U64} {dev reset : Bool}
    (hcs : capA st s0 slot = .Untyped p sb fi dev)
    (hv : p.val % 2 ^ sb.val = 0 ∧ sb.val ≤ 47 ∧ fi.val ≤ 2 ^ sb.val)
    (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) :
    (dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14) ∧ aligned.val % 8 = 0 ∧
      (if reset then 0#u64 else fi).val < 2 ^ sb.val ∧ p.val + (if reset then 0#u64 else fi).val ≤ aligned.val ∧
      aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val ∧
      (∀ j l, j < win.val → l < win.val → djA dest off j = djA dest off l → j = l) ∧
      (∀ j, j < win.val → CapRt.Canonical (bjA aligned (zA nt.val us) j)) ∧ p.val + 2 ^ sb.val ≤ 2 ^ 64 := by
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, -, -, eal, ⟨i2, i4, e2, e4, hwin⟩, hdv⟩ := hU
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
  have h4 := untyped.retype_size.ge4 ers
  obtain ⟨hpal, hsb47, hfi⟩ := hv
  have hpc : CapRt.Canonical p := by
    have w := CapRt.decodeF_encWf (L.mem s0 slot).bv (L.mem s0 (wa slot 8#u64)).bv
    have e : CapRt.decodeF (L.mem s0 slot).bv (L.mem s0 (wa slot 8#u64)).bv = .Untyped p sb fi dev := hcs
    rw [e] at w; exact w.1
  have hc := untyped.retype_dest.cnode (idx := idx) (dep := dep) (off := off) (win := win) hT (hx x hxm hx0)
  rw [erd, WP.spec_ok] at hc
  obtain ⟨y, hy, rd, g, b, hcy, hle⟩ := hc dest rfl
  have hr : rd.val < 64 := (RootOK.of_slot hT hy (by rw [capA_eq, hcy])).2 dest rd g b rfl
  have h63 : 2 ^ rd.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw1 : 1 ≤ win.val := by
    have := untyped.retype_dest.win1 (st := st) s0 x idx dep off win
    rw [erd, WP.spec_ok] at this; exact this dest rfl
  have hf' : (if reset then 0#u64 else fi).val ≤ 2 ^ sb.val := by
    cases reset
    · exact hfi
    · show (0#u64 : U64).val ≤ _; simp
  generalize (if reset then 0#u64 else fi) = f at eal e4 hf' ⊢
  have hsb : sb.val < 64 := by omega
  have hz : val.val < 64 := hv64
  have hi2 : i2.val = 2 ^ sb.val := by
    have := shl1_val hsb; rw [e2, WP.spec_ok] at this; exact this
  have hsubv : (core.num.U64.wrapping_sub i2 f).val = 2 ^ sb.val - f.val := by
    have hM : 2 ^ sb.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hsb
    have := hf'
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits, hi2]
    generalize 2 ^ sb.val = M at *
    omega
  have hi4 : i4.val = (2 ^ sb.val - f.val) / 2 ^ val.val := by
    rw [CapRt.shr_u64_eq _ _ (by rw [and63_of_lt hz]; exact hz)] at e4
    have e := okinj e4
    subst e
    show BitVec.toNat (_ >>> _) = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, and63_of_lt hz]
    exact congrArg (· / 2 ^ val.val) hsubv
  have hpl : p.val < 2 ^ 64 := p.bv.isLt
  have hPM : p.val + 2 ^ sb.val ≤ 2 ^ 64 := al_fit hpal (by omega) hpl
  have hw : win.val ≤ (2 ^ sb.val - f.val) / 2 ^ val.val := by rw [← hi4]; exact hwin
  obtain ⟨h1, h2, h3⟩ := region_natA p.val f.val (2 ^ sb.val) (2 ^ val.val) win.val sb.val val.val rfl rfl hpal hf'
    hw1 hw
  have hwk : win.val * 2 ^ val.val ≤ 2 ^ sb.val - f.val :=
    le_trans (Nat.mul_le_mul_right _ hw) (Nat.div_mul_le_self _ _)
  have hk : 1 * 2 ^ val.val ≤ win.val * 2 ^ val.val := Nat.mul_le_mul_right _ hw1
  have hwl : win.val ≤ win.val * 2 ^ val.val := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have hs47 : 2 ^ sb.val ≤ 2 ^ 47 := Nat.pow_le_pow_right (by norm_num) hsb47
  have hpf : (wa p f).val = p.val + f.val := by rw [wa_val, Nat.mod_eq_of_lt (by omega)]
  have hal := align_up_valA hz (by rw [hpf]; omega) eal
  rw [hpf] at hal
  rw [← hval]
  refine ⟨fun hd => ?_, ?_, by omega, by rw [hal]; exact h1, by rw [hal]; exact h3,
    djA_inj (by omega) (by omega), fun j hj => ?_, hPM⟩
  · rcases hdv hd with h | h
    · exact objects.is_frame_type.neA h
    · rw [h]; simp [fl4_abi.consts.object.Untyped]
  · have h8 : 8 ∣ 2 ^ val.val := by
      have := Nat.pow_dvd_pow 2 (show 3 ≤ val.val by omega); simpa using this
    rw [hal]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h8 (Nat.dvd_of_mod_eq_zero h2))
  · have a1 : (j + 1) * 2 ^ val.val ≤ win.val * 2 ^ val.val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at a1
    have hb := bjA_val (base := aligned) (z := val) (j := j) (by omega)
    exact canon_reg hpc hpal hsb47 (by omega) (by omega)

/-! ## The grown heap -/

/-- **The heap after the creation** (x86 P3 `extendTh`): the new objects' kind at `bjA aligned z j`, `j < win`
(none for an untyped), the old heap elsewhere. -/
noncomputable def utGrow (H : Heap) (nt us aligned win : U64) : Heap := fun q => by
  classical exact if (newKind nt.val us.val).isSome ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j
    then newKind nt.val us.val else H q

/-- A new object's size is the creation's object size. -/
theorem newKind_bitsA {n : Nat} {us : U64} {k : HKind} (h : newKind n us.val = some k) (hn : n < 15)
    (hus : us.val < 64) : k.bits = (zA n us).val := by
  have e5 : (wa us 5#u64).val = us.val + 5 := by
    rw [wa_val, show (5#u64 : U64).val = 5 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold newKind at h
  unfold zA
  interval_cases n <;> first | (simp at h; subst h; simp [HKind.bits, e5]) | (simp at h)

theorem utGrow_new {H : Heap} {nt us aligned win q : U64} {k : HKind} (hn : nt.val < 15) (hus : us.val < 64)
    (hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hq : utGrow H nt us aligned win q = some k) : H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ (zA nt.val us).val ≤ aligned.val +
        win.val * 2 ^ (zA nt.val us).val ∧ k.bits = (zA nt.val us).val) := by
  unfold utGrow at hq
  split at hq
  · rename_i hc
    obtain ⟨-, j, hj, rfl⟩ := hc
    right
    have a1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at a1
    have hk1 : 1 ≤ 2 ^ (zA nt.val us).val := Nat.one_le_two_pow
    rw [bjA_val (by omega)]
    refine ⟨fun h0 => by rw [h0] at hq; simp [newKind] at hq, by omega, by omega, newKind_bitsA hq hn hus⟩
  · exact Or.inl hq

/-- **The grown heap's `hH'` / `hHH'` / `hHn`** when no object of the heap meets `[p + f, p + 2^sb)` and the
objects lie between `p + f` and the region's end. -/
theorem utGrow.grow {H : Heap} {p sb f aligned nt us win : U64} (hn : nt.val < 15) (hus : us.val < 64)
    (hfree : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val + f.val ∨ p.val + 2 ^ sb.val ≤ q.val)
    (hA0 : p.val + f.val ≤ aligned.val) (hAw : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hPM : p.val + 2 ^ sb.val ≤ 2 ^ 64) :
    (∀ q k, utGrow H nt us aligned win q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val)) ∧
    (∀ q k, H q = some k → utGrow H nt us aligned win q = some k) ∧
    (∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k →
      utGrow H nt us aligned win (bjA aligned (zA nt.val us) j) = some k) := by
  refine ⟨fun q k hq => ?_, fun q k hq => ?_, fun j hj k hk => ?_⟩
  · rcases utGrow_new hn hus (by omega) hq with h | ⟨h0, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h0, h1, by rw [h3]; exact h2⟩
  · unfold utGrow
    split
    · rename_i hc
      obtain ⟨-, j, hj, rfl⟩ := hc
      exfalso
      have a1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val :=
        Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at a1
      have hk1 : 1 ≤ 2 ^ (zA nt.val us).val := Nat.one_le_two_pow
      have hk2 : 1 ≤ 2 ^ k.bits := Nat.one_le_two_pow
      have hb := bjA_val (base := aligned) (z := zA nt.val us) (j := j) (by omega)
      rcases hfree _ k hq with h | h <;> omega
    · exact hq
  · unfold utGrow
    rw [if_pos ⟨by rw [hk]; rfl, j, hj, rfl⟩]
    exact hk

/-- **Every new object lies inside `[p + f, p + 2^sb)`** (the hook for `RegionIn`'s retype preservation): an object
of the grown heap is an old one or lies between the free index and the end of the parent untyped's region. -/
theorem utGrow.inR {H : Heap} {p sb f aligned nt us win : U64} (hn : nt.val < 15) (hus : us.val < 64)
    (hA0 : p.val + f.val ≤ aligned.val) (hAw : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hPM : p.val + 2 ^ sb.val ≤ 2 ^ 64) :
    ∀ q k, utGrow H nt us aligned win q = some k → H q = some k ∨
      (p.val + f.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ p.val + 2 ^ sb.val) := fun q k hq => by
  rcases utGrow_new hn hus (by omega) hq with h | ⟨-, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨by omega, by rw [h3]; omega⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
