/-
P3 (aarch64, A64 P7, line `rich`, E1 part G2c): **`poolOff` and `frBase` of the whole-record witness at `w1r`**
(`RichG2.poolOff`, `RichG2.frBase`; `P3/A64WitRichRecA`).

* `rich_poolOff`: the ASID table of `w1r` is `w1`'s (entry 0 = the root pool `bwv PLb`, the rest zero), and the root pool
  is still a 4 KiB `other` object of `richH`, off every `richOS` slot and off the kernel-state nodes: its entry words are
  `PoolW` words (`BootPool.poolW`'s argument over `richH`).
* `rich_frBase`: every physical cap of `richOS` has its range below the `Large` frame `FRn` (`[FRn, FRn + 2^21)`) or
  above it (`RFd`; the `w1` caps by `capOf` / `bufC` case split, the new caps by their constants), so the `Large` frame
  cap of `newC 4` is disjoint from all of them (itself: `WithinA`); the 4 KiB `w1` frames (`RootCap.fr`) lie below every
  new range key cap, and `w1`'s own `frBase` covers the `w1` pairs.
Hypotheses: `BootLay1`, `W1W`. Named premises: none. New module (imports `A64WitRichG2A` only).
-/
import Fl4ProofsA64.P3.A64WitRichG2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-! ## Ranges: below or above the `Large` frame -/

/-- A physical cap's range is nonempty and misses `[FRn, FRn + 2^21)`: it ends below it or starts above it. -/
def RFd (c : capability.Cap) : Prop :=
  physA c = true → baseA c ≤ topA c ∧ (topA c < FRn ∨ FRn + 2 ^ 21 ≤ baseA c)

theorem rfd_np {c : capability.Cap} (h : physA c = false) : RFd c := fun h' => absurd (h.symm.trans h') (by decide)

theorem rfd_of {c : capability.Cap} {p : U64} {n : Nat} (hp : ptrA c = p) (hs : (sizeA c).val = n) (h64 : n < 64)
    (hw : p.val + 2 ^ n ≤ 2 ^ 64) (hr : p.val + 2 ^ n ≤ FRn ∨ FRn + 2 ^ 21 ≤ p.val) : RFd c := by
  intro _
  have hm := mskA_val (b := sizeA c) (by omega)
  rw [hs] at hm
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hb : baseA c = p.val := by unfold baseA; rw [hp]
  have ht : topA c = p.val + (2 ^ n - 1) := by
    unfold topA; rw [hp, wadd_val (by rw [hm]; omega), hm]
  rw [ht, hb]
  generalize 2 ^ n = M at *
  refine ⟨by omega, ?_⟩
  rcases hr with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

theorem rfd_ptr {c : capability.Cap} {n b : Nat} (hp : ptrA c = bwv n) (hn : n < 2 ^ 64) (hs : (sizeA c).val = b)
    (h64 : b < 64) (hw : n + 2 ^ b ≤ 2 ^ 64) (hr : n + 2 ^ b ≤ FRn ∨ FRn + 2 ^ 21 ≤ n) : RFd c :=
  rfd_of (p := bwv n) hp hs h64 (by rw [bwv_val hn]; exact hw) (by rw [bwv_val hn]; exact hr)

theorem base_ge {c : capability.Cap} {n m : Nat} (hp : ptrA c = bwv n) (hn : n < 2 ^ 64) (h : m ≤ n) :
    m ≤ baseA c := by
  unfold baseA; rw [hp, bwv_val hn]; exact h

set_option hygiene false in
/-- `RFd` of a concrete root cap (`physr`'s pattern with the `Large` frame in place of the RAM untyped). -/
macro "rfdtac" : tactic => `(tactic| first
  | exact rfd_np (physA_of rfl)
  | (refine rfd_of (ptrA_of rfl) (sz_th _) (by decide) (by decide) ?_; first | exact Or.inl (by decide) | exact Or.inr (by decide))
  | (refine rfd_of (ptrA_of rfl) (sz_cn _ _ _) (by decide) (by decide) ?_; first | exact Or.inl (by decide) | exact Or.inr (by decide))
  | (refine rfd_of (ptrA_of rfl) (sz_vs _ _ _) (by decide) (by decide) ?_; first | exact Or.inl (by decide) | exact Or.inr (by decide))
  | (refine rfd_of (ptrA_of rfl) (sz_ap _ _) (by decide) (by decide) ?_; first | exact Or.inl (by decide) | exact Or.inr (by decide))
  | (refine rfd_of (ptrA_of rfl) (sz_sc _) (by decide) (by decide) ?_; first | exact Or.inl (by decide) | exact Or.inr (by decide))
  | (refine rfd_of (ptrA_of rfl) (sz_pt _ _ _ _) (by decide) (by decide) ?_; first | exact Or.inl (by decide) | exact Or.inr (by decide))
  | (refine rfd_of (ptrA_of rfl) (sz_fr _ _ _ _ _ _ _) (by decide) (by decide) ?_; first | exact Or.inl (by decide) | exact Or.inr (by decide))
  | exact rfd_of (ptrA_of rfl) (sz_ut _ _ _) (by decide) (by decide) (Or.inl (by decide)))

set_option maxHeartbeats 4000000 in
theorem capOf_rfd (nc i : Nat) : RFd (capOf nc i) := by
  capsplit rfdtac

theorem bufC_rfd : RFd bufC := by rfdtac

/-! ### The new caps -/

theorem sz_c0 (p x : U64) (b : Bool) (y z : U64) : (sizeA (.Ept p x b y z)).val = 13 := by
  rw [sizeA_of rfl]
  first | exact fl4_abi.consts.bits.STAGE2_VSPACE.val_eq | (unfold fl4_abi.consts.bits.STAGE2_VSPACE; rfl)

theorem sz_c1 (p : U64) (m : Bool) (a : U64) : (sizeA (.HighVSpace p m a)).val = 13 := by
  rw [sizeA_of rfl]
  first | exact fl4_abi.consts.bits.HIGH_VSPACE.val_eq | (unfold fl4_abi.consts.bits.HIGH_VSPACE; rfl)

theorem sz_vc (p : U64) : (sizeA (.Vcpu p)).val = 12 := by
  rw [sizeA_of rfl]
  first | exact fl4_abi.consts.bits.VCPU.val_eq | (unfold fl4_abi.consts.bits.VCPU; rfl)

theorem sz_ut12 (p i : U64) (d : Bool) : (sizeA (.Untyped p 12#u64 i d)).val = 12 := by
  rw [sizeA_ut]; rfl

theorem ptrA_fr (p : U64) (sz : capability.FrameSize) (rt : U64) (dv m e : Bool) (a v : U64) :
    ptrA (.Frame p sz rt dv m e a v) = p := ptrA_of rfl

theorem new4_eq : newC 4 = .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64 := by simp [newC]

/-- The `Large` frame cap's range. -/
theorem new4_rng : baseA (newC 4) = FRn ∧ topA (newC 4) = FRn + (2 ^ 21 - 1) := by
  rw [new4_eq]
  have e21 : (21#u64 : U64).val = 21 := rfl
  have h := frame_rangeA (q := bwv FRn) (r := 3#u64) (a := 0#u64) (v := 0#u64) (bits := 21#u64)
    (sz := .Large) (d := false) (m := false) (e := false) rfl (by rw [vFR, e21]; norm_num)
  rw [vFR, e21] at h
  exact h

theorem new_lt4 {k : Nat} (hk : k < 4) : RFd (newC k) ∧ S2n ≤ baseA (newC k) := by
  interval_cases k
  · rw [show newC 0 = .Ept (bwv S2n) 0#u64 true 2#u64 0#u64 by simp [newC]]
    exact ⟨rfd_ptr (n := S2n) (b := 13) (ptrA_of rfl) (by norm_num) (sz_c0 _ _ _ _ _) (by norm_num) (by norm_num)
      (Or.inl (by norm_num)), base_ge (n := S2n) (ptrA_of rfl) (by norm_num) le_rfl⟩
  · rw [show newC 1 = .HighVSpace (bwv HWn) true 3#u64 by simp [newC]]
    exact ⟨rfd_ptr (n := HWn) (b := 13) (ptrA_of rfl) (by norm_num) (sz_c1 _ _ _) (by norm_num) (by norm_num)
      (Or.inl (by norm_num)), base_ge (n := HWn) (ptrA_of rfl) (by norm_num) (by norm_num)⟩
  · rw [show newC 2 = .PageTable (bwv T2n) true 2#u64 0#u64 by simp [newC]]
    exact ⟨rfd_ptr (n := T2n) (b := 12) (ptrA_of rfl) (by norm_num) (sz_pt _ _ _ _) (by norm_num) (by norm_num)
      (Or.inl (by norm_num)), base_ge (n := T2n) (ptrA_of rfl) (by norm_num) (by norm_num)⟩
  · rw [show newC 3 = .PageTable (bwv UPn) false 0#u64 0#u64 by simp [newC]]
    exact ⟨rfd_ptr (n := UPn) (b := 12) (ptrA_of rfl) (by norm_num) (sz_pt _ _ _ _) (by norm_num) (by norm_num)
      (Or.inl (by norm_num)), base_ge (n := UPn) (ptrA_of rfl) (by norm_num) (by norm_num)⟩

theorem vc_rfd {k : Nat} (hk : k < 2) : RFd (vcC k) ∧ S2n ≤ baseA (vcC k) := by
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · rw [show vcC 0 = .Vcpu (bwv VBn) by simp [vcC]]
    exact ⟨rfd_ptr (n := VBn) (b := 12) (ptrA_of rfl) (by norm_num) (sz_vc _) (by norm_num) (by norm_num)
      (Or.inr (by norm_num)), base_ge (n := VBn) (ptrA_of rfl) (by norm_num) (by norm_num)⟩
  · rw [show vcC 1 = .Vcpu (bwv VRn) by simp [vcC]]
    exact ⟨rfd_ptr (n := VRn) (b := 12) (ptrA_of rfl) (by norm_num) (sz_vc _) (by norm_num) (by norm_num)
      (Or.inr (by norm_num)), base_ge (n := VRn) (ptrA_of rfl) (by norm_num) (by norm_num)⟩

theorem tv_rfd : RFd tvC ∧ S2n ≤ baseA tvC :=
  ⟨rfd_ptr (n := TVn) (b := 12) (ptrA_of rfl) (by norm_num) (sz_th _) (by norm_num) (by norm_num)
    (Or.inr (by norm_num)), base_ge (n := TVn) (ptrA_of rfl) (by norm_num) (by norm_num)⟩

theorem dev_rfd : RFd devC :=
  rfd_ptr (n := DVn) (b := 12) (ptrA_of rfl) (by norm_num) (sz_ut12 _ _ _) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))

/-! ## The slots of `richOS` -/

section g2c
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

theorem w1_rfd (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ w1OS kb ib nc) : RFd (capA bst S1 y) := by
  rcases w1_capS (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
    h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · exact rfd_np physA_null
  · exact capOf_rfd nc i
  · exact capOf_rfd nc 2
  · exact capOf_rfd nc 3
  · exact bufC_rfd
  · exact rfd_np physA_null

/-- Every `richOS` cap is `RFd` or the `Large` frame cap. -/
theorem rich_rfd (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ richOS kb ib nc) :
    RFd (capA bst SR x) ∨ capA bst SR x = newC 4 := by
  rcases rcap_cases P hx with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · rw [e]; exact Or.inl (w1_rfd P hw)
  · by_cases h4 : k = 4
    · exact Or.inr (by rw [e, h4])
    · exact Or.inl (by rw [e]; exact (new_lt4 (by omega)).1)
  · exact Or.inl (by rw [e]; exact (vc_rfd hk).1)
  · exact Or.inl (by rw [e]; exact dev_rfd)
  · exact Or.inl (by rw [e]; exact rfd_np physA_null)
  · exact Or.inl (by rw [e]; exact tv_rfd.1)

/-- A range key cap of `richOS` is a `w1` cap or lies at or above `S2n`. -/
theorem rich_rk (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ richOS kb ib nc) (kz : RngKeyA (capA bst SR x)) :
    (x ∈ w1OS kb ib nc ∧ capA bst SR x = capA bst S1 x) ∨ S2n ≤ baseA (capA bst SR x) := by
  rcases rcap_cases P hx with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · exact Or.inl ⟨hw, e⟩
  · by_cases h4 : k = 4
    · exfalso; rw [e, h4, new4_eq] at kz; simp [RngKeyA, isFrA] at kz
    · exact Or.inr (by rw [e]; exact (new_lt4 (by omega)).2)
  · exact Or.inr (by rw [e]; exact (vc_rfd hk).2)
  · exfalso; rw [e] at kz; simp [RngKeyA, devC, isUtA] at kz
  · exfalso; rw [e] at kz; simp [RngKeyA, physA_null] at kz
  · exact Or.inr (by rw [e]; exact tv_rfd.2)

/-- A frame cap of `richOS` is a small `w1` frame (`RootCap.fr`) or the `Large` frame cap. -/
theorem rich_frCls (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ richOS kb ib nc)
    (fy : isFrA (capA bst SR y) = true) :
    (y ∈ w1OS kb ib nc ∧ capA bst SR y = capA bst S1 y ∧ ∃ (p rt : U64) (dv m e : Bool) (a v : U64),
      capA bst S1 y = .Frame p .Small rt dv m e a v ∧ p.val ≤ IMb) ∨ capA bst SR y = newC 4 := by
  rcases rcap_cases P hy with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · left
    refine ⟨hw, e, ?_⟩
    have rc := w1_rootCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hw
    rw [e] at fy
    revert fy
    cases h : capA bst S1 y <;> try (simp [isFrA]; done)
    rename_i p sz rt dv m e' a v
    intro _
    obtain ⟨rfl, hp⟩ := rc.fr p sz rt dv m e' a v h
    refine ⟨p, rt, dv, m, e', a, v, rfl, ?_⟩
    unfold FrPg at hp
    rcases hp with ⟨h1, h2, h3⟩ | h | h | h <;> omega
  · by_cases h4 : k = 4
    · exact Or.inr (by rw [e, h4])
    · exfalso; rw [e] at fy
      interval_cases k <;> first | exact absurd rfl h4 | (simp [newC, isFrA] at fy)
  · exfalso; rw [e] at fy; interval_cases k <;> simp [vcC, isFrA] at fy
  · exfalso; rw [e] at fy; simp [devC, isFrA] at fy
  · exfalso; rw [e] at fy; simp [isFrA] at fy
  · exfalso; rw [e] at fy; simp [tvC, isFrA] at fy

theorem small_rng {p rt a v : U64} {dv m e : Bool} (hp : p.val ≤ IMb) :
    baseA (.Frame p .Small rt dv m e a v) = p.val ∧ topA (.Frame p .Small rt dv m e a v) = p.val + 4095 := by
  have e12 : (12#u64 : U64).val = 12 := rfl
  have h := frame_rangeA (q := p) (r := rt) (a := a) (v := v) (bits := 12#u64) (sz := .Small) (d := dv) (m := m)
    (e := e) rfl (by rw [e12]; omega)
  rw [e12] at h
  have h4 : (2 : Nat) ^ 12 - 1 = 4095 := by norm_num
  rw [h4] at h
  exact h

/-! ## `frBase` -/

theorem rich_frBase (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    FrBaseApartA bst (richOS kb ib nc) SR := by
  have hF := hW.frBase
  refine ⟨?_, ?_, ?_⟩
  · intro y hy z hz fy kz
    rcases rich_frCls P hy fy with ⟨hyw, ey, p, rt, dv, m, e', a, v, hc, hp⟩ | hy4
    · rcases rich_rk P hz kz with ⟨hzw, ez⟩ | hS
      · have := hF.1 y hyw z hzw (by rw [← ey]; exact fy) (by rw [← ez]; exact kz)
        rw [ey, ez]; exact this
      · intro h
        rw [ey, hc, ptrA_fr] at h
        have := congrArg UScalar.val h
        unfold baseA at hS
        omega
    · rcases rich_rfd P hz with hR | hz4
      · intro h
        rw [hy4, new4_eq, ptrA_fr] at h
        have h1 := hR kz.1
        have := congrArg UScalar.val h
        rw [vFR] at this
        unfold baseA at h1
        omega
      · exact absurd kz.2.2 (by rw [hz4, new4_eq]; simp [isFrA])
  · intro y hy z hz fy kz
    rcases rich_frCls P hy fy with ⟨hyw, ey, p, rt, dv, m, e', a, v, hc, hp⟩ | hy4
    · rcases rich_rk P hz kz with ⟨hzw, ez⟩ | hS
      · have := hF.2.1 y hyw z hzw (by rw [← ey]; exact fy) (by rw [← ez]; exact kz)
        rw [ey, ez]; exact this
      · obtain ⟨b1, t1⟩ := small_rng (p := p) (rt := rt) (a := a) (v := v) (dv := dv) (m := m) (e := e') hp
        rw [ey, hc, b1, t1]
        rintro ⟨c1, c2⟩
        omega
    · rcases rich_rfd P hz with hR | hz4
      · have h1 := hR kz.1
        rw [hy4, new4_rng.1, new4_rng.2]
        rintro ⟨c1, c2⟩
        omega
      · exact absurd kz.2.2 (by rw [hz4, new4_eq]; simp [isFrA])
  · intro y hy p rt mp e asid va hc z hz pz
    have fy : isFrA (capA bst SR y) = true := by rw [hc]; rfl
    have hy4 : capA bst SR y = newC 4 := by
      rcases rich_frCls P hy fy with ⟨hyw, ey, p0, rt0, dv0, m0, e0, a0, v0, hc0, -⟩ | h
      · exfalso
        have := hc.symm.trans (ey.trans hc0)
        cases this
      · exact h
    rcases rich_rfd P hz with hR | hz4
    · have h1 := hR pz
      left
      unfold DisjA
      rw [hy4, new4_rng.1, new4_rng.2]
      omega
    · right; right
      unfold WithinA
      rw [hy4, hz4]
      exact ⟨le_refl _, le_refl _⟩

/-! ## `poolOff` -/

/-- **The ASID table of `w1r`**: entry 0 the root pool, the rest zero. -/
theorem rich_asidW (P : BootLay1 kb ib nc) {hi : U64} (hh : hi.val < 128) :
    bL.mem SR (atAF kb hi) = if hi.val = 0 then bwv PLb else 0#u64 := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  have hk := P.w0.kbw
  have v := atAF_valA (kb := kb) hk hh
  rw [richMem (by show (atAF kb hi).val % 8 = 0; rw [v]; have := P.w0.kb64; omega), richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  show w1vFM nc _ _ = _
  rw [w1vFM_out (by omega)]
  exact w1v_asidW (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hh

/-- **The root pool's entry words are `PoolW` words over `richH`** (`BootPool.poolW`'s proof). -/
theorem rich_poolW (P : BootLay1 kb ib nc) (asid : U64) :
    PoolW bst (richH kb ib nc) (richZA kb ib nc).Cs (richOS kb ib nc) SR
      (wa (bwv PLb) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) := by
  have hH := richH_ok P
  have W := w1_pool (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have hobj : richH kb ib nc (bwv PLb) = some (.other 12) := richH_of_w1 P W.obj
  have hks : RegionOffNodes bst (richZA kb ib nc).Cs SR (bwv PLb).val ((bwv PLb).val + 4096) :=
    ⟨fun c hc => W.ks.1 c hc, W.ks.2⟩
  have hos : ∀ y ∈ richOS kb ib nc, y.val + 32 ≤ (bwv PLb).val ∨ (bwv PLb).val + 4096 ≤ y.val := by
    intro y hy
    rcases hy with hy | ⟨i, hi, rfl⟩
    · exact W.os y hy
    · rw [slotIdx_val (by rw [vTV]; norm_num) hi, vTV, vPL]; omega
  have hp := hH.align (bwv PLb) _ hobj
  have hf := hH.fits (bwv PLb) _ hobj
  simp only [HKind.bits] at hp hf
  have h4 : (2 : Nat) ^ 12 = 4096 := by norm_num
  rw [h4] at hp hf
  generalize bwv PLb = p at hobj hks hos hp hf ⊢
  have ha := and511 asid
  have hm := mul8_val (and511 asid)
  have hv : (wa (p) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)).val =
      (p).val + (asid &&& 511#u64).val * 8 := by
    rw [wadd_val (by rw [hm]; omega), hm]
  have hal : Aligned (wa (p) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) := by
    show _ % 8 = 0; rw [hv]; omega
  refine ⟨hal, ⟨hal, p, _, hobj, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), ?_⟩, ?_, fun y hy hyb => ?_,
    RegionOffNodes.sub hks (by omega) (by omega) (by omega)⟩
  · unfold InObj; simp only [HKind.bits, h4]; rw [hv]; omega
  · rintro ⟨-, q, k, hq, hk, hin⟩
    have hne : q ≠ p := by
      rintro rfl
      rw [hobj] at hq
      cases hq
      rcases hk with h | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
    obtain ⟨i1, i2⟩ := hin
    have g := hH.disj q k (p) _ hq hobj hne
    rw [show (HKind.other 12).bits = 12 from rfl, h4] at g
    omega
  · rw [hv] at hyb
    rcases hos y hy with g | g <;> omega

/-- **`PoolOff` at `w1r`.** -/
theorem rich_poolOff (P : BootLay1 kb ib nc) :
    PoolOff bst (richH kb ib nc) (richZA kb ib nc).Cs (richOS kb ib nc) SR := fun i => by
  rw [vspace.asid_table.eq]
  refine (WP.spec_ok _).2 fun h asid => ?_
  have e : bL.mem SR (wa kb (AtOff i)) = if (i &&& 127#u64).val = 0 then bwv PLb else 0#u64 :=
    rich_asidW P (and127_lt i)
  have h' : bL.mem SR (wa kb (AtOff i)) ≠ 0#u64 := h
  have hv : bL.mem SR (wa kb (AtOff i)) = bwv PLb := by
    rw [e] at h' ⊢
    by_cases c : (i &&& 127#u64).val = 0
    · simp [c]
    · rw [if_neg c] at h'; exact absurd rfl h'
  show PoolW bst (richH kb ib nc) (richZA kb ib nc).Cs (richOS kb ib nc) SR
    (wa (bL.mem SR (wa kb (AtOff i))) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64))
  rw [hv]
  exact rich_poolW P asid

end g2c

end

end Fl4ProofsA64.P3.Wit
