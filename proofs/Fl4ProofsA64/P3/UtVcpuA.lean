/-
P3 (aarch64, A64-P3 Untyped W4 leaf; Architect 21:51Z D7): **a retyped VCPU**. `vcpu::init` on a zeroed VCPU leaves
exactly the words of `fl4_vcpu_init default_vcpu` (`Ext/ARMVCPURun`).

* **`utVcpu_specA`**: the spec's 64-register view of `fl4VcpuInit defaultVcpu`: `utVcpuWordA`.
* **`ut_freshVcpuA`**: `vcpu::init` writes only in the VCPU's 4 KiB; after it the header words (`TCB`, `OWNER_CPU`,
  `VPPI_MASKED`, `RUN_CALLER`, `RUN_OFFSET`, `RUN_OUT_MASK`) are zero (`utVcpu_headerA`) and register word `i` is the
  spec's register `i`: all 70 words (S4's required form, Architect 22:56Z).

A standalone leaf: it reads no joint record. S4 consumes it when it adds the register-image relation.

Premise [P] (`hP`, S4's `VcpuPlatAgreeA` at the backend state): `vcpu_midr`, `vcpu_vgic_vtr` and `vcpu_gic_version`
agree with `fl4A64Platform` and `config_ARM_GIC_V3`. Hypotheses: the VCPU's 4 KiB are zero, aligned and do not wrap.
New definitions and lemmas only.
-/
import Fl4ProofsA64.P3.UtSpecA
import Fl4ProofsA64.P1.QueueReset
import Fl4ProofsA64.P1.MdbA64
import Fl4ProofsA64.P1.QueueInv
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec side -/

/-- A register write truncates the VGIC `HCR` to 32 bits. -/
def utRegTruncA (j : Nat) (w : Word) : Word :=
  if j = vrVgicHcr then ucast 64 (ucast 32 w) else w

theorem utToEnum_injA : ∀ i < 25, ∀ j < 25, VCPUReg.toEnum i = VCPUReg.toEnum j → i = j := by decide

/-- Reading after writing a VCPU register other than `VGIC_VMCR` (36, whose width S4's Delta 1 changes;
`vcpu::init` does not write it). -/
theorem utRegGet_setA (v : Vcpu) (i j : Nat) (hi : i < 64) (hj : j < 64) (hj36 : j ≠ 36) (w : Word) :
    fl4VcpuRegGet (fl4VcpuRegSet j w v) i = if i = j then utRegTruncA j w else fl4VcpuRegGet v i := by
  have e35 : vrVgicHcr = 35 := rfl
  have e36 : vrVgicVmcr = 36 := rfl
  have e48 : vrVgicLr0 = 48 := rfl
  unfold fl4VcpuRegGet fl4VcpuRegSet utRegTruncA
  rw [e35, e48]
  have hj36' : ¬ j = vrVgicVmcr := by rw [e36]; exact hj36
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    by_cases h25 : i < 25
    · simp only [h25, ↓reduceIte, show ¬ i = 35 by omega, Function.update_self]
    by_cases h35 : i = 35
    · subst h35; simp
    have h36 : ¬ i = vrVgicVmcr := by rw [e36]; exact hj36
    by_cases h48 : 48 ≤ i
    · simp only [h25, h35, h36, h48, hi, and_self, ↓reduceIte, Function.update_self]
    simp only [h25, h35, h36, h48, hi, false_and, ↓reduceIte, ↓reduceDIte, Function.update_self]
  rw [ite_eq_right hij]
  by_cases hj25 : j < 25
  · simp only [hj25, ↓reduceIte]
    by_cases h25 : i < 25
    · have hne : VCPUReg.toEnum i ≠ VCPUReg.toEnum j := fun h => hij (utToEnum_injA i h25 j hj25 h)
      simp only [h25, ↓reduceIte, Function.update_of_ne hne]
    · simp only [h25, ↓reduceIte]
  simp only [hj25, ↓reduceIte]
  by_cases hj35 : j = 35
  · subst hj35
    simp only [↓reduceIte, hij]
  simp only [hj35, hj36', ↓reduceIte]
  by_cases hj48 : 48 ≤ j
  · simp only [hj48, hj, and_self, ↓reduceIte]
    by_cases h25 : i < 25
    · simp only [h25, ↓reduceIte]
    by_cases h35 : i = 35
    · subst h35; simp
    by_cases h36 : i = 36
    · subst h36; simp
    by_cases h48 : 48 ≤ i
    · have hne : i - 48 ≠ j - 48 := by omega
      simp only [h25, h35, h36, h48, hi, and_self, ↓reduceIte, Function.update_of_ne hne]
    simp only [h25, h35, h36, h48, false_and, ↓reduceIte]
  simp only [hj48, false_and, hj, ↓reduceIte, ↓reduceDIte]
  by_cases h25 : i < 25
  · simp only [h25, ↓reduceIte]
  by_cases h35 : i = 35
  · subst h35; simp
  by_cases h36 : i = 36
  · subst h36
    have hne36 : (36 : Fin 64) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
    simp [Function.update_of_ne hne36]
  by_cases h48 : 48 ≤ i
  · simp only [h25, h35, h36, h48, hi, and_self, ↓reduceIte]
  have hne : (⟨i, hi⟩ : Fin 64) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
  simp only [h25, h35, h36, h48, hi, false_and, ↓reduceIte, ↓reduceDIte, Function.update_of_ne hne]

/-- The registers of `default_vcpu` other than `SCTLR` and the VGIC `HCR` (both overwritten by the init) are zero. -/
theorem utRegGet_defaultA (i : Nat) (hi : i < 64) (h0 : i ≠ 0) (h35 : i ≠ 35) :
    fl4VcpuRegGet defaultVcpu i = 0 := by
  interval_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h35 | rfl

/-- The VCPU after the six register writes of `vcpu::init`, before the status sync. -/
def utVcpuPreA : Vcpu :=
  let v := fl4VcpuRegSet vrSctlr sctlrEl1Default defaultVcpu
  let v := fl4VcpuRegSet vrVmpidr vmpidrDefault v
  let v := fl4VcpuRegSet vrVpidr fl4A64Platform.vcpuMidr v
  let v := fl4VcpuRegSet vrHcr hcrForced1 v
  let v := fl4VcpuRegSet vrVgicHcr (1 ||| if fl4GicV3 then (1 <<< 11) else 0) v
  fl4VcpuRegSet vrVgicVtr abiVgicVtr v

/-- The VGIC `HCR` word of a new VCPU. -/
def utVgicHcrA : Word := if fl4GicV3 then 0x801 else 0x1

/-- The registers before the sync. -/
def utVcpuPreWordA (i : Nat) : Word :=
  if i = 0 then sctlrEl1Default else if i = 15 then vmpidrDefault else if i = 25 then fl4A64Platform.vcpuMidr
  else if i = 26 then hcrForced1 else if i = 34 then abiVgicVtr else if i = 35 then utVgicHcrA else 0

theorem utVcpuPre_getA (i : Nat) (hi : i < 64) : fl4VcpuRegGet utVcpuPreA i = utVcpuPreWordA i := by
  have e0 : vrSctlr = 0 := rfl
  have e15 : vrVmpidr = 15 := rfl
  have e25 : vrVpidr = 25 := rfl
  have e26 : vrHcr = 26 := rfl
  have e34 : vrVgicVtr = 34 := rfl
  have e35 : vrVgicHcr = 35 := rfl
  have hg : ucast 64 (ucast 32 (1 ||| if fl4GicV3 then (1 <<< 11) else 0 : Word)) = utVgicHcrA := by
    unfold utVgicHcrA; cases fl4GicV3 <;> rfl
  unfold utVcpuPreA utVcpuPreWordA
  simp only [e0, e15, e25, e26, e34, e35]
  rw [utRegGet_setA _ i 34 hi (by omega) (by omega), utRegGet_setA _ i 35 hi (by omega) (by omega),
    utRegGet_setA _ i 26 hi (by omega) (by omega), utRegGet_setA _ i 25 hi (by omega) (by omega),
    utRegGet_setA _ i 15 hi (by omega) (by omega), utRegGet_setA _ i 0 hi (by omega) (by omega)]
  simp only [utRegTruncA, e35]
  by_cases h34 : i = 34
  · subst h34; simp
  by_cases h35 : i = 35
  · subst h35
    simp (config := { decide := true }) only [↓reduceIte]
    exact hg
  by_cases h26 : i = 26
  · subst h26; simp
  by_cases h25 : i = 25
  · subst h25; simp
  by_cases h15 : i = 15
  · subst h15; simp
  by_cases h0 : i = 0
  · subst h0; simp
  simp only [h34, h35, h26, h25, h15, h0, ↓reduceIte]
  exact utRegGet_defaultA i hi h0 h35

/-- `2^n - 1` as a word. -/
def utOnesA (n : Nat) : Word := BitVec.ofNat 64 (2 ^ n - 1)

theorem utOnes_stepA : ∀ n < 16, utOnesA n ||| ((1 : Word) <<< n) = utOnesA (n + 1) := by decide

theorem utVgicHcr_bitsA :
    utVgicHcrA &&& 2 = 0 ∧ utVgicHcrA &&& 4 = 0 ∧ utVgicHcrA &&& 8 = 0 ∧ utVgicHcrA &&& 16 = 0 ∧
      utVgicHcrA &&& 32 = 0 ∧ utVgicHcrA &&& 64 = 0 ∧ utVgicHcrA &&& 128 = 0 := by
  unfold utVgicHcrA; cases fl4GicV3 <;> decide

/-- **The register words of a new VCPU** with `lrs` list registers in use. -/
def utVcpuWordA (lrs i : Nat) : Word := if i = 39 then utOnesA lrs else utVcpuPreWordA i

theorem fl4NumLrs_leA : fl4NumLrs ≤ 16 := by
  unfold fl4NumLrs
  dsimp only
  split_ifs <;> omega

theorem utSync_getA (v : Vcpu) (lrs : Nat) (hl : lrs ≤ 16) (g : Bool)
    (hv : ∀ i < 64, fl4VcpuRegGet v i = utVcpuPreWordA i) (i : Nat) (hi : i < 64) :
    fl4VcpuRegGet (syncVgicStatus v lrs g) i = utVcpuWordA lrs i := by
  let step := fun (acc : Word × Word × Nat × Bool) (i : Nat) =>
    let (elrsr, eisr, valid, pend) := acc
    let (state, hw, eoi) := lrFields (fl4VcpuRegGet v (vrVgicLr0 + i)) g
    if state = 0 ∧ (hw ≠ 0 ∨ eoi = 0) then (elrsr ||| ((1 <<< i : Nat) : Word), eisr, valid, pend)
    else if state = 0 ∧ hw = 0 ∧ eoi ≠ 0 then (elrsr, eisr ||| ((1 <<< i : Nat) : Word), valid, pend)
    else (elrsr, eisr, valid + 1, pend || decide (state = 1))
  have hlr : ∀ k < lrs, fl4VcpuRegGet v (vrVgicLr0 + k) = 0 := by
    intro k hk
    have e48 : vrVgicLr0 = 48 := rfl
    rw [e48, hv _ (by omega)]
    unfold utVcpuPreWordA
    simp only [show ¬ 48 + k = 0 by omega, show ¬ 48 + k = 15 by omega, show ¬ 48 + k = 25 by omega,
      show ¬ 48 + k = 26 by omega, show ¬ 48 + k = 34 by omega, show ¬ 48 + k = 35 by omega, ↓reduceIte]
  have hf : ∀ n ≤ lrs, (List.range n).foldl step (0, 0, 0, false) = (utOnesA n, 0, 0, false) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      have hz : lrFields (0 : Word) g = (0, 0, 0) := by cases g <;> rfl
      simp only [List.foldl_cons, List.foldl_nil, step, hlr n (by omega), hz, ne_eq, not_true_eq_false, false_or,
        and_self, ↓reduceIte]
      rw [(show ∀ m < 16, utOnesA m ||| ((1 <<< m : Nat) : Word) = utOnesA (m + 1) by decide) n (by omega)]
  have hh : fl4VcpuRegGet v vrVgicHcr = utVgicHcrA := by
    rw [show vrVgicHcr = 35 from rfl, hv 35 (by omega)]; rfl
  have hm : fl4VcpuRegGet v vrVgicVmcr = 0 := by
    rw [show vrVgicVmcr = 36 from rfl, hv 36 (by omega)]; rfl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := utVgicHcr_bitsA
  have e : syncVgicStatus v lrs g =
      fl4VcpuRegSet vrVgicMisr 0 (fl4VcpuRegSet vrVgicEisr 0 (fl4VcpuRegSet vrVgicElrsr (utOnesA lrs) v)) := by
    unfold syncVgicStatus
    dsimp only
    generalize hr : List.foldl _ _ _ = r
    obtain rfl : r = (utOnesA lrs, 0, 0, false) := hr.symm.trans (hf lrs (le_refl _))
    simp only [hh, hm, b1, b2, b3, b4, b5, b6, b7, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
      decide_false, Bool.false_eq_true, BitVec.or_self]
  rw [e, show vrVgicMisr = 37 from rfl, show vrVgicEisr = 38 from rfl, show vrVgicElrsr = 39 from rfl,
    utRegGet_setA _ i 37 hi (by omega) (by omega), utRegGet_setA _ i 38 hi (by omega) (by omega),
    utRegGet_setA _ i 39 hi (by omega) (by omega), hv i hi]
  unfold utVcpuWordA
  have t37 : ∀ w : Word, utRegTruncA 37 w = w := fun w => ite_eq_right (by decide)
  have t38 : ∀ w : Word, utRegTruncA 38 w = w := fun w => ite_eq_right (by decide)
  have t39 : ∀ w : Word, utRegTruncA 39 w = w := fun w => ite_eq_right (by decide)
  simp only [t37, t38, t39]
  by_cases h37 : i = 37
  · subst h37; rfl
  by_cases h38 : i = 38
  · subst h38; rfl
  simp only [h37, h38, ↓reduceIte]

/-- **The spec's register view of a new VCPU.** -/
theorem utVcpu_specA (i : Nat) (hi : i < 64) :
    fl4VcpuRegGet (fl4VcpuInit defaultVcpu) i = utVcpuWordA fl4NumLrs i := by
  have e : ∀ j, fl4VcpuRegGet (fl4VcpuInit defaultVcpu) j =
      fl4VcpuRegGet (syncVgicStatus
        { utVcpuPreA with vcpuExt :=
            { utVcpuPreA.vcpuExt with ownerCpu := 0, runCaller := none, runOffset := 0, runOutMask := 0 } }
        fl4NumLrs fl4GicV3) j := fun _ => rfl
  rw [e]
  exact utSync_getA _ _ fl4NumLrs_leA _ (fun k hk => (show fl4VcpuRegGet _ k = fl4VcpuRegGet utVcpuPreA k from rfl).trans
    (utVcpuPre_getA k hk)) i hi

/-- The header fields of a new VCPU, which FL4's words `0x00..0x28` encode as zero. -/
theorem utVcpu_headerA :
    (fl4VcpuInit defaultVcpu).vcpuTcb = none ∧ (fl4VcpuInit defaultVcpu).vcpuExt.ownerCpu = 0 ∧
      (fl4VcpuInit defaultVcpu).vcpuVppiMasked = (fun _ => false) ∧
      (fl4VcpuInit defaultVcpu).vcpuExt.runCaller = none ∧ (fl4VcpuInit defaultVcpu).vcpuExt.runOffset = 0 ∧
      (fl4VcpuInit defaultVcpu).vcpuExt.runOutMask = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The FL4 side -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- Byte offset `K` of the VCPU at `vc`. -/
def utAtA (vc : U64) (K : Nat) : U64 := wa vc ⟨BitVec.ofNat 64 K⟩

theorem utAt_valA {vc : U64} {K : Nat} (hf : vc.val + 4096 ≤ 2 ^ 64) (hK : K < 4096) :
    (utAtA vc K).val = vc.val + K := by
  have hk : (⟨BitVec.ofNat 64 K⟩ : U64).val = K := by
    show (BitVec.ofNat 64 K).toNat = K
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold utAtA
  rw [wa_valP, hk, Nat.mod_eq_of_lt (by omega)]

theorem utAt_alA {vc : U64} {K : Nat} (hal : vc.val % 8 = 0) (hf : vc.val + 4096 ≤ 2 ^ 64) (hK : K < 4096)
    (h8 : K % 8 = 0) : Aligned (utAtA vc K) := by
  show (utAtA vc K).val % 8 = 0
  rw [utAt_valA hf hK]; omega

/-- Read after write, at offsets of one VCPU. -/
theorem utAt_wrA {vc : U64} (hal : vc.val % 8 = 0) (hf : vc.val + 4096 ≤ 2 ^ 64) (s : S) (v : U64) {K K' : Nat}
    (hK : K < 4096) (h8 : K % 8 = 0) (hK' : K' < 4096) (h8' : K' % 8 = 0) :
    L.mem (L.wr s (utAtA vc K) v) (utAtA vc K') = if K = K' then v else L.mem s (utAtA vc K') := by
  rw [LawfulStore.mem_wr_val (utAt_alA hal hf hK h8) (utAt_alA hal hf hK' h8'), utAt_valA hf hK, utAt_valA hf hK']
  by_cases h : K = K'
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem utAt_ofA {vc k : U64} {K : Nat} (h : k.val = K) : wa vc k = utAtA vc K := by
  unfold utAtA
  congr 1
  apply UScalar.eq_of_val_eq
  show k.val = (BitVec.ofNat 64 K).toNat
  have : k.val < 2 ^ 64 := k.bv.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem ut_reg_addrA (vc idx : U64) (hi : idx.val < 64) :
    vcpu.reg_addr vc idx = ok (utAtA vc (64 + 8 * idx.val)) := by
  have h64 : (vcpu.REGS).val = 64 := by simp [vcpu.REGS]
  have hm : (core.num.U64.wrapping_mul idx 8#u64).val = 8 * idx.val := by
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
  unfold vcpu.reg_addr utAtA
  simp only [lift, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  simp only [wa_valP, h64, hm]
  have : (⟨BitVec.ofNat 64 (64 + 8 * idx.val)⟩ : U64).val = 64 + 8 * idx.val := by
    show (BitVec.ofNat 64 (64 + 8 * idx.val)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [this]
  have : vc.val < 2 ^ 64 := vc.bv.isLt
  omega

theorem ut_reg_setA (s : S) (vc idx v : U64) (hi : idx.val < 64) :
    vcpu.reg_set st s vc idx v = ok (L.wr s (utAtA vc (64 + 8 * idx.val)) v) := by
  unfold vcpu.reg_set
  rw [ut_reg_addrA vc idx hi, bind_ok, L.write_eq]

theorem ut_reg_getA (s : S) (vc idx : U64) (hi : idx.val < 64) :
    vcpu.reg_get st s vc idx = ok (L.mem s (utAtA vc (64 + 8 * idx.val))) := by
  unfold vcpu.reg_get
  rw [ut_reg_addrA vc idx hi, bind_ok, L.read_eq]

/-- The list-register scan over zero registers: every register in use is empty. -/
theorem ut_sync_loopA (s : S) (vc lrs : U64) (g : Bool) (hl : lrs.val ≤ 16)
    (hz : ∀ k < lrs.val, L.mem s (utAtA vc (64 + 8 * (48 + k))) = 0#u64) :
    vcpu.sync_vgic_status_loop st s vc lrs g 0#u64 0#u64 0#u64 false 0#u64 ⦃ r =>
      r.1.bv = utOnesA lrs.val ∧ r.2.1 = 0#u64 ∧ r.2.2.1 = 0#u64 ∧ r.2.2.2 = false ⦄ := by
  unfold vcpu.sync_vgic_status_loop
  refine loop.spec_decr_nat (measure := fun x => lrs.val - x.2.2.2.2.val)
    (inv := fun x => x.2.2.2.2.val ≤ lrs.val ∧ x.1.bv = utOnesA x.2.2.2.2.val ∧ x.2.1 = 0#u64 ∧
      x.2.2.1 = 0#u64 ∧ x.2.2.2.1 = false) _ _ _ ?_ ?_
  rotate_left
  · exact ⟨Nat.zero_le _, rfl, rfl, rfl, rfl⟩
  rintro ⟨e, ei, vl, hp, i⟩ ⟨hi, he, hei, hvl, hhp⟩
  simp only at hi he hei hvl hhp ⊢
  subst hei hvl hhp
  unfold vcpu.sync_vgic_status_loop.body
  by_cases hlt : i < lrs
  · rw [ite_eq_left hlt]
    have hlt' : i.val < lrs.val := hlt
    have hL : (fl4_abi.consts.vcpu_reg.VGIC_LR0).val = 48 := by simp [fl4_abi.consts.vcpu_reg.VGIC_LR0]
    have hidx : (core.num.U64.wrapping_add fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val = 48 + i.val := by
      rw [wa_valP, hL]; omega
    simp only [lift, bind_ok]
    rw [ut_reg_getA s vc _ (by omega), bind_ok, hidx, hz i.val hlt']
    have hs : ∀ n : I32, 0 ≤ n.val → n.val < 64 → ((0#u64 : U64) >>> n : Result U64) = ok 0#u64 := by
      intro n h0 h1
      have : ((0#u64 : U64) >>> n : Result U64) ⦃ z => z = 0#u64 ⦄ := by
        step as ⟨z, hz1, hz2⟩
        apply UScalar.eq_of_val_eq
        simp [hz1]
      obtain ⟨z, ez, hz0⟩ := spec_exists_dut this
      rw [ez, hz0]
    have hf : (if g then (do
          let i2 ← (0#u64 : U64) >>> 62#i32
          let i4 ← (0#u64 : U64) >>> 61#i32
          let i6 ← (0#u64 : U64) >>> 41#i32
          ok (i2 &&& 3#u64, i4 &&& 1#u64, i6 &&& 1#u64))
        else (do
          let i2 ← (0#u64 : U64) >>> 28#i32
          let i4 ← (0#u64 : U64) >>> 31#i32
          let i6 ← (0#u64 : U64) >>> 19#i32
          ok (i2 &&& 3#u64, i4 &&& 1#u64, i6 &&& 1#u64))) = ok (0#u64, 0#u64, 0#u64) := by
      cases g <;>
        simp only [Bool.false_eq_true, ↓reduceIte, hs 62#i32 (by decide) (by decide),
          hs 61#i32 (by decide) (by decide), hs 41#i32 (by decide) (by decide), hs 28#i32 (by decide) (by decide),
          hs 31#i32 (by decide) (by decide), hs 19#i32 (by decide) (by decide), bind_ok] <;> rfl
    rw [hf]
    simp only [bind_ok, uncurry_apply_pair]
    have h64 : i.val < 64 := by omega
    obtain ⟨sh, esh, hsh⟩ : ∃ sh : U64, (1#u64 <<< i : Result U64) = ok sh ∧ sh.bv = (1 : Word) <<< i.val := by
      have : (1#u64 <<< i : Result U64) ⦃ z => z.bv = (1 : Word) <<< i.val ⦄ := by
        step as ⟨z, hz1, hz2⟩
        exact hz2
      exact spec_exists_dut this
    obtain ⟨i1, ei1, hi1⟩ := spec_exists_dut (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
    have hi1v : i1.val = i.val + 1 := by simpa using hi1
    have h0ne : ((0#u64 : U64) != 0#u64) = false := rfl
    simp only [↓reduceIte, h0ne, Bool.false_eq_true, esh, bind_ok, ei1, uncurry_apply_pair, WP.spec_ok]
    refine ⟨⟨by omega, ?_, by trivial, by trivial, by trivial⟩, by omega⟩
    rw [hi1v, ← utOnes_stepA i.val (by omega), ← he, ← hsh]
    rfl
  · rw [ite_eq_right hlt, WP.spec_ok]
    have : i.val = lrs.val := by have : ¬ i.val < lrs.val := hlt; omega
    exact ⟨by rw [he, this], rfl, rfl, rfl⟩

/-- `sync_vgic_status` on a VCPU whose list registers and `VMCR` are zero and whose `HCR` is a new VCPU's. -/
theorem ut_sync_statusA (s : S) (vc lrs : U64) (g : Bool) (hl : lrs.val ≤ 16)
    (hz : ∀ k < lrs.val, L.mem s (utAtA vc (64 + 8 * (48 + k))) = 0#u64)
    (hh : (L.mem s (utAtA vc (64 + 8 * 35))).bv = utVgicHcrA)
    (hm : L.mem s (utAtA vc (64 + 8 * 36)) = 0#u64) :
    ∃ el : U64, el.bv = utOnesA lrs.val ∧ vcpu.sync_vgic_status st s vc lrs g =
      ok (L.wr (L.wr (L.wr s (utAtA vc (64 + 8 * 39)) el) (utAtA vc (64 + 8 * 38)) 0#u64)
        (utAtA vc (64 + 8 * 37)) 0#u64) := by
  obtain ⟨⟨el, ei, vl, hp⟩, eloop, h1, h2, h3, h4⟩ := spec_exists_dut (ut_sync_loopA (st := st) s vc lrs g hl hz)
  simp only at h1 h2 h3 h4
  subst h2 h3 h4
  refine ⟨el, h1, ?_⟩
  have hv35 : (fl4_abi.consts.vcpu_reg.VGIC_HCR).val = 35 := by simp [fl4_abi.consts.vcpu_reg.VGIC_HCR]
  have hv36 : (fl4_abi.consts.vcpu_reg.VGIC_VMCR).val = 36 := by simp [fl4_abi.consts.vcpu_reg.VGIC_VMCR]
  have hv37 : (fl4_abi.consts.vcpu_reg.VGIC_MISR).val = 37 := by simp [fl4_abi.consts.vcpu_reg.VGIC_MISR]
  have hv38 : (fl4_abi.consts.vcpu_reg.VGIC_EISR).val = 38 := by simp [fl4_abi.consts.vcpu_reg.VGIC_EISR]
  have hv39 : (fl4_abi.consts.vcpu_reg.VGIC_ELRSR).val = 39 := by simp [fl4_abi.consts.vcpu_reg.VGIC_ELRSR]
  have hcr : L.mem s (utAtA vc (64 + 8 * 35)) = ⟨utVgicHcrA⟩ := by
    rw [UScalar.eq_equiv_bv_eq]; exact hh
  unfold vcpu.sync_vgic_status
  rw [eloop]
  simp only [bind_ok, uncurry_apply_pair]
  rw [ut_reg_getA s vc _ (by omega), bind_ok, ut_reg_getA s vc _ (by omega), bind_ok, hv35, hv36, hcr, hm]
  have key : ∀ k : Std.U64 → Result S,
      (do
        let misr ←
          if (0#u64 : U64) != 0#u64 then do
            let i ← (1#u64 <<< 0#i32 : Result U64)
            ok (0#u64 ||| i)
          else ok 0#u64
        let i ← (1#u64 <<< 1#i32 : Result U64)
        let i1 ← lift ((⟨utVgicHcrA⟩ : U64) &&& i)
        let misr1 ←
          if i1 != 0#u64 then if (0#u64 : U64) <= 1#u64 then ok (misr ||| i) else ok misr else ok misr
        let i2 ← (1#u64 <<< 2#i32 : Result U64)
        let i3 ← lift ((⟨utVgicHcrA⟩ : U64) &&& i2)
        let misr2 ←
          if i3 != 0#u64 then do
            let i4 ← ((⟨utVgicHcrA⟩ : U64) >>> 27#i32 : Result U64)
            let i5 ← lift (i4 &&& 31#u64)
            if i5 != 0#u64 then ok (misr1 ||| i2) else ok misr1
          else ok misr1
        let i4 ← (1#u64 <<< 3#i32 : Result U64)
        let i5 ← lift ((⟨utVgicHcrA⟩ : U64) &&& i4)
        let misr3 ←
          if i5 != 0#u64 then if false then ok misr2 else ok (misr2 ||| i4) else ok misr2
        let i6 ← (1#u64 <<< 4#i32 : Result U64)
        let i7 ← lift ((⟨utVgicHcrA⟩ : U64) &&& i6)
        let misr4 ←
          if i7 != 0#u64 then do
            let i8 ← (1#u64 <<< 0#i32 : Result U64)
            let i9 ← lift ((0#u64 : U64) &&& i8)
            if i9 != 0#u64 then ok (misr3 ||| i6) else ok misr3
          else ok misr3
        let i8 ← (1#u64 <<< 5#i32 : Result U64)
        let i9 ← lift ((⟨utVgicHcrA⟩ : U64) &&& i8)
        let misr5 ←
          if i9 != 0#u64 then do
            let i10 ← (1#u64 <<< 0#i32 : Result U64)
            let i11 ← lift ((0#u64 : U64) &&& i10)
            if i11 = 0#u64 then ok (misr4 ||| i8) else ok misr4
          else ok misr4
        let i10 ← (1#u64 <<< 6#i32 : Result U64)
        let i11 ← lift ((⟨utVgicHcrA⟩ : U64) &&& i10)
        let misr6 ←
          if i11 != 0#u64 then do
            let i12 ← lift ((0#u64 : U64) &&& i)
            if i12 != 0#u64 then ok (misr5 ||| i10) else ok misr5
          else ok misr5
        let i12 ← (1#u64 <<< 7#i32 : Result U64)
        let i13 ← lift ((⟨utVgicHcrA⟩ : U64) &&& i12)
        let misr7 ←
          if i13 != 0#u64 then do
            let i14 ← lift ((0#u64 : U64) &&& i)
            if i14 = 0#u64 then ok (misr6 ||| i12) else ok misr6
          else ok misr6
        k misr7) = k 0#u64 := by
    intro k
    have s0 : (1#u64 <<< 0#i32 : Result U64) = ok 1#u64 := rfl
    have s1 : (1#u64 <<< 1#i32 : Result U64) = ok 2#u64 := rfl
    have s2 : (1#u64 <<< 2#i32 : Result U64) = ok 4#u64 := rfl
    have s3 : (1#u64 <<< 3#i32 : Result U64) = ok 8#u64 := rfl
    have s4 : (1#u64 <<< 4#i32 : Result U64) = ok 16#u64 := rfl
    have s5 : (1#u64 <<< 5#i32 : Result U64) = ok 32#u64 := rfl
    have s6 : (1#u64 <<< 6#i32 : Result U64) = ok 64#u64 := rfl
    have s7 : (1#u64 <<< 7#i32 : Result U64) = ok 128#u64 := rfl
    have hw : (⟨utVgicHcrA⟩ : U64) = if fl4GicV3 then 2049#u64 else 1#u64 := by
      unfold utVgicHcrA; cases fl4GicV3 <;> rfl
    have hand : ∀ c : U64, c = 2#u64 ∨ c = 4#u64 ∨ c = 8#u64 ∨ c = 16#u64 ∨ c = 32#u64 ∨ c = 64#u64 ∨ c = 128#u64 →
        (⟨utVgicHcrA⟩ : U64) &&& c = 0#u64 := by
      intro c hc
      rw [hw]
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases fl4GicV3 <;> rfl
    have a2 := hand 2#u64 (by simp)
    have a4 := hand 4#u64 (by simp)
    have a8 := hand 8#u64 (by simp)
    have a16 := hand 16#u64 (by simp)
    have a32 := hand 32#u64 (by simp)
    have a64 := hand 64#u64 (by simp)
    have a128 := hand 128#u64 (by simp)
    have n0 : ((0#u64 : U64) != 0#u64) = false := rfl
    simp only [s0, s1, s2, s3, s4, s5, s6, s7, a2, a4, a8, a16, a32, a64, a128, n0, lift, bind_ok,
      Bool.false_eq_true, ↓reduceIte]
  have e := key (fun misr7 => do
    let s1 ← vcpu.reg_set st s vc fl4_abi.consts.vcpu_reg.VGIC_ELRSR el
    let s2 ← vcpu.reg_set st s1 vc fl4_abi.consts.vcpu_reg.VGIC_EISR 0#u64
    vcpu.reg_set st s2 vc fl4_abi.consts.vcpu_reg.VGIC_MISR misr7)
  refine Eq.trans e ?_
  rw [ut_reg_setA s vc _ _ (by omega), bind_ok, ut_reg_setA _ vc _ _ (by omega), bind_ok,
    ut_reg_setA _ vc _ _ (by omega), hv39, hv38, hv37]

/-- `abi_vgic_vtr` is the spec's `abiVgicVtr`. -/
theorem ut_abi_vtrA (vtr : U64) (g : Bool) (hv : vtr.bv = fl4A64Platform.vgicVtr) (hg : g = fl4GicV3) :
    ∃ x : U64, vcpu.abi_vgic_vtr vtr g = ok x ∧ x.bv = abiVgicVtr := by
  have h0 : vtr = 0#u64 ↔ fl4A64Platform.vgicVtr = 0 := by
    rw [← hv, UScalar.eq_equiv_bv_eq]; rfl
  have hge : ∀ x : U64, (x >= 16#u64) ↔ x.bv ≥ 16 := fun x => by
    show (16#u64 : U64).val ≤ x.val ↔ _
    rfl
  have hz' : ¬ vtr = 0#u64 → ¬ vtr.bv = 0 := fun hz h => hz (h0.2 (hv ▸ h))
  unfold vcpu.abi_vgic_vtr abiVgicVtr
  rw [← hg]
  by_cases hz : vtr = 0#u64
  · rw [ite_eq_left hz]
    exact ⟨0#u64, rfl, by rw [← hv, ite_eq_left (show vtr.bv = 0 by rw [hz]; rfl)]; rfl⟩
  rw [ite_eq_right hz]
  simp only [← hv]
  have hnz := hz' hz
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    by_cases h16 : (vtr &&& 63#u64) >= 16#u64
    · have : vtr.bv &&& 0x3f ≥ 16 := (hge _).1 h16
      rw [ite_eq_left h16]
      exact ⟨_, rfl, by rw [ite_eq_right hnz, ite_eq_left this]; rfl⟩
    · have : ¬ vtr.bv &&& 0x3f ≥ 16 := fun h => h16 ((hge _).2 h)
      rw [ite_eq_right h16]
      exact ⟨_, rfl, by rw [ite_eq_right hnz, ite_eq_right this]⟩
  · simp only [↓reduceIte, lift, bind_ok]
    by_cases h16 : (vtr &&& 31#u64) >= 16#u64
    · have : vtr.bv &&& 0x1f ≥ 16 := (hge _).1 h16
      rw [ite_eq_left h16]
      exact ⟨_, rfl, by rw [ite_eq_right hnz, ite_eq_left this]; rfl⟩
    · have : ¬ vtr.bv &&& 0x1f ≥ 16 := fun h => h16 ((hge _).2 h)
      rw [ite_eq_right h16]
      exact ⟨_, rfl, by rw [ite_eq_right hnz, ite_eq_right this]⟩

/-- `num_lrs` is the spec's `fl4NumLrs`. -/
theorem ut_num_lrsA (ar : machine.Arch A) (a : A) (vtr gv : U64) (hvtr : ar.vcpu_vgic_vtr a = ok vtr)
    (hv : vtr.bv = fl4A64Platform.vgicVtr) (hgv : ar.vcpu_gic_version a = ok gv)
    (hg : decide (gv = 3#u64) = fl4GicV3) :
    ∃ n : U64, vcpu.num_lrs ar a = ok n ∧ n.val = fl4NumLrs := by
  have h0 : vtr = 0#u64 ↔ fl4A64Platform.vgicVtr = 0 := by
    rw [← hv, UScalar.eq_equiv_bv_eq]; rfl
  unfold vcpu.num_lrs fl4NumLrs
  rw [hvtr, bind_ok]
  by_cases hz : vtr = 0#u64
  · rw [ite_eq_left hz]
    exact ⟨0#u64, rfl, by rw [← hv, ite_eq_left (show vtr.bv = 0 by rw [hz]; rfl)]; rfl⟩
  rw [ite_eq_right hz, hgv, bind_ok]
  have hnz : ¬ vtr.bv = 0 := fun h => hz (h0.2 (hv ▸ h))
  simp only [← hv, ite_eq_right hnz]
  have hmin : ∀ (x : U64), x.val ≤ 63 →
      ∃ n : U64, (do let i2 ← x + 1#u64; ok (core.cmp.impls.OrdU64.min i2 16#u64)) = ok n ∧
        n.val = min (x.val + 1) 16 := by
    intro x hx
    obtain ⟨y, ey, hy⟩ := spec_exists_dut (U64.add_spec (x := x) (y := 1#u64) (by scalar_tac))
    have hyv : y.val = x.val + 1 := by simpa using hy
    refine ⟨_, by rw [ey, bind_ok], ?_⟩
    unfold core.cmp.impls.OrdU64.min
    have h16 : (16#u64 : U64).val = 16 := rfl
    split
    all_goals (rename_i h; have h' := h; simp only [UScalar.lt_equiv, h16, hyv] at h' ⊢; omega)
  by_cases h3 : gv = 3#u64
  · have hg3 : fl4GicV3 = true := by rw [← hg]; simp [h3]
    rw [ite_eq_left h3, hg3]
    simp only [lift, bind_ok, ↓reduceIte]
    have hb : (vtr &&& 31#u64).val = (vtr.bv &&& 0x1f).toNat := rfl
    obtain ⟨n, en, hn⟩ := hmin (vtr &&& 31#u64) (by
      have : (vtr &&& 31#u64).val ≤ 31 := by rw [UScalar.val_and]; exact Nat.and_le_right
      omega)
    exact ⟨n, en, by rw [hn, hb]⟩
  · have hg3 : fl4GicV3 = false := by rw [← hg]; simp [h3]
    rw [ite_eq_right h3, hg3]
    simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
    have hb : (vtr &&& 63#u64).val = (vtr.bv &&& 0x3f).toNat := rfl
    obtain ⟨n, en, hn⟩ := hmin (vtr &&& 63#u64) (by
      rw [UScalar.val_and]; exact Nat.and_le_right)
    exact ⟨n, en, by rw [hn, hb]⟩

/-- **A fresh VCPU** (module docstring; S4's required form, `a64s4vcpu-contract.md` §2.3): `vcpu::init` on a zeroed
VCPU writes only in its 4 KiB, leaves the six header words zero and register word `i` the spec's register `i` of
`fl4_vcpu_init default_vcpu`. `hP` is S4's [P] `VcpuPlatAgreeA ar` at `a`. -/
theorem ut_freshVcpuA (ar : machine.Arch A) (s : S) (a : A) (vc : U64) (hal : Aligned vc)
    (hf : vc.val + 4096 ≤ 2 ^ 64)
    (hz : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa vc o) = 0#u64)
    (hP : ar.vcpu_midr a = ok ⟨fl4A64Platform.vcpuMidr⟩ ∧ ar.vcpu_vgic_vtr a = ok ⟨fl4A64Platform.vgicVtr⟩ ∧
      ∃ g : U64, ar.vcpu_gic_version a = ok g ∧ decide (g = 3#u64) = config_ARM_GIC_V3) :
    vcpu.init st ar s a vc ⦃ s' =>
      WritesIn st s s' (fun b => ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa vc o) ∧
      (∀ K, K = 0 ∨ K = 8 ∨ K = 16 ∨ K = 24 ∨ K = 32 ∨ K = 40 →
        L.mem s' (wa vc ⟨BitVec.ofNat 64 K⟩) = 0#u64) ∧
      (∀ i < 64, (L.mem s' (wa vc ⟨BitVec.ofNat 64 (64 + 8 * i)⟩)).bv =
        fl4VcpuRegGet (fl4VcpuInit defaultVcpu) i) ⦄ := by
  obtain ⟨hmidr, hvtr, gv, hgv, hg3'⟩ := hP
  obtain ⟨midr, hmdef⟩ : ∃ x : U64, x = ⟨fl4A64Platform.vcpuMidr⟩ := ⟨_, rfl⟩
  obtain ⟨vtr, hvdef⟩ : ∃ x : U64, x = ⟨fl4A64Platform.vgicVtr⟩ := ⟨_, rfl⟩
  rw [← hmdef] at hmidr
  rw [← hvdef] at hvtr
  have hm : midr.bv = fl4A64Platform.vcpuMidr := by rw [hmdef]
  have hv : vtr.bv = fl4A64Platform.vgicVtr := by rw [hvdef]
  have hg3 : decide (gv = 3#u64) = fl4GicV3 := hg3'
  have hal' : vc.val % 8 = 0 := hal
  have hzK : ∀ K < 4096, K % 8 = 0 → L.mem s (utAtA vc K) = 0#u64 := by
    intro K hK h8
    have hk : (⟨BitVec.ofNat 64 K⟩ : U64).val = K := by
      show (BitVec.ofNat 64 K).toNat = K
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hz _ (by omega) (by omega)
  -- the writes stay in the VCPU's page
  have hW : ∀ (s1 s2 : S) (K : Nat) (v : U64), K < 4096 → K % 8 = 0 →
      WritesIn st s1 s2 (fun b => ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa vc o) →
      WritesIn st s1 (L.wr s2 (utAtA vc K) v) (fun b => ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa vc o) := by
    intro s1 s2 K v hK h8 ⟨k1, k2, k3⟩
    refine ⟨by rw [L.ksb_wr, k1], by rw [L.cpu_wr, k2], fun b hb hnb => ?_⟩
    have hk : (⟨BitVec.ofNat 64 K⟩ : U64).val = K := by
      show (BitVec.ofNat 64 K).toNat = K
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hne : utAtA vc K ≠ b := fun e => hnb ⟨⟨BitVec.ofNat 64 K⟩, by omega, by omega, e.symm⟩
    rw [L.mem_wr s2 _ v b (utAt_alA hal' hf hK h8) hb, ite_eq_right hne, k3 b hb hnb]
  suffices h : vcpu.init st ar s a vc ⦃ s' =>
      WritesIn st s s' (fun b => ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa vc o) ∧
      (∀ K, K = 0 ∨ K = 8 ∨ K = 16 ∨ K = 24 ∨ K = 32 ∨ K = 40 → L.mem s' (utAtA vc K) = 0#u64) ∧
      (∀ i < 64, (L.mem s' (utAtA vc (64 + 8 * i))).bv = fl4VcpuRegGet (fl4VcpuInit defaultVcpu) i) ⦄ from h
  have o0 : (vcpu.TCB).val = 0 := by simp [vcpu.TCB]
  have o1 : (vcpu.OWNER_CPU).val = 8 := by simp [vcpu.OWNER_CPU]
  have o2 : (vcpu.VPPI_MASKED).val = 16 := by simp [vcpu.VPPI_MASKED]
  have o3 : (vcpu.RUN_CALLER).val = 24 := by simp [vcpu.RUN_CALLER]
  have o4 : (vcpu.RUN_OFFSET).val = 32 := by simp [vcpu.RUN_OFFSET]
  have o5 : (vcpu.RUN_OUT_MASK).val = 40 := by simp [vcpu.RUN_OUT_MASK]
  have r0 : (fl4_abi.consts.vcpu_reg.SCTLR).val = 0 := by simp [fl4_abi.consts.vcpu_reg.SCTLR]
  have r15 : (fl4_abi.consts.vcpu_reg.VMPIDR_EL2).val = 15 := by simp [fl4_abi.consts.vcpu_reg.VMPIDR_EL2]
  have r25 : (fl4_abi.consts.vcpu_reg.VPIDR_EL2).val = 25 := by simp [fl4_abi.consts.vcpu_reg.VPIDR_EL2]
  have r26 : (fl4_abi.consts.vcpu_reg.HCR_EL2).val = 26 := by simp [fl4_abi.consts.vcpu_reg.HCR_EL2]
  have r34 : (fl4_abi.consts.vcpu_reg.VGIC_VTR).val = 34 := by simp [fl4_abi.consts.vcpu_reg.VGIC_VTR]
  have r35 : (fl4_abi.consts.vcpu_reg.VGIC_HCR).val = 35 := by simp [fl4_abi.consts.vcpu_reg.VGIC_HCR]
  obtain ⟨hcr, ehcr, vhcr⟩ : ∃ x : U64, vcpu.HCR_FORCED_1 = ok x ∧ x.bv = hcrForced1 := by
    obtain ⟨x, ex, hx⟩ := spec_exists_dut Fl4ProofsA64.P0.Consts.vcpu.HCR_FORCED_1.spec
    exact ⟨x, ex, by rw [hx]; rfl⟩
  obtain ⟨vh, evh, vvh⟩ : ∃ x : U64, (if gv = 3#u64 then (1#u64 <<< 11#i32 : Result U64) else ok 0#u64) = ok x ∧
      (1#u64 ||| x).bv = utVgicHcrA := by
    unfold utVgicHcrA
    by_cases h : gv = 3#u64
    · have hg : fl4GicV3 = true := by rw [← hg3]; simp [h]
      rw [ite_eq_left h, hg]; exact ⟨_, rfl, rfl⟩
    · have hg : fl4GicV3 = false := by rw [← hg3]; simp [h]
      rw [ite_eq_right h, hg]; exact ⟨_, rfl, rfl⟩
  obtain ⟨vt, evt, vvt⟩ := ut_abi_vtrA vtr (decide (gv = 3#u64)) hv hg3
  obtain ⟨n, en, vn⟩ := ut_num_lrsA ar a vtr gv hvtr hv hgv hg3
  have hn16 : n.val ≤ 16 := by rw [vn]; exact fl4NumLrs_leA
  unfold vcpu.init
  simp only [lift, bind_ok, L.write_eq]
  rw [utAt_ofA o0, utAt_ofA o1, utAt_ofA o2, utAt_ofA o3, utAt_ofA o4, utAt_ofA o5,
    ut_reg_setA _ vc _ _ (by omega), bind_ok, ut_reg_setA _ vc _ _ (by omega), bind_ok, hmidr, bind_ok,
    ut_reg_setA _ vc _ _ (by omega), bind_ok, ehcr, bind_ok, ut_reg_setA _ vc _ _ (by omega), bind_ok, hgv, bind_ok,
    evh, bind_ok, ut_reg_setA _ vc _ _ (by omega), bind_ok, hvtr, bind_ok, evt, bind_ok,
    ut_reg_setA _ vc _ _ (by omega), bind_ok, en, bind_ok, r0, r15, r25, r26, r35, r34]
  set s12 := L.wr (L.wr (L.wr (L.wr (L.wr (L.wr (L.wr (L.wr (L.wr (L.wr (L.wr (L.wr s
      (utAtA vc 0) 0#u64) (utAtA vc 8) 0#u64) (utAtA vc 16) 0#u64) (utAtA vc 24) 0#u64) (utAtA vc 32) 0#u64)
      (utAtA vc 40) 0#u64) (utAtA vc (64 + 8 * 0)) vcpu.SCTLR_EL1_DEFAULT)
      (utAtA vc (64 + 8 * 15)) vcpu.VMPIDR_DEFAULT) (utAtA vc (64 + 8 * 25)) midr) (utAtA vc (64 + 8 * 26)) hcr)
      (utAtA vc (64 + 8 * 35)) (1#u64 ||| vh)) (utAtA vc (64 + 8 * 34)) vt with hs12
  have h12 : ∀ K < 4096, K % 8 = 0 → L.mem s12 (utAtA vc K) =
      if K = 64 + 8 * 34 then vt else if K = 64 + 8 * 35 then 1#u64 ||| vh else if K = 64 + 8 * 26 then hcr
      else if K = 64 + 8 * 25 then midr else if K = 64 + 8 * 15 then vcpu.VMPIDR_DEFAULT
      else if K = 64 + 8 * 0 then vcpu.SCTLR_EL1_DEFAULT else 0#u64 := by
    intro K hK h8
    rw [hs12]
    simp only [utAt_wrA hal hf _ _ (show 64 + 8 * 34 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 64 + 8 * 35 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 64 + 8 * 26 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 64 + 8 * 25 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 64 + 8 * 15 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 64 + 8 * 0 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 40 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 32 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 24 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 16 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 8 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 0 < 4096 by omega) (by omega) hK h8, hzK K hK h8,
      eq_comm (b := K), ite_self]
  have hz12 : ∀ k < n.val, L.mem s12 (utAtA vc (64 + 8 * (48 + k))) = 0#u64 := by
    intro k hk
    rw [h12 _ (by omega) (by omega)]
    simp only [show ¬ 64 + 8 * (48 + k) = 64 + 8 * 34 by omega, show ¬ 64 + 8 * (48 + k) = 64 + 8 * 35 by omega,
      show ¬ 64 + 8 * (48 + k) = 64 + 8 * 26 by omega, show ¬ 64 + 8 * (48 + k) = 64 + 8 * 25 by omega,
      show ¬ 64 + 8 * (48 + k) = 64 + 8 * 15 by omega, show ¬ 64 + 8 * (48 + k) = 64 + 8 * 0 by omega, ↓reduceIte]
  have hh12 : (L.mem s12 (utAtA vc (64 + 8 * 35))).bv = utVgicHcrA := by
    rw [h12 _ (by omega) (by omega)]; exact vvh
  have hm12 : L.mem s12 (utAtA vc (64 + 8 * 36)) = 0#u64 := by
    rw [h12 _ (by omega) (by omega)]; rfl
  obtain ⟨el, vel, esync⟩ := ut_sync_statusA (st := st) s12 vc n (decide (gv = 3#u64)) hn16 hz12 hh12 hm12
  rw [esync, WP.spec_ok]
  have hfin : ∀ K < 4096, K % 8 = 0 →
      L.mem (L.wr (L.wr (L.wr s12 (utAtA vc (64 + 8 * 39)) el) (utAtA vc (64 + 8 * 38)) 0#u64)
        (utAtA vc (64 + 8 * 37)) 0#u64) (utAtA vc K) =
      if K = 64 + 8 * 37 then 0#u64 else if K = 64 + 8 * 38 then 0#u64 else if K = 64 + 8 * 39 then el
      else L.mem s12 (utAtA vc K) := by
    intro K hK h8
    simp only [utAt_wrA hal hf _ _ (show 64 + 8 * 37 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 64 + 8 * 38 < 4096 by omega) (by omega) hK h8,
      utAt_wrA hal hf _ _ (show 64 + 8 * 39 < 4096 by omega) (by omega) hK h8, eq_comm (b := K)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs12]
    repeat' (first
      | exact WritesIn.refl _ _
      | refine hW _ _ _ _ (by omega) (by omega) ?_)
  · intro K hK
    have hK' : K < 64 ∧ K % 8 = 0 := by omega
    rw [hfin K (by omega) hK'.2, h12 K (by omega) hK'.2]
    simp only [show ¬ K = 64 + 8 * 37 by omega, show ¬ K = 64 + 8 * 38 by omega, show ¬ K = 64 + 8 * 39 by omega,
      show ¬ K = 64 + 8 * 34 by omega, show ¬ K = 64 + 8 * 35 by omega, show ¬ K = 64 + 8 * 26 by omega,
      show ¬ K = 64 + 8 * 25 by omega, show ¬ K = 64 + 8 * 15 by omega, show ¬ K = 64 + 8 * 0 by omega, ↓reduceIte]
  · intro i hi
    rw [utVcpu_specA i hi, hfin _ (by omega) (by omega), h12 _ (by omega) (by omega)]
    have e : ∀ k : Nat, (64 + 8 * i = 64 + 8 * k) = (i = k) := fun k => propext (by omega)
    simp only [e]
    unfold utVcpuWordA utVcpuPreWordA
    by_cases h39 : i = 39
    · subst h39; simpa [vn] using vel
    by_cases h38 : i = 38
    · subst h38; rfl
    by_cases h37 : i = 37
    · subst h37; rfl
    simp only [h37, h38, h39, ↓reduceIte]
    by_cases h34 : i = 34
    · subst h34; simpa using vvt
    by_cases h35 : i = 35
    · subst h35; simpa using vvh
    by_cases h26 : i = 26
    · subst h26; simpa using vhcr
    by_cases h25 : i = 25
    · subst h25; simpa using hm
    by_cases h15 : i = 15
    · subst h15
      simp (config := { decide := true }) only [↓reduceIte]
      unfold vcpu.VMPIDR_DEFAULT; rfl
    by_cases h0 : i = 0
    · subst h0
      simp (config := { decide := true }) only [↓reduceIte]
      unfold vcpu.SCTLR_EL1_DEFAULT; rfl
    simp only [h34, h35, h26, h25, h15, h0, ↓reduceIte]
    rfl

end

end

end Fl4ProofsA64.P3
