/-
P3 (aarch64, A64-P3 S4 W2a): **Simple VCPU register & VPPI invocations on `VcpuTopPostA`**:
- Sanitizer / helper equivalences: `vcpu_is_readonly_reg_eqA`, `vcpu_is_vgic_ap1r_eqA`,
  `vcpu_sanitize_hcr_eqA`, `vcpu_sanitize_vgic_hcr_eqA`, `vcpu_sanitize_vgic_lr_eqA`,
  `vcpu_lr_is_empty_eqA`.
- Non-link VCPU write framing: `JAtZAX.of_vcpuNonLinkWrA`, `TreeA.of_vcpuNonLinkWrA`,
  `CarryA.of_vcpuNonLinkWrA`.
- Label 64 `ARMVCPUAckVPPI`: `vcpu_ack_vppi_jA`.
- Label 62 `ARMVCPUReadReg`: `vcpu_read_reg_jA` (reusing `FrReplyA.reply1_jA`).
- Label 63 `ARMVCPUWriteReg`: `vcpu_write_reg_jA` (using `sync_vgic_status_refinesA`).
- Label 61 `ARMVCPUInjectIRQ`: `vcpu_inject_irq_jA` (including post-`stall_vcpu` `DeleteFirst` on
  `VcpuTopPostA` with `AR a1 Z.hw`).

Named premises: `[P] VcpuPlatAgreeA ar`, `[P] VcpuArchKeepsA ar AR`, `[S]` local-core
`stall_vcpu` affinity.
-/
import Fl4ProofsA64.P3.VcpuFrameMemA
import Fl4ProofsA64.P3.RestartA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Pure helper & sanitizer equivalences -/

private theorem lift_ok {α : Type} (x : α) : (lift x : Result α) = ok x := rfl

private theorem spec_bind_assoc {α β γ : Type} {x : Result α} {f : α → Result β} {g : β → Result γ}
    {P : β → Prop} {Q : γ → Prop}
    (h1 : (do let a ← x; f a) ⦃ P ⦄)
    (h2 : ∀ b, P b → g b ⦃ Q ⦄) :
    (do let a ← x; let b ← f a; g b) ⦃ Q ⦄ := by
  rw [← Std.bind_assoc]; exact WP.spec_bind h1 h2

private theorem spec_bind_of_ok {α β : Type} {x : Result α} {g : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (h1 : (do let a ← x; ok a) ⦃ P ⦄)
    (h2 : ∀ a, P a → g a ⦃ Q ⦄) :
    (do let a ← x; g a) ⦃ Q ⦄ := by
  have h := spec_bind_assoc h1 h2
  simpa only [bind_ok] using h

theorem vcpu_is_readonly_reg_eqA (r : U64) :
    vcpu.is_readonly_reg r = ok (fl4VcpuRegReadOnly r.val) := by
  unfold vcpu.is_readonly_reg fl4VcpuRegReadOnly
    vrFarEl2 vrHpfarEl2 vrEsrEl2 vrVgicVtr vrVgicMisr vrVgicEisr vrVgicElrsr
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i _ h31 h32 h33 h34 h37 h38 h39
    have hne : ∀ (k : U64) (n : Nat), k.val = n → r ≠ k → r.val ≠ n :=
      fun k _ hn h e => h (UScalar.eq_of_val_eq (e.trans hn.symm))
    simp [hne 31#u64 31 rfl h31, hne 32#u64 32 rfl h32, hne 33#u64 33 rfl h33,
          hne 34#u64 34 rfl h34, hne 37#u64 37 rfl h37, hne 38#u64 38 rfl h38,
          hne 39#u64 39 rfl h39]

theorem vcpu_is_vgic_ap1r_eqA (r : U64) :
    vcpu.is_vgic_ap1r r = ok (fl4IsVgicAp1r r.val) := by
  unfold vcpu.is_vgic_ap1r fl4IsVgicAp1r vrVgicAp1r0 vrVgicAp1r3
  have h44 : (fl4_abi.consts.vcpu_reg.VGIC_AP1R0).val = 44 := by
    unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R0; rfl
  have h47 : (fl4_abi.consts.vcpu_reg.VGIC_AP1R3).val = 47 := by
    unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R3; rfl
  by_cases hge : r ≥ fl4_abi.consts.vcpu_reg.VGIC_AP1R0
  · rw [if_pos hge]
    have hge' : 44 ≤ r.val := by
      have : fl4_abi.consts.vcpu_reg.VGIC_AP1R0.val ≤ r.val := hge
      omega
    by_cases hle : r ≤ fl4_abi.consts.vcpu_reg.VGIC_AP1R3
    · have hle' : r.val ≤ 47 := by
        have : r.val ≤ fl4_abi.consts.vcpu_reg.VGIC_AP1R3.val := hle
        omega
      simp [hle, hge', hle']
    · have hle' : ¬ r.val ≤ 47 := by
        intro h; apply hle; change r.val ≤ fl4_abi.consts.vcpu_reg.VGIC_AP1R3.val; omega
      simp [hle, hge', hle']
  · rw [if_neg hge]
    have hge' : ¬ 44 ≤ r.val := by
      intro h; apply hge; change fl4_abi.consts.vcpu_reg.VGIC_AP1R0.val ≤ r.val; omega
    simp [hge']

theorem vcpu_sanitize_hcr_eqA (v : U64) :
    vcpu.sanitize_hcr v = ok ⟨sanitizeHcr v.bv⟩ := by
  unfold vcpu.sanitize_hcr sanitizeHcr
  rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.vcpu.HCR_VMM_ALLOWED.spec, bind_ok]
  simp only [lift, bind_ok]
  rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.vcpu.HCR_FORCED_1.spec, bind_ok]
  rfl

theorem vcpu_sanitize_vgic_hcr_eqA (v : U64) (gicV3 : Bool) :
    vcpu.sanitize_vgic_hcr v gicV3 = ok ⟨sanitizeVgicHcr v.bv gicV3⟩ := by
  unfold vcpu.sanitize_vgic_hcr sanitizeVgicHcr
  have hshl : ∀ (x : U64) (k : I32) (n : Nat) (hk : 0 ≤ k.val ∧ k.val < 64) (hn : k.val.toNat = n),
      x <<< k = ok ⟨x.bv <<< n⟩ :=
    fun _ _ _ hk hn => by rw [u64_shl_i32_ok hk.1 hk.2, hn]
  cases gicV3
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hshl 31#u64 27#i32 27 (by decide) rfl, bind_ok]
    simp only [lift, bind_ok]; rfl
  · simp only [↓reduceIte]
    rw [hshl 31#u64 27#i32 27 (by decide) rfl, bind_ok,
        hshl 1#u64 14#i32 14 (by decide) rfl, bind_ok, lift_ok, bind_ok,
        hshl 1#u64 12#i32 12 (by decide) rfl, bind_ok, lift_ok, bind_ok,
        hshl 1#u64 11#i32 11 (by decide) rfl, bind_ok, lift_ok, bind_ok,
        hshl 1#u64 10#i32 10 (by decide) rfl, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok]
    rfl

theorem vcpu_sanitize_vgic_lr_eqA (v : U64) (gicV3 : Bool) :
    vcpu.sanitize_vgic_lr v gicV3 = ok ((sanitizeVgicLr v.bv gicV3).map fun w => (⟨w⟩ : U64)) := by
  unfold vcpu.sanitize_vgic_lr sanitizeVgicLr
  have hshr : ∀ (x : U64) (k : I32) (n : Nat) (hk : 0 ≤ k.val ∧ k.val < 64) (hn : k.val.toNat = n),
      x >>> k = ok ⟨x.bv >>> n⟩ :=
    fun _ _ _ hk hn => by rw [u64_shr_i32_ok hk.1 hk.2, hn]
  cases gicV3
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hshr v 28#i32 28 (by decide) rfl, bind_ok]
    simp only [lift, bind_ok]
    have hmask : vcpu.sanitize_vgic_lr.MASK_V2 =
        ok ⟨((1 : Word) <<< 30) ||| ((3 : Word) <<< 28) ||| ((0x1f : Word) <<< 23) |||
            ((1 : Word) <<< 19) ||| ((7 : Word) <<< 10) ||| (0x3ff : Word)⟩ := by
      rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.vcpu.sanitize_vgic_lr.MASK_V2.spec]; rfl
    by_cases hst : (v.bv >>> 28) &&& 3 ≠ 0
    · have hst' : ((⟨v.bv >>> 28⟩ &&& 3#u64 : U64) != 0#u64) = true :=
        bne_iff_ne.2 (fun e => hst (by have := congrArg UScalar.bv e; simpa using this))
      rw [if_pos hst']
      by_cases hvid : (v.bv &&& 0x3ff) > 1019
      · have hvid' : (v &&& 1023#u64 : U64) > 1019#u64 := hvid
        rw [if_pos hvid', if_pos ⟨hst, hvid⟩]; rfl
      · have hvid' : ¬ ((v &&& 1023#u64 : U64) > 1019#u64) := hvid
        rw [if_neg hvid', if_neg (fun h => hvid h.2), hmask, bind_ok]; rfl
    · have hst' : ((⟨v.bv >>> 28⟩ &&& 3#u64 : U64) != 0#u64) = false := by
        rw [bne_eq_false_iff_eq]; apply u64_eq_of_bv_eq; simpa using not_not.1 hst
      rw [if_neg (by simp [hst']), if_neg (fun h => hst h.1), hmask, bind_ok]; rfl
  · simp only [↓reduceIte]
    rw [hshr v 62#i32 62 (by decide) rfl, bind_ok]
    simp only [lift, bind_ok]
    have hmask : vcpu.sanitize_vgic_lr.MASK_V3 =
        ok ⟨((3 : Word) <<< 62) ||| ((1 : Word) <<< 60) ||| ((0xff : Word) <<< 48) |||
            ((1 : Word) <<< 41) ||| (0xffffffff : Word)⟩ := by
      rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.vcpu.sanitize_vgic_lr.MASK_V3.spec]; rfl
    by_cases hst : (v.bv >>> 62) &&& 3 ≠ 0
    · have hst' : ((⟨v.bv >>> 62⟩ &&& 3#u64 : U64) != 0#u64) = true :=
        bne_iff_ne.2 (fun e => hst (by have := congrArg UScalar.bv e; simpa using this))
      rw [if_pos hst']
      by_cases hvid1 : (v.bv &&& 0xffffffff) > 1019
      · have hvid1' : (v &&& 4294967295#u64 : U64) > 1019#u64 := hvid1
        rw [if_pos hvid1']
        by_cases hvid2 : (v.bv &&& 0xffffffff) < 8192
        · have hvid2' : (v &&& 4294967295#u64 : U64) < 8192#u64 := hvid2
          rw [if_pos hvid2', if_pos ⟨hst, hvid1, hvid2⟩]; rfl
        · have hvid2' : ¬ ((v &&& 4294967295#u64 : U64) < 8192#u64) := hvid2
          rw [if_neg hvid2', if_neg (fun h => hvid2 h.2.2), hmask, bind_ok]; rfl
      · have hvid1' : ¬ ((v &&& 4294967295#u64 : U64) > 1019#u64) := hvid1
        rw [if_neg hvid1', if_neg (fun h => hvid1 h.2.1), hmask, bind_ok]; rfl
    · have hst' : ((⟨v.bv >>> 62⟩ &&& 3#u64 : U64) != 0#u64) = false := by
        rw [bne_eq_false_iff_eq]; apply u64_eq_of_bv_eq; simpa using not_not.1 hst
      rw [if_neg (by simp [hst']), if_neg (fun h => hst h.1), hmask, bind_ok]; rfl

theorem vcpu_lr_is_empty_eqA (lr : U64) (gicV3 : Bool) :
    vcpu.lr_is_empty lr gicV3 = ok (lrIsEmpty lr.bv gicV3) := by
  unfold vcpu.lr_is_empty lrIsEmpty lrFields
  have hshr : ∀ (x : U64) (k : I32) (n : Nat) (hk : 0 ≤ k.val ∧ k.val < 64) (hn : k.val.toNat = n),
      x >>> k = ok ⟨x.bv >>> n⟩ :=
    fun _ _ _ hk hn => by rw [u64_shr_i32_ok hk.1 hk.2, hn]
  cases gicV3
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hshr lr 28#i32 28 (by decide) rfl, bind_ok, lift_ok, bind_ok,
        hshr lr 31#i32 31 (by decide) rfl, bind_ok, lift_ok, bind_ok,
        hshr lr 19#i32 19 (by decide) rfl, bind_ok, lift_ok, bind_ok, bind_ok]
    change (if ((⟨lr.bv >>> 28⟩ : U64) &&& 3#u64) = 0#u64 then
      if (((⟨lr.bv >>> 31⟩ : U64) &&& 1#u64) != 0#u64) = true then ok true
      else ok (decide (((⟨lr.bv >>> 19⟩ : U64) &&& 1#u64) = 0#u64))
      else ok false) = _
    by_cases hst : (lr.bv >>> 28) &&& 3 = 0
    · have hst' : (⟨lr.bv >>> 28⟩ &&& 3#u64 : U64) = 0#u64 := by apply u64_eq_of_bv_eq; exact hst
      rw [if_pos hst']
      by_cases hhw : (lr.bv >>> 31) &&& 1 ≠ 0
      · have hhw' : ((⟨lr.bv >>> 31⟩ &&& 1#u64 : U64) != 0#u64) = true :=
          bne_iff_ne.2 (fun e => hhw (by have := congrArg UScalar.bv e; simpa using this))
        rw [if_pos hhw']; exact congrArg ok (decide_eq_true ⟨hst, Or.inl hhw⟩).symm
      · have hhw' : ((⟨lr.bv >>> 31⟩ &&& 1#u64 : U64) != 0#u64) = false := by
          rw [bne_eq_false_iff_eq]; apply u64_eq_of_bv_eq; simpa using not_not.1 hhw
        rw [if_neg (by simp [hhw'])]
        by_cases heoi : (lr.bv >>> 19) &&& 1 = 0
        · have heoi' : (⟨lr.bv >>> 19⟩ &&& 1#u64 : U64) = 0#u64 := by apply u64_eq_of_bv_eq; exact heoi
          exact congrArg ok (by rw [decide_eq_true heoi', decide_eq_true ⟨hst, Or.inr heoi⟩])
        · have heoi' : (⟨lr.bv >>> 19⟩ &&& 1#u64 : U64) ≠ 0#u64 := fun e => heoi (congrArg UScalar.bv e)
          exact congrArg ok (by rw [decide_eq_false heoi', decide_eq_false (fun h => h.2.elim hhw heoi)])
    · have hst' : (⟨lr.bv >>> 28⟩ &&& 3#u64 : U64) ≠ 0#u64 := fun e => hst (congrArg UScalar.bv e)
      rw [if_neg hst']; exact congrArg ok (decide_eq_false (fun h => hst h.1)).symm
  · simp only [↓reduceIte]
    rw [hshr lr 62#i32 62 (by decide) rfl, bind_ok, lift_ok, bind_ok,
        hshr lr 61#i32 61 (by decide) rfl, bind_ok, lift_ok, bind_ok,
        hshr lr 41#i32 41 (by decide) rfl, bind_ok, lift_ok, bind_ok, bind_ok]
    change (if ((⟨lr.bv >>> 62⟩ : U64) &&& 3#u64) = 0#u64 then
      if (((⟨lr.bv >>> 61⟩ : U64) &&& 1#u64) != 0#u64) = true then ok true
      else ok (decide (((⟨lr.bv >>> 41⟩ : U64) &&& 1#u64) = 0#u64))
      else ok false) = _
    by_cases hst : (lr.bv >>> 62) &&& 3 = 0
    · have hst' : (⟨lr.bv >>> 62⟩ &&& 3#u64 : U64) = 0#u64 := by apply u64_eq_of_bv_eq; exact hst
      rw [if_pos hst']
      by_cases hhw : (lr.bv >>> 61) &&& 1 ≠ 0
      · have hhw' : ((⟨lr.bv >>> 61⟩ &&& 1#u64 : U64) != 0#u64) = true :=
          bne_iff_ne.2 (fun e => hhw (by have := congrArg UScalar.bv e; simpa using this))
        rw [if_pos hhw']; exact congrArg ok (decide_eq_true ⟨hst, Or.inl hhw⟩).symm
      · have hhw' : ((⟨lr.bv >>> 61⟩ &&& 1#u64 : U64) != 0#u64) = false := by
          rw [bne_eq_false_iff_eq]; apply u64_eq_of_bv_eq; simpa using not_not.1 hhw
        rw [if_neg (by simp [hhw'])]
        by_cases heoi : (lr.bv >>> 41) &&& 1 = 0
        · have heoi' : (⟨lr.bv >>> 41⟩ &&& 1#u64 : U64) = 0#u64 := by apply u64_eq_of_bv_eq; exact heoi
          exact congrArg ok (by rw [decide_eq_true heoi', decide_eq_true ⟨hst, Or.inr heoi⟩])
        · have heoi' : (⟨lr.bv >>> 41⟩ &&& 1#u64 : U64) ≠ 0#u64 := fun e => heoi (congrArg UScalar.bv e)
          exact congrArg ok (by rw [decide_eq_false heoi', decide_eq_false (fun h => h.2.elim hhw heoi)])
    · have hst' : (⟨lr.bv >>> 62⟩ &&& 3#u64 : U64) ≠ 0#u64 := fun e => hst (congrArg UScalar.bv e)
      rw [if_neg hst']; exact congrArg ok (decide_eq_false (fun h => hst h.1)).symm

/-! ## Non-link VCPU write framing (`JAtZAX`, `TreeA`, `CarryA`) -/

section vcpu_frame
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- Any write strictly inside `VcPage Z.V` and off `{v, wa v 24#u64}` misses `FootA Z s`. -/
theorem not_footA_of_vcNonLinkA {Z : XSetsA} {OS Ub : Set U64} {s : S}
    (hP : VcPlacedA Z OS Ub (L.ksb s)) (hksFit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    {b : U64} (hb : VcPage Z.V b) (hnl : ∀ v ∈ Z.V, b ≠ v ∧ b ≠ wa v 24#u64) :
    ¬ FootA (L := L) Z s b := by
  intro hf
  cases hf with
  | slot y _ hy h4 =>
    obtain ⟨h0, h8, h16, h24⟩ := hSw b hb y hy
    rcases h4 with rfl | rfl | rfl | rfl <;> contradiction
  | nslot _ hfn =>
    cases hfn with
    | node c _ hc h4 =>
      rcases h4 with rfl | rfl | rfl | rfl
      · exact hP.disj_node hksFit hb (hCs c hc) (by unfold layout.node.CUR_THREAD; decide) rfl
      · exact hP.disj_node hksFit hb (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide) rfl
      · exact hP.disj_node hksFit hb (hCs c hc) (by unfold layout.node.CUR_SC; decide) rfl
      · exact hP.disj_node hksFit hb (hCs c hc) (by unfold layout.node.IDLE_SC; decide) rfl
    | cur _ h2 =>
      rcases h2 with rfl | rfl
      · exact hP.disj_node hksFit hb hcpu (by unfold layout.node.SCHED_ACTION; decide) rfl
      · exact hP.disj_node hksFit hb hcpu (by unfold layout.node.CUR_TIME; decide) rfl
    | tcb t _ ht h5 =>
      obtain ⟨v, hv, o, ho, _, hbe⟩ := hb
      rcases h5 with h5 | h5 | h5 | h5 | h5
      · rw [stA_eq_wa] at h5; exact hP.disj_tcb v hv t ht o 3328#u64 ho (by decide) (hbe.symm.trans h5)
      · exact hP.disj_tcb v hv t ht o _ ho (by decide) (hbe.symm.trans h5)
      · exact hP.disj_tcb v hv t ht o _ ho (by decide) (hbe.symm.trans h5)
      · exact hP.disj_tcb v hv t ht o _ ho (by decide) (hbe.symm.trans h5)
      · rw [runVcpuA] at h5; exact hP.disj_tcb v hv t ht o _ ho (by decide) (hbe.symm.trans h5)
    | sc c hc =>
      obtain ⟨v, hv, o, ho, _, hbe⟩ := hb
      exact hP.disj_sc v hv c hc o 24#u64 ho (by decide) hbe.symm
    | vcpu v _ hv h2 =>
      obtain ⟨h0, h24⟩ := hnl v hv
      rcases h2 with rfl | rfl <;> contradiction
    | irq i hi =>
      apply hP.disj_ks _ hb
      have hval : (irqWordA (L.ksb s) i).val = (L.ksb s).val + 224 + 8 * i.val := by
        have hk := (L.ksb s).hBounds
        simp only [ksSizeA] at hksFit
        unfold irqWordA irqOffA
        simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
          U64.size_def, U64.numBits, UScalar.size, UScalarTy.numBits] at hk ⊢
        have h224 : (224#u64 : U64).val = 224 := rfl
        have h8 : (8#u64 : U64).val = 8 := rfl
        rw [h224, h8]
        omega
      rw [hval]; simp only [ksSizeA]; omega
    | cur2 _ h2 =>
      rcases h2 with rfl | rfl
      · exact hP.disj_node hksFit hb hcpu (by unfold layout.node.CONSUMED; decide) rfl
      · exact hP.disj_node hksFit hb hcpu (by unfold layout.node.REPROGRAM; decide) rfl
    | glob _ h2 =>
      apply hP.disj_ks _ hb
      rcases h2 with rfl | rfl
      · have hval : (wa (L.ksb s) 8#u64).val = (L.ksb s).val + 8 := by
          rw [wa_valP]; simp only [ksSizeA] at hksFit
          have h8 : (8#u64 : U64).val = 8 := rfl; rw [h8]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hval]; simp only [ksSizeA]; omega
      · have hval : (wa (L.ksb s) 16#u64).val = (L.ksb s).val + 16 := by
          rw [wa_valP]; simp only [ksSizeA] at hksFit
          have h16 : (16#u64 : U64).val = 16 := rfl; rw [h16]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hval]; simp only [ksSizeA]; omega
    | tcb2 t _ ht h2 =>
      obtain ⟨v, hv, o, ho, _, hbe⟩ := hb
      rcases h2 with h2 | h2
      · exact hP.disj_tcb v hv t ht o _ ho (by decide) (hbe.symm.trans h2)
      · exact hP.disj_tcb v hv t ht o _ ho (by decide) (hbe.symm.trans h2)
    | sc2 c hc =>
      obtain ⟨v, hv, o, ho, _, hbe⟩ := hb
      exact hP.disj_sc v hv c hc o 72#u64 ho (by decide) hbe.symm
    | vs _ hvs => exact hP.disj_vs _ hb hvs
    | ext _ hext => exact hExt _ hb hext

/-- Updating a VCPU's non-link fields (`vcpuTcb` and `vcpuExt.runCaller` unchanged) in `σ`
preserves `JAtZAX` and `TyKeepA`. -/
theorem JAtZAX.of_specVcpuNonLinkA {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A}
    {σ : State Unit} {m : Fl4SpecA64.McState}
    (J : JAtZAX (L := L) AR Z s a σ m) {vc : U64} (hvc : vc ∈ Z.V)
    {v v' : Fl4SpecA64.Vcpu} (hk : σ.kheap (specPtr vc) = some (.archObj (.vcpu v)))
    (htcb : v'.vcpuTcb = v.vcpuTcb) (hrc : v'.vcpuExt.runCaller = v.vcpuExt.runCaller) :
    JAtZAX (L := L) AR Z s a (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) m ∧
    TyKeepA σ (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) := by
  have hne_nonV : ∀ p, σ.kheap p ≠ some (.archObj (.vcpu v)) → p ≠ specPtr vc := by
    intro p hne heq; subst heq; exact hne hk
  have hkh_other : ∀ p, p ≠ specPtr vc → (updKSc σ (specPtr vc) (.archObj (.vcpu v'))).kheap p = σ.kheap p :=
    fun p hne => updKSc_other σ hne
  have hT : TcbKeepA Z.T σ (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) := by
    intro t ht x hkt
    exact ⟨x, by rw [hkh_other (specPtr t) (hne_nonV _ (by rw [hkt]; simp))]; exact hkt, rfl⟩
  have hC : ∀ c ∈ Z.C, (updKSc σ (specPtr vc) (.archObj (.vcpu v'))).kheap (scRenA m c) =
      σ.kheap (scRenA m c) := by
    intro c hc
    obtain ⟨y, n, hkc, -⟩ := J.1.sch.sc c hc
    exact hkh_other _ (hne_nonV _ (by rw [hkc]; simp))
  have hG : SpecGlobA σ (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) :=
    SpecGlobA.ofKey rfl
  have hst' : StateRelA Z.th (L.mem s) (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) :=
    { cnode := fun p r hp => by
        obtain ⟨cs, hkcs, hrest⟩ := J.1.st.cnode p r hp
        rw [hkh_other (specPtr p) (hne_nonV _ (by rw [hkcs]; simp))]
        exact ⟨cs, hkcs, hrest⟩
      tcb := fun t ht => by
        obtain ⟨x, hkt, hrest⟩ := J.1.st.tcb t ht
        rw [hkh_other (specPtr t) (hne_nonV _ (by rw [hkt]; simp))]
        exact ⟨x, hkt, hrest⟩ }
  have hcdt' : CdtRelA st Z.th s (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) Z.G :=
    ⟨J.1.cdt.tree, J.1.cdt.cdt, J.1.cdt.cdt_slot, J.1.cdt.orig, J.1.cdt.par_slot, J.1.cdt.prev⟩
  have hvs' : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s) (L.ksb s)
      (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) :=
    J.1.vs.of_spec rfl fun p hp => by
      apply hkh_other p
      intro heq; subst heq
      rcases hp with ⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩
      · obtain ⟨ap, hkap, -⟩ := J.1.vs.pool q hq
        rw [hqp, hk] at hkap; cases hkap
      · obtain ⟨pt, hkpt, -⟩ := J.1.vs.pt q hq
        rw [hqp, hk] at hkpt; cases hkpt
      · obtain ⟨l1, hkl1⟩ := J.2.2.2.obj q hq
        rw [hqp, hk] at hkl1; cases hkl1
  have hext' : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s)
      (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) :=
    J.1.ext.of_spec rfl fun q hq => by
      apply hkh_other (specPtr q)
      intro heq
      rcases hq with hq | hq | hq
      · obtain ⟨ap, hkap, -⟩ := J.1.vs.pool q hq
        rw [heq, hk] at hkap; cases hkap
      · obtain ⟨es, hkes⟩ := J.2.2.1.obj q hq
        rw [heq, hk] at hkes; cases hkes
      · obtain ⟨pt, hkpt, -⟩ := J.1.ext.s2pt q hq
        rw [heq, hk] at hkpt; cases hkpt
  have J1' : JAtZA (L := L) AR Z s a (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) m :=
    { J.1 with
      st := hst'
      cdt := hcdt'
      sch := J.1.sch.of_spec hT hC hG
      irq := J.1.irq.of_spec hG
      rest := J.1.rest.of_spec hT hC hG
      vs := hvs'
      ext := hext'
      vsu := J.1.vsu.of_frame J.1.ext.xal (fun _ _ => rfl) ⟨rfl, fun p hp => hkh_other _ fun heq => by
        obtain ⟨ap, hkap, -⟩ := J.1.vs.pool p hp
        rw [heq, hk] at hkap; cases hkap⟩ (PtClosedA.refl _ _ _ _) }
  refine ⟨⟨J1', ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, J.2.1.cap⟩
    · intro w hw
      by_cases hweq : w = vc
      · subst hweq
        obtain ⟨x0, hk0, h0, h24⟩ := J.2.1.obj w hw
        rw [hk] at hk0; cases hk0
        exact ⟨v', updKSc_same _ _ _, by rw [htcb]; exact h0, by rw [hrc]; exact h24⟩
      · obtain ⟨xw, hkw, h0, h24⟩ := J.2.1.obj w hw
        exact ⟨xw, by rw [hkh_other _ (fun h => hweq (specPtr_inj h))]; exact hkw, h0, h24⟩
    · intro p x hkp
      by_cases hp : p = specPtr vc
      · subst hp; exact ⟨vc, hvc, rfl⟩
      · rw [hkh_other p hp] at hkp; exact J.2.1.back p x hkp
    · intro t ht
      obtain ⟨xt, hkt, h1, h2⟩ := J.2.1.tcb t ht
      exact ⟨xt, by rw [hkh_other _ (hne_nonV _ (by rw [hkt]; simp))]; exact hkt, h1, h2⟩
  · refine ⟨?_, ?_, J.2.2.1.cap⟩
    · intro r hr
      obtain ⟨es, hkr⟩ := J.2.2.1.obj r hr
      exact ⟨es, by rw [hkh_other _ (hne_nonV _ (by rw [hkr]; simp))]; exact hkr⟩
    · intro p es hkp
      by_cases hp : p = specPtr vc
      · subst hp; rw [updKSc_same] at hkp; cases hkp
      · rw [hkh_other p hp] at hkp; exact J.2.2.1.back p es hkp
  · refine ⟨?_, ?_, J.2.2.2.cap⟩
    · intro r hr
      obtain ⟨l1, hkr⟩ := J.2.2.2.obj r hr
      exact ⟨l1, by rw [hkh_other _ (hne_nonV _ (by rw [hkr]; simp))]; exact hkr⟩
    · intro p l1 hkp
      by_cases hp : p = specPtr vc
      · subst hp; rw [updKSc_same] at hkp; cases hkp
      · rw [hkh_other p hp] at hkp; exact J.2.2.2.back p l1 hkp
  · refine ⟨fun o r cs ho => ?_, fun o t ho => ?_⟩
    · by_cases hp : o = specPtr vc
      · subst hp; rw [updKSc_same] at ho; cases ho
      · rw [hkh_other o hp] at ho; exact ⟨cs, ho⟩
    · by_cases hp : o = specPtr vc
      · subst hp; rw [updKSc_same] at ho; cases ho
      · rw [hkh_other o hp] at ho; exact ⟨t, ho⟩

/-- Combined framing of `JAtZAX`, `TreeA`, `CarryA` across a non-link VCPU write + spec update. -/
theorem vcpuNonLinkWr_frameA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {s s' : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState}
    (J : JAtZAX (L := L) AR Z s a σ m)
    (hTr : TreeA st OS Z.G.chains Z.G.par s)
    (hP : VcPlacedA Z OS Ub (L.ksb s))
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ b, FootA (L := L) Z s b → Aligned b)
    {W : U64 → Prop} (hw : WritesIn st s s' W)
    (hWvc : ∀ b, W b → VcPage Z.V b ∧ ∀ v ∈ Z.V, b ≠ v ∧ b ≠ wa v 24#u64)
    {vc : U64} (hvc : vc ∈ Z.V) {v v' : Fl4SpecA64.Vcpu}
    (hk : σ.kheap (specPtr vc) = some (.archObj (.vcpu v)))
    (htcb : v'.vcpuTcb = v.vcpuTcb) (hrc : v'.vcpuExt.runCaller = v.vcpuExt.runCaller)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) :
    let σ' := updKSc σ (specPtr vc) (.archObj (.vcpu v'))
    JAtZAX (L := L) AR Z s' a σ' m ∧
    TreeA st OS Z.G.chains Z.G.par s' ∧
    (CarryA Z (L.mem s) σ → CarryA Z (L.mem s') σ') := by
  have hJ1 : JAtZAX (L := L) AR Z s' a σ m :=
    J.of_writesIn hw (fun b hb =>
      let ⟨hbp, hnl⟩ := hWvc b hb
      not_footA_of_vcNonLinkA hP J.1.ksFit hCs hcpu hExt hSw hbp hnl) hfa
  obtain ⟨hJ2, hTy⟩ := JAtZAX.of_specVcpuNonLinkA hJ1 hvc hk htcb hrc
  have hosKeep : OSKeep st OS s s' := by
    intro y hy
    have hal : Aligned y := hP.al_os y hy
    have hdisj : ∀ b, W b → b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64 :=
      fun b hb => hP.disj_os b (hWvc b hb).1 y hy
    have halK : ∀ K : U64, K.val % 8 = 0 → Aligned (wa y K) := fun K hK => by
      unfold Aligned at hal ⊢
      rw [wa_valP]
      have : (y.val + K.val) % 2 ^ 64 % 8 = (y.val + K.val) % 8 := Nat.mod_mod_of_dvd _ (by decide)
      omega
    refine ⟨hw.mem_eq hal (fun h => (hdisj y h).1 rfl),
      hw.mem_eq (halK 8#u64 (by decide)) (fun h => (hdisj _ h).2.1 rfl),
      hw.mem_eq (halK 16#u64 (by decide)) (fun h => (hdisj _ h).2.2.1 rfl),
      hw.mem_eq (halK 24#u64 (by decide)) (fun h => (hdisj _ h).2.2.2 rfl)⟩
  have hTr' : TreeA st OS Z.G.chains Z.G.par s' := hTr.keepO hosKeep
  refine ⟨hJ2, hTr', fun C => ?_⟩
  have hcap_os : ∀ y ∈ OS, capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy => by
    obtain ⟨h0, h8, -, -⟩ := hosKeep y hy
    unfold capAtA; rw [h0, h8]
  refine ⟨C.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (hcap_os y (hsub y hy))),
    C.2.of_keepA hTy.1 hTy.2 fun y hy => ?_⟩
  rw [hcap_os y ((hTr.lk.members y).1 hy).1]
  exact CapFinEqA.refl _

end vcpu_frame

/-! ## Label 64: `ARMVCPUAckVPPI` (`vcpu_ack_vppi_jA`) -/

section labels
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- Shared decode-site context for VCPU invocations (no new premise: all fields are standard S3
decode-site facts plus `VcpuRelA` and `[S]` local-core `stall_vcpu` affinity). -/
structure VcpuDecCtxA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap)
    (OS U Ac Pp Tb Ub : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (s : S) (a : A) (σ : State Unit) (m : Fl4SpecA64.McState) (vc : U64) : Prop where
  E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m
  hV : VcpuRelA (L := L) Z OS Ub s σ
  hTr : TreeA st OS Z.G.chains Z.G.par s
  hvc : vc ∈ Z.V
  hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b
  hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
    b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64
  hfa : ∀ b, FootA (L := L) Z s b → Aligned b
  hsub : ∀ y, IsSlotA Z.th y → y ∈ OS
  hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T
  hCurNoRun : L.mem s (runVcpuA (L.curW s)) = 0#u64
  hStallT : L.mem s vc ≠ 0#u64 → smp.remote_tcb_stall st ar s a (L.mem s vc) = ok (s, a)
  hStallC : L.mem s (wa vc 24#u64) ≠ 0#u64 →
    smp.remote_tcb_stall st ar s a (L.mem s (wa vc 24#u64)) = ok (s, a)

/-- Helper: `NonDetE.liftME Fl4ArchInvocation.vcpu` on a single error outcome. -/
theorem liftME_vcpu_errA {d : SEMonad Unit Fl4VcpuInvocation} {σ : State Unit} {e : SyscallError}
    (h : d.run σ = ({(.error e, σ)}, False)) :
    (NonDetE.liftME Fl4ArchInvocation.vcpu d).run σ = ({(.error e, σ)}, False) := by
  unfold NonDetE.liftME
  change (d.run >>= _) σ = _
  rw [nd_bind_oneSc h]; rfl

/-- Helper: `NonDetE.liftME Fl4ArchInvocation.vcpu` on a single ok outcome. -/
theorem liftME_vcpu_okA {d : SEMonad Unit Fl4VcpuInvocation} {σ : State Unit} {inv : Fl4VcpuInvocation}
    (h : d.run σ = ({(.ok inv, σ)}, False)) :
    (.ok (Fl4ArchInvocation.vcpu inv), σ) ∈ ((NonDetE.liftME Fl4ArchInvocation.vcpu d).run σ).1 ∧
    ¬ ((NonDetE.liftME Fl4ArchInvocation.vcpu d).run σ).2 := by
  unfold NonDetE.liftME
  change (_, _) ∈ ((d.run >>= _) σ).1 ∧ ¬ ((d.run >>= _) σ).2
  rw [nd_bind_oneSc h]
  exact ⟨Set.mem_singleton _, id⟩

private theorem ndE_throw_bind {α β : Type} (e : SyscallError) (f : α → SEMonad Unit β) (σ : State Unit) :
    (NonDetE.throwError e >>= f).run σ = ({(.error e, σ)}, False) := by
  unfold NonDetE.throwError
  change ((NonDet.pure (Except.error e)) >>= (ExceptT.bindCont f)) σ = _
  rw [nd_bind_oneSc (rfl : NonDet.pure (Except.error e) σ = ({(Except.error e, σ)}, False))]
  rfl

private theorem ndE_pure_bind {α β : Type} (x : α) (f : α → SEMonad Unit β) (σ : State Unit) :
    ((pure x : SEMonad Unit α) >>= f).run σ = (f x).run σ := by
  change ((NonDet.pure (Except.ok x)) >>= (ExceptT.bindCont f)) σ = _
  rw [nd_bind_oneSc (rfl : NonDet.pure (Except.ok x) σ = ({(Except.ok x, σ)}, False))]
  rfl

private theorem ndE_whenE_true {β : Type} {P : Prop} [Decidable P] (h : P)
    (e : SyscallError) (f : Unit → SEMonad Unit β) (σ : State Unit) :
    (NonDetE.whenE P (NonDetE.throwError e) >>= f).run σ = ({(.error e, σ)}, False) := by
  unfold NonDetE.whenE; rw [if_pos h]; exact ndE_throw_bind e f σ

private theorem ndE_whenE_false {β : Type} {P : Prop} [Decidable P] (h : ¬ P)
    (e : SyscallError) (f : Unit → SEMonad Unit β) (σ : State Unit) :
    (NonDetE.whenE P (NonDetE.throwError e) >>= f).run σ = (f ()).run σ := by
  unfold NonDetE.whenE; rw [if_neg h]; exact ndE_pure_bind () f σ

private theorem ndE_unlessE_true {β : Type} {P : Prop} [Decidable P] (h : P)
    (e : SyscallError) (f : Unit → SEMonad Unit β) (σ : State Unit) :
    (NonDetE.unlessE P (NonDetE.throwError e) >>= f).run σ = (f ()).run σ := by
  unfold NonDetE.unlessE; rw [if_pos h]; exact ndE_pure_bind () f σ

private theorem ndE_unlessE_false {β : Type} {P : Prop} [Decidable P] (h : ¬ P)
    (e : SyscallError) (f : Unit → SEMonad Unit β) (σ : State Unit) :
    (NonDetE.unlessE P (NonDetE.throwError e) >>= f).run σ = ({(.error e, σ)}, False) := by
  unfold NonDetE.unlessE; rw [if_neg h]; exact ndE_throw_bind e f σ

private theorem ndE_liftE_bind {α β : Type} (m : SMonad Unit α) (f : α → SEMonad Unit β)
    (σ σ' : State Unit) (a : α) (hm : m σ = ({(a, σ')}, False)) :
    (NonDetE.liftE m >>= f).run σ = (f a).run σ' := by
  have h1 : (NonDetE.liftE (ε := SyscallError) m).run σ = ({(Except.ok a, σ')}, False) := by
    change (m >>= fun x => NonDet.pure (Except.ok x)) σ = _
    rw [nd_bind_oneSc hm]; rfl
  change (ExceptT.run (NonDetE.liftE (ε := SyscallError) m) >>= ExceptT.bindCont f) σ = _
  rw [nd_bind_oneSc h1]; rfl

private theorem u64_sub_ok {x y : U64} (hle : y.val ≤ x.val) :
    x - y = ok ⟨BitVec.ofNat 64 (x.val - y.val)⟩ := by
  apply eq_of_spec_fd
  refine WP.spec_mono (U64.sub_spec (x := x) (y := y) hle) ?_
  intro r hr
  apply UScalar.eq_of_val_eq
  rw [hr.1]
  change x.val - y.val = (BitVec.ofNat 64 (x.val - y.val)).toNat
  rw [BitVec.toNat_ofNat]
  have hx := x.hBounds
  simp only [U64.size_def, U64.numBits, UScalar.size, UScalarTy.numBits] at hx
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem writesIn_wrA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    (s : S) {a v : U64} (ha : Aligned a) :
    WritesIn st s (L.wr s a v) (fun b => b = a) :=
  ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun b hb hne => mem_wr_neA ha hb (Ne.symm hne)⟩

private theorem footA_of_wrA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {s : S} (hfa : ∀ b, FootA (L := L) Z s b → Aligned b) (a v : U64) :
    ∀ b, FootA (L := L) Z (L.wr s a v) b → Aligned b := by
  intro b hb; apply hfa b
  cases hb with
  | slot y _ hy h4 => exact FootA.slot y _ hy h4
  | nslot _ hfn =>
    refine FootA.nslot _ ?_
    cases hfn with
    | node c _ hc h4 => exact FootNA.node c _ hc (by simpa [LawfulStore.nodeAt, L.ksb_wr] using h4)
    | cur _ h2 => exact FootNA.cur _ (by simpa [LawfulStore.nodeAt, L.ksb_wr, L.cpu_wr] using h2)
    | tcb t _ ht h5 => exact FootNA.tcb t _ ht h5
    | sc c hc => exact FootNA.sc c hc
    | vcpu v _ hv h2 => exact FootNA.vcpu v _ hv h2
    | irq i hi => exact FootNA.irq i hi |> fun h => by simpa [L.ksb_wr] using h
    | cur2 _ h2 => exact FootNA.cur2 _ (by simpa [LawfulStore.nodeAt, L.ksb_wr, L.cpu_wr] using h2)
    | glob _ h2 => exact FootNA.glob _ (by simpa [L.ksb_wr] using h2)
    | tcb2 t _ ht h2 => exact FootNA.tcb2 t _ ht h2
    | sc2 c hc => exact FootNA.sc2 c hc
    | vs _ hvs => exact FootNA.vs _ (by simpa [L.ksb_wr] using hvs)
    | ext _ hext => exact FootNA.ext _ hext

private theorem vc_ne_stA {Z : XSetsA} {OS Ub : Set U64} {ksb : U64}
    (hPl : VcPlacedA Z OS Ub ksb) {t : U64} (ht : t ∈ Z.T) :
    ∀ v ∈ Z.V, stA t ≠ v ∧ stA t ≠ wa v 24#u64 := by
  intro v hv
  have hwa0 : wa v 0#u64 = v := by
    apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  have h0 := (hPl.disj_tcb v hv t ht 0#u64 3328#u64 (by decide) (by decide)).symm
  rw [hwa0, ← stA_eq_wa] at h0
  have h24 := (hPl.disj_tcb v hv t ht 24#u64 3328#u64 (by decide) (by decide)).symm
  rw [← stA_eq_wa] at h24
  exact ⟨h0, h24⟩

private theorem vcpuRegWA_nonLinkA {Z : XSetsA} {OS Ub : Set U64} {ksb : U64}
    (hPl : VcPlacedA Z OS Ub ksb) {vc : U64} (hvc : vc ∈ Z.V) {i : Nat} (hi : i < 64) :
    ∀ b, b = vcpuRegWA vc i → VcPage Z.V b ∧ ∀ v' ∈ Z.V, b ≠ v' ∧ b ≠ wa v' 24#u64 := by
  rintro _ rfl
  refine ⟨vcpuRegWA_in_vcPage hvc hi, fun v' hv' => ?_⟩
  have hwa0 : wa v' 0#u64 = v' := by
    apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  have hlt : (vcpuRegOffA i).val < 4096 := by rw [vcpuRegOffA_val hi]; omega
  by_cases heq : v' = vc
  · subst heq
    have hne0 : vcpuRegOffA i ≠ 0#u64 := fun h => by
      have := congrArg UScalar.val h; rw [vcpuRegOffA_val hi] at this; change _ = 0 at this; omega
    have hne24 : vcpuRegOffA i ≠ 24#u64 := fun h => by
      have := congrArg UScalar.val h; rw [vcpuRegOffA_val hi] at this; change _ = 24 at this; omega
    have h1 := hPl.same_vcpu_ne hv' hlt (by decide) hne0
    rw [hwa0] at h1
    exact ⟨h1, hPl.same_vcpu_ne hv' hlt (by decide) hne24⟩
  · have h1 := hPl.disj_vcpu (ov₁ := vcpuRegOffA i) (ov₂ := 0#u64) hvc hv' (Ne.symm heq) hlt (by decide)
    rw [hwa0] at h1
    exact ⟨h1, hPl.disj_vcpu (ov₁ := vcpuRegOffA i) (ov₂ := 24#u64) hvc hv' (Ne.symm heq) hlt (by decide)⟩

private theorem carryA_of_restartA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {OS : Set U64} {s : S} {σ : State Unit} {xct : Tcb}
    (hTr : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hkct : σ.kheap σ.curThread = some (.tcb xct))
    (hos1 : ∀ y ∈ OS, L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) y = L.mem s y ∧
      L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa y 16#u64) = L.mem s (wa y 16#u64) ∧
      L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa y 24#u64) = L.mem s (wa y 24#u64)) :
    CarryA Z (L.mem s) σ →
      CarryA Z (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART))
        (stUpdA σ σ.curThread xct .restart) := by
  intro hC
  have hcap_os : ∀ y ∈ OS, capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) y =
      capAtA (L.mem s) y := fun y hy => by
    obtain ⟨h0, h8, -, -⟩ := hos1 y hy; unfold capAtA; rw [h0, h8]
  have hTy1 : TyKeepA σ (stUpdA σ σ.curThread xct .restart) := by
    refine ⟨fun o r cs ho => ?_, fun o t ho => ?_⟩
    · by_cases hp : o = σ.curThread
      · subst hp; unfold stUpdA setObjA at ho; simp [Function.update] at ho
      · unfold stUpdA setObjA at ho; simp [Function.update, hp] at ho; exact ⟨cs, ho⟩
    · by_cases hp : o = σ.curThread
      · subst hp; exact ⟨xct, hkct⟩
      · unfold stUpdA setObjA at ho; simp [Function.update, hp] at ho; exact ⟨t, ho⟩
  exact ⟨hC.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (hcap_os y (hsub y hy))),
    hC.2.of_keepA hTy1.1 hTy1.2 fun y hy => by
      rw [hcap_os y ((hTr.lk.members y).1 hy).1]; exact CapFinEqA.refl _⟩

/-- **Label 64 (`ARMVCPUAckVPPI`)** on `VcpuTopPostA`. -/
theorem vcpu_ack_vppi_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (hAK : VcpuArchKeepsA ar AR)
    (C : VcpuDecCtxA (st := st) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (length buf : U64) (calling : Bool) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x) :
    vcpu.decode_ack_vppi st ar s a vc length buf ⦃ res =>
      VcpuTopPostA (L := L) AR Z OS m calling σ
        ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
          decodeFl4VcpuAckVppi (Z := Unit) (specPtr vc) (args.map UScalar.bv)).run σ) s res ⦄ := by
  have hAR : AR a Z.hw := C.E.j.1.ar
  unfold vcpu.decode_ack_vppi
  by_cases hlen1 : length < 1#u64
  · rw [if_pos hlen1]
    unfold error.truncated
    rw [bind_ok, WP.spec_ok]
    have hlt : (args.map UScalar.bv).length < 1 := by
      rw [List.length_map, ← hlen]; exact hlen1
    have hd : (decodeFl4VcpuAckVppi (Z := Unit) (specPtr vc) (args.map UScalar.bv)).run σ =
        ({(.error .truncatedMessage, σ)}, False) := by
      unfold decodeFl4VcpuAckVppi NonDetE.whenE
      rw [if_pos hlt]; exact ndE_throw_bind _ _ _
    exact ⟨rfl, hAR, .truncatedMessage, liftME_vcpu_errA hd, Or.inl trivial⟩
  · rw [if_neg hlen1]
    have hge1 : 1 ≤ args.length := by
      have : ¬ length.val < 1 := hlen1
      omega
    have hct : sched.cur_thread st s = ok (L.curW s) := eq_of_spec_fd (sched.cur_thread.spec s)
    rw [hct, bind_ok]
    cases hargs_eq : args with
    | nil => simp [hargs_eq] at hge1
    | cons a0 rest =>
      have ha0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok a0 :=
        hargs 0#u64 a0 (by simp [hargs_eq])
      rw [ha0, bind_ok]
      have htid : layout.irq.TIMER_ID = 27#u64 := by
        unfold layout.irq.TIMER_ID; rfl
      rw [htid]
      by_cases h27 : a0 = 27#u64
      · subst h27
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hcurT : L.curW s ∈ Z.T := C.E.j.1.curT (L.cpu s) C.E.j.1.sch.cpuCs
        have hvc_st := vc_ne_stA C.hV.place hcurT
        refine WP.spec_bind (stall_vcpu_localA hAK hAR vc C.hStallT C.hStallC) ?_
        rintro ⟨s1, a1⟩ ⟨hs1, hAR1⟩
        dsimp only at hs1; subst s1
        change (do
          let s2 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
          let i ← lift (wa vc vcpu.VPPI_MASKED)
          let masked ← st.read s2 i
          let i1 ← lift (wa vc vcpu.VPPI_MASKED)
          let i2 ← lift (~~~1#u64)
          let i3 ← lift (masked &&& i2)
          let s3 ← st.write s2 i1 i3
          ok (core.result.Result.Ok (), s3, a1)) ⦃ _ ⦄
        obtain ⟨xct, hkct, hst_ok, hst_spec, E1, -, hos1, -, -⟩ :=
          C.E.restartA P Y hrun hcur hvs hvc_st
        rw [hst_ok, bind_ok]
        unfold vcpu.VPPI_MASKED
        simp only [lift, bind_ok, L.read_eq, L.write_eq, WP.spec_ok]
        -- Build spec decode + perform
        have hd : (decodeFl4VcpuAckVppi (Z := Unit) (specPtr vc) ((27#u64 :: rest).map UScalar.bv)).run σ =
            ({(.ok (.ackVppi (specPtr vc)), σ)}, False) := by
          unfold decodeFl4VcpuAckVppi NonDetE.whenE
          simp [the]
        obtain ⟨v, hkv, htv, hrv⟩ := C.hV.core.obj vc C.hvc
        have hne_vc_ct : specPtr vc ≠ σ.curThread := by
          intro h; rw [h, hkct] at hkv; cases hkv
        have hkv1 : (stUpdA σ σ.curThread xct .restart).kheap (specPtr vc) = some (.archObj (.vcpu v)) := by
          unfold stUpdA setObjA; simp [Function.update, hne_vc_ct, hkv]
        have hperf : fl4PerformVcpuInv (Z := Unit) (.ackVppi (specPtr vc))
            (stUpdA σ σ.curThread xct .restart) =
            ({([], updKSc (stUpdA σ σ.curThread xct .restart) (specPtr vc) (.archObj (.vcpu
              { v with vcpuVppiMasked := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer false })))},
             False) :=
          fl4PerformVcpuInv_ackVppi_eqA C.hV.arch hkv1
        -- Frame JAtZAX, TreeA, CarryA across `stA` write and `wa vc 16` write
        have hE1_a1 : JAtZAX (L := L) AR Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) a1
            (stUpdA σ σ.curThread xct .restart) m :=
          ⟨{ E1.j.1 with ar := hAR1 }, E1.j.2⟩
        have hTr1 : TreeA st OS Z.G.chains Z.G.par (L.wr s (stA (L.curW s)) sched.TS_RESTART) :=
          C.hTr.keepO hos1
        have hCs128 : ∀ c ∈ Z.Cs, c.val < 128 := by
          obtain ⟨n, -, hn128, hcn⟩ := C.E.j.1.csN
          intro c hc; have := (hcn c).1 hc; omega
        have hcpu128 : (L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART)).val < 128 := by
          rw [L.cpu_wr]; exact hCs128 _ C.E.j.1.sch.cpuCs
        have hfa1 := footA_of_wrA C.hfa (stA (L.curW s)) sched.TS_RESTART
        have hWvc : ∀ b, b = wa vc 16#u64 → VcPage Z.V b ∧ ∀ v' ∈ Z.V, b ≠ v' ∧ b ≠ wa v' 24#u64 := by
          rintro _ rfl
          refine ⟨vcpuHdr_in_vcPage C.hvc (by decide) (by decide), fun v' hv' => ?_⟩
          have hwa0 : wa v' 0#u64 = v' := by
            apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
          by_cases heq : v' = vc
          · subst heq
            have h1 := C.hV.place.same_vcpu_ne (o₁ := 16#u64) (o₂ := 0#u64) hv' (by decide) (by decide) (by decide)
            rw [hwa0] at h1
            exact ⟨h1, C.hV.place.same_vcpu_ne (o₁ := 16#u64) (o₂ := 24#u64) hv' (by decide) (by decide) (by decide)⟩
          · have h1 := C.hV.place.disj_vcpu (ov₁ := 16#u64) (ov₂ := 0#u64) C.hvc hv' (Ne.symm heq) (by decide) (by decide)
            rw [hwa0] at h1
            exact ⟨h1, C.hV.place.disj_vcpu (ov₁ := 16#u64) (ov₂ := 24#u64) C.hvc hv' (Ne.symm heq) (by decide) (by decide)⟩
        have h16_al : Aligned (wa vc 16#u64) := aligned_wa (C.hV.place.vc_al C.hvc) 16#u64 (by decide)
        obtain ⟨hJ2, hTr2, hCar2⟩ := vcpuNonLinkWr_frameA
          (v' := { v with vcpuVppiMasked := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer false })
          hE1_a1 hTr1 (by rw [L.ksb_wr]; exact C.hV.place) hCs128 hcpu128 C.hExt C.hSw hfa1
          (writesIn_wrA _ h16_al) hWvc C.hvc hkv1 rfl rfl C.hsub
        have hCar1 := carryA_of_restartA C.hTr C.hsub hkct hos1
        refine ⟨.vcpu (.ackVppi (specPtr vc)), liftME_vcpu_okA hd,
          stUpdA σ σ.curThread xct .restart, hst_spec, _, [], ?_, Or.inl ⟨Z, hJ2, hTr2, fun hC => hCar2 (hCar1 hC)⟩⟩
        unfold fl4ArchPerformInvocation NonDetE.liftE
        change (Except.ok [], _) ∈ ((fl4PerformVcpuInv (.ackVppi (specPtr vc)) >>= _) _).1
        rw [nd_bind_oneSc hperf]
        exact Set.mem_singleton _
      · rw [if_pos (bne_iff_ne.2 h27)]
        unfold error.invalid_arg
        rw [bind_ok, WP.spec_ok]
        have h27bv : a0.bv ≠ 27 := fun e => h27 (u64_eq_of_bv_eq e)
        have hd : (decodeFl4VcpuAckVppi (Z := Unit) (specPtr vc) ((a0 :: rest).map UScalar.bv)).run σ =
            ({(.error (.invalidArgument 0), σ)}, False) := by
          unfold decodeFl4VcpuAckVppi
          rw [ndE_whenE_false (by simp)]
          exact ndE_whenE_true (by simpa [the] using h27bv) _ _ _
        exact ⟨rfl, hAR, .invalidArgument 0, liftME_vcpu_errA hd, Or.inl rfl⟩

/-- `vcpu.reply1` is definitionally identical to `vspace.reply1` (`FrReplyA.reply1_jA`). -/
theorem vcpu_reply1_eq_vspace (s : S) (t : obj.Tcb) (call : Bool) (v : U64) :
    vcpu.reply1 st s t call v = vspace.reply1 st s t call v := rfl

/-- **Label 62 (`ARMVCPUReadReg`)** on `VcpuTopPostA` (reply-aware branch via `FrReplyA.reply1_jA`). -/
theorem vcpu_read_reg_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (C : VcpuDecCtxA (st := st) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hvcR : ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (Pl : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (length buf : U64) (call : Bool) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x) :
    vcpu.decode_read_reg st ar s a vc length call buf ⦃ res =>
      VcpuTopPostA (L := L) AR Z OS m call σ
        ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
          decodeFl4VcpuReadReg (Z := Unit) (specPtr vc) (args.map UScalar.bv)).run σ) s res ⦄ := by
  have hAR : AR a Z.hw := C.E.j.1.ar
  unfold vcpu.decode_read_reg
  by_cases hlen1 : length < 1#u64
  · rw [if_pos hlen1]
    unfold error.truncated; rw [bind_ok, WP.spec_ok]
    have hlt : (args.map UScalar.bv).length < 1 := by rw [List.length_map, ← hlen]; exact hlen1
    have hd : (decodeFl4VcpuReadReg (Z := Unit) (specPtr vc) (args.map UScalar.bv)).run σ =
        ({(.error .truncatedMessage, σ)}, False) := by
      unfold decodeFl4VcpuReadReg NonDetE.whenE; rw [if_pos hlt]; exact ndE_throw_bind _ _ _
    exact ⟨rfl, hAR, .truncatedMessage, liftME_vcpu_errA hd, Or.inl trivial⟩
  · rw [if_neg hlen1]
    have hge1 : 1 ≤ args.length := by have : ¬ length.val < 1 := hlen1; omega
    have hct : sched.cur_thread st s = ok (L.curW s) := eq_of_spec_fd (sched.cur_thread.spec s)
    rw [hct, bind_ok]
    cases hargs_eq : args with
    | nil => simp [hargs_eq] at hge1
    | cons field rest =>
      rw [hargs 0#u64 field (by simp [hargs_eq]), bind_ok]
      have hnum : (fl4_abi.consts.vcpu_reg.NUM).val = 64 := by
        unfold fl4_abi.consts.vcpu_reg.NUM; rfl
      by_cases hge64 : field ≥ fl4_abi.consts.vcpu_reg.NUM
      · rw [if_pos hge64]
        unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
        have hf64 : field.val ≥ vrNum := by
          have : fl4_abi.consts.vcpu_reg.NUM.val ≤ field.val := hge64
          unfold vrNum; omega
        have hd : (decodeFl4VcpuReadReg (Z := Unit) (specPtr vc) ((field :: rest).map UScalar.bv)).run σ =
            ({(.error (.invalidArgument 0), σ)}, False) := by
          unfold decodeFl4VcpuReadReg
          rw [ndE_whenE_false (by simp)]
          exact ndE_whenE_true (by simpa [the] using hf64) _ _ _
        exact ⟨rfl, hAR, .invalidArgument 0, liftME_vcpu_errA hd, Or.inl rfl⟩
      · rw [if_neg hge64, vcpu_num_lrs_eqA hP a, bind_ok]
        have hf_lt64 : field.val < 64 := by
          have : ¬ fl4_abi.consts.vcpu_reg.NUM.val ≤ field.val := hge64; omega
        have hlr0 : (fl4_abi.consts.vcpu_reg.VGIC_LR0).val = 48 := by
          unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
        have hlrs_val : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val = fl4NumLrs := by
          change (BitVec.ofNat 64 fl4NumLrs).toNat = fl4NumLrs
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := fl4NumLrs_le_16; omega)
        -- Shared body for the valid-field path (both `field ≥ 48 ∧ field - 48 < lrs` and `field < 48`)
        have hvalid_body : ¬ (field.val ≥ vrVgicLr0 ∧ field.val - vrVgicLr0 ≥ fl4NumLrs) →
            (do
              let (s1, a1) ← vcpu.stall_vcpu st ar s a vc
              let i1 ← ar.vcpu_gic_version a1
              let val ←
                if field = fl4_abi.consts.vcpu_reg.VGIC_VTR then do
                  let i2 ← ar.vcpu_vgic_vtr a1
                  vcpu.abi_vgic_vtr i2 (i1 = 3#u64)
                else if i1 = 3#u64 then vcpu.reg_get st s1 vc field
                else do
                  let b ← vcpu.is_vgic_ap1r field
                  if b then ok 0#u64 else vcpu.reg_get st s1 vc field
              let s2 ← sched.set_thread_state st s1 (L.curW s) sched.TS_RESTART
              let s3 ← vcpu.reply1 st s2 (L.curW s) call val
              ok (core.result.Result.Ok (), s3, a1)) ⦃ res =>
              VcpuTopPostA (L := L) AR Z OS m call σ
                ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
                  decodeFl4VcpuReadReg (Z := Unit) (specPtr vc) ((field :: rest).map UScalar.bv)).run σ) s res ⦄ := by
          intro hlr_ok
          have hcurT : L.curW s ∈ Z.T := C.E.j.1.curT (L.cpu s) C.E.j.1.sch.cpuCs
          have hvc_st := vc_ne_stA C.hV.place hcurT
          refine WP.spec_bind (stall_vcpu_localA hAK hAR vc C.hStallT C.hStallC) ?_
          rintro ⟨s1, a1⟩ ⟨hs1, hAR1⟩
          dsimp only at hs1; subst s1
          change (do
            let i1 ← ar.vcpu_gic_version a1
            let val ←
              if field = fl4_abi.consts.vcpu_reg.VGIC_VTR then do
                let i2 ← ar.vcpu_vgic_vtr a1
                vcpu.abi_vgic_vtr i2 (i1 = 3#u64)
              else if i1 = 3#u64 then vcpu.reg_get st s vc field
              else do
                let b ← vcpu.is_vgic_ap1r field
                if b then ok 0#u64 else vcpu.reg_get st s vc field
            let s2 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
            let s3 ← vcpu.reply1 st s2 (L.curW s) call val
            ok (core.result.Result.Ok (), s3, a1)) ⦃ _ ⦄
          obtain ⟨g, hga1, hgb1⟩ := hP.gic a1
          rw [hga1, bind_ok]
          have hgb1' : decide (g = 3#u64) = fl4GicV3 := hgb1
          obtain ⟨v, hkv, -, -⟩ := C.hV.core.obj vc C.hvc
          have hfield_eq : field = ⟨BitVec.ofNat 64 field.val⟩ := by
            apply UScalar.eq_of_val_eq
            change field.val = (BitVec.ofNat 64 field.val).toNat
            rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
          have hget_f : vcpu.reg_get st s vc field = ok (L.mem s (vcpuRegWA vc field.val)) := by
            conv_lhs => rw [hfield_eq]
            exact vcpu_reg_get_eqA s vc hf_lt64
          have hval_eval :
              (if field = fl4_abi.consts.vcpu_reg.VGIC_VTR then do
                let i2 ← ar.vcpu_vgic_vtr a1
                vcpu.abi_vgic_vtr i2 (g = 3#u64)
              else if g = 3#u64 then vcpu.reg_get st s vc field
              else do
                let b ← vcpu.is_vgic_ap1r field
                if b then ok 0#u64 else vcpu.reg_get st s vc field) =
              ok ⟨if field.val = vrVgicVtr then abiVgicVtr
                  else if ¬fl4GicV3 ∧ fl4IsVgicAp1r field.val then 0
                  else fl4VcpuRegGet v field.val⟩ := by
            by_cases hvtr : field.val = vrVgicVtr
            · have hvtr' : field = fl4_abi.consts.vcpu_reg.VGIC_VTR :=
                UScalar.eq_of_val_eq (by unfold fl4_abi.consts.vcpu_reg.VGIC_VTR vrVgicVtr at *; simpa using hvtr)
              rw [if_pos hvtr', if_pos hvtr, hP.vtr a1, bind_ok]
              have hdec : (decide (g = 3#u64)) = fl4GicV3 := hgb1'
              simpa [hdec] using vcpu_abi_vgic_vtr_eqA hP a1
            · have hvtr' : field ≠ fl4_abi.consts.vcpu_reg.VGIC_VTR :=
                fun e => hvtr (by have := congrArg UScalar.val e; unfold fl4_abi.consts.vcpu_reg.VGIC_VTR vrVgicVtr at *; simpa using this)
              rw [if_neg hvtr', if_neg hvtr]
              by_cases hg3 : g = 3#u64
              · have hfl : fl4GicV3 = true := by rw [← hgb1', decide_eq_true hg3]
                rw [if_pos hg3]
                simp only [hfl, not_true_eq_false, false_and, ↓reduceIte]
                rw [hget_f]
                congr 1; apply u64_eq_of_bv_eq
                exact C.hV.regs vc C.hvc v hkv field.val hf_lt64
              · have hfl : fl4GicV3 = false := by rw [← hgb1', decide_eq_false hg3]
                rw [if_neg hg3, vcpu_is_vgic_ap1r_eqA field, bind_ok]
                simp only [hfl, Bool.false_eq_true, not_false_eq_true, true_and]
                by_cases hap : fl4IsVgicAp1r field.val = true
                · rw [if_pos hap, if_pos hap]; rfl
                · rw [if_neg hap, if_neg hap, hget_f]
                  congr 1; apply u64_eq_of_bv_eq
                  exact C.hV.regs vc C.hvc v hkv field.val hf_lt64
          rw [hval_eval, bind_ok]
          obtain ⟨xct, hkct, hst_ok, hst_spec, E1, -, hos1, -, -⟩ :=
            C.E.restartA Pl Y hrun hcur hvs hvc_st
          rw [hst_ok, bind_ok, vcpu_reply1_eq_vspace]
          have hE1_a1 : JAtZAX (L := L) AR Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) a1
              (stUpdA σ σ.curThread xct .restart) m :=
            ⟨{ E1.j.1 with ar := hAR1 }, E1.j.2⟩
          have hTr1 : TreeA st OS Z.G.chains Z.G.par (L.wr s (stA (L.curW s)) sched.TS_RESTART) :=
            C.hTr.keepO hos1
          have hE_a1 : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a1 σ m :=
            { C.E with j := ⟨{ C.E.j.1 with ar := hAR1 }, C.E.j.2⟩ }
          have hO0 := C.E.stOffA RS.vc
          have hst_al : Aligned (stA (L.curW s)) := by
            rw [stA_eq_wa]; exact aligned_wa (C.hV.place.al_t _ hcurT) 3328#u64 (by decide)
          have hks1 : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
          have hcpu1 : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
          have hcur1 : L.curW (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.curW s := by
            set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART
            change L.mem s2 (L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD) = L.curW s
            rw [hcpu1, show L.nodeAt s2 (L.cpu s) layout.node.CUR_THREAD =
              L.nodeAt s (L.cpu s) layout.node.CUR_THREAD by unfold LawfulStore.nodeAt; rw [hks1]]
            exact mem_wr_neA hst_al (C.hV.place.node_al (L.cpu s) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide))
              (hO0.node (L.cpu s) C.E.j.1.sch.cpuCs layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide)).symm
          have hd : (decodeFl4VcpuReadReg (Z := Unit) (specPtr vc) ((field :: rest).map UScalar.bv)).run σ =
              ({(.ok (.readReg (specPtr vc) field.val), σ)}, False) := by
            unfold decodeFl4VcpuReadReg
            rw [ndE_whenE_false (by simp),
                ndE_whenE_false (by simp [the, vrNum]; omega),
                ndE_whenE_false (by simpa [the] using hlr_ok)]
            rfl
          have hne_vc_ct : specPtr vc ≠ σ.curThread := by
            intro h; rw [h, hkct] at hkv; cases hkv
          have hkv1 : (stUpdA σ σ.curThread xct .restart).kheap (specPtr vc) = some (.archObj (.vcpu v)) := by
            unfold stUpdA setObjA; simp [Function.update, hne_vc_ct, hkv]
          have hperf := fl4PerformVcpuInv_readReg_eqA field.val
            (show (stUpdA σ σ.curThread xct .restart).archState.armCurrentVcpu = none from C.hV.arch) hkv1
          have hsc_cur := C.E.j.1.sch.tcb (L.curW s) hcurT
          obtain ⟨x0, hk0, -, hsc0⟩ := hsc_cur
          rw [← C.E.j.1.sch.curThread, hkct] at hk0; cases hk0
          have hsc_some : xct.tcbSchedContext = some (scRenA m (L.mem s (scA (L.curW s)))) := by
            rw [hsc0, optScA, if_neg hcur.2.1]
          have hscC : L.mem s (scA (L.curW s)) ∈ Z.C := C.E.j.1.rest.scMem (L.curW s) hcurT hcur.2.1
          obtain ⟨ysc, nsc, hysc, -⟩ := C.E.j.1.sch.sc _ hscC
          have hrm0 : 0 < ysc.scRefillMax := by
            obtain ⟨y', n', hy', hrm'⟩ := C.E.j.1.rest.refillMax _ hscC
            rw [hysc] at hy'; cases hy'
            have hwH : L.mem s (scA (L.curW s)) ∈ H.scs := by rw [C.E.scs]; exact hscC
            have hrm_nz : L.rmax s (L.mem s (scA (L.curW s))) ≠ 0#u64 :=
              (C.E.sys.ent.bxi.2.2.2.2.act _ hwH).1 hcur.2.2
            rw [hrm']
            have e2 : L.rmax s (L.mem s (scA (L.curW s))) = L.mem s (wa (L.mem s (scA (L.curW s))) 72#u64) := by
              unfold LawfulStore.rmax; rw [maxA_eqA]
            rw [e2] at hrm_nz
            exact Nat.pos_of_ne_zero (fun e => hrm_nz (UScalar.eq_of_val_eq (by simpa using e)))
          have hne_st_sc : stA (L.curW s) ≠ scA (L.curW s) := by
            rw [scA]; exact (hO0.fld (L.curW s) hcurT 3464#u64 (by decide) (fun _ => by decide)).symm
          have hne_st_inq : stA (L.curW s) ≠ inqA (L.curW s) := by
            rw [inqA]; exact (hO0.fld (L.curW s) hcurT 3592#u64 (by decide) (fun _ => by decide)).symm
          have hrm1 : L.rmax (L.wr s (stA (L.curW s)) sched.TS_RESTART) (L.mem s (scA (L.curW s))) =
              L.rmax s (L.mem s (scA (L.curW s))) := by
            have hwH : L.mem s (scA (L.curW s)) ∈ H.scs := by rw [C.E.scs]; exact hscC
            have hmΩ : maxA (L.mem s (scA (L.curW s))) ∈ H.omega :=
              C.E.sys.ent.bxi.2.2.2.2.sub _ (C.E.sys.ent.bxi.2.2.2.2.all _ hwH).2.1
            have hma : Aligned (maxA (L.mem s (scA (L.curW s)))) := (C.E.sq.omega _ hmΩ).1
            have hmx : stA (L.curW s) ≠ maxA (L.mem s (scA (L.curW s))) :=
              fun e => hO0.om _ (Or.inr (Or.inr (Or.inr ⟨L.mem s (scA (L.curW s)), hscC, Or.inr (maxA_eqA _)⟩))) e.symm
            exact mem_wr_neA hst_al hma hmx
          have hrq1 : σ.curThread ∉ (stUpdA σ σ.curThread xct .restart).releaseQueue := by
            have hq : specPtr (L.curW s) ∉ σ.releaseQueue := by
              rw [C.E.j.1.rest.rel]; intro hm
              obtain ⟨r, hr, er⟩ := List.mem_map.1 hm
              have e' : r = L.curW s := specPtr_inj er; subst e'
              have hct : L.curW s ∈ H.tcbs := C.E.sq.curT
              have haf := C.E.sq.inR _ C.E.sq.cur _ hr
              exact ((C.E.sq.released _ hct).2 (by rw [haf]; exact hr)) hcur.1
            simpa [stUpdA, setObjA, C.E.j.1.sch.curThread] using hq
          have hk1_ct : (stUpdA σ σ.curThread xct .restart).kheap σ.curThread =
              some (.tcb { xct with tcbState := .restart }) := by
            unfold stUpdA setObjA; simp [Function.update]
          have hhy1 : ∃ y n, (stUpdA σ σ.curThread xct .restart).kheap
              (scRenA m (L.mem s (scA (L.curW s)))) = some (.schedContext y n) ∧ 0 < y.scRefillMax := by
            have hne_sc_ct : scRenA m (L.mem s (scA (L.curW s))) ≠ σ.curThread := by
              intro h; rw [h, hkct] at hysc; cases hysc
            refine ⟨ysc, nsc, ?_, hrm0⟩
            unfold stUpdA setObjA; simp [Function.update, hne_sc_ct, hysc]
          have hsc1 : L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (scA (L.curW s)) =
              L.mem s (scA (L.curW s)) :=
            mem_wr_neA hst_al (aligned_wa (C.hV.place.al_t _ hcurT) 3464#u64 (by decide)) hne_st_sc
          have hiq1 : L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (inqA (L.curW s)) =
              L.mem s (inqA (L.curW s)) :=
            mem_wr_neA hst_al (aligned_wa (C.hV.place.al_t _ hcurT) 3592#u64 (by decide)) hne_st_inq
          refine WP.spec_bind (reply1_jA hE_a1 RS hvcR hE1_a1 hTr1 hks1 hcpu1 hcur1
            hsc1 hiq1 hrm1 hk1_ct rfl hrq1 hsc_some hhy1 call _) ?_
          rintro s3 ⟨σ3, hrep3, hJ3, hTr3, hCar3⟩
          rw [WP.spec_ok]
          have hCar1 := carryA_of_restartA C.hTr C.hsub hkct hos1
          refine ⟨.vcpu (.readReg (specPtr vc) field.val), liftME_vcpu_okA hd,
            stUpdA σ σ.curThread xct .restart, hst_spec, stUpdA σ σ.curThread xct .restart, _, ?_,
            Or.inr ⟨σ3, hrep3, hJ3, hTr3, fun hC => hCar3 (hCar1 hC)⟩⟩
          unfold fl4ArchPerformInvocation NonDetE.liftE
          change (Except.ok _, _) ∈ ((fl4PerformVcpuInv (.readReg (specPtr vc) field.val) >>= _) _).1
          rw [nd_bind_oneSc hperf]
          exact Set.mem_singleton _
        by_cases hge48 : field ≥ fl4_abi.consts.vcpu_reg.VGIC_LR0
        · rw [if_pos hge48]
          have hge48' : 48 ≤ field.val := by
            have : fl4_abi.consts.vcpu_reg.VGIC_LR0.val ≤ field.val := hge48; omega
          have hsub_eq := u64_sub_ok (x := field) (y := fl4_abi.consts.vcpu_reg.VGIC_LR0)
            (by rw [hlr0]; omega)
          have hsub_val : (⟨BitVec.ofNat 64 (field.val - fl4_abi.consts.vcpu_reg.VGIC_LR0.val)⟩ : U64).val =
              field.val - fl4_abi.consts.vcpu_reg.VGIC_LR0.val := by
            change (BitVec.ofNat 64 _).toNat = _
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          rw [hsub_eq, bind_ok]
          set sub : U64 := ⟨BitVec.ofNat 64 (field.val - fl4_abi.consts.vcpu_reg.VGIC_LR0.val)⟩
          by_cases hge_lrs : sub ≥ ⟨BitVec.ofNat 64 fl4NumLrs⟩
          · rw [if_pos hge_lrs]
            unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
            have hcond : field.val ≥ vrVgicLr0 ∧ field.val - vrVgicLr0 ≥ fl4NumLrs := by
              have h1 : fl4NumLrs ≤ sub.val := by
                have : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val ≤ sub.val := hge_lrs
                omega
              unfold vrVgicLr0; omega
            have hd : (decodeFl4VcpuReadReg (Z := Unit) (specPtr vc) ((field :: rest).map UScalar.bv)).run σ =
                ({(.error (.invalidArgument 0), σ)}, False) := by
              unfold decodeFl4VcpuReadReg
              rw [ndE_whenE_false (by simp),
                  ndE_whenE_false (by simp [the, vrNum]; omega)]
              exact ndE_whenE_true (by simpa [the] using hcond) _ _ _
            exact ⟨rfl, hAR, .invalidArgument 0, liftME_vcpu_errA hd, Or.inl rfl⟩
          · rw [if_neg hge_lrs]
            apply hvalid_body
            intro hbad
            apply hge_lrs
            change (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val ≤ sub.val
            rw [hlrs_val, hsub_val, hlr0]
            unfold vrVgicLr0 at hbad; omega
        · rw [if_neg hge48]
          apply hvalid_body
          intro hbad
          apply hge48
          change fl4_abi.consts.vcpu_reg.VGIC_LR0.val ≤ field.val
          rw [hlr0]; unfold vrVgicLr0 at hbad; omega

/-! ### Helper for `VcpuRelA` across `restartA` and `reg_set` + optional `sync_vgic_status` -/

private theorem vcpuRelA_of_restartA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {OS Ub : Set U64} {s : S} {σ : State Unit} {xct : Tcb}
    (hV : VcpuRelA (L := L) Z OS Ub s σ)
    (hcurT : L.curW s ∈ Z.T)
    (hCurNoRun : L.mem s (runVcpuA (L.curW s)) = 0#u64)
    (hkct : σ.kheap σ.curThread = some (.tcb xct))
    (hcore1 : VcpuCoreA (L := L) Z (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (stUpdA σ σ.curThread xct .restart))
    (hos1 : ∀ y ∈ OS, L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) y = L.mem s y ∧
      L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa y 16#u64) = L.mem s (wa y 16#u64) ∧
      L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa y 24#u64) = L.mem s (wa y 24#u64))
    (hCs128 : ∀ c ∈ Z.Cs, c.val < 128)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    (hO0_node : ∀ c ∈ Z.Cs, L.nodeAt s c layout.node.IDLE_THREAD ≠ stA (L.curW s))
    (hTcbDisj : ∀ t₁ ∈ Z.T, ∀ t₂ ∈ Z.T, ∀ o₁ o₂ : U64, o₁.val < 4096 → o₂.val < 4096 →
      (t₁ ≠ t₂ ∨ o₁ ≠ o₂) → wa t₁ o₁ ≠ wa t₂ o₂) :
    VcpuRelA (L := L) Z OS Ub (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (stUpdA σ σ.curThread xct .restart) := by
  set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART
  set σ1 := stUpdA σ σ.curThread xct .restart
  have hst_al : Aligned (stA (L.curW s)) := by
    rw [stA_eq_wa]; exact aligned_wa (hV.place.al_t _ hcurT) 3328#u64 (by decide)
  have hvc_mem : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s2 (wa v o) = L.mem s (wa v o) := fun v hv o ho ho8 => by
    have hne : stA (L.curW s) ≠ wa v o := by
      rw [stA_eq_wa]; exact (hV.place.disj_tcb v hv (L.curW s) hcurT o 3328#u64 ho (by decide)).symm
    exact mem_wr_neA hst_al (aligned_wa (hV.place.vc_al hv) o ho8) hne
  have hwa0 : ∀ v : U64, wa v 0#u64 = v := fun v => by
    apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  have hvc0 : ∀ v ∈ Z.V, L.mem s2 v = L.mem s v := fun v hv => by
    rw [← hwa0 v]; exact hvc_mem v hv 0#u64 (by decide) (by decide)
  have htcb_other : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → o ≠ 3328#u64 →
      L.mem s2 (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 hne => by
    have hneq : stA (L.curW s) ≠ wa t o := by
      rw [stA_eq_wa]; exact hTcbDisj _ hcurT t ht 3328#u64 o (by decide) ho (Or.inr hne.symm)
    exact mem_wr_neA hst_al (aligned_wa (hV.place.al_t t ht) o ho8) hneq
  have hrun_mem : ∀ t ∈ Z.T, L.mem s2 (runVcpuA t) = L.mem s (runVcpuA t) := fun t ht => by
    have hreq : runVcpuA t = wa t 3672#u64 := by unfold runVcpuA; rfl
    rw [hreq]; exact htcb_other t ht 3672#u64 (by decide) (by decide) (by decide)
  have hkv_eq : ∀ v ∈ Z.V, ∀ x, σ1.kheap (specPtr v) = some (.archObj (.vcpu x)) →
      σ.kheap (specPtr v) = some (.archObj (.vcpu x)) := fun v hv x hkx => by
    obtain ⟨v0, hkv0, -, -⟩ := hV.core.obj v hv
    have hne : specPtr v ≠ σ.curThread := fun h => by rw [h, hkct] at hkv0; cases hkv0
    unfold σ1 stUpdA setObjA at hkx
    simpa [Function.update, hne] using hkx
  refine ⟨hcore1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hV.arch, by rw [L.ksb_wr]; exact hV.place⟩
  · intro v hv; rw [hvc_mem v hv 8#u64 (by decide) (by decide)]; exact hV.owner v hv
  · intro v hv x hkx; rw [hvc_mem v hv 16#u64 (by decide) (by decide)]; exact hV.vppi v hv x (hkv_eq v hv x hkx)
  · intro v hv x hkx; rw [hvc_mem v hv 32#u64 (by decide) (by decide)]; exact hV.runOff v hv x (hkv_eq v hv x hkx)
  · intro v hv x hkx; rw [hvc_mem v hv 40#u64 (by decide) (by decide)]; exact hV.runOut v hv x (hkv_eq v hv x hkx)
  · intro v hv x hkx i hi
    have hlt : (vcpuRegOffA i).val < 4096 := by rw [vcpuRegOffA_val hi]; omega
    have h8 : (vcpuRegOffA i).val % 8 = 0 := by rw [vcpuRegOffA_val hi]; omega
    rw [vcpuRegWA, hvc_mem v hv (vcpuRegOffA i) hlt h8]
    exact hV.regs v hv x (hkv_eq v hv x hkx) i hi
  · intro v hv t ht hne
    rw [hvc0 v hv] at ht
    obtain ⟨htT, htv⟩ := hV.bind_v2t v hv t ht hne
    exact ⟨htT, by rw [htcb_other t htT 3664#u64 (by decide) (by decide) (by decide)]; exact htv⟩
  · intro t ht v hv hne
    rw [htcb_other t ht 3664#u64 (by decide) (by decide) (by decide)] at hv
    obtain ⟨hvV, hvt⟩ := hV.bind_t2v t ht v hv hne
    exact ⟨hvV, by rw [hvc0 v hvV]; exact hvt⟩
  · intro v hv c hc hne
    rw [hvc_mem v hv 24#u64 (by decide) (by decide)] at hc
    obtain ⟨hcT, hcv⟩ := hV.run_v2c v hv c hc hne
    exact ⟨hcT, by rw [hrun_mem c hcT]; exact hcv⟩
  · intro c hc v hv hne
    rw [hrun_mem c hc] at hv
    obtain ⟨hvV, hvc'⟩ := hV.run_c2v c hc v hv hne
    exact ⟨hvV, by rw [hvc_mem v hvV 24#u64 (by decide) (by decide)]; exact hvc'⟩
  · intro c hc hne
    rw [hrun_mem c hc] at hne
    have hne_c : c ≠ L.curW s := fun h => by subst h; exact hne hCurNoRun
    have hne_st : stA (L.curW s) ≠ stA c := by
      rw [stA_eq_wa, stA_eq_wa]
      exact hTcbDisj _ hcurT c hc 3328#u64 3328#u64 (by decide) (by decide) (Or.inl hne_c.symm)
    rw [mem_wr_neA hst_al (by rw [stA_eq_wa]; exact aligned_wa (hV.place.al_t c hc) 3328#u64 (by decide)) hne_st]
    exact hV.run_state c hc hne
  · intro t ht hne
    rw [htcb_other t ht 3664#u64 (by decide) (by decide) (by decide)] at hne
    rw [hrun_mem t ht]; exact hV.bind_run_disj t ht hne
  · intro c hc
    have hni : L.nodeAt s2 c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD := by
      unfold LawfulStore.nodeAt; rw [L.ksb_wr]
    have hal_ni : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
      hV.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)
    have hmem_ni : L.mem s2 (L.nodeAt s2 c layout.node.IDLE_THREAD) =
        L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) := by
      rw [hni]; exact mem_wr_neA hst_al hal_ni (hO0_node c hc).symm
    rw [hmem_ni]
    have hidT := hIdleT c hc
    rw [htcb_other _ hidT 3664#u64 (by decide) (by decide) (by decide), hrun_mem _ hidT]
    exact hV.idle_no_vcpu c hc
  · intro v hv hor
    rw [hvc0 v hv, hvc_mem v hv 24#u64 (by decide) (by decide)] at hor
    obtain ⟨y, hy, hcap⟩ := hV.live v hv hor
    refine ⟨y, hy, ?_⟩
    obtain ⟨h0, h8, -, -⟩ := hos1 y hy
    unfold capAtA; rw [h0, h8]; exact hcap

private theorem sanitizeVgicHcr_u32 (v : Word) (gicV3 : Bool) :
    ucast 64 (ucast 32 (sanitizeVgicHcr v gicV3)) = sanitizeVgicHcr v gicV3 := by
  have hlt : (sanitizeVgicHcr v gicV3).toNat < 2 ^ 32 := by
    unfold sanitizeVgicHcr
    cases gicV3
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    · simp only [↓reduceIte, BitVec.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  apply BitVec.eq_of_toNat_eq
  simp [ucast]; omega

private theorem vcpu_reg_sync_frameA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a a1 : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64} {xct : Tcb} {v : Vcpu}
    (C : VcpuDecCtxA (st := st) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    (hAR1 : AR a1 Z.hw)
    (hkct : σ.kheap σ.curThread = some (.tcb xct))
    (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu v)))
    (E1 : JAtZAX (L := L) AR Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) a
      (stUpdA σ σ.curThread xct .restart) m)
    (hos1 : ∀ y ∈ OS, L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) y = L.mem s y ∧
      L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa y 16#u64) = L.mem s (wa y 16#u64) ∧
      L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa y 24#u64) = L.mem s (wa y 24#u64))
    (reg : U64) (hreg : reg.val < 64) (val : U64)
    (hhcr32 : reg.val = vrVgicHcr → ucast 64 (ucast 32 val.bv) = val.bv) (doSync : Bool) :
    (do
      let s3 ← vcpu.reg_set st (L.wr s (stA (L.curW s)) sched.TS_RESTART) vc reg val
      if doSync then vcpu.sync_vgic_status st s3 vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ fl4GicV3
      else ok s3) ⦃ s' =>
      let v1 := fl4VcpuRegSet reg.val val.bv v
      let v2 := if doSync then syncVgicStatus v1 fl4NumLrs fl4GicV3 else v1
      let σ2 := updKSc (stUpdA σ σ.curThread xct .restart) (specPtr vc) (.archObj (.vcpu v2))
      JAtZAX (L := L) AR Z s' a1 σ2 m ∧
      TreeA st OS Z.G.chains Z.G.par s' ∧
      (CarryA Z (L.mem s) σ → CarryA Z (L.mem s') σ2) ⦄ := by
  set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART
  set σ1 := stUpdA σ σ.curThread xct .restart
  have hreg_eq : reg = ⟨BitVec.ofNat 64 reg.val⟩ := by
    apply UScalar.eq_of_val_eq
    change reg.val = (BitVec.ofNat 64 reg.val).toNat
    rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
  have hset : vcpu.reg_set st s2 vc reg val = ok (L.wr s2 (vcpuRegWA vc reg.val) val) := by
    conv_lhs => rw [hreg_eq]
    exact vcpu_reg_set_eqA s2 vc hreg val
  rw [hset, bind_ok]
  set s3 := L.wr s2 (vcpuRegWA vc reg.val) val
  have hcurT : L.curW s ∈ Z.T := C.E.j.1.curT (L.cpu s) C.E.j.1.sch.cpuCs
  have hE1_a1 : JAtZAX (L := L) AR Z s2 a1 σ1 m := ⟨{ E1.1 with ar := hAR1 }, E1.2⟩
  have hTr1 : TreeA st OS Z.G.chains Z.G.par s2 := C.hTr.keepO hos1
  have hCar1 := carryA_of_restartA C.hTr C.hsub hkct hos1
  have hCs128 : ∀ c ∈ Z.Cs, c.val < 128 := by
    obtain ⟨n, -, hn128, hcn⟩ := C.E.j.1.csN
    intro c hc; have := (hcn c).1 hc; omega
  have hcpu128 : (L.cpu s2).val < 128 := by rw [L.cpu_wr]; exact hCs128 _ C.E.j.1.sch.cpuCs
  have hfa1 := footA_of_wrA C.hfa (stA (L.curW s)) sched.TS_RESTART
  have hne_vc_ct : specPtr vc ≠ σ.curThread := fun h => by rw [h, hkct] at hkv; cases hkv
  have hkv1 : σ1.kheap (specPtr vc) = some (.archObj (.vcpu v)) := by
    unfold σ1 stUpdA setObjA; simp [Function.update, hne_vc_ct, hkv]
  have hreg_al : Aligned (vcpuRegWA vc reg.val) :=
    C.hV.place.vcPage_al (vcpuRegWA_in_vcPage C.hvc hreg)
  have hPl2 : VcPlacedA Z OS Ub (L.ksb s2) := by rw [L.ksb_wr]; exact C.hV.place
  have hmeta1 := fl4VcpuRegSet_pres_metaA reg.val val.bv v
  cases doSync with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    obtain ⟨hJ2, hTr2, hCar2⟩ := vcpuNonLinkWr_frameA hE1_a1 hTr1 hPl2 hCs128 hcpu128
      C.hExt C.hSw hfa1 (writesIn_wrA s2 hreg_al) (vcpuRegWA_nonLinkA C.hV.place C.hvc hreg)
      C.hvc hkv1 hmeta1.1 hmeta1.2.2.1 C.hsub
    exact ⟨hJ2, hTr2, fun hC => hCar2 (hCar1 hC)⟩
  | true =>
    simp only [↓reduceIte]
    have hO0 := C.E.stOffA (vc_ne_stA C.hV.place hcurT)
    have hO0_node : ∀ c ∈ Z.Cs, L.nodeAt s c layout.node.IDLE_THREAD ≠ stA (L.curW s) := fun c hc =>
      hO0.node c hc layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)
    have hTcbDisj : ∀ t₁ ∈ Z.T, ∀ t₂ ∈ Z.T, ∀ o₁ o₂ : U64, o₁.val < 4096 → o₂.val < 4096 →
        (t₁ ≠ t₂ ∨ o₁ ≠ o₂) → wa t₁ o₁ ≠ wa t₂ o₂ := by
      intro t₁ ht₁ t₂ ht₂ o₁ o₂ ho₁ ho₂ hne heq
      have h1 : t₁ ∈ H.tcbs := by rw [C.E.tcbs]; exact ht₁
      have h2 : t₂ ∈ H.tcbs := by rw [C.E.tcbs]; exact ht₂
      have hta1 : TcbAddr t₁ := C.E.sq.tcbs t₁ h1
      have hta2 : TcbAddr t₂ := C.E.sq.tcbs t₂ h2
      have hb1 := t₁.hBounds; have hb2 := t₂.hBounds
      simp only [U64.size_def, U64.numBits, UScalar.size, UScalarTy.numBits] at hb1 hb2
      have h4k1 := hta1.align; have h4k2 := hta2.align
      have hw1 : (wa t₁ o₁).val = t₁.val + o₁.val := by
        rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      have hw2 : (wa t₂ o₂).val = t₂.val + o₂.val := by
        rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      have hval := congrArg UScalar.val heq
      rw [hw1, hw2] at hval
      cases hne with
      | inl hne_t =>
        exact hne_t (UScalar.eq_of_val_eq (by omega))
      | inr hne_o =>
        by_cases htEq : t₁ = t₂
        · subst htEq; exact hne_o (UScalar.eq_of_val_eq (by omega))
        · exact htEq (UScalar.eq_of_val_eq (by omega))
    have hV2 : VcpuRelA (L := L) Z OS Ub s2 σ1 :=
      vcpuRelA_of_restartA C.hV hcurT C.hCurNoRun hkct E1.2.1 hos1 hCs128 C.hIdleT hO0_node hTcbDisj
    have hksFit2 : (L.ksb s2).val + ksSizeA ≤ 2 ^ 64 := by rw [L.ksb_wr]; exact C.E.j.1.ksFit
    have hIdleT2 : ∀ c ∈ Z.Cs, L.mem s2 (L.nodeAt s2 c layout.node.IDLE_THREAD) ∈ Z.T := fun c hc => by
      have hni : L.nodeAt s2 c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD := by
        unfold LawfulStore.nodeAt; rw [L.ksb_wr]
      have hst_al : Aligned (stA (L.curW s)) := by
        rw [stA_eq_wa]; exact aligned_wa (C.hV.place.al_t _ hcurT) 3328#u64 (by decide)
      have hal_ni : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
        C.hV.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)
      rw [hni, mem_wr_neA hst_al hal_ni (hO0_node c hc).symm]; exact C.hIdleT c hc
    have hV3 : VcpuRelA (L := L) Z OS Ub s3
        (updKSc σ1 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet reg.val val.bv v)))) :=
      hV2.upd_regA hksFit2 hCs128 hIdleT2 C.hvc hkv1 hreg val hhcr32
    have hksFit3 : (L.ksb s3).val + ksSizeA ≤ 2 ^ 64 := by rw [L.ksb_wr]; exact hksFit2
    have hIdleT3 : ∀ c ∈ Z.Cs, L.mem s3 (L.nodeAt s3 c layout.node.IDLE_THREAD) ∈ Z.T := fun c hc => by
      have hni : L.nodeAt s3 c layout.node.IDLE_THREAD = L.nodeAt s2 c layout.node.IDLE_THREAD := by
        unfold LawfulStore.nodeAt; rw [L.ksb_wr]
      have hal_ni : Aligned (L.nodeAt s2 c layout.node.IDLE_THREAD) :=
        hPl2.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)
      have hne_ni : vcpuRegWA vc reg.val ≠ L.nodeAt s2 c layout.node.IDLE_THREAD :=
        fun heq => hPl2.disj_node hksFit2 (vcpuRegWA_in_vcPage C.hvc hreg) (hCs128 c hc)
          (by unfold layout.node.IDLE_THREAD; decide) heq
      rw [hni, mem_wr_neA hreg_al hal_ni hne_ni]; exact hIdleT2 c hc
    refine WP.spec_mono (sync_vgic_status_refinesA hV3 hksFit3 hCs128 hIdleT3 C.hvc (updKSc_same σ1 _ _)) ?_
    rintro s4 ⟨-, hwr4⟩
    have hwr_all : WritesIn st s2 s4 (fun b =>
        b = vcpuRegWA vc reg.val ∨ b = vcpuRegWA vc vrVgicElrsr ∨
        b = vcpuRegWA vc vrVgicEisr ∨ b = vcpuRegWA vc vrVgicMisr) := by
      refine ⟨hwr4.1.trans (L.ksb_wr _ _ _), hwr4.2.1.trans (L.cpu_wr _ _ _), fun b hb hnot => ?_⟩
      have hnot4 : ¬ (b = vcpuRegWA vc vrVgicElrsr ∨ b = vcpuRegWA vc vrVgicEisr ∨ b = vcpuRegWA vc vrVgicMisr) :=
        fun h => hnot (Or.inr h)
      have hnot3 : b ≠ vcpuRegWA vc reg.val := fun h => hnot (Or.inl h)
      rw [hwr4.2.2 b hb hnot4]
      exact mem_wr_neA hreg_al hb hnot3.symm
    have hW_all : ∀ b, (b = vcpuRegWA vc reg.val ∨ b = vcpuRegWA vc vrVgicElrsr ∨
        b = vcpuRegWA vc vrVgicEisr ∨ b = vcpuRegWA vc vrVgicMisr) →
        VcPage Z.V b ∧ ∀ v' ∈ Z.V, b ≠ v' ∧ b ≠ wa v' 24#u64 := by
      intro b hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact vcpuRegWA_nonLinkA C.hV.place C.hvc hreg _ rfl
      · exact vcpuRegWA_nonLinkA C.hV.place C.hvc (by unfold vrVgicElrsr; omega) _ rfl
      · exact vcpuRegWA_nonLinkA C.hV.place C.hvc (by unfold vrVgicEisr; omega) _ rfl
      · exact vcpuRegWA_nonLinkA C.hV.place C.hvc (by unfold vrVgicMisr; omega) _ rfl
    have hmeta2 := syncVgicStatus_pres_metaA (fl4VcpuRegSet reg.val val.bv v) fl4NumLrs fl4GicV3
    obtain ⟨hJ2, hTr2, hCar2⟩ := vcpuNonLinkWr_frameA hE1_a1 hTr1 hPl2 hCs128 hcpu128
      C.hExt C.hSw hfa1 hwr_all hW_all C.hvc hkv1
      (hmeta2.1.trans hmeta1.1) (hmeta2.2.2.1.trans hmeta1.2.2.1) C.hsub
    exact ⟨hJ2, hTr2, fun hC => hCar2 (hCar1 hC)⟩

/-- **Label 63 (`ARMVCPUWriteReg`)** on `VcpuTopPostA`. -/
theorem vcpu_write_reg_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (C : VcpuDecCtxA (st := st) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (Pl : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (length buf : U64) (call : Bool) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x) :
    vcpu.decode_write_reg st ar s a vc length buf ⦃ res =>
      VcpuTopPostA (L := L) AR Z OS m call σ
        ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
          decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc) (args.map UScalar.bv)).run σ) s res ⦄ := by
  have hAR : AR a Z.hw := C.E.j.1.ar
  unfold vcpu.decode_write_reg
  by_cases hlen2 : length < 2#u64
  · rw [if_pos hlen2]
    unfold error.truncated; rw [bind_ok, WP.spec_ok]
    have hlt : (args.map UScalar.bv).length < 2 := by rw [List.length_map, ← hlen]; exact hlen2
    have hd : (decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc) (args.map UScalar.bv)).run σ =
        ({(.error .truncatedMessage, σ)}, False) := by
      unfold decodeFl4VcpuWriteReg NonDetE.whenE; rw [if_pos hlt]; exact ndE_throw_bind _ _ _
    exact ⟨rfl, hAR, .truncatedMessage, liftME_vcpu_errA hd, Or.inl trivial⟩
  · rw [if_neg hlen2]
    have hge2 : 2 ≤ args.length := by have : ¬ length.val < 2 := hlen2; omega
    have hct : sched.cur_thread st s = ok (L.curW s) := eq_of_spec_fd (sched.cur_thread.spec s)
    rw [hct, bind_ok]
    cases hargs_eq : args with
    | nil => simp [hargs_eq] at hge2
    | cons field rest =>
      cases hrest_eq : rest with
      | nil => simp [hargs_eq, hrest_eq] at hge2
      | cons val rest2 =>
        rw [hargs 0#u64 field (by simp [hargs_eq]), bind_ok,
            hargs 1#u64 val (by simp [hargs_eq, hrest_eq]), bind_ok]
        have hnum : (fl4_abi.consts.vcpu_reg.NUM).val = 64 := by
          unfold fl4_abi.consts.vcpu_reg.NUM; rfl
        have hlr0 : (fl4_abi.consts.vcpu_reg.VGIC_LR0).val = 48 := by
          unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
        by_cases hge64 : field ≥ fl4_abi.consts.vcpu_reg.NUM
        · rw [if_pos hge64]
          unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
          have hf64 : field.val ≥ vrNum := by
            have : fl4_abi.consts.vcpu_reg.NUM.val ≤ field.val := hge64
            unfold vrNum; omega
          have hd : (decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc)
              ((field :: val :: rest2).map UScalar.bv)).run σ =
              ({(.error (.invalidArgument 0), σ)}, False) := by
            unfold decodeFl4VcpuWriteReg
            rw [ndE_whenE_false (by simp)]
            exact ndE_whenE_true (by simpa [the] using Or.inl hf64) _ _ _
          exact ⟨rfl, hAR, .invalidArgument 0, liftME_vcpu_errA hd, Or.inl rfl⟩
        · rw [if_neg hge64, vcpu_is_readonly_reg_eqA field, bind_ok]
          have hf_lt64 : field.val < 64 := by
            have : ¬ fl4_abi.consts.vcpu_reg.NUM.val ≤ field.val := hge64; omega
          by_cases hro : fl4VcpuRegReadOnly field.val = true
          · rw [if_pos hro]
            unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
            have hd : (decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc)
                ((field :: val :: rest2).map UScalar.bv)).run σ =
                ({(.error (.invalidArgument 0), σ)}, False) := by
              unfold decodeFl4VcpuWriteReg
              rw [ndE_whenE_false (by simp)]
              exact ndE_whenE_true (by simpa [the] using Or.inr hro) _ _ _
            exact ⟨rfl, hAR, .invalidArgument 0, liftME_vcpu_errA hd, Or.inl rfl⟩
          · rw [if_neg hro, vcpu_num_lrs_eqA hP a, bind_ok]
            obtain ⟨g, hga, hgb⟩ := hP.gic a
            rw [hga, bind_ok]
            have hgb' : decide (g = 3#u64) = fl4GicV3 := hgb
            have hlrs_val : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val = fl4NumLrs := by
              change (BitVec.ofNat 64 fl4NumLrs).toNat = fl4NumLrs
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := fl4NumLrs_le_16; omega)
            have hcurT : L.curW s ∈ Z.T := C.E.j.1.curT (L.cpu s) C.E.j.1.sch.cpuCs
            have hvc_st := vc_ne_stA C.hV.place hcurT
            obtain ⟨v, hkv, -, -⟩ := C.hV.core.obj vc C.hvc
            have hnot_bad : ¬ (field.val ≥ vrNum ∨ fl4VcpuRegReadOnly field.val = true) := by
              unfold vrNum; exact fun h => h.elim (by omega) hro
            by_cases hge48 : field ≥ fl4_abi.consts.vcpu_reg.VGIC_LR0
            · rw [if_pos hge48]
              have hge48' : 48 ≤ field.val := by
                have : fl4_abi.consts.vcpu_reg.VGIC_LR0.val ≤ field.val := hge48; omega
              have hsub_eq := u64_sub_ok (x := field) (y := fl4_abi.consts.vcpu_reg.VGIC_LR0)
                (by rw [hlr0]; omega)
              have hsub_val : (⟨BitVec.ofNat 64 (field.val - fl4_abi.consts.vcpu_reg.VGIC_LR0.val)⟩ : U64).val =
                  field.val - fl4_abi.consts.vcpu_reg.VGIC_LR0.val := by
                change (BitVec.ofNat 64 _).toNat = _
                rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
              rw [hsub_eq, bind_ok]
              set sub : U64 := ⟨BitVec.ofNat 64 (field.val - fl4_abi.consts.vcpu_reg.VGIC_LR0.val)⟩
              by_cases hge_lrs : sub ≥ ⟨BitVec.ofNat 64 fl4NumLrs⟩
              · rw [if_pos hge_lrs]
                unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
                have hcond : field.val - vrVgicLr0 ≥ fl4NumLrs := by
                  have h1 : fl4NumLrs ≤ sub.val := by
                    have : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val ≤ sub.val := hge_lrs; omega
                  unfold vrVgicLr0; omega
                have hd : (decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc)
                    ((field :: val :: rest2).map UScalar.bv)).run σ =
                    ({(.error (.invalidArgument 0), σ)}, False) := by
                  unfold decodeFl4VcpuWriteReg
                  rw [ndE_whenE_false (by simp), ndE_whenE_false (by simpa [the] using hnot_bad),
                      if_pos (by simp [the, vrVgicLr0]; omega)]
                  exact ndE_whenE_true (by simpa [the] using hcond) _ _ _
                exact ⟨rfl, hAR, .invalidArgument 0, liftME_vcpu_errA hd, Or.inl rfl⟩
              · rw [if_neg hge_lrs]
                have hlt_lrs : ¬ (field.val - vrVgicLr0 ≥ fl4NumLrs) := by
                  intro hbad; apply hge_lrs
                  change (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val ≤ sub.val
                  rw [hlrs_val, hsub_val, hlr0]; unfold vrVgicLr0 at hbad; omega
                have hsan := vcpu_sanitize_vgic_lr_eqA val fl4GicV3
                rw [show (decide (g = 3#u64)) = fl4GicV3 from hgb']
                rw [hsan, bind_ok]
                cases hopt : sanitizeVgicLr val.bv fl4GicV3 with
                | none =>
                  simp only [Option.map_none]
                  unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
                  have hd : (decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc)
                      ((field :: val :: rest2).map UScalar.bv)).run σ =
                      ({(.error (.invalidArgument 1), σ)}, False) := by
                    unfold decodeFl4VcpuWriteReg
                    rw [ndE_whenE_false (by simp), ndE_whenE_false (by simpa [the] using hnot_bad),
                        if_pos (by simp [the, vrVgicLr0]; omega),
                        ndE_whenE_false (by simpa [the] using hlt_lrs)]
                    simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, the, hopt]; rfl
                  exact ⟨rfl, hAR, .invalidArgument 1, liftME_vcpu_errA hd, Or.inl rfl⟩
                | some san =>
                  simp only [Option.map_some]
                  refine WP.spec_bind (stall_vcpu_localA hAK hAR vc C.hStallT C.hStallC) ?_
                  rintro ⟨s1, a1⟩ ⟨hs1, hAR1⟩
                  dsimp only at hs1; subst s1
                  change (do
                    let s2 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
                    let s3 ← vcpu.reg_set st s2 vc field ⟨san⟩
                    let s4 ← vcpu.sync_vgic_status st s3 vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ fl4GicV3
                    ok (core.result.Result.Ok (), s4, a1)) ⦃ _ ⦄
                  obtain ⟨xct, hkct, hst_ok, hst_spec, E1, -, hos1, -, -⟩ :=
                    C.E.restartA Pl Y hrun hcur hvs hvc_st
                  rw [hst_ok, bind_ok]
                  have hne_vc_ct : specPtr vc ≠ σ.curThread := fun h => by rw [h, hkct] at hkv; cases hkv
                  have hkv1 : (stUpdA σ σ.curThread xct .restart).kheap (specPtr vc) = some (.archObj (.vcpu v)) := by
                    unfold stUpdA setObjA; simp [Function.update, hne_vc_ct, hkv]
                  have hnot_ap1r : fl4IsVgicAp1r field.val = false := by
                    unfold fl4IsVgicAp1r vrVgicAp1r0 vrVgicAp1r3; simp; omega
                  have hsync_cond : field.val ≥ vrVgicLr0 ∨ field.val = vrVgicHcr ∨ field.val = vrVgicVmcr :=
                    Or.inl (by unfold vrVgicLr0; omega)
                  have hperf := fl4PerformVcpuInv_writeReg_eqA field.val san
                    (show (stUpdA σ σ.curThread xct .restart).archState.armCurrentVcpu = none from C.hV.arch) hkv1
                  simp only [hnot_ap1r, Bool.false_eq_true, and_false, ↓reduceIte, hsync_cond] at hperf
                  have hd : (decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc)
                      ((field :: val :: rest2).map UScalar.bv)).run σ =
                      ({(.ok (.writeReg (specPtr vc) field.val san), σ)}, False) := by
                    unfold decodeFl4VcpuWriteReg
                    rw [ndE_whenE_false (by simp), ndE_whenE_false (by simpa [the] using hnot_bad),
                        if_pos (by simp [the, vrVgicLr0]; omega),
                        ndE_whenE_false (by simpa [the] using hlt_lrs)]
                    simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, the, hopt]; rfl
                  have hstep := vcpu_reg_sync_frameA C hAR1 hkct hkv E1.j hos1 field hf_lt64 ⟨san⟩
                    (by intro h; unfold vrVgicHcr at h; omega) true
                  simp only [↓reduceIte] at hstep
                  refine spec_bind_assoc hstep ?_
                  rintro s4 ⟨hJ4, hTr4, hCar4⟩
                  rw [WP.spec_ok]
                  refine ⟨.vcpu (.writeReg (specPtr vc) field.val san), liftME_vcpu_okA hd,
                    stUpdA σ σ.curThread xct .restart, hst_spec, _, [], ?_, Or.inl ⟨Z, hJ4, hTr4, hCar4⟩⟩
                  unfold fl4ArchPerformInvocation NonDetE.liftE
                  change (Except.ok [], _) ∈ ((fl4PerformVcpuInv (.writeReg (specPtr vc) field.val san) >>= _) _).1
                  rw [nd_bind_oneSc hperf]; exact Set.mem_singleton _
            · rw [if_neg hge48]
              have hlt48 : ¬ (field.val ≥ vrVgicLr0) := by
                intro hbad; apply hge48; change fl4_abi.consts.vcpu_reg.VGIC_LR0.val ≤ field.val
                rw [hlr0]; unfold vrVgicLr0 at hbad; omega
              refine WP.spec_bind (stall_vcpu_localA hAK hAR vc C.hStallT C.hStallC) ?_
              rintro ⟨s1, a1⟩ ⟨hs1, hAR1⟩
              dsimp only at hs1; subst s1
              change (do
                let s2 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
                if g = 3#u64 then do
                  let v0 ← if field = fl4_abi.consts.vcpu_reg.HCR_EL2 then vcpu.sanitize_hcr val
                    else if field = fl4_abi.consts.vcpu_reg.VGIC_HCR then vcpu.sanitize_vgic_hcr val (g = 3#u64)
                    else ok val
                  let s3 ← vcpu.reg_set st s2 vc field v0
                  if field = fl4_abi.consts.vcpu_reg.VGIC_HCR then do
                    let s4 ← vcpu.sync_vgic_status st s3 vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ (g = 3#u64)
                    ok (core.result.Result.Ok (), s4, a1)
                  else if field = fl4_abi.consts.vcpu_reg.VGIC_VMCR then do
                    let s4 ← vcpu.sync_vgic_status st s3 vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ (g = 3#u64)
                    ok (core.result.Result.Ok (), s4, a1)
                  else ok (core.result.Result.Ok (), s3, a1)
                else do
                  let b1 ← vcpu.is_vgic_ap1r field
                  if b1 then ok (core.result.Result.Ok (), s2, a1)
                  else do
                    let v0 ← if field = fl4_abi.consts.vcpu_reg.HCR_EL2 then vcpu.sanitize_hcr val
                      else if field = fl4_abi.consts.vcpu_reg.VGIC_HCR then vcpu.sanitize_vgic_hcr val (g = 3#u64)
                      else ok val
                    let s3 ← vcpu.reg_set st s2 vc field v0
                    if field = fl4_abi.consts.vcpu_reg.VGIC_HCR then do
                      let s4 ← vcpu.sync_vgic_status st s3 vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ (g = 3#u64)
                      ok (core.result.Result.Ok (), s4, a1)
                    else if field = fl4_abi.consts.vcpu_reg.VGIC_VMCR then do
                      let s4 ← vcpu.sync_vgic_status st s3 vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ (g = 3#u64)
                      ok (core.result.Result.Ok (), s4, a1)
                    else ok (core.result.Result.Ok (), s3, a1)) ⦃ _ ⦄
              obtain ⟨xct, hkct, hst_ok, hst_spec, E1, -, hos1, -, -⟩ :=
                C.E.restartA Pl Y hrun hcur hvs hvc_st
              rw [hst_ok, bind_ok]
              have hne_vc_ct : specPtr vc ≠ σ.curThread := fun h => by rw [h, hkct] at hkv; cases hkv
              have hkv1 : (stUpdA σ σ.curThread xct .restart).kheap (specPtr vc) = some (.archObj (.vcpu v)) := by
                unfold stUpdA setObjA; simp [Function.update, hne_vc_ct, hkv]
              set wSpec : Word :=
                if field.val = vrHcr then sanitizeHcr val.bv
                else if field.val = vrVgicHcr then sanitizeVgicHcr val.bv fl4GicV3
                else val.bv
              have hd : (decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc)
                  ((field :: val :: rest2).map UScalar.bv)).run σ =
                  ({(.ok (.writeReg (specPtr vc) field.val wSpec), σ)}, False) := by
                unfold decodeFl4VcpuWriteReg
                rw [ndE_whenE_false (by simp), ndE_whenE_false (by simpa [the] using hnot_bad),
                    if_neg (by simpa [the] using hlt48)]
                rfl
              have hval_san :
                  (if field = fl4_abi.consts.vcpu_reg.HCR_EL2 then vcpu.sanitize_hcr val
                   else if field = fl4_abi.consts.vcpu_reg.VGIC_HCR then vcpu.sanitize_vgic_hcr val fl4GicV3
                   else ok val) = ok ⟨wSpec⟩ := by
                have hhcr_val : (fl4_abi.consts.vcpu_reg.HCR_EL2).val = vrHcr := by
                  unfold fl4_abi.consts.vcpu_reg.HCR_EL2 vrHcr; rfl
                have hvhcr_val : (fl4_abi.consts.vcpu_reg.VGIC_HCR).val = vrVgicHcr := by
                  unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl
                by_cases hh : field.val = vrHcr
                · have hh' : field = fl4_abi.consts.vcpu_reg.HCR_EL2 := UScalar.eq_of_val_eq (by omega)
                  rw [if_pos hh', vcpu_sanitize_hcr_eqA val]; simp only [wSpec, hh, ↓reduceIte]
                · have hh' : field ≠ fl4_abi.consts.vcpu_reg.HCR_EL2 := fun e => hh (by rw [e, hhcr_val])
                  rw [if_neg hh']
                  by_cases hvh : field.val = vrVgicHcr
                  · have hvh' : field = fl4_abi.consts.vcpu_reg.VGIC_HCR := UScalar.eq_of_val_eq (by omega)
                    rw [if_pos hvh', vcpu_sanitize_vgic_hcr_eqA val fl4GicV3]
                    change ok (⟨sanitizeVgicHcr val.bv fl4GicV3⟩ : U64) =
                      ok (⟨if field.val = vrHcr then _ else if field.val = vrVgicHcr then _ else _⟩ : U64)
                    rw [if_neg hh, if_pos hvh]
                  · have hvh' : field ≠ fl4_abi.consts.vcpu_reg.VGIC_HCR := fun e => hvh (by rw [e, hvhcr_val])
                    rw [if_neg hvh']
                    change ok val =
                      ok (⟨if field.val = vrHcr then _ else if field.val = vrVgicHcr then _ else _⟩ : U64)
                    rw [if_neg hh, if_neg hvh]
              -- Shared non-AP1R write+sync tail
              have htail : ¬ (¬fl4GicV3 = true ∧ fl4IsVgicAp1r field.val = true) →
                  (do
                    let v0 ← if field = fl4_abi.consts.vcpu_reg.HCR_EL2 then vcpu.sanitize_hcr val
                      else if field = fl4_abi.consts.vcpu_reg.VGIC_HCR then vcpu.sanitize_vgic_hcr val fl4GicV3
                      else ok val
                    let s3 ← vcpu.reg_set st (L.wr s (stA (L.curW s)) sched.TS_RESTART) vc field v0
                    if field = fl4_abi.consts.vcpu_reg.VGIC_HCR then do
                      let s4 ← vcpu.sync_vgic_status st s3 vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ fl4GicV3
                      ok (core.result.Result.Ok (), s4, a1)
                    else if field = fl4_abi.consts.vcpu_reg.VGIC_VMCR then do
                      let s4 ← vcpu.sync_vgic_status st s3 vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ fl4GicV3
                      ok (core.result.Result.Ok (), s4, a1)
                    else ok (core.result.Result.Ok (), s3, a1)) ⦃ res =>
                    VcpuTopPostA (L := L) AR Z OS m call σ
                      ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
                        decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc) ((field :: val :: rest2).map UScalar.bv)).run σ) s res ⦄ := by
                intro hnot_ap
                rw [hval_san, bind_ok]
                have hvhcr_val : (fl4_abi.consts.vcpu_reg.VGIC_HCR).val = vrVgicHcr := by
                  unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl
                have hvmcr_val : (fl4_abi.consts.vcpu_reg.VGIC_VMCR).val = vrVgicVmcr := by
                  unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR vrVgicVmcr; rfl
                have hperf := fl4PerformVcpuInv_writeReg_eqA field.val wSpec
                  (show (stUpdA σ σ.curThread xct .restart).archState.armCurrentVcpu = none from C.hV.arch) hkv1
                rw [if_neg hnot_ap] at hperf
                by_cases hvh : field = fl4_abi.consts.vcpu_reg.VGIC_HCR
                · simp only [if_pos hvh]
                  have hsync : field.val ≥ vrVgicLr0 ∨ field.val = vrVgicHcr ∨ field.val = vrVgicVmcr :=
                    Or.inr (Or.inl (by rw [hvh, hvhcr_val]))
                  dsimp only at hperf; rw [if_pos hsync] at hperf
                  have hstep := vcpu_reg_sync_frameA C hAR1 hkct hkv E1.j hos1 field hf_lt64 ⟨wSpec⟩
                    (by
                      intro _; simp only [wSpec]
                      have hne_hcr : field.val ≠ vrHcr := by
                        rw [hvh, hvhcr_val]; unfold vrVgicHcr vrHcr; decide
                      have heq_vhcr : field.val = vrVgicHcr := by rw [hvh, hvhcr_val]
                      rw [if_neg hne_hcr, if_pos heq_vhcr]
                      exact sanitizeVgicHcr_u32 val.bv fl4GicV3) true
                  simp only [↓reduceIte] at hstep
                  refine spec_bind_assoc hstep ?_
                  rintro s4 ⟨hJ4, hTr4, hCar4⟩
                  rw [WP.spec_ok]
                  refine ⟨.vcpu (.writeReg (specPtr vc) field.val wSpec), liftME_vcpu_okA hd,
                    stUpdA σ σ.curThread xct .restart, hst_spec, _, [], ?_, Or.inl ⟨Z, hJ4, hTr4, hCar4⟩⟩
                  unfold fl4ArchPerformInvocation NonDetE.liftE
                  change (Except.ok [], _) ∈ ((fl4PerformVcpuInv (.writeReg (specPtr vc) field.val wSpec) >>= _) _).1
                  rw [nd_bind_oneSc hperf]; exact Set.mem_singleton _
                · simp only [if_neg hvh]
                  by_cases hvm : field = fl4_abi.consts.vcpu_reg.VGIC_VMCR
                  · simp only [if_pos hvm]
                    have hsync : field.val ≥ vrVgicLr0 ∨ field.val = vrVgicHcr ∨ field.val = vrVgicVmcr :=
                      Or.inr (Or.inr (by rw [hvm, hvmcr_val]))
                    dsimp only at hperf; rw [if_pos hsync] at hperf
                    have hstep := vcpu_reg_sync_frameA C hAR1 hkct hkv E1.j hos1 field hf_lt64 ⟨wSpec⟩
                      (by intro h; exact absurd (UScalar.eq_of_val_eq (by rw [hvhcr_val]; exact h)) hvh) true
                    simp only [↓reduceIte] at hstep
                    refine spec_bind_assoc hstep ?_
                    rintro s4 ⟨hJ4, hTr4, hCar4⟩
                    rw [WP.spec_ok]
                    refine ⟨.vcpu (.writeReg (specPtr vc) field.val wSpec), liftME_vcpu_okA hd,
                      stUpdA σ σ.curThread xct .restart, hst_spec, _, [], ?_, Or.inl ⟨Z, hJ4, hTr4, hCar4⟩⟩
                    unfold fl4ArchPerformInvocation NonDetE.liftE
                    change (Except.ok [], _) ∈ ((fl4PerformVcpuInv (.writeReg (specPtr vc) field.val wSpec) >>= _) _).1
                    rw [nd_bind_oneSc hperf]; exact Set.mem_singleton _
                  · simp only [if_neg hvm]
                    have hnsync : ¬ (field.val ≥ vrVgicLr0 ∨ field.val = vrVgicHcr ∨ field.val = vrVgicVmcr) := by
                      intro h; rcases h with h | h | h
                      · exact hlt48 h
                      · exact hvh (UScalar.eq_of_val_eq (by rw [hvhcr_val]; exact h))
                      · exact hvm (UScalar.eq_of_val_eq (by rw [hvmcr_val]; exact h))
                    dsimp only at hperf; rw [if_neg hnsync] at hperf
                    have hstep := vcpu_reg_sync_frameA C hAR1 hkct hkv E1.j hos1 field hf_lt64 ⟨wSpec⟩
                      (by intro h; exact absurd (UScalar.eq_of_val_eq (by rw [hvhcr_val]; exact h)) hvh) false
                    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                    refine spec_bind_of_ok hstep ?_
                    rintro s3 ⟨hJ3, hTr3, hCar3⟩
                    rw [WP.spec_ok]
                    refine ⟨.vcpu (.writeReg (specPtr vc) field.val wSpec), liftME_vcpu_okA hd,
                      stUpdA σ σ.curThread xct .restart, hst_spec, _, [], ?_, Or.inl ⟨Z, hJ3, hTr3, hCar3⟩⟩
                    unfold fl4ArchPerformInvocation NonDetE.liftE
                    change (Except.ok [], _) ∈ ((fl4PerformVcpuInv (.writeReg (specPtr vc) field.val wSpec) >>= _) _).1
                    rw [nd_bind_oneSc hperf]; exact Set.mem_singleton _
              by_cases hg3 : g = 3#u64
              · have hfl : fl4GicV3 = true := by rw [← hgb', decide_eq_true hg3]
                rw [if_pos hg3]
                have hdec : (decide (g = 3#u64)) = fl4GicV3 := hgb'
                simpa [hdec] using htail (by simp [hfl])
              · have hfl : fl4GicV3 = false := by rw [← hgb', decide_eq_false hg3]
                rw [if_neg hg3, vcpu_is_vgic_ap1r_eqA field, bind_ok]
                by_cases hap : fl4IsVgicAp1r field.val = true
                · rw [if_pos hap, WP.spec_ok]
                  have hperf := fl4PerformVcpuInv_writeReg_eqA field.val wSpec
                    (show (stUpdA σ σ.curThread xct .restart).archState.armCurrentVcpu = none from C.hV.arch) hkv1
                  have hap_cond : ¬fl4GicV3 = true ∧ fl4IsVgicAp1r field.val = true := by simp [hfl, hap]
                  rw [if_pos hap_cond] at hperf
                  have hE1_a1 : JAtZAX (L := L) AR Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) a1
                      (stUpdA σ σ.curThread xct .restart) m :=
                    ⟨{ E1.j.1 with ar := hAR1 }, E1.j.2⟩
                  have hTr1 : TreeA st OS Z.G.chains Z.G.par (L.wr s (stA (L.curW s)) sched.TS_RESTART) :=
                    C.hTr.keepO hos1
                  have hCar1 := carryA_of_restartA C.hTr C.hsub hkct hos1
                  refine ⟨.vcpu (.writeReg (specPtr vc) field.val wSpec), liftME_vcpu_okA hd,
                    stUpdA σ σ.curThread xct .restart, hst_spec, _, [], ?_, Or.inl ⟨Z, hE1_a1, hTr1, hCar1⟩⟩
                  unfold fl4ArchPerformInvocation NonDetE.liftE
                  change (Except.ok [], _) ∈ ((fl4PerformVcpuInv (.writeReg (specPtr vc) field.val wSpec) >>= _) _).1
                  rw [nd_bind_oneSc hperf]; exact Set.mem_singleton _
                · rw [if_neg hap]
                  have hdec : (decide (g = 3#u64)) = fl4GicV3 := hgb'
                  simpa [hdec] using htail (by simp [hap])

private theorem vcpu_inject_lr_eqA (virq priority group : U64) (g : U64)
    (hgb : decide (g = 3#u64) = fl4GicV3) :
    (if g = 3#u64 then do
      let i4 ← 1#u64 <<< 62#i32
      let i5 ← lift (group &&& 1#u64)
      let i6 ← i5 <<< 60#i32
      let i7 ← lift (i4 ||| i6)
      let i8 ← lift (priority &&& 255#u64)
      let i9 ← i8 <<< 48#i32
      let i10 ← lift (i7 ||| i9)
      let i11 ← 1#u64 <<< 41#i32
      let i12 ← lift (i10 ||| i11)
      ok (i12 ||| virq)
    else do
      let i4 ← lift (group &&& 1#u64)
      let i5 ← i4 <<< 30#i32
      let i6 ← 1#u64 <<< 28#i32
      let i7 ← lift (i5 ||| i6)
      let i8 ← lift (priority &&& 31#u64)
      let i9 ← i8 <<< 23#i32
      let i10 ← lift (i7 ||| i9)
      let i11 ← 1#u64 <<< 19#i32
      let i12 ← lift (i10 ||| i11)
      let i13 ← lift (virq &&& 1023#u64)
      ok (i12 ||| i13)) = ok ⟨fl4InjectLr virq.bv priority.bv group.bv fl4GicV3⟩ := by
  unfold fl4InjectLr
  have hshl : ∀ (x : U64) (k : I32) (n : Nat) (hk : 0 ≤ k.val ∧ k.val < 64) (hn : k.val.toNat = n),
      x <<< k = ok ⟨x.bv <<< n⟩ :=
    fun _ _ _ hk hn => by rw [u64_shl_i32_ok hk.1 hk.2, hn]
  by_cases hg3 : g = 3#u64
  · have hfl : fl4GicV3 = true := by rw [← hgb, decide_eq_true hg3]
    rw [if_pos hg3, if_pos hfl,
        hshl 1#u64 62#i32 62 (by decide) rfl, bind_ok,
        lift_ok, bind_ok,
        hshl _ 60#i32 60 (by decide) rfl, bind_ok,
        lift_ok, bind_ok,
        lift_ok, bind_ok,
        hshl _ 48#i32 48 (by decide) rfl, bind_ok,
        lift_ok, bind_ok,
        hshl 1#u64 41#i32 41 (by decide) rfl, bind_ok,
        lift_ok, bind_ok]
    exact congrArg ok (u64_eq_of_bv_eq rfl)
  · have hfl : fl4GicV3 = false := by rw [← hgb, decide_eq_false hg3]
    rw [if_neg hg3, if_neg (by simp [hfl]),
        lift_ok, bind_ok,
        hshl _ 30#i32 30 (by decide) rfl, bind_ok,
        hshl 1#u64 28#i32 28 (by decide) rfl, bind_ok,
        lift_ok, bind_ok,
        lift_ok, bind_ok,
        hshl _ 23#i32 23 (by decide) rfl, bind_ok,
        lift_ok, bind_ok,
        hshl 1#u64 19#i32 19 (by decide) rfl, bind_ok,
        lift_ok, bind_ok,
        lift_ok, bind_ok]
    exact congrArg ok (u64_eq_of_bv_eq rfl)

/-- **Label 61 (`ARMVCPUInjectIRQ`)** on `VcpuTopPostA`, including the post-`stall_vcpu`
`DeleteFirst` error branch (`AR a1 Z.hw`). -/
theorem vcpu_inject_irq_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (C : VcpuDecCtxA (st := st) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (Pl : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (length buf : U64) (call : Bool) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x) :
    vcpu.decode_inject_irq st ar s a vc length buf ⦃ res =>
      VcpuTopPostA (L := L) AR Z OS m call σ
        ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
          decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc) (args.map UScalar.bv)).run σ) s res ⦄ := by
  have hAR : AR a Z.hw := C.E.j.1.ar
  unfold vcpu.decode_inject_irq
  by_cases hlen1 : length < 1#u64
  · rw [if_pos hlen1]
    unfold error.truncated; rw [bind_ok, WP.spec_ok]
    have hlt : (args.map UScalar.bv).length < 1 := by rw [List.length_map, ← hlen]; exact hlen1
    have hd : (decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc) (args.map UScalar.bv)).run σ =
        ({(.error .truncatedMessage, σ)}, False) := by
      unfold decodeFl4VcpuInjectIrq NonDetE.whenE; rw [if_pos hlt]; exact ndE_throw_bind _ _ _
    exact ⟨rfl, hAR, .truncatedMessage, liftME_vcpu_errA hd, Or.inl trivial⟩
  · rw [if_neg hlen1]
    have hge1 : 1 ≤ args.length := by have : ¬ length.val < 1 := hlen1; omega
    have hct : sched.cur_thread st s = ok (L.curW s) := eq_of_spec_fd (sched.cur_thread.spec s)
    rw [hct, bind_ok]
    cases hargs_eq : args with
    | nil => simp [hargs_eq] at hge1
    | cons mr0 rest =>
      have hshr : ∀ (x : U64) (k : I32) (n : Nat) (hk : 0 ≤ k.val ∧ k.val < 64) (hn : k.val.toNat = n),
          x >>> k = ok ⟨x.bv >>> n⟩ :=
        fun _ _ _ hk hn => by rw [u64_shr_i32_ok hk.1 hk.2, hn]
      rw [hargs 0#u64 mr0 (by simp [hargs_eq]), bind_ok,
          lift_ok, bind_ok,
          hshr mr0 16#i32 16 (by decide) rfl, bind_ok,
          lift_ok, bind_ok,
          hshr mr0 24#i32 24 (by decide) rfl, bind_ok,
          lift_ok, bind_ok,
          hshr mr0 32#i32 32 (by decide) rfl, bind_ok,
          lift_ok, bind_ok]
      rw [vcpu_num_lrs_eqA hP a, bind_ok]
      obtain ⟨g, hga, hgb⟩ := hP.gic a
      rw [hga, bind_ok]
      set virq : U64 := mr0 &&& 65535#u64
      set priority : U64 := ⟨mr0.bv >>> 16⟩ &&& 255#u64
      set group : U64 := ⟨mr0.bv >>> 24⟩ &&& 255#u64
      set index : U64 := ⟨mr0.bv >>> 32⟩ &&& 255#u64
      have hlrs_val : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val = fl4NumLrs := by
        change (BitVec.ofNat 64 fl4NumLrs).toNat = fl4NumLrs
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := fl4NumLrs_le_16; omega)
      by_cases hidx : index ≥ ⟨BitVec.ofNat 64 fl4NumLrs⟩
      · rw [if_pos hidx, lift_ok, bind_ok]
        unfold error.range; rw [bind_ok, WP.spec_ok]
        have hidx' : index.val ≥ fl4NumLrs := by
          have : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val ≤ index.val := hidx; omega
        have hd : (decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc)
            ((mr0 :: rest).map UScalar.bv)).run σ =
            ({(.error (.rangeError 0 (BitVec.ofNat 64 (fl4NumLrs - 1))), σ)}, False) := by
          unfold decodeFl4VcpuInjectIrq
          rw [ndE_whenE_false (by simp)]
          have hcond : ((mr0.bv >>> 32) &&& 0xff).toNat ≥ fl4NumLrs := hidx'
          exact ndE_whenE_true (by simpa [the] using hcond) _ _ _
        have hsat : (core.num.U64.saturating_sub ⟨BitVec.ofNat 64 fl4NumLrs⟩ 1#u64).bv =
            BitVec.ofNat 64 (fl4NumLrs - 1) := by
          apply BitVec.eq_of_toNat_eq
          change (core.num.U64.saturating_sub ⟨BitVec.ofNat 64 fl4NumLrs⟩ 1#u64).val = _
          rw [P0.saturating_sub_u64_val, hlrs_val]
          change fl4NumLrs - 1 = (fl4NumLrs - 1) % 2 ^ 64
          exact (Nat.mod_eq_of_lt (by have := fl4NumLrs_le_16; omega)).symm
        exact ⟨rfl, hAR, .rangeError 0 (BitVec.ofNat 64 (fl4NumLrs - 1)), liftME_vcpu_errA hd,
          Or.inl ⟨rfl, hsat.symm⟩⟩
      · rw [if_neg hidx]
        have hidx_lt : index.val < fl4NumLrs := by
          have : ¬ (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val ≤ index.val := hidx; omega
        by_cases hgrp : group > 1#u64
        · rw [if_pos hgrp]
          unfold error.range; rw [bind_ok, WP.spec_ok]
          have hgrp' : group.bv > 1 := hgrp
          have hd : (decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc)
              ((mr0 :: rest).map UScalar.bv)).run σ =
              ({(.error (.rangeError 0 1), σ)}, False) := by
            unfold decodeFl4VcpuInjectIrq
            have hni : ¬ (((mr0.bv >>> 32) &&& 0xff).toNat ≥ fl4NumLrs) := by
              change ¬ (index.val ≥ fl4NumLrs); omega
            rw [ndE_whenE_false (by simp), ndE_whenE_false (by simpa [the] using hni)]
            exact ndE_whenE_true (by simpa [the, group] using hgrp') _ _ _
          exact ⟨rfl, hAR, .rangeError 0 1, liftME_vcpu_errA hd, Or.inl ⟨rfl, rfl⟩⟩
        · rw [if_neg hgrp]
          have hgrp_ok : ¬ (group.bv > 1) := hgrp
          -- Shared valid-virq inject body
          have hinject_body : ¬ (virq.bv > 1019 ∧ ¬ (fl4GicV3 = true ∧ virq.bv ≥ 8192)) →
              (do
                let (s1, a1) ← vcpu.stall_vcpu st ar s a vc
                let lr_reg ← lift (core.num.U64.wrapping_add fl4_abi.consts.vcpu_reg.VGIC_LR0 index)
                let cur ← vcpu.reg_get st s1 vc lr_reg
                let b ← vcpu.lr_is_empty cur (g = 3#u64)
                if b then do
                  let lr ←
                    if g = 3#u64 then do
                      let i4 ← 1#u64 <<< 62#i32
                      let i5 ← lift (group &&& 1#u64)
                      let i6 ← i5 <<< 60#i32
                      let i7 ← lift (i4 ||| i6)
                      let i8 ← lift (priority &&& 255#u64)
                      let i9 ← i8 <<< 48#i32
                      let i10 ← lift (i7 ||| i9)
                      let i11 ← 1#u64 <<< 41#i32
                      let i12 ← lift (i10 ||| i11)
                      ok (i12 ||| virq)
                    else do
                      let i4 ← lift (group &&& 1#u64)
                      let i5 ← i4 <<< 30#i32
                      let i6 ← 1#u64 <<< 28#i32
                      let i7 ← lift (i5 ||| i6)
                      let i8 ← lift (priority &&& 31#u64)
                      let i9 ← i8 <<< 23#i32
                      let i10 ← lift (i7 ||| i9)
                      let i11 ← 1#u64 <<< 19#i32
                      let i12 ← lift (i10 ||| i11)
                      let i13 ← lift (virq &&& 1023#u64)
                      ok (i12 ||| i13)
                  let s2 ← sched.set_thread_state st s1 (L.curW s) sched.TS_RESTART
                  let s3 ← vcpu.reg_set st s2 vc lr_reg lr
                  let s4 ← vcpu.sync_vgic_status st s3 vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ (g = 3#u64)
                  ok (core.result.Result.Ok (), s4, a1)
                else
                  ok (core.result.Result.Err (error.Exc.Sys error.SysError.DeleteFirst), s1, a1)) ⦃ res =>
                VcpuTopPostA (L := L) AR Z OS m call σ
                  ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
                    decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc) ((mr0 :: rest).map UScalar.bv)).run σ) s res ⦄ := by
            intro hvirq_ok
            refine WP.spec_bind (stall_vcpu_localA hAK hAR vc C.hStallT C.hStallC) ?_
            rintro ⟨s1, a1⟩ ⟨hs1, hAR1⟩
            dsimp only at hs1; subst s1
            change (do
              let lr_reg ← lift (core.num.U64.wrapping_add fl4_abi.consts.vcpu_reg.VGIC_LR0 index)
              let cur ← vcpu.reg_get st s vc lr_reg
              let b ← vcpu.lr_is_empty cur (g = 3#u64)
              if b then do
                let lr ←
                  if g = 3#u64 then do
                    let i4 ← 1#u64 <<< 62#i32
                    let i5 ← lift (group &&& 1#u64)
                    let i6 ← i5 <<< 60#i32
                    let i7 ← lift (i4 ||| i6)
                    let i8 ← lift (priority &&& 255#u64)
                    let i9 ← i8 <<< 48#i32
                    let i10 ← lift (i7 ||| i9)
                    let i11 ← 1#u64 <<< 41#i32
                    let i12 ← lift (i10 ||| i11)
                    ok (i12 ||| virq)
                  else do
                    let i4 ← lift (group &&& 1#u64)
                    let i5 ← i4 <<< 30#i32
                    let i6 ← 1#u64 <<< 28#i32
                    let i7 ← lift (i5 ||| i6)
                    let i8 ← lift (priority &&& 31#u64)
                    let i9 ← i8 <<< 23#i32
                    let i10 ← lift (i7 ||| i9)
                    let i11 ← 1#u64 <<< 19#i32
                    let i12 ← lift (i10 ||| i11)
                    let i13 ← lift (virq &&& 1023#u64)
                    ok (i12 ||| i13)
                let s2 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
                let s3 ← vcpu.reg_set st s2 vc lr_reg lr
                let s4 ← vcpu.sync_vgic_status st s3 vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ (g = 3#u64)
                ok (core.result.Result.Ok (), s4, a1)
              else
                ok (core.result.Result.Err (error.Exc.Sys error.SysError.DeleteFirst), s, a1)) ⦃ _ ⦄
            rw [lift_ok, bind_ok]
            have hlrs16 := fl4NumLrs_le_16
            have hlr_reg_val : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 index).val = vrVgicLr0 + index.val := by
              rw [wa_valP]
              have h48 : (fl4_abi.consts.vcpu_reg.VGIC_LR0).val = 48 := by
                unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
              rw [h48]; unfold vrVgicLr0; exact Nat.mod_eq_of_lt (by omega)
            have hlr_lt64 : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 index).val < 64 := by
              rw [hlr_reg_val]; unfold vrVgicLr0; omega
            have hlr_eq : wa fl4_abi.consts.vcpu_reg.VGIC_LR0 index = ⟨BitVec.ofNat 64 (vrVgicLr0 + index.val)⟩ := by
              apply UScalar.eq_of_val_eq
              rw [hlr_reg_val]
              change _ = (BitVec.ofNat 64 _).toNat
              rw [BitVec.toNat_ofNat]; unfold vrVgicLr0; exact (Nat.mod_eq_of_lt (by omega)).symm
            rw [hlr_eq, vcpu_reg_get_eqA s vc (by unfold vrVgicLr0; omega), bind_ok]
            have hdec : (decide (g = 3#u64)) = fl4GicV3 := hgb
            rw [hdec, vcpu_lr_is_empty_eqA _ fl4GicV3, bind_ok]
            obtain ⟨v, hkv, -, -⟩ := C.hV.core.obj vc C.hvc
            have hcur_bv : (L.mem s (vcpuRegWA vc (vrVgicLr0 + index.val))).bv =
                fl4VcpuRegGet v (vrVgicLr0 + index.val) :=
              C.hV.regs vc C.hvc v hkv (vrVgicLr0 + index.val) (by unfold vrVgicLr0; omega)
            rw [hcur_bv]
            have hni : ¬ (((mr0.bv >>> 32) &&& 0xff).toNat ≥ fl4NumLrs) := by
              change ¬ (index.val ≥ fl4NumLrs); omega
            by_cases hemp : lrIsEmpty (fl4VcpuRegGet v (vrVgicLr0 + index.val)) fl4GicV3 = true
            · rw [if_pos hemp, vcpu_inject_lr_eqA virq priority group g hgb, bind_ok]
              have hcurT : L.curW s ∈ Z.T := C.E.j.1.curT (L.cpu s) C.E.j.1.sch.cpuCs
              have hvc_st := vc_ne_stA C.hV.place hcurT
              obtain ⟨xct, hkct, hst_ok, hst_spec, E1, -, hos1, -, -⟩ :=
                C.E.restartA Pl Y hrun hcur hvs hvc_st
              rw [hst_ok, bind_ok]
              have hne_vc_ct : specPtr vc ≠ σ.curThread := fun h => by rw [h, hkct] at hkv; cases hkv
              have hkv1 : (stUpdA σ σ.curThread xct .restart).kheap (specPtr vc) = some (.archObj (.vcpu v)) := by
                unfold stUpdA setObjA; simp [Function.update, hne_vc_ct, hkv]
              have hd : (decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc)
                  ((mr0 :: rest).map UScalar.bv)).run σ =
                  ({(.ok (.injectIrq (specPtr vc) index.val
                    (fl4InjectLr virq.bv priority.bv group.bv fl4GicV3)), σ)}, False) := by
                unfold decodeFl4VcpuInjectIrq
                rw [ndE_whenE_false (by simp), ndE_whenE_false (by simpa [the] using hni),
                    ndE_whenE_false (by simpa [the, group] using hgrp_ok),
                    ndE_whenE_false (by simpa [the, virq] using hvirq_ok)]
                have hidx_eq : ((the ((mr0 :: rest).map UScalar.bv)[0]? >>> 32) &&& 0xff).toNat = index.val := rfl
                rw [ndE_liftE_bind _ _ _ _ () (fl4VcpuFlush_noneA C.hV.arch (specPtr vc)),
                    hidx_eq,
                    ndE_liftE_bind _ _ _ _ (fl4VcpuRegGet v (vrVgicLr0 + index.val))
                      (fl4VcpuGet_eqA (vrVgicLr0 + index.val) hkv)]
                exact ndE_unlessE_true hemp _ _ _
              have hperf := fl4PerformVcpuInv_injectIrq_eqA index.val
                (fl4InjectLr virq.bv priority.bv group.bv fl4GicV3) hkv1
              have hstep := vcpu_reg_sync_frameA C hAR1 hkct hkv E1.j hos1
                (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 index) hlr_lt64
                ⟨fl4InjectLr virq.bv priority.bv group.bv fl4GicV3⟩
                (by intro h; rw [hlr_reg_val] at h; unfold vrVgicLr0 vrVgicHcr at h; omega) true
              simp only [↓reduceIte] at hstep
              rw [hlr_reg_val, hlr_eq] at hstep
              refine spec_bind_assoc hstep ?_
              rintro s4 ⟨hJ4, hTr4, hCar4⟩
              rw [WP.spec_ok]
              refine ⟨.vcpu (.injectIrq (specPtr vc) index.val
                  (fl4InjectLr virq.bv priority.bv group.bv fl4GicV3)), liftME_vcpu_okA hd,
                stUpdA σ σ.curThread xct .restart, hst_spec, _, [], ?_, Or.inl ⟨Z, hJ4, hTr4, hCar4⟩⟩
              unfold fl4ArchPerformInvocation NonDetE.liftE
              change (Except.ok [], _) ∈ ((fl4PerformVcpuInv _ >>= _) _).1
              rw [nd_bind_oneSc hperf]; exact Set.mem_singleton _
            · rw [if_neg hemp, WP.spec_ok]
              have hd : (decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc)
                  ((mr0 :: rest).map UScalar.bv)).run σ =
                  ({(.error .deleteFirst, σ)}, False) := by
                unfold decodeFl4VcpuInjectIrq
                rw [ndE_whenE_false (by simp), ndE_whenE_false (by simpa [the] using hni),
                    ndE_whenE_false (by simpa [the, group] using hgrp_ok),
                    ndE_whenE_false (by simpa [the, virq] using hvirq_ok)]
                have hidx_eq : ((the ((mr0 :: rest).map UScalar.bv)[0]? >>> 32) &&& 0xff).toNat = index.val := rfl
                rw [ndE_liftE_bind _ _ _ _ () (fl4VcpuFlush_noneA C.hV.arch (specPtr vc)),
                    hidx_eq,
                    ndE_liftE_bind _ _ _ _ (fl4VcpuRegGet v (vrVgicLr0 + index.val))
                      (fl4VcpuGet_eqA (vrVgicLr0 + index.val) hkv)]
                exact ndE_unlessE_false hemp _ _ _
              exact ⟨rfl, hAR1, .deleteFirst, liftME_vcpu_errA hd, Or.inl trivial⟩
          by_cases hgt : virq > 1019#u64
          · rw [if_pos hgt]
            have hgt' : virq.bv > 1019 := hgt
            by_cases hg3 : g = 3#u64
            · have hfl : fl4GicV3 = true := by unfold fl4GicV3; rw [← hgb, decide_eq_true hg3]
              rw [if_pos hg3]
              by_cases hlpi : virq ≥ 8192#u64
              · rw [if_pos hlpi]
                exact hinject_body (fun h => h.2 ⟨hfl, hlpi⟩)
              · rw [if_neg hlpi]
                unfold error.range; rw [bind_ok, WP.spec_ok]
                have hbad : virq.bv > 1019 ∧ ¬ (fl4GicV3 = true ∧ virq.bv ≥ 8192) :=
                  ⟨hgt', fun h => hlpi h.2⟩
                have hd : (decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc)
                    ((mr0 :: rest).map UScalar.bv)).run σ =
                    ({(.error (.rangeError 0 1019), σ)}, False) := by
                  unfold decodeFl4VcpuInjectIrq
                  have hni : ¬ (((mr0.bv >>> 32) &&& 0xff).toNat ≥ fl4NumLrs) := by
                    change ¬ (index.val ≥ fl4NumLrs); omega
                  rw [ndE_whenE_false (by simp), ndE_whenE_false (by simpa [the] using hni),
                      ndE_whenE_false (by simpa [the, group] using hgrp_ok)]
                  exact ndE_whenE_true (by simpa [the, virq] using hbad) _ _ _
                exact ⟨rfl, hAR, .rangeError 0 1019, liftME_vcpu_errA hd, Or.inl ⟨rfl, rfl⟩⟩
            · have hfl : fl4GicV3 = false := by unfold fl4GicV3; rw [← hgb, decide_eq_false hg3]
              rw [if_neg hg3]
              unfold error.range; rw [bind_ok, WP.spec_ok]
              have hbad : virq.bv > 1019 ∧ ¬ (fl4GicV3 = true ∧ virq.bv ≥ 8192) :=
                ⟨hgt', fun h => by rw [hfl] at h; cases h.1⟩
              have hd : (decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc)
                  ((mr0 :: rest).map UScalar.bv)).run σ =
                  ({(.error (.rangeError 0 1019), σ)}, False) := by
                unfold decodeFl4VcpuInjectIrq
                have hni : ¬ (((mr0.bv >>> 32) &&& 0xff).toNat ≥ fl4NumLrs) := by
                  change ¬ (index.val ≥ fl4NumLrs); omega
                rw [ndE_whenE_false (by simp), ndE_whenE_false (by simpa [the] using hni),
                    ndE_whenE_false (by simpa [the, group] using hgrp_ok)]
                exact ndE_whenE_true (by simpa [the, virq] using hbad) _ _ _
              exact ⟨rfl, hAR, .rangeError 0 1019, liftME_vcpu_errA hd, Or.inl ⟨rfl, rfl⟩⟩
          · rw [if_neg hgt]
            exact hinject_body (fun h => hgt h.1)

end labels

end

end Fl4ProofsA64.P3.Vcpu
