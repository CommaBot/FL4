/-
P3 (aarch64, A64-P3 S4 W3): **VCPU write-state-from-frame refinement** (`fl4VcpuRegSet_comm`,
`vcpu.copy_reg_range_from_frame`, `vcpu.write_state_from_frame`).
-/
import Fl4ProofsA64.P3.VcpuXferReadJA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Section 3: `vcpu.copy_reg_range_from_frame` and `vcpu.write_state_from_frame` -/

section write_state
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

private theorem fl4VcpuRegSet_lt25 {i : Nat} (hi : i < 25) (w : Word) (v : Vcpu) :
    fl4VcpuRegSet i w v = { v with vcpuRegs := Function.update v.vcpuRegs (VCPUReg.toEnum i) w } := by
  unfold fl4VcpuRegSet; rw [if_pos hi]

private theorem fl4VcpuRegSet_hcr (w : Word) (v : Vcpu) :
    fl4VcpuRegSet vrVgicHcr w v = { v with vcpuVgic := { v.vcpuVgic with vgicHcr := ucast 32 w } } := by
  unfold fl4VcpuRegSet; rw [if_neg (by decide), if_pos rfl]

private theorem fl4VcpuRegSet_vmcr (w : Word) (v : Vcpu) :
    fl4VcpuRegSet vrVgicVmcr w v =
      { v with vcpuVgic := { v.vcpuVgic with vgicVmcr := ucast 32 w },
               vcpuExt := { v.vcpuExt with regs := Function.update v.vcpuExt.regs ⟨vrVgicVmcr, by decide⟩ w } } := by
  unfold fl4VcpuRegSet; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]

private theorem fl4VcpuRegSet_lr {i : Nat} (h1 : vrVgicLr0 ≤ i) (h2 : i < 64) (w : Word) (v : Vcpu) :
    fl4VcpuRegSet i w v =
      { v with vcpuVgic := { v.vcpuVgic with vgicLr := Function.update v.vcpuVgic.vgicLr (i - vrVgicLr0) w } } := by
  unfold fl4VcpuRegSet
  rw [if_neg (by unfold vrVgicLr0 at h1; omega), if_neg (by unfold vrVgicHcr vrVgicLr0 at *; omega),
      if_neg (by unfold vrVgicVmcr vrVgicLr0 at *; omega), if_pos ⟨h1, h2⟩]

private theorem fl4VcpuRegSet_ext {i : Nat} (h1 : 25 ≤ i) (h2 : i ≠ vrVgicHcr) (h3 : i ≠ vrVgicVmcr)
    (h4 : ¬ vrVgicLr0 ≤ i) (h5 : i < 64) (w : Word) (v : Vcpu) :
    fl4VcpuRegSet i w v = { v with vcpuExt := { v.vcpuExt with regs := Function.update v.vcpuExt.regs ⟨i, h5⟩ w } } := by
  unfold fl4VcpuRegSet
  rw [if_neg (by omega), if_neg h2, if_neg h3, if_neg (fun h => h4 h.1), dif_pos h5]

/-- Disjoint register updates on `Vcpu` commute (`i ≠ j`, `i < 64`, `j < 64`). -/
theorem fl4VcpuRegSet_comm {i j : Nat} (hi : i < 64) (hj : j < 64) (hne : i ≠ j)
    (wi wj : Word) (v : Vcpu) :
    fl4VcpuRegSet i wi (fl4VcpuRegSet j wj v) = fl4VcpuRegSet j wj (fl4VcpuRegSet i wi v) := by
  have hcls : ∀ k, k < 64 →
      k < 25 ∨ k = vrVgicHcr ∨ k = vrVgicVmcr ∨ (vrVgicLr0 ≤ k ∧ k < 64) ∨
      (25 ≤ k ∧ k ≠ vrVgicHcr ∧ k ≠ vrVgicVmcr ∧ ¬ vrVgicLr0 ≤ k) := by
    intro k hk; unfold vrVgicHcr vrVgicVmcr vrVgicLr0; omega
  have htoEnum_idx : ∀ a < 25, (VCPUReg.toEnum a).ctorIdx = a := by
    intro a ha; interval_cases a <;> rfl
  have htoEnum_ne : ∀ {a b : Nat}, a < 25 → b < 25 → a ≠ b → VCPUReg.toEnum a ≠ VCPUReg.toEnum b := by
    intro a b ha hb hab heq
    have := congrArg VCPUReg.ctorIdx heq
    rw [htoEnum_idx a ha, htoEnum_idx b hb] at this; exact hab this
  rcases hcls i hi with hi1 | rfl | rfl | ⟨hi4a, hi4b⟩ | ⟨hi5a, hi5b, hi5c, hi5d⟩ <;>
  rcases hcls j hj with hj1 | rfl | rfl | ⟨hj4a, hj4b⟩ | ⟨hj5a, hj5b, hj5c, hj5d⟩
  · rw [fl4VcpuRegSet_lt25 hj1, fl4VcpuRegSet_lt25 hi1, fl4VcpuRegSet_lt25 hi1, fl4VcpuRegSet_lt25 hj1]
    dsimp only; rw [Function.update_comm (htoEnum_ne hi1 hj1 hne)]
  · rw [fl4VcpuRegSet_hcr, fl4VcpuRegSet_lt25 hi1, fl4VcpuRegSet_lt25 hi1, fl4VcpuRegSet_hcr]
  · rw [fl4VcpuRegSet_vmcr, fl4VcpuRegSet_lt25 hi1, fl4VcpuRegSet_lt25 hi1, fl4VcpuRegSet_vmcr]
  · rw [fl4VcpuRegSet_lr hj4a hj4b, fl4VcpuRegSet_lt25 hi1, fl4VcpuRegSet_lt25 hi1, fl4VcpuRegSet_lr hj4a hj4b]
  · rw [fl4VcpuRegSet_ext hj5a hj5b hj5c hj5d hj, fl4VcpuRegSet_lt25 hi1, fl4VcpuRegSet_lt25 hi1, fl4VcpuRegSet_ext hj5a hj5b hj5c hj5d hj]
  · rw [fl4VcpuRegSet_lt25 hj1, fl4VcpuRegSet_hcr, fl4VcpuRegSet_hcr, fl4VcpuRegSet_lt25 hj1]
  · exact absurd rfl hne
  · rw [fl4VcpuRegSet_vmcr, fl4VcpuRegSet_hcr, fl4VcpuRegSet_hcr, fl4VcpuRegSet_vmcr]
  · rw [fl4VcpuRegSet_lr hj4a hj4b, fl4VcpuRegSet_hcr, fl4VcpuRegSet_hcr, fl4VcpuRegSet_lr hj4a hj4b]
  · rw [fl4VcpuRegSet_ext hj5a hj5b hj5c hj5d hj, fl4VcpuRegSet_hcr, fl4VcpuRegSet_hcr, fl4VcpuRegSet_ext hj5a hj5b hj5c hj5d hj]
  · rw [fl4VcpuRegSet_lt25 hj1, fl4VcpuRegSet_vmcr, fl4VcpuRegSet_vmcr, fl4VcpuRegSet_lt25 hj1]
  · rw [fl4VcpuRegSet_hcr, fl4VcpuRegSet_vmcr, fl4VcpuRegSet_vmcr, fl4VcpuRegSet_hcr]
  · exact absurd rfl hne
  · rw [fl4VcpuRegSet_lr hj4a hj4b, fl4VcpuRegSet_vmcr, fl4VcpuRegSet_vmcr, fl4VcpuRegSet_lr hj4a hj4b]
  · rw [fl4VcpuRegSet_ext hj5a hj5b hj5c hj5d hj, fl4VcpuRegSet_vmcr, fl4VcpuRegSet_vmcr, fl4VcpuRegSet_ext hj5a hj5b hj5c hj5d hj]
    have hne_f : (⟨vrVgicVmcr, by decide⟩ : Fin 64) ≠ ⟨j, hj⟩ := fun e => hj5c (congrArg Fin.val e).symm
    dsimp only; rw [Function.update_comm hne_f]
  · rw [fl4VcpuRegSet_lt25 hj1, fl4VcpuRegSet_lr hi4a hi4b, fl4VcpuRegSet_lr hi4a hi4b, fl4VcpuRegSet_lt25 hj1]
  · rw [fl4VcpuRegSet_hcr, fl4VcpuRegSet_lr hi4a hi4b, fl4VcpuRegSet_lr hi4a hi4b, fl4VcpuRegSet_hcr]
  · rw [fl4VcpuRegSet_vmcr, fl4VcpuRegSet_lr hi4a hi4b, fl4VcpuRegSet_lr hi4a hi4b, fl4VcpuRegSet_vmcr]
  · rw [fl4VcpuRegSet_lr hj4a hj4b, fl4VcpuRegSet_lr hi4a hi4b, fl4VcpuRegSet_lr hi4a hi4b, fl4VcpuRegSet_lr hj4a hj4b]
    have hne_lr : i - vrVgicLr0 ≠ j - vrVgicLr0 := by omega
    dsimp only; rw [Function.update_comm hne_lr]
  · rw [fl4VcpuRegSet_ext hj5a hj5b hj5c hj5d hj, fl4VcpuRegSet_lr hi4a hi4b, fl4VcpuRegSet_lr hi4a hi4b, fl4VcpuRegSet_ext hj5a hj5b hj5c hj5d hj]
  · rw [fl4VcpuRegSet_lt25 hj1, fl4VcpuRegSet_ext hi5a hi5b hi5c hi5d hi, fl4VcpuRegSet_ext hi5a hi5b hi5c hi5d hi, fl4VcpuRegSet_lt25 hj1]
  · rw [fl4VcpuRegSet_hcr, fl4VcpuRegSet_ext hi5a hi5b hi5c hi5d hi, fl4VcpuRegSet_ext hi5a hi5b hi5c hi5d hi, fl4VcpuRegSet_hcr]
  · rw [fl4VcpuRegSet_vmcr, fl4VcpuRegSet_ext hi5a hi5b hi5c hi5d hi, fl4VcpuRegSet_ext hi5a hi5b hi5c hi5d hi, fl4VcpuRegSet_vmcr]
    have hne_f : (⟨i, hi⟩ : Fin 64) ≠ ⟨vrVgicVmcr, by decide⟩ := fun e => hi5c (congrArg Fin.val e)
    dsimp only; rw [Function.update_comm hne_f]
  · rw [fl4VcpuRegSet_lr hj4a hj4b, fl4VcpuRegSet_ext hi5a hi5b hi5c hi5d hi, fl4VcpuRegSet_ext hi5a hi5b hi5c hi5d hi, fl4VcpuRegSet_lr hj4a hj4b]
  · rw [fl4VcpuRegSet_ext hj5a hj5b hj5c hj5d hj, fl4VcpuRegSet_ext hi5a hi5b hi5c hi5d hi,
        fl4VcpuRegSet_ext hi5a hi5b hi5c hi5d hi, fl4VcpuRegSet_ext hj5a hj5b hj5c hj5d hj]
    have hne_f : (⟨i, hi⟩ : Fin 64) ≠ ⟨j, hj⟩ := fun e => hne (congrArg Fin.val e)
    dsimp only; rw [Function.update_comm hne_f]

private theorem vcpu_reg_set_u64_eqA (s : S) (vc r : U64) (hr : r.val < 64) (w : U64) :
    vcpu.reg_set st s vc r w = ok (L.wr s (vcpuRegWA vc r.val) w) := by
  have h := vcpu_reg_set_eqA (L := L) s vc hr w
  rwa [u64_ofNat_val] at h

private theorem ucast_u32_eq_of_shr32A {w : Word} (h : w >>> 32 = 0) :
    ucast 64 (ucast 32 w) = w := by
  apply BitVec.eq_of_toNat_eq
  have hshr : w.toNat / 2 ^ 32 = 0 := by
    have h1 := congrArg BitVec.toNat h
    simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using h1
  have hlt : w.toNat < 2 ^ 32 := Nat.lt_of_div_eq_zero (by decide) hshr
  simp only [ucast, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt,
             Nat.mod_eq_of_lt (lt_trans hlt (by decide : 2 ^ 32 < 2 ^ 64))]

private theorem vcpuRegWA_ne_hdrA {Z : XSetsA} {OS Ub : Set U64} {ksb : U64}
    (hP : VcPlacedA Z OS Ub ksb) {vc : U64} (hvc : vc ∈ Z.V) {i : Nat} (hi : i < 64)
    {q : U64} (hq : q ∈ Z.V) :
    vcpuRegWA vc i ≠ q ∧ vcpuRegWA vc i ≠ wa q 24#u64 := by
  have hne : ∀ o : U64, o.val < 64 → vcpuRegWA vc i ≠ wa q o := fun o ho => by
    by_cases heq : q = vc
    · subst heq
      exact hP.same_vcpu_ne hq (by rw [vcpuRegOffA_val hi]; omega) (by omega)
        (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; omega)
    · exact hP.disj_vcpu hvc hq (Ne.symm heq) (by rw [vcpuRegOffA_val hi]; omega) (by omega)
  have h0 := hne 0#u64 (by decide)
  have hwa0 : wa q 0#u64 = q := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  rw [hwa0] at h0
  exact ⟨h0, hne 24#u64 (by decide)⟩

private theorem vcpuHdr16_ne_hdrA {Z : XSetsA} {OS Ub : Set U64} {ksb : U64}
    (hP : VcPlacedA Z OS Ub ksb) {vc : U64} (hvc : vc ∈ Z.V) {q : U64} (hq : q ∈ Z.V) :
    wa vc 16#u64 ≠ q ∧ wa vc 16#u64 ≠ wa q 24#u64 := by
  have hne : ∀ o : U64, o.val < 4096 → o ≠ 16#u64 → wa vc 16#u64 ≠ wa q o := fun o ho hno => by
    by_cases heq : q = vc
    · subst heq; exact hP.same_vcpu_ne hq (by decide) ho hno.symm
    · exact hP.disj_vcpu hvc hq (Ne.symm heq) (by decide) ho
  have h0 := hne 0#u64 (by decide) (by decide)
  have hwa0 : wa q 0#u64 = q := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  rw [hwa0] at h0
  exact ⟨h0, hne 24#u64 (by decide) (by decide)⟩

/-- Helper: single VCPU register write on `VcpuXferStateA`. -/
private theorem vcpu_reg_wr_oneA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc : U64} (hvc : vc ∈ Z.V) {v : Vcpu}
    (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu v)))
    {r : U64} (hr : r.val < 64) (w : U64) (hhcr : r.val = vrVgicHcr → w.bv >>> 32 = 0) :
    let v' := fl4VcpuRegSet r.val w.bv v
    let σ' := updKSc σ (specPtr vc) (.archObj (.vcpu v'))
    vcpu.reg_set st s vc r w ⦃ s' =>
      fl4VcpuSet (specPtr vc) r.val w.bv σ = ({((), σ')}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
      σ'.machineState = σ.machineState ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
      (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
  dsimp only
  rw [vcpu_reg_set_u64_eqA s vc r hr w, WP.spec_ok]
  set b : U64 := vcpuRegWA vc r.val
  have hb_vc : VcPage Z.V b := vcpuRegWA_in_vcPage hvc hr
  have hba : Aligned b := X.vcpu.place.vcPage_al hb_vc
  have hnl : ∀ q ∈ Z.V, b ≠ q ∧ b ≠ wa q 24#u64 := fun q hq =>
    vcpuRegWA_ne_hdrA X.vcpu.place hvc hr hq
  have hV' := VcpuRelA.upd_regA X.vcpu X.j.1.ksFit hCs hIdleT hvc hkv hr w
    (fun h => ucast_u32_eq_of_shr32A (hhcr h))
  have hmeta := fl4VcpuRegSet_pres_metaA r.val w.bv v
  have X' := X.vc_nonlink_wr hCs hcpu hExt hSw hfa hsub hU (writesIn_wrA s b w hba)
    (fun q hq => by subst hq; exact ⟨hb_vc, hnl⟩) hvc hkv hmeta.1 hmeta.2.2.1 hV'
  refine ⟨fl4VcpuSet_eqA r.val w.bv hkv, X', rfl, L.ksb_wr _ _ _, L.cpu_wr _ _ _,
    fun q hq => hfa q ((FootA_wr_eqA Z s b w q).1 hq), fun c hc => ?_⟩
  have hne_idle : L.nodeAt s c layout.node.IDLE_THREAD ≠ b := fun e =>
    not_footA_of_vcNonLinkA X.vcpu.place X.j.1.ksFit hCs hcpu hExt hSw hb_vc hnl
      (e ▸ FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
  have hal_idle : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
    hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
  rw [nodeAt_wrA, mem_wr_neA hba hal_idle hne_idle.symm]; exact hIdleT c hc

/-- **`vcpu.copy_reg_range_from_frame` refines `copyRegsFromFrame`** for `start ≤ end_incl < 64`
when `vrVgicHcr` is not in `[start..end_incl]`. -/
theorem copy_reg_range_from_frame_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc frame start end_incl : U64} (hvc : vc ∈ Z.V) (hWin : FrameWinA Ub frame)
    (hle : start.val ≤ end_incl.val) (hend : end_incl.val < 64)
    (hnoHcr : ∀ k, start.val ≤ k → k ≤ end_incl.val → k ≠ vrVgicHcr) :
    vcpu.copy_reg_range_from_frame st s vc frame start end_incl ⦃ s' =>
      ∃ σ', copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange start.val end_incl.val) σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
        σ'.machineState = σ.machineState ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
        (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
        (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
  unfold vcpu.copy_reg_range_from_frame vcpu.copy_reg_range_from_frame_loop
  let Inv : (S × U64) → Prop := fun (s1, r) =>
    start.val ≤ r.val ∧ r.val ≤ end_incl.val + 1 ∧
    ∃ σ1, copyRegsFromFrame (specPtr vc) (specPtr frame) (List.range' start.val (r.val - start.val)) σ = ({((), σ1)}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 ∧
      σ1.machineState = σ.machineState ∧ L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
      (∀ q, FootA (L := L) Z s1 q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) ∈ Z.T)
  let Post : S → Prop := fun s' =>
    ∃ σ', copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange start.val end_incl.val) σ = ({((), σ')}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
      σ'.machineState = σ.machineState ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
      (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T)
  apply loop.spec_decr_nat (measure := fun p => end_incl.val + 1 - p.2.val) (inv := Inv) (post := Post)
  swap
  · exact ⟨le_rfl, by omega, σ, by simp [copyRegsFromFrame, NonDet.mapMx]; rfl, X, rfl, rfl, rfl, hfa, hIdleT⟩
  rintro ⟨s1, r⟩ ⟨hsr, hre, σ1, hspec1, X1, hms1, hksb1, hcpu1, hfa1, hIdle1⟩
  dsimp only
  unfold vcpu.copy_reg_range_from_frame_loop.body
  by_cases hle_r : r ≤ end_incl
  · have hr_lt : r.val < 64 := by have : r.val ≤ end_incl.val := hle_r; omega
    have hle_val : r.val ≤ end_incl.val := hle_r
    rw [if_pos hle_r, u64_mul_ok (by change r.val * 8 < 2 ^ 64; omega), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
    have hmul_eq : (⟨BitVec.ofNat 64 (r.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * r.val)⟩ := by
      congr 1; congr 1; change r.val * 8 = 8 * r.val; omega
    rw [hmul_eq]
    set w : U64 := L.mem s1 (wa frame ⟨BitVec.ofNat 64 (8 * r.val)⟩)
    obtain ⟨v, hkv1, -, -⟩ := X1.vcpu.core.obj vc hvc
    have hw_bv : w.bv = loadWordAt σ1.machineState.underlyingMemory (bufAddr (specPtr frame) r.val) := by
      have h1 := X1.fmem.agree _ (hWin.2 r.val (by omega))
      rw [specPtr_wa_wordA (by have := hWin.1; omega)] at h1; exact h1
    refine WP.spec_bind (vcpu_reg_wr_oneA X1 hU hCs (hcpu1 ▸ hcpu) hExt hSw hfa1 hsub hIdle1 hvc hkv1 hr_lt w
      (fun h => absurd h (hnoHcr r.val hsr hle_val))) ?_
    rintro s2 ⟨hset2, X2, hms2, hksb2, hcpu2, hfa2, hIdle2⟩
    rw [u64_add_ok (by change r.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
    have hr1_val : (⟨BitVec.ofNat 64 (r.val + 1#u64.val)⟩ : U64).val = r.val + 1 := by
      change (BitVec.ofNat 64 (r.val + 1)).toNat = r.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hstep_spec : copyRegsFromFrame (specPtr vc) (specPtr frame)
        (List.range' start.val (r.val + 1 - start.val)) σ =
        ({((), updKSc σ1 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet r.val w.bv v))))}, False) := by
      have hrg : List.range' start.val (r.val + 1 - start.val) =
          List.range' start.val (r.val - start.val) ++ [r.val] := by
        have : r.val + 1 - start.val = (r.val - start.val) + 1 := by omega
        rw [this, List.range'_concat]; congr 1; congr 1; simp only [Nat.one_mul]; omega
      rw [hrg]; unfold copyRegsFromFrame at hspec1 ⊢
      rw [mapMx_appendA, nd_bind_oneSc hspec1]
      unfold NonDet.mapMx
      change ((do let w ← loadWordOffs (specPtr frame) r.val; fl4VcpuSet (specPtr vc) r.val w) >>= fun _ => NonDet.pure ()) σ1 = _
      rw [nd_bind_oneSc (by
        rw [nd_bind_oneSc (loadWordOffs_eqA (specPtr frame) r.val σ1 (al3_of_frameWinA X1.fmem hWin r.val (by omega))),
            ← hw_bv, hset2])]
      rfl
    refine ⟨⟨by rw [hr1_val]; omega, by rw [hr1_val]; omega, _, by rw [hr1_val]; exact hstep_spec, X2,
      hms2.trans hms1, hksb2.trans hksb1, hcpu2.trans hcpu1, hfa2, hIdle2⟩, by rw [hr1_val]; omega⟩
  · rw [if_neg hle_r, WP.spec_ok]
    have hreq : r.val = end_incl.val + 1 := by
      have : ¬ r.val ≤ end_incl.val := hle_r; omega
    dsimp only [Post]
    refine ⟨σ1, ?_, X1, hms1, hksb1, hcpu1, hfa1, hIdle1⟩
    unfold idxRange; rwa [← hreq]

/-- Helper: `vcpu.write_state_from_frame_loop0` (and identically `loop2`) refines the LR write loop. -/
private theorem write_lrs_loop_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc : U64} (hvc : vc ∈ Z.V)
    {arr : Array U64 16#usize} {lrsList : List Word}
    (hlen : lrsList.length = fl4NumLrs)
    (harr : ∀ j, j < fl4NumLrs → (arr.val[j]!).bv = lrsList[j]!) :
    vcpu.write_state_from_frame_loop0 st s vc arr ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 ⦃ s' =>
      ∃ σ', NonDet.mapMx (fun (i, w) => fl4VcpuSet (specPtr vc) (vrVgicLr0 + i) w)
          ((List.range fl4NumLrs).zip lrsList) σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
        σ'.machineState = σ.machineState ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
        (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
        (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
  have hlrs16 : fl4NumLrs ≤ 16 := fl4NumLrs_le_16
  have hlrs_val : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val = fl4NumLrs := by
    change (BitVec.ofNat 64 fl4NumLrs).toNat = fl4NumLrs
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  let pairs := (List.range fl4NumLrs).zip lrsList
  have hpairs_len : pairs.length = fl4NumLrs := by simp [pairs, hlen]
  unfold vcpu.write_state_from_frame_loop0
  let stepSpec : Nat × Word → SMonad Unit Unit := fun (i, w) => fl4VcpuSet (specPtr vc) (vrVgicLr0 + i) w
  let Inv : (S × U64) → Prop := fun (s1, i) =>
    i.val ≤ fl4NumLrs ∧
    ∃ σ1, NonDet.mapMx stepSpec (pairs.take i.val) σ = ({((), σ1)}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 ∧
      σ1.machineState = σ.machineState ∧ L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
      (∀ q, FootA (L := L) Z s1 q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) ∈ Z.T)
  let Post : S → Prop := fun s' =>
    ∃ σ', NonDet.mapMx stepSpec pairs σ = ({((), σ')}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
      σ'.machineState = σ.machineState ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
      (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T)
  apply loop.spec_decr_nat (measure := fun p => fl4NumLrs - p.2.val) (inv := Inv) (post := Post)
  swap
  · exact ⟨by simp, σ, by simp [NonDet.mapMx]; rfl, X, rfl, rfl, rfl, hfa, hIdleT⟩
  rintro ⟨s1, i⟩ ⟨hle, σ1, hspec1, X1, hms1, hksb1, hcpu1, hfa1, hIdle1⟩
  dsimp only
  unfold vcpu.write_state_from_frame_loop0.body
  by_cases hlt : i < ⟨BitVec.ofNat 64 fl4NumLrs⟩
  · have hilt : i.val < fl4NumLrs := by
      have : i.val < (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val := hlt; omega
    have hi16 : i < 16#u64 := by change i.val < 16; omega
    rw [if_pos hlt, if_pos hi16, lift_ok, bind_ok, lift_ok, bind_ok]
    have hcast_val : (UScalar.cast .Usize i).val = i.val := by
      rw [UScalar.cast_val_eq]
      change i.val % 2 ^ System.Platform.numBits = i.val
      exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega)
    have harr_len : arr.length = 16 := arr.property
    refine WP.spec_bind (Array.index_usize_spec arr (UScalar.cast .Usize i) (by rw [hcast_val]; omega)) ?_
    rintro w hw_eq
    have hr_val : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val = vrVgicLr0 + i.val := by
      rw [wa_valP]
      have h48 : fl4_abi.consts.vcpu_reg.VGIC_LR0.val = 48 := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
      rw [h48]; unfold vrVgicLr0; exact Nat.mod_eq_of_lt (by omega)
    have hr_lt64 : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val < 64 := by rw [hr_val]; unfold vrVgicLr0; omega
    obtain ⟨v, hkv1, -, -⟩ := X1.vcpu.core.obj vc hvc
    refine WP.spec_bind (vcpu_reg_wr_oneA X1 hU hCs (hcpu1 ▸ hcpu) hExt hSw hfa1 hsub hIdle1 hvc hkv1 hr_lt64 w
      (by intro h; rw [hr_val] at h; unfold vrVgicLr0 vrVgicHcr at h; omega)) ?_
    rintro s2 ⟨hset2, X2, hms2, hksb2, hcpu2, hfa2, hIdle2⟩
    rw [u64_add_ok (by change i.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
    have hw_bv : w.bv = lrsList[i.val]! := by
      rw [hw_eq]; simp only [hcast_val]
      have harr_vlen : arr.val.length = 16 := arr.property
      have hget : arr.val[i.val]! = arr.val[i.val]'(by omega) := getElem!_pos _ _ (by omega)
      rw [← hget]; exact harr i.val hilt
    have hstep_spec : NonDet.mapMx stepSpec (pairs.take (i.val + 1)) σ =
        ({((), updKSc σ1 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val w.bv v))))}, False) := by
      have htake : pairs.take (i.val + 1) = pairs.take i.val ++ [(i.val, lrsList[i.val]!)] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
        congr 1; congr 1
        simp only [pairs, List.getElem_zip, List.getElem_range]
        congr 1; exact (getElem!_pos _ _ (by omega)).symm
      rw [htake, mapMx_appendA, nd_bind_oneSc hspec1]
      unfold NonDet.mapMx
      change (stepSpec (i.val, lrsList[i.val]!) >>= fun _ => NonDet.pure ()) σ1 = _
      rw [hr_val] at hset2 ⊢
      rw [nd_bind_oneSc (by dsimp only [stepSpec]; rw [← hw_bv]; exact hset2)]; rfl
    have hi1_val : (⟨BitVec.ofNat 64 (i.val + 1#u64.val)⟩ : U64).val = i.val + 1 := by
      change (BitVec.ofNat 64 (i.val + 1)).toNat = i.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨⟨by rw [hi1_val]; omega, _, by rw [hi1_val]; exact hstep_spec, X2,
      hms2.trans hms1, hksb2.trans hksb1, hcpu2.trans hcpu1, hfa2, hIdle2⟩, by rw [hi1_val]; omega⟩
  · rw [if_neg hlt, WP.spec_ok]
    have hieq : i.val = fl4NumLrs := by
      have : ¬ i.val < (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val := hlt; omega
    dsimp only [Post]
    refine ⟨σ1, ?_, X1, hms1, hksb1, hcpu1, hfa1, hIdle1⟩
    rw [hieq, ← hpairs_len, List.take_length] at hspec1; exact hspec1

/-- Helper: `asUser t (setRegister r w)` on a TCB `x`. -/
private theorem asUser_setReg_eqA {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (r : Register) (w : Word) :
    asUser t (setRegister r w) σ =
      ({((), ctxUpdA σ t x { x.tcbArch.tcbContext with userRegs := Function.update x.tcbArch.tcbContext.userRegs r w })}, False) :=
  asUser_setReg_oneA hk r w

set_option maxHeartbeats 400000 in
/-- Helper: `vcpu.write_state_from_frame_loop1` (and identically `loop3`, `loop4`) refines
the 37-GPR write loop + `FAULT_IP := ELR_EL1`. -/
private theorem write_gprs_loop_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {frame t_ptr : U64} (hWin : FrameWinA Ub frame) (ht : t_ptr ∈ Z.T) :
    (do
      let s1 ← vcpu.write_state_from_frame_loop1 st s (wa frame 512#u64) t_ptr 0#u64
      let pc ← obj.Tcb.reg st t_ptr s1 layout.reg.ELR_EL1
      obj.Tcb.set_reg st t_ptr s1 layout.reg.FAULT_IP pc) ⦃ s' =>
      ∃ σ', (do
          NonDet.mapMx (fun (i, r) => do
            let w ← loadWordOffs (specPtr frame) (64 + i)
            asUser (specPtr t_ptr) (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w)))
            (List.range fl4UserRegs.length |>.zip fl4UserRegs)
          asUser (specPtr t_ptr) do
            let pc ← getRegister nextInstructionRegister
            setRegister faultRegister pc) σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ⦄ := by
  have hcnt : layout.reg.COUNT.val = 37 := by unfold layout.reg.COUNT; rfl
  have hlen37 : fl4UserRegs.length = 37 := rfl
  let pairs : List (Nat × Register) := (List.range fl4UserRegs.length).zip fl4UserRegs
  have hpairs_len : pairs.length = 37 := by simp [pairs, hlen37]
  let stepSpec : Nat × Register → SMonad Unit Unit := fun (i, r) => do
    let w ← loadWordOffs (specPtr frame) (64 + i)
    asUser (specPtr t_ptr) (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w))
  have hloop : vcpu.write_state_from_frame_loop1 st s (wa frame 512#u64) t_ptr 0#u64 ⦃ s1 =>
      ∃ σ1, NonDet.mapMx stepSpec pairs σ = ({((), σ1)}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 ∧
        L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
        (∀ q, FootA (L := L) Z s1 q → Aligned q) ∧
        (∀ c ∈ Z.Cs, L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
    unfold vcpu.write_state_from_frame_loop1
    let Inv : (S × U64) → Prop := fun (s1, i) =>
      i.val ≤ 37 ∧
      ∃ σ1, NonDet.mapMx stepSpec (pairs.take i.val) σ = ({((), σ1)}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 ∧
        L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
        (∀ q, FootA (L := L) Z s1 q → Aligned q) ∧
        (∀ c ∈ Z.Cs, L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) ∈ Z.T)
    let Post : S → Prop := fun s1 =>
      ∃ σ1, NonDet.mapMx stepSpec pairs σ = ({((), σ1)}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 ∧
        L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
        (∀ q, FootA (L := L) Z s1 q → Aligned q) ∧
        (∀ c ∈ Z.Cs, L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) ∈ Z.T)
    apply loop.spec_decr_nat (measure := fun p => 37 - p.2.val) (inv := Inv) (post := Post)
    swap
    · exact ⟨by decide, σ, by simp [NonDet.mapMx]; rfl, X, rfl, rfl, hfa, hIdleT⟩
    rintro ⟨s1, i⟩ ⟨hle37, σ1, hspec1, X1, hksb1, hcpu1, hfa1, hIdle1⟩
    dsimp only
    unfold vcpu.write_state_from_frame_loop1.body
    by_cases hi37 : i < layout.reg.COUNT
    · have hilt : i.val < 37 := by have : i.val < layout.reg.COUNT.val := hi37; omega
      rw [if_pos hi37, u64_mul_ok (by change i.val * 8 < 2 ^ 64; omega), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
      have hwa_eq : wa (wa frame 512#u64) ⟨BitVec.ofNat 64 (i.val * 8#u64.val)⟩ =
          wa frame ⟨BitVec.ofNat 64 (8 * (64 + i.val))⟩ := by
        apply UScalar.eq_of_val_eq
        rw [wa_valP, wa_valP, wa_valP]
        have h512 : (512#u64 : U64).val = 512 := rfl
        have h8i : (⟨BitVec.ofNat 64 (i.val * 8#u64.val)⟩ : U64).val = 8 * i.val := by
          change (BitVec.ofNat 64 (i.val * 8)).toNat = 8 * i.val
          rw [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have h864 : (⟨BitVec.ofNat 64 (8 * (64 + i.val))⟩ : U64).val = 512 + 8 * i.val := by
          change (BitVec.ofNat 64 _).toNat = _
          rw [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [h512, h8i, h864, Nat.mod_eq_of_lt (by have := hWin.1; omega),
            Nat.mod_eq_of_lt (by have := hWin.1; omega), Nat.mod_eq_of_lt (by have := hWin.1; omega)]
        omega
      rw [hwa_eq]
      set raw : U64 := L.mem s1 (wa frame ⟨BitVec.ofNat 64 (8 * (64 + i.val))⟩)
      have hraw_bv : raw.bv = loadWordAt σ1.machineState.underlyingMemory (bufAddr (specPtr frame) (64 + i.val)) := by
        have h1 := X1.fmem.agree _ (hWin.2 (64 + i.val) (by omega))
        rw [specPtr_wa_wordA (by have := hWin.1; omega)] at h1; exact h1
      have hspsr_iff : i = layout.reg.SPSR_EL1 ↔ idxRegA i.val = .spsrEl1 := by
        have h33 : layout.reg.SPSR_EL1.val = 33 := by unfold layout.reg.SPSR_EL1; rfl
        constructor
        · intro e; have : i.val = 33 := by rw [e, h33]
          rw [this]; rfl
        · intro e
          apply UScalar.eq_of_val_eq; rw [h33]
          have : (regIdxA (idxRegA i.val)).val = (regIdxA .spsrEl1).val := by rw [e]
          rw [regIdxA_idxRegA i.val hilt] at this
          simpa [regIdxA, Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64)] using this
      have hsan_ok : (if i = layout.reg.SPSR_EL1 then regs.sanitise_vcpu_spsr raw else ok raw) =
          ok ⟨if idxRegA i.val = .spsrEl1 then sanitiseVcpuSpsr raw.bv else raw.bv⟩ := by
        by_cases hs : i = layout.reg.SPSR_EL1
        · rw [if_pos hs, if_pos (hspsr_iff.1 hs), sanitise_vcpu_spsr_eqA]
        · rw [if_neg hs, if_neg (fun h => hs (hspsr_iff.2 h))]
      set wv : U64 := ⟨if idxRegA i.val = .spsrEl1 then sanitiseVcpuSpsr raw.bv else raw.bv⟩
      rw [hsan_ok, bind_ok, eq_of_spec_fd (obj.Tcb.set_reg.spec s1 t_ptr i wv), bind_ok,
          u64_add_ok (by change i.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
      have hi_eq : i = regIdxA (idxRegA i.val) := by
        rw [regIdxA_idxRegA i.val hilt]
        exact UScalar.eq_of_val_eq (by
          change i.val = (BitVec.ofNat 64 i.val).toNat
          rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm)
      have hreg_set_eq : L.wr s1 (Endp.regA t_ptr i) wv = L.wr s1 (Endp.regA t_ptr (regIdxA (idxRegA i.val))) wv := by
        rw [← hi_eq]
      rw [hreg_set_eq]
      obtain ⟨xt, hkt, -⟩ := X1.j.1.sch.tcb t_ptr ht
      have X2 := X1.tcb_reg_wr hU hCs (hcpu1 ▸ hcpu) hfa1 hsub hIdle1
        (by rw [hksb1]; exact hksTcb) hSlotTcb ht hkt (idxRegA i.val) wv
      have hstep_spec : NonDet.mapMx stepSpec (pairs.take (i.val + 1)) σ =
          ({((), ctxUpdA σ1 (specPtr t_ptr) xt
            { xt.tcbArch.tcbContext with userRegs := Function.update xt.tcbArch.tcbContext.userRegs (idxRegA i.val) wv.bv })}, False) := by
        have htake : pairs.take (i.val + 1) = pairs.take i.val ++ [(i.val, idxRegA i.val)] := by
          rw [List.take_succ_eq_append_getElem (by omega)]
          congr 1; congr 1
          simp only [pairs, List.getElem_zip, List.getElem_range, fl4UserRegs_getElemA i.val hilt]
        rw [htake, mapMx_appendA, nd_bind_oneSc hspec1]
        unfold NonDet.mapMx
        change (stepSpec (i.val, idxRegA i.val) >>= fun _ => NonDet.pure ()) σ1 = _
        rw [nd_bind_oneSc (by
          dsimp only [stepSpec]
          rw [nd_bind_oneSc (loadWordOffs_eqA (specPtr frame) (64 + i.val) σ1 (al3_of_frameWinA X1.fmem hWin (64 + i.val) (by omega))), ← hraw_bv]
          exact asUser_setReg_eqA hkt (idxRegA i.val) wv.bv)]
        rfl
      have hi1_val : (⟨BitVec.ofNat 64 (i.val + 1#u64.val)⟩ : U64).val = i.val + 1 := by
        change (BitVec.ofNat 64 (i.val + 1)).toNat = i.val + 1
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hta := hU.tcb_al t_ptr ht
      have hreg := regA_eq_wa_KA t_ptr (idxRegA i.val)
      set K : U64 := wa 256#u64 (core.num.U64.wrapping_mul (regIdxA (idxRegA i.val)) 8#u64)
      have hKval : K.val = 256 + (regIdxA (idxRegA i.val)).val * 8 := hreg.1
      have hregK : Endp.regA t_ptr (regIdxA (idxRegA i.val)) = wa t_ptr K := hreg.2
      have hlt_r : (regIdxA (idxRegA i.val)).val < 37 := regIdxA_lt _
      have hK_ge : 256 ≤ K.val := by omega
      have hK_lt : K.val < 3328 := by omega
      have hK_al : K.val % 8 = 0 := by omega
      have hba : Aligned (Endp.regA t_ptr (regIdxA (idxRegA i.val))) := by
        rw [hregK]
        exact aligned_wa (by unfold Aligned; have := hta.align; omega) K hK_al
      have hfa2 : ∀ q, FootA (L := L) Z (L.wr s1 (Endp.regA t_ptr (regIdxA (idxRegA i.val))) wv) q → Aligned q :=
        fun q hq => hfa1 q ((FootA_wr_eqA Z s1 _ _ q).1 hq)
      have hIdle2 : ∀ c ∈ Z.Cs,
          L.mem (L.wr s1 (Endp.regA t_ptr (regIdxA (idxRegA i.val))) wv)
            (L.nodeAt (L.wr s1 (Endp.regA t_ptr (regIdxA (idxRegA i.val))) wv) c layout.node.IDLE_THREAD) ∈ Z.T := by
        intro c hc
        have hne_idle : L.nodeAt s1 c layout.node.IDLE_THREAD ≠ Endp.regA t_ptr (regIdxA (idxRegA i.val)) := by
          obtain ⟨k, hk, hne⟩ := nodeAt_eq_wa_ksbA (L := L) s1 c layout.node.IDLE_THREAD (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide)
          rw [hne, hksb1, hregK]
          exact (hksTcb t_ptr ht K hK_ge hK_lt k hk).symm
        have hal_idle : Aligned (L.nodeAt s1 c layout.node.IDLE_THREAD) :=
          hfa1 _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
        rw [nodeAt_wrA, mem_wr_neA hba hal_idle hne_idle.symm]; exact hIdle1 c hc
      refine ⟨⟨by rw [hi1_val]; omega, _, by rw [hi1_val]; exact hstep_spec, X2,
        by rw [L.ksb_wr]; exact hksb1, by rw [L.cpu_wr]; exact hcpu1, hfa2, hIdle2⟩, by rw [hi1_val]; omega⟩
    · rw [if_neg hi37, WP.spec_ok]
      have hieq : i.val = 37 := by have : ¬ i.val < layout.reg.COUNT.val := hi37; omega
      dsimp only [Post]
      refine ⟨σ1, ?_, X1, hksb1, hcpu1, hfa1, hIdle1⟩
      rw [hieq, ← hpairs_len, List.take_length] at hspec1; exact hspec1
  refine WP.spec_bind hloop ?_
  rintro s1 ⟨σ1, hsp1, X1, hksb1, hcpu1, hfa1, hIdle1⟩
  rw [eq_of_spec_fd (obj.Tcb.reg.spec s1 t_ptr layout.reg.ELR_EL1), bind_ok,
      eq_of_spec_fd (obj.Tcb.set_reg.spec s1 t_ptr layout.reg.FAULT_IP _), WP.spec_ok]
  obtain ⟨xt, hkt, -⟩ := X1.j.1.sch.tcb t_ptr ht
  have helr_eq : layout.reg.ELR_EL1 = regIdxA .nextIP := by unfold layout.reg.ELR_EL1 regIdxA; rfl
  have hflt_eq : layout.reg.FAULT_IP = regIdxA .faultIP := by unfold layout.reg.FAULT_IP regIdxA; rfl
  have hpc_bv : (L.mem s1 (Endp.regA t_ptr layout.reg.ELR_EL1)).bv = xt.tcbArch.tcbContext.userRegs .nextIP := by
    rw [helr_eq]; exact X1.regs t_ptr ht xt hkt .nextIP
  rw [hflt_eq]
  have X2 := X1.tcb_reg_wr hU hCs (hcpu1 ▸ hcpu) hfa1 hsub hIdle1
    (by rw [hksb1]; exact hksTcb) hSlotTcb ht hkt .faultIP (L.mem s1 (Endp.regA t_ptr layout.reg.ELR_EL1))
  refine ⟨_, ?_, X2⟩
  rw [nd_bind_oneSc hsp1]
  have hasu_eq : (asUser (specPtr t_ptr) do
      let pc ← getRegister nextInstructionRegister
      setRegister faultRegister pc) σ1 =
    asUser (specPtr t_ptr) (setRegister faultRegister (xt.tcbArch.tcbContext.userRegs .nextIP)) σ1 := by
    have hg : NonDet.getsThe (getTcb (Z := Unit) (specPtr t_ptr)) σ1 = ({(xt, σ1)}, False) := by
      simp [NonDet.getsThe, getTcb, readObject, hkt, NonDet.assertOpt]; rfl
    have hpure : ∀ {α} (x : α), (pure x : SMonad Unit α) σ1 = ({(x, σ1)}, False) := fun _ => rfl
    unfold asUser
    rw [nd_bind_oneSc hg, nd_bind_oneSc (hpure _),
        nd_bind_oneSc hg, nd_bind_oneSc (hpure _)]
    congr 1; congr 1
    unfold getRegister setRegister nextInstructionRegister faultRegister archTcbContextGet
    simp [Bind.bind, NonDet.instMonad, NonDet.bind, NonDet.gets, NonDet.modify]
  rw [hasu_eq, ← hpc_bv]
  exact asUser_setReg_oneA hkt .faultIP (L.mem s1 (Endp.regA t_ptr layout.reg.ELR_EL1)).bv

/-- Helper: commuting `copyRegsFromFrame` (over registers `< 48`) past `setLrs` (over `48..48+lrs-1`)
on the spec side, because both only update `σ.kheap (specPtr vc)` and neither touches `underlyingMemory`. -/
private theorem fl4VcpuSet_lrs_comm_regA {vc : ObjRef} {σ : State Unit} {v : Vcpu}
    (hk : σ.kheap vc = some (.archObj (.vcpu v)))
    {r : Nat} (hr : r < 48) (wr : Word) {lrs : List (Nat × Word)}
    (hlrs : ∀ p ∈ lrs, p.1 < 16) :
    (do
      fl4VcpuSet vc r wr
      NonDet.mapMx (fun (i, w) => fl4VcpuSet vc (vrVgicLr0 + i) w) lrs) σ =
    (do
      NonDet.mapMx (fun (i, w) => fl4VcpuSet vc (vrVgicLr0 + i) w) lrs
      fl4VcpuSet vc r wr) σ := by
  induction lrs generalizing σ v with
  | nil =>
    rw [nd_bind_oneSc (fl4VcpuSet_eqA r wr hk)]
    have hnil : NonDet.mapMx (fun (i, w) => fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + i) w) [] = NonDet.pure () := rfl
    rw [hnil, nd_bind_oneSc (m := NonDet.pure ()) rfl, fl4VcpuSet_eqA r wr hk]; rfl
  | cons p tl ih =>
    rcases p with ⟨i, wi⟩
    have hi16 : i < 16 := hlrs (i, wi) (List.mem_cons_self ..)
    have hne : r ≠ vrVgicLr0 + i := by unfold vrVgicLr0; omega
    have h1 : NonDet.mapMx (fun (k, w) => fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + k) w) ((i, wi) :: tl) =
        (fl4VcpuSet vc (vrVgicLr0 + i) wi >>= fun _ =>
          NonDet.mapMx (fun (k, w) => fl4VcpuSet vc (vrVgicLr0 + k) w) tl) := rfl
    rw [h1]
    -- LHS: set r, set lr_i, set tl
    rw [nd_bind_oneSc (fl4VcpuSet_eqA r wr hk),
        nd_bind_oneSc (fl4VcpuSet_eqA (vrVgicLr0 + i) wi (updKSc_same _ _ _))]
    -- RHS: set lr_i, set tl, set r
    rw [nd_bind_assocSc, nd_bind_oneSc (fl4VcpuSet_eqA (vrVgicLr0 + i) wi hk)]
    have hcomm := fl4VcpuRegSet_comm (by omega) (by unfold vrVgicLr0; omega) hne wr wi v
    have hupd_eq : updKSc (updKSc σ vc (.archObj (.vcpu (fl4VcpuRegSet r wr v)))) vc
        (.archObj (.vcpu (fl4VcpuRegSet (vrVgicLr0 + i) wi (fl4VcpuRegSet r wr v)))) =
      updKSc (updKSc σ vc (.archObj (.vcpu (fl4VcpuRegSet (vrVgicLr0 + i) wi v)))) vc
        (.archObj (.vcpu (fl4VcpuRegSet r wr (fl4VcpuRegSet (vrVgicLr0 + i) wi v)))) := by
      rw [hcomm]; simp [updKSc, Function.update_idem]
    rw [hupd_eq]
    have hih := @ih (updKSc σ vc (.archObj (.vcpu (fl4VcpuRegSet (vrVgicLr0 + i) wi v))))
      (fl4VcpuRegSet (vrVgicLr0 + i) wi v) (updKSc_same _ _ _) (fun q hq => hlrs q (List.mem_cons_of_mem _ hq))
    rw [nd_bind_oneSc (fl4VcpuSet_eqA r wr (updKSc_same _ _ _))] at hih
    exact hih

/-- Commuting `copyRegsFromFrame` (over `rs` with all `< 48`) past `setLrs`. -/
private theorem copyRegsFromFrame_lrs_commA {vc frame : ObjRef} {σ : State Unit} {v : Vcpu}
    (hk : σ.kheap vc = some (.archObj (.vcpu v)))
    {rs : List Nat} (hrs : ∀ r ∈ rs, r < 48)
    (hal : ∀ r ∈ rs, bufAddr frame r &&& mask 3 = 0)
    {lrs : List (Nat × Word)} (hlrs : ∀ p ∈ lrs, p.1 < 16) :
    (do
      copyRegsFromFrame vc frame rs
      NonDet.mapMx (fun (i, w) => fl4VcpuSet vc (vrVgicLr0 + i) w) lrs) σ =
    (do
      NonDet.mapMx (fun (i, w) => fl4VcpuSet vc (vrVgicLr0 + i) w) lrs
      copyRegsFromFrame vc frame rs) σ := by
  induction rs generalizing σ v with
  | nil =>
    have hnil : copyRegsFromFrame (Z := Unit) vc frame [] = NonDet.pure () := rfl
    rw [hnil, nd_bind_oneSc (m := NonDet.pure ()) rfl]
    change NonDet.mapMx _ lrs σ = (NonDet.mapMx _ lrs >>= fun _ => NonDet.pure ()) σ
    rcases h : NonDet.mapMx (fun (i, w) => fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + i) w) lrs σ with ⟨S, f⟩
    unfold Bind.bind NonDet.instMonad NonDet.bind NonDet.pure
    dsimp only; rw [h]; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨?_, by simp⟩
    ext ⟨a, s⟩; simp
  | cons r tl ih =>
    have hr48 : r < 48 := hrs r (List.mem_cons_self ..)
    have hal_r : bufAddr frame r &&& mask 3 = 0 := hal r (List.mem_cons_self ..)
    have hcons : copyRegsFromFrame (Z := Unit) vc frame (r :: tl) =
        (loadWordOffs frame r >>= fun w => fl4VcpuSet vc r w >>= fun _ => copyRegsFromFrame vc frame tl) := by
      funext s0
      change ((loadWordOffs frame r >>= fun w => fl4VcpuSet vc r w) >>= fun _ =>
        copyRegsFromFrame vc frame tl) s0 = _
      rw [nd_bind_assocSc]
    rw [hcons, nd_bind_assocSc, nd_bind_oneSc (loadWordOffs_eqA frame r σ hal_r), nd_bind_assocSc]
    set wr := loadWordAt σ.machineState.underlyingMemory (bufAddr frame r)
    rw [nd_bind_oneSc (fl4VcpuSet_eqA r wr hk)]
    rw [ih (updKSc_same _ _ _) (fun q hq => hrs q (List.mem_cons_of_mem _ hq))
      (fun q hq => hal q (List.mem_cons_of_mem _ hq))]
    -- Now LHS is: (setLrs >>= copyRegs tl) (updKSc σ vc (set r wr v))
    -- = (set r wr >>= setLrs >>= copyRegs tl) σ
    -- = (setLrs >>= set r wr >>= copyRegs tl) σ (by fl4VcpuSet_lrs_comm_regA)
    have hlhs : (do
        NonDet.mapMx (fun (i, w) => fl4VcpuSet vc (vrVgicLr0 + i) w) lrs
        copyRegsFromFrame vc frame tl) (updKSc σ vc (.archObj (.vcpu (fl4VcpuRegSet r wr v)))) =
      (do
        (do fl4VcpuSet vc r wr; NonDet.mapMx (fun (i, w) => fl4VcpuSet vc (vrVgicLr0 + i) w) lrs)
        copyRegsFromFrame vc frame tl) σ := by
      rw [nd_bind_assocSc, nd_bind_oneSc (fl4VcpuSet_eqA r wr hk)]
    rw [hlhs, nd_bind_assocSc]
    -- Show setLrs preserves underlyingMemory so loadWordOffs frame r gives the same wr!
    have hlrs_um : ∀ (l : List (Nat × Word)) (s0 : State Unit) (v0 : Vcpu),
        s0.kheap vc = some (.archObj (.vcpu v0)) →
        ∃ v1, NonDet.mapMx (fun (i, w) => fl4VcpuSet vc (vrVgicLr0 + i) w) l s0 =
          ({((), updKSc s0 vc (.archObj (.vcpu v1)))}, False) := by
      intro l; induction l with
      | nil =>
        intro s0 v0 hk0; refine ⟨v0, ?_⟩
        unfold NonDet.mapMx
        have : updKSc s0 vc (.archObj (.vcpu v0)) = s0 := by
          have hkeq : Function.update s0.kheap vc (some (.archObj (.vcpu v0))) = s0.kheap :=
            Function.update_eq_self_iff.2 hk0.symm
          cases s0; unfold updKSc; simp only [hkeq]
        rw [this]; rfl
      | cons q ltl ihl =>
        intro s0 v0 hk0
        rcases q with ⟨qi, qw⟩
        obtain ⟨v1, hv1⟩ := ihl _ _ (updKSc_same s0 vc (.archObj (.vcpu (fl4VcpuRegSet (vrVgicLr0 + qi) qw v0))))
        refine ⟨v1, ?_⟩
        unfold NonDet.mapMx
        change (fl4VcpuSet vc (vrVgicLr0 + qi) qw >>= fun _ =>
          NonDet.mapMx (fun (i, w) => fl4VcpuSet vc (vrVgicLr0 + i) w) ltl) s0 = _
        rw [nd_bind_oneSc (fl4VcpuSet_eqA (vrVgicLr0 + qi) qw hk0), hv1]
        simp [updKSc, Function.update_idem]
    obtain ⟨v1, hv1⟩ := hlrs_um lrs σ v hk
    have hcomm := fl4VcpuSet_lrs_comm_regA hk hr48 wr hlrs
    have hstep1 : (do fl4VcpuSet vc r wr; NonDet.mapMx (fun (i, w) => fl4VcpuSet vc (vrVgicLr0 + i) w) lrs) σ =
        ({((), updKSc σ vc (.archObj (.vcpu (fl4VcpuRegSet r wr v1))))}, False) := by
      rw [hcomm, nd_bind_oneSc hv1, fl4VcpuSet_eqA r wr (updKSc_same _ _ _)]
      simp [updKSc, Function.update_idem]
    rw [← nd_bind_assocSc, nd_bind_oneSc hstep1, nd_bind_oneSc hv1,
        nd_bind_oneSc (loadWordOffs_eqA frame r _ hal_r)]
    -- `updKSc` preserves `machineState.underlyingMemory`!
    have hum : (updKSc σ vc (.archObj (.vcpu v1))).machineState.underlyingMemory =
        σ.machineState.underlyingMemory := rfl
    rw [hum, nd_bind_oneSc (fl4VcpuSet_eqA r wr (updKSc_same _ _ _))]
    simp [updKSc, Function.update_idem]

/-- **`vcpu.write_state_from_frame` refines `fl4WriteStateFromFrame`** across all 6 mask bits
(`EL1_SYSREGS`, `HYP`, `TIMER`, `VGIC` / `VGIC_LR`, `GPRS`) and `mask = 0`, preserving
`VcpuXferStateA`. Reused by both label 68 (`vcpu_write_state_jA`) and W4 (`vcpu_run_jA`). -/
theorem write_state_from_frame_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hP : VcpuPlatAgreeA ar)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {vc frame mask : U64} (hvc : vc ∈ Z.V) (hWin : FrameWinA Ub frame)
    {vgic : U64 × Array U64 16#usize} {vgicSpec : Word × List Word}
    (hVgic : mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 →
      vgic.1.bv = vgicSpec.1 ∧ vgicSpec.1 >>> 32 = 0 ∧
      vgicSpec.2.length = fl4NumLrs ∧ ∀ j, j < fl4NumLrs → (vgic.2.val[j]!).bv = vgicSpec.2[j]!) :
    vcpu.write_state_from_frame st ar s a vc frame mask vgic ⦃ s' =>
      ∃ σ', fl4WriteStateFromFrame (specPtr vc) (specPtr frame) mask.bv vgicSpec σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ⦄ := by
  unfold vcpu.write_state_from_frame
  by_cases hm0 : mask = 0#u64
  · rw [if_pos hm0, WP.spec_ok]
    refine ⟨σ, ?_, X⟩
    subst hm0
    unfold fl4WriteStateFromFrame NonDet.when
    simp only [show (0#u64 : U64).bv = 0 from rfl,
               show (0 : Word) &&& smEl1 = 0 from rfl, show (0 : Word) &&& smHyp = 0 from rfl,
               show (0 : Word) &&& smTimer = 0 from rfl, show (0 : Word) &&& smVgic = 0 from rfl,
               show (0 : Word) &&& smVgicLr = 0 from rfl, show (0 : Word) &&& smGprs = 0 from rfl,
               ne_eq, not_true_eq_false, ↓reduceIte]
    rw [nd_bind_oneSc (m := NonDet.pure ()) rfl, nd_bind_oneSc (m := NonDet.pure ()) rfl,
        nd_bind_oneSc (m := NonDet.pure ()) rfl, nd_bind_oneSc (m := NonDet.pure ()) rfl]; rfl
  · rw [if_neg hm0]
    -- Helper for trailing GPRS block (identical across loop1, loop3, loop4)
    have hGprs_step : ∀ (sG : S) (σG : State Unit)
        (XG : VcpuXferStateA (L := L) AR Z OS Ub m a sG σG)
        (hksbG : L.ksb sG = L.ksb s) (hcpuG : L.cpu sG = L.cpu s)
        (hfaG : ∀ q, FootA (L := L) Z sG q → Aligned q)
        (hIdleG : ∀ c ∈ Z.Cs, L.mem sG (L.nodeAt sG c layout.node.IDLE_THREAD) ∈ Z.T),
        (do
          let i13 ← fl4_abi.consts.vcpu_state_mask.GPRS
          let i14 ← lift (mask &&& i13)
          if i14 != 0#u64 then do
            let i15 ← 64#u64 * 8#u64
            let gprs_base ← lift (wa frame i15)
            let i16 ← lift (wa vc vcpu.TCB)
            let t_ptr ← st.read sG i16
            if t_ptr != 0#u64 then do
              let s10 ← vcpu.write_state_from_frame_loop1 st sG gprs_base t_ptr 0#u64
              let pc ← obj.Tcb.reg st t_ptr s10 layout.reg.ELR_EL1
              obj.Tcb.set_reg st t_ptr s10 layout.reg.FAULT_IP pc
            else ok sG
          else ok sG) ⦃ s' =>
          ∃ σ', (NonDet.when (mask.bv &&& smGprs ≠ 0) do
              let v ← getVcpu (specPtr vc)
              match v.vcpuTcb with
              | some t => do
                NonDet.mapMx (fun (i, r) => do
                  let w ← loadWordOffs (specPtr frame) (64 + i)
                  asUser t (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w)))
                  (List.range fl4UserRegs.length |>.zip fl4UserRegs)
                asUser t do
                  let pc ← getRegister nextInstructionRegister
                  setRegister faultRegister pc
              | none => pure ()) σG = ({((), σ')}, False) ∧
            VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ⦄ := by
      intro sG σG XG hksbG hcpuG hfaG hIdleG
      rw [sm_gprs_ok, bind_ok, lift_ok, bind_ok]
      by_cases hg : (mask &&& 16#u64 != 0#u64) = true
      · have hgb : mask.bv &&& smGprs ≠ 0 := fun e => by
          have : mask &&& 16#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at hg
        rw [if_pos hg, u64_mul_ok (by decide), bind_ok, lift_ok, bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
        have hwa0 : wa vc vcpu.TCB = vc := by
          apply UScalar.eq_of_val_eq; rw [wa_valP]; unfold vcpu.TCB; simp [UScalar.hBounds]
        rw [hwa0]
        obtain ⟨v, hkv, hvtcb, -⟩ := XG.vcpu.core.obj vc hvc
        by_cases hnz : (L.mem sG vc != 0#u64) = true
        · have hne0 : L.mem sG vc ≠ 0#u64 := bne_iff_ne.1 hnz
          have hv1 : v.vcpuTcb = some (specPtr (L.mem sG vc)) := by rw [hvtcb]; unfold optRefA; simp [hne0]
          obtain ⟨ht_in, -⟩ := XG.vcpu.bind_v2t vc hvc (L.mem sG vc) rfl hne0
          rw [if_pos hnz]
          refine WP.spec_mono (write_gprs_loop_refinesA XG hU hCs (hcpuG ▸ hcpu) hfaG hsub hIdleG
            (by rw [hksbG]; exact hksTcb) hSlotTcb hWin ht_in) ?_
          rintro s' ⟨σ', hsp', X'⟩
          refine ⟨σ', ?_, X'⟩
          unfold NonDet.when; rw [if_pos hgb, nd_bind_oneSc (getVcpu_eqA hkv), hv1]; exact hsp'
        · have heq0 : L.mem sG vc = 0#u64 := by
            by_contra hne; exact hnz (bne_iff_ne.2 hne)
          have hv0 : v.vcpuTcb = none := by rw [hvtcb, heq0]; rfl
          rw [if_neg hnz, WP.spec_ok]
          refine ⟨σG, ?_, XG⟩
          unfold NonDet.when; rw [if_pos hgb, nd_bind_oneSc (getVcpu_eqA hkv), hv0]; rfl
      · have hgb : ¬ (mask.bv &&& smGprs ≠ 0) := fun hne => hg (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg hg, WP.spec_ok]
        exact ⟨σG, by unfold NonDet.when; rw [if_neg hgb]; rfl, XG⟩
    -- Step 1: EL1_SYSREGS
    have hStep1 : (do
        let i ← fl4_abi.consts.vcpu_state_mask.EL1_SYSREGS
        let i1 ← lift (mask &&& i)
        if i1 != 0#u64 then do
          let s2 ← vcpu.copy_reg_range_from_frame st s vc frame 0#u64 fl4_abi.consts.vcpu_reg.CSSELR_EL1
          vcpu.copy_reg_range_from_frame st s2 vc frame fl4_abi.consts.vcpu_reg.ACTLR_EL1 fl4_abi.consts.vcpu_reg.MDCCINT_EL1
        else ok s) ⦃ s1 =>
        ∃ σ1, (NonDet.when (mask.bv &&& smEl1 ≠ 0) do
            copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange 0 vrCsselr)
            copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrActlr vrMdccint)) σ = ({((), σ1)}, False) ∧
          VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 ∧
          σ1.machineState = σ.machineState ∧ L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
          (∀ q, FootA (L := L) Z s1 q → Aligned q) ∧
          (∀ c ∈ Z.Cs, L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
      rw [sm_el1_ok, bind_ok, lift_ok, bind_ok]
      by_cases h1 : (mask &&& 1#u64 != 0#u64) = true
      · have h1b : mask.bv &&& smEl1 ≠ 0 := fun e => by
          have : mask &&& 1#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h1
        rw [if_pos h1]
        have hcs : fl4_abi.consts.vcpu_reg.CSSELR_EL1.val = vrCsselr := by
          unfold fl4_abi.consts.vcpu_reg.CSSELR_EL1 vrCsselr; rfl
        have hact : fl4_abi.consts.vcpu_reg.ACTLR_EL1.val = vrActlr := by
          unfold fl4_abi.consts.vcpu_reg.ACTLR_EL1 vrActlr; rfl
        have hmdc : fl4_abi.consts.vcpu_reg.MDCCINT_EL1.val = vrMdccint := by
          unfold fl4_abi.consts.vcpu_reg.MDCCINT_EL1 vrMdccint; rfl
        refine WP.spec_bind (copy_reg_range_from_frame_refinesA X hU hCs hcpu hExt hSw hfa hsub hIdleT hvc hWin
          (Nat.zero_le _) (by rw [hcs]; unfold vrCsselr; decide)
          (fun k _ hk => by rw [hcs] at hk; unfold vrCsselr vrVgicHcr at *; omega)) ?_
        rintro s2 ⟨σ2, hsp2, X2, hms2, hksb2, hcpu2, hfa2, hIdle2⟩
        refine WP.spec_mono (copy_reg_range_from_frame_refinesA X2 hU hCs (hcpu2 ▸ hcpu) hExt hSw hfa2 hsub hIdle2 hvc hWin
          (by rw [hact, hmdc]; unfold vrActlr vrMdccint; decide) (by rw [hmdc]; unfold vrMdccint; decide)
          (fun k _ hk => by rw [hmdc] at hk; unfold vrMdccint vrVgicHcr at *; omega)) ?_
        rintro s1 ⟨σ1, hsp1, X1, hms1, hksb1, hcpu1, hfa1, hIdle1⟩
        refine ⟨σ1, ?_, X1, hms1.trans hms2, hksb1.trans hksb2, hcpu1.trans hcpu2, hfa1, hIdle1⟩
        unfold NonDet.when; rw [if_pos h1b]
        have h0val : (0#u64 : U64).val = 0 := rfl
        rw [h0val, hcs] at hsp2; rw [hact, hmdc] at hsp1
        rw [nd_bind_oneSc hsp2]; exact hsp1
      · have h1b : ¬ (mask.bv &&& smEl1 ≠ 0) := fun hne => h1 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg h1, WP.spec_ok]
        exact ⟨σ, by unfold NonDet.when; rw [if_neg h1b]; rfl, X, rfl, rfl, rfl, hfa, hIdleT⟩
    rw [sm_el1_ok, bind_ok, lift_ok, bind_ok] at hStep1 ⊢
    refine WP.spec_bind hStep1 ?_
    rintro s1 ⟨σ1, hsp1, X1, hms1, hksb1, hcpu1, hfa1, hIdle1⟩
    -- Step 2: HYP
    have hStep2 : (do
        let i2 ← fl4_abi.consts.vcpu_state_mask.HYP
        let i3 ← lift (mask &&& i2)
        if i3 != 0#u64 then do
          let i4 ← lift (mask &&& 1#u64)
          let s3 ←
            if i4 = 0#u64 then do
              let i5 ← fl4_abi.consts.vcpu_reg.VMPIDR_EL2 * 8#u64
              let i6 ← lift (wa frame i5)
              let i7 ← st.read s1 i6
              vcpu.reg_set st s1 vc fl4_abi.consts.vcpu_reg.VMPIDR_EL2 i7
            else ok s1
          let i5 ← fl4_abi.consts.vcpu_reg.VDISR_EL2 * 8#u64
          let i6 ← lift (wa frame i5)
          let i7 ← st.read s3 i6
          let s4 ← vcpu.reg_set st s3 vc fl4_abi.consts.vcpu_reg.VDISR_EL2 i7
          let i8 ← fl4_abi.consts.vcpu_reg.VPIDR_EL2 * 8#u64
          let i9 ← lift (wa frame i8)
          let i10 ← st.read s4 i9
          let s5 ← vcpu.reg_set st s4 vc fl4_abi.consts.vcpu_reg.VPIDR_EL2 i10
          let i11 ← fl4_abi.consts.vcpu_reg.HCR_EL2 * 8#u64
          let i12 ← lift (wa frame i11)
          let i13 ← st.read s5 i12
          let i14 ← vcpu.sanitize_hcr i13
          let s6 ← vcpu.reg_set st s5 vc fl4_abi.consts.vcpu_reg.HCR_EL2 i14
          let i15 ← fl4_abi.consts.vcpu_reg.VSESR_EL2 * 8#u64
          let i16 ← lift (wa frame i15)
          let i17 ← st.read s6 i16
          vcpu.reg_set st s6 vc fl4_abi.consts.vcpu_reg.VSESR_EL2 i17
        else ok s1) ⦃ s2 =>
        ∃ σ2, (NonDet.when (mask.bv &&& smHyp ≠ 0) do
            NonDet.when (mask.bv &&& smEl1 = 0) <| copyRegsFromFrame (specPtr vc) (specPtr frame) [vrVmpidr]
            copyRegsFromFrame (specPtr vc) (specPtr frame) [vrVdisr, vrVpidr]
            let hcr ← loadWordOffs (specPtr frame) vrHcr
            fl4VcpuSet (specPtr vc) vrHcr (sanitizeHcr hcr)
            copyRegsFromFrame (specPtr vc) (specPtr frame) [vrVsesr]) σ1 = ({((), σ2)}, False) ∧
          VcpuXferStateA (L := L) AR Z OS Ub m a s2 σ2 ∧
          σ2.machineState = σ.machineState ∧ L.ksb s2 = L.ksb s ∧ L.cpu s2 = L.cpu s ∧
          (∀ q, FootA (L := L) Z s2 q → Aligned q) ∧
          (∀ c ∈ Z.Cs, L.mem s2 (L.nodeAt s2 c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
      rw [sm_hyp_ok, bind_ok, lift_ok, bind_ok]
      by_cases h2 : (mask &&& 2#u64 != 0#u64) = true
      · have h2b : mask.bv &&& smHyp ≠ 0 := fun e => by
          have : mask &&& 2#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h2
        rw [if_pos h2, lift_ok, bind_ok]
        have hvmp : fl4_abi.consts.vcpu_reg.VMPIDR_EL2.val = vrVmpidr := by
          unfold fl4_abi.consts.vcpu_reg.VMPIDR_EL2 vrVmpidr; rfl
        have hvdi : fl4_abi.consts.vcpu_reg.VDISR_EL2.val = vrVdisr := by
          unfold fl4_abi.consts.vcpu_reg.VDISR_EL2 vrVdisr; rfl
        have hvpi : fl4_abi.consts.vcpu_reg.VPIDR_EL2.val = vrVpidr := by
          unfold fl4_abi.consts.vcpu_reg.VPIDR_EL2 vrVpidr; rfl
        have hhcr_v : fl4_abi.consts.vcpu_reg.HCR_EL2.val = vrHcr := by
          unfold fl4_abi.consts.vcpu_reg.HCR_EL2 vrHcr; rfl
        have hvse : fl4_abi.consts.vcpu_reg.VSESR_EL2.val = vrVsesr := by
          unfold fl4_abi.consts.vcpu_reg.VSESR_EL2 vrVsesr; rfl
        have hVmpStep : (if mask &&& 1#u64 = 0#u64 then do
              let i5 ← fl4_abi.consts.vcpu_reg.VMPIDR_EL2 * 8#u64
              let i6 ← lift (wa frame i5)
              let i7 ← st.read s1 i6
              vcpu.reg_set st s1 vc fl4_abi.consts.vcpu_reg.VMPIDR_EL2 i7
            else ok s1) ⦃ s3 =>
            ∃ σ3, (NonDet.when (mask.bv &&& smEl1 = 0) <| copyRegsFromFrame (specPtr vc) (specPtr frame) [vrVmpidr]) σ1 = ({((), σ3)}, False) ∧
              VcpuXferStateA (L := L) AR Z OS Ub m a s3 σ3 ∧
              σ3.machineState = σ.machineState ∧ L.ksb s3 = L.ksb s ∧ L.cpu s3 = L.cpu s ∧
              (∀ q, FootA (L := L) Z s3 q → Aligned q) ∧
              (∀ c ∈ Z.Cs, L.mem s3 (L.nodeAt s3 c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
          by_cases he0 : mask &&& 1#u64 = 0#u64
          · have he0b : mask.bv &&& smEl1 = 0 := congrArg UScalar.bv he0
            rw [if_pos he0, u64_mul_ok (by rw [hvmp]; unfold vrVmpidr; decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
            have hm1 : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VMPIDR_EL2.val * 8#u64.val)⟩ : U64) =
                ⟨BitVec.ofNat 64 (8 * vrVmpidr)⟩ := by congr 1; rw [hvmp]; unfold vrVmpidr; rfl
            rw [hm1]
            obtain ⟨v1, hkv1, -, -⟩ := X1.vcpu.core.obj vc hvc
            have hw_bv : (L.mem s1 (wa frame ⟨BitVec.ofNat 64 (8 * vrVmpidr)⟩)).bv =
                loadWordAt σ1.machineState.underlyingMemory (bufAddr (specPtr frame) vrVmpidr) := by
              have h := X1.fmem.agree _ (hWin.2 vrVmpidr (by unfold vrVmpidr; decide))
              rw [specPtr_wa_wordA (by have := hWin.1; unfold vrVmpidr; omega)] at h; exact h
            refine WP.spec_mono (vcpu_reg_wr_oneA X1 hU hCs (hcpu1 ▸ hcpu) hExt hSw hfa1 hsub hIdle1 hvc hkv1
              (by rw [hvmp]; unfold vrVmpidr; decide) _ (by intro h; rw [hvmp] at h; unfold vrVmpidr vrVgicHcr at h; omega)) ?_
            rintro s3 ⟨hset3, X3, hms3, hksb3, hcpu3, hfa3, hIdle3⟩
            refine ⟨_, ?_, X3, hms3.trans hms1, hksb3.trans hksb1, hcpu3.trans hcpu1, hfa3, hIdle3⟩
            unfold NonDet.when copyRegsFromFrame NonDet.mapMx
            rw [if_pos he0b]
            change ((do let w ← loadWordOffs (specPtr frame) vrVmpidr; fl4VcpuSet (specPtr vc) vrVmpidr w) >>= fun _ => NonDet.pure ()) σ1 = _
            rw [nd_bind_oneSc (by
              rw [nd_bind_oneSc (loadWordOffs_eqA (specPtr frame) vrVmpidr σ1 (al3_of_frameWinA X1.fmem hWin vrVmpidr (by unfold vrVmpidr; decide))), ← hw_bv]
              rw [hvmp] at hset3; exact hset3)]
            rw [hvmp]; rfl
          · have he0b : ¬ (mask.bv &&& smEl1 = 0) := fun e => he0 (u64_eq_of_bv_eq e)
            rw [if_neg he0, WP.spec_ok]
            exact ⟨σ1, by unfold NonDet.when; rw [if_neg he0b]; rfl, X1, hms1, hksb1, hcpu1, hfa1, hIdle1⟩
        refine WP.spec_bind hVmpStep ?_
        rintro s3 ⟨σ3, hsp3, X3, hms3, hksb3, hcpu3, hfa3, hIdle3⟩
        -- VDISR
        rw [u64_mul_ok (by rw [hvdi]; unfold vrVdisr; decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
        have hm2 : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VDISR_EL2.val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vrVdisr)⟩ := by congr 1; rw [hvdi]; unfold vrVdisr; rfl
        rw [hm2]
        obtain ⟨v3, hkv3, -, -⟩ := X3.vcpu.core.obj vc hvc
        have hw_vdi : (L.mem s3 (wa frame ⟨BitVec.ofNat 64 (8 * vrVdisr)⟩)).bv =
            loadWordAt σ3.machineState.underlyingMemory (bufAddr (specPtr frame) vrVdisr) := by
          have h := X3.fmem.agree _ (hWin.2 vrVdisr (by unfold vrVdisr; decide))
          rw [specPtr_wa_wordA (by have := hWin.1; unfold vrVdisr; omega)] at h; exact h
        refine WP.spec_bind (vcpu_reg_wr_oneA X3 hU hCs (hcpu3 ▸ hcpu) hExt hSw hfa3 hsub hIdle3 hvc hkv3
          (by rw [hvdi]; unfold vrVdisr; decide) _ (by intro h; rw [hvdi] at h; unfold vrVdisr vrVgicHcr at h; omega)) ?_
        rintro s4 ⟨hset4, X4, hms4, hksb4, hcpu4, hfa4, hIdle4⟩
        -- VPIDR
        rw [u64_mul_ok (by rw [hvpi]; unfold vrVpidr; decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
        have hm3 : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VPIDR_EL2.val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vrVpidr)⟩ := by congr 1; rw [hvpi]; unfold vrVpidr; rfl
        rw [hm3]
        obtain ⟨v4, hkv4, -, -⟩ := X4.vcpu.core.obj vc hvc
        have hw_vpi : (L.mem s4 (wa frame ⟨BitVec.ofNat 64 (8 * vrVpidr)⟩)).bv =
            loadWordAt σ3.machineState.underlyingMemory (bufAddr (specPtr frame) vrVpidr) := by
          have h := X4.fmem.agree _ (hWin.2 vrVpidr (by unfold vrVpidr; decide))
          rw [specPtr_wa_wordA (by have := hWin.1; unfold vrVpidr; omega)] at h; exact h
        refine WP.spec_bind (vcpu_reg_wr_oneA X4 hU hCs (hcpu4.trans hcpu3 ▸ hcpu) hExt hSw hfa4 hsub hIdle4 hvc hkv4
          (by rw [hvpi]; unfold vrVpidr; decide) _ (by intro h; rw [hvpi] at h; unfold vrVpidr vrVgicHcr at h; omega)) ?_
        rintro s5 ⟨hset5, X5, hms5, hksb5, hcpu5, hfa5, hIdle5⟩
        -- HCR_EL2 (sanitized)
        rw [u64_mul_ok (by rw [hhcr_v]; unfold vrHcr; decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok,
            vcpu_sanitize_hcr_eqA, bind_ok]
        have hm4 : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.HCR_EL2.val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vrHcr)⟩ := by congr 1; rw [hhcr_v]; unfold vrHcr; rfl
        rw [hm4]
        obtain ⟨v5, hkv5, -, -⟩ := X5.vcpu.core.obj vc hvc
        have hw_hcr : (L.mem s5 (wa frame ⟨BitVec.ofNat 64 (8 * vrHcr)⟩)).bv =
            loadWordAt σ3.machineState.underlyingMemory (bufAddr (specPtr frame) vrHcr) := by
          have h := X5.fmem.agree _ (hWin.2 vrHcr (by unfold vrHcr; decide))
          rw [specPtr_wa_wordA (by have := hWin.1; unfold vrHcr; omega)] at h; exact h
        refine WP.spec_bind (vcpu_reg_wr_oneA X5 hU hCs (hcpu5.trans (hcpu4.trans hcpu3) ▸ hcpu) hExt hSw hfa5 hsub hIdle5 hvc hkv5
          (by rw [hhcr_v]; unfold vrHcr; decide) _ (by intro h; rw [hhcr_v] at h; unfold vrHcr vrVgicHcr at h; omega)) ?_
        rintro s6 ⟨hset6, X6, hms6, hksb6, hcpu6, hfa6, hIdle6⟩
        -- VSESR_EL2
        rw [u64_mul_ok (by rw [hvse]; unfold vrVsesr; decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
        have hm5 : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VSESR_EL2.val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vrVsesr)⟩ := by congr 1; rw [hvse]; unfold vrVsesr; rfl
        rw [hm5]
        obtain ⟨v6, hkv6, -, -⟩ := X6.vcpu.core.obj vc hvc
        have hw_vse : (L.mem s6 (wa frame ⟨BitVec.ofNat 64 (8 * vrVsesr)⟩)).bv =
            loadWordAt σ3.machineState.underlyingMemory (bufAddr (specPtr frame) vrVsesr) := by
          have h := X6.fmem.agree _ (hWin.2 vrVsesr (by unfold vrVsesr; decide))
          rw [specPtr_wa_wordA (by have := hWin.1; unfold vrVsesr; omega)] at h; exact h
        refine WP.spec_mono (vcpu_reg_wr_oneA X6 hU hCs (hcpu6.trans (hcpu5.trans (hcpu4.trans hcpu3)) ▸ hcpu) hExt hSw hfa6 hsub hIdle6 hvc hkv6
          (by rw [hvse]; unfold vrVsesr; decide) _ (by intro h; rw [hvse] at h; unfold vrVsesr vrVgicHcr at h; omega)) ?_
        rintro s2 ⟨hset2, X2, hms2, hksb2, hcpu2, hfa2, hIdle2⟩
        refine ⟨_, ?_, X2,
          hms2.trans (hms6.trans (hms5.trans (hms4.trans hms3))),
          hksb2.trans (hksb6.trans (hksb5.trans (hksb4.trans hksb3))),
          hcpu2.trans (hcpu6.trans (hcpu5.trans (hcpu4.trans hcpu3))), hfa2, hIdle2⟩
        unfold NonDet.when at hsp3 ⊢; rw [if_pos h2b, nd_bind_oneSc hsp3]
        simp only [hvdi, hvpi, hhcr_v, hvse] at hset4 hset5 hset6 hset2
        have hum_upd : ∀ (s0 : State Unit) (p : ObjRef) (o : KernelObject),
            (updKSc s0 p o).machineState.underlyingMemory = s0.machineState.underlyingMemory := fun _ _ _ => rfl
        have hbv_mk : ∀ (w : Word), U64.bv ⟨w⟩ = w := fun _ => rfl
        rw [nd_bind_oneSc (by
          unfold copyRegsFromFrame NonDet.mapMx
          change ((do let w ← loadWordOffs (specPtr frame) vrVdisr; fl4VcpuSet (specPtr vc) vrVdisr w) >>= fun _ =>
            (do let w ← loadWordOffs (specPtr frame) vrVpidr; fl4VcpuSet (specPtr vc) vrVpidr w) >>= fun _ => NonDet.pure ()) σ3 = _
          rw [nd_bind_oneSc (by rw [nd_bind_oneSc (loadWordOffs_eqA (specPtr frame) vrVdisr σ3 (al3_of_frameWinA X3.fmem hWin vrVdisr (by unfold vrVdisr; decide))), ← hw_vdi]; exact hset4),
              nd_bind_oneSc (by rw [nd_bind_oneSc (loadWordOffs_eqA (specPtr frame) vrVpidr _ (al3_of_frameWinA X4.fmem hWin vrVpidr (by unfold vrVpidr; decide))), hum_upd, ← hw_vpi]; exact hset5)]
          rfl)]
        rw [nd_bind_oneSc (loadWordOffs_eqA (specPtr frame) vrHcr _ (al3_of_frameWinA X5.fmem hWin vrHcr (by unfold vrHcr; decide))), hum_upd, hum_upd, ← hw_hcr]
        rw [hbv_mk] at hset6
        rw [nd_bind_oneSc hset6]
        unfold copyRegsFromFrame NonDet.mapMx
        change ((do let w ← loadWordOffs (specPtr frame) vrVsesr; fl4VcpuSet (specPtr vc) vrVsesr w) >>= fun _ => NonDet.pure ()) _ = _
        rw [nd_bind_oneSc (by rw [nd_bind_oneSc (loadWordOffs_eqA (specPtr frame) vrVsesr _ (al3_of_frameWinA X6.fmem hWin vrVsesr (by unfold vrVsesr; decide))), hum_upd, hum_upd, hum_upd, ← hw_vse]; exact hset2)]
        simp only [hvdi, hvpi, hhcr_v, hvse, hbv_mk]; rfl
      · have h2b : ¬ (mask.bv &&& smHyp ≠ 0) := fun hne => h2 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg h2, WP.spec_ok]
        exact ⟨σ1, by unfold NonDet.when; rw [if_neg h2b]; rfl, X1, hms1, hksb1, hcpu1, hfa1, hIdle1⟩
    rw [sm_hyp_ok, bind_ok, lift_ok, bind_ok] at hStep2 ⊢
    refine WP.spec_bind hStep2 ?_
    rintro s2 ⟨σ2, hsp2, X2, hms2, hksb2, hcpu2, hfa2, hIdle2⟩
    -- Step 3: TIMER
    have hStep3 : (do
        let i4 ← fl4_abi.consts.vcpu_state_mask.TIMER
        let i5 ← lift (mask &&& i4)
        if i5 != 0#u64 then do
          let s4 ← vcpu.copy_reg_range_from_frame st s2 vc frame fl4_abi.consts.vcpu_reg.CNTV_CTL fl4_abi.consts.vcpu_reg.CNTKCTL_EL1
          let i6 ← 64#u64 + 37#u64
          let i7 ← i6 * 8#u64
          let vppi_addr ← lift (wa frame i7)
          let i8 ← st.read s4 vppi_addr
          let m1 ← lift (i8 &&& 1#u64)
          let i9 ← lift (wa vc vcpu.VPPI_MASKED)
          st.write s4 i9 m1
        else ok s2) ⦃ s3 =>
        ∃ σ3, (NonDet.when (mask.bv &&& smTimer ≠ 0) do
            copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrCntvCtl vrCntkctl)
            let w ← loadWordOffs (specPtr frame) vppiWord
            let v ← getVcpu (specPtr vc)
            let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer (decide (w &&& 1 ≠ 0))
            setVcpu (specPtr vc) { v with vcpuVppiMasked := mk }) σ2 = ({((), σ3)}, False) ∧
          VcpuXferStateA (L := L) AR Z OS Ub m a s3 σ3 ∧
          σ3.machineState = σ.machineState ∧ L.ksb s3 = L.ksb s ∧ L.cpu s3 = L.cpu s ∧
          (∀ q, FootA (L := L) Z s3 q → Aligned q) ∧
          (∀ c ∈ Z.Cs, L.mem s3 (L.nodeAt s3 c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
      rw [sm_timer_ok, bind_ok, lift_ok, bind_ok]
      by_cases h3 : (mask &&& 4#u64 != 0#u64) = true
      · have h3b : mask.bv &&& smTimer ≠ 0 := fun e => by
          have : mask &&& 4#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h3
        rw [if_pos h3]
        have hctl : fl4_abi.consts.vcpu_reg.CNTV_CTL.val = vrCntvCtl := by
          unfold fl4_abi.consts.vcpu_reg.CNTV_CTL vrCntvCtl; rfl
        have hkctl : fl4_abi.consts.vcpu_reg.CNTKCTL_EL1.val = vrCntkctl := by
          unfold fl4_abi.consts.vcpu_reg.CNTKCTL_EL1 vrCntkctl; rfl
        refine WP.spec_bind (copy_reg_range_from_frame_refinesA X2 hU hCs (hcpu2 ▸ hcpu) hExt hSw hfa2 hsub hIdle2 hvc hWin
          (by rw [hctl, hkctl]; unfold vrCntvCtl vrCntkctl; decide) (by rw [hkctl]; unfold vrCntkctl; decide)
          (fun k _ hk => by rw [hkctl] at hk; unfold vrCntkctl vrVgicHcr at *; omega)) ?_
        rintro s4 ⟨σ4, hsp4, X4, hms4, hksb4, hcpu4, hfa4, hIdle4⟩
        rw [u64_add_ok (by decide), bind_ok, u64_mul_ok (by decide), bind_ok, lift_ok, bind_ok,
            L.read_eq, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok, L.write_eq, WP.spec_ok]
        have hvppi_off : wa vc vcpu.VPPI_MASKED = wa vc 16#u64 := by unfold vcpu.VPPI_MASKED; rfl
        have hm_vp : (⟨BitVec.ofNat 64 ((⟨BitVec.ofNat 64 (64#u64.val + 37#u64.val)⟩ : U64).val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vppiWord)⟩ := by unfold vppiWord; rfl
        rw [hvppi_off, hm_vp]
        set wvp : U64 := L.mem s4 (wa frame ⟨BitVec.ofNat 64 (8 * vppiWord)⟩)
        have hwvp_bv : wvp.bv = loadWordAt σ4.machineState.underlyingMemory (bufAddr (specPtr frame) vppiWord) := by
          have h := X4.fmem.agree _ (hWin.2 vppiWord (by unfold vppiWord; decide))
          rw [specPtr_wa_wordA (by have := hWin.1; unfold vppiWord; omega)] at h
          exact h
        obtain ⟨v4, hkv4, -, -⟩ := X4.vcpu.core.obj vc hvc
        set mk := Function.update v4.vcpuVppiMasked .vppiEventIRQ_VTimer (decide (wvp.bv &&& 1 ≠ 0))
        have hb_vc : VcPage Z.V (wa vc 16#u64) := vcpuHdr_in_vcPage hvc (by decide) (by decide)
        have hba : Aligned (wa vc 16#u64) := aligned_wa (by have := X4.vcpu.place.al vc hvc; unfold Aligned; omega) 16#u64 (by decide)
        have hnl : ∀ q ∈ Z.V, wa vc 16#u64 ≠ q ∧ wa vc 16#u64 ≠ wa q 24#u64 := fun q hq =>
          vcpuHdr16_ne_hdrA X4.vcpu.place hvc hq
        have hbit : wvp &&& 1#u64 = if decide (wvp.bv &&& 1 ≠ 0) then 1#u64 else 0#u64 := by
          by_cases hz : wvp.bv &&& 1 = 0
          · rw [decide_eq_false (not_not.2 hz), if_neg (by decide)]
            exact u64_eq_of_bv_eq hz
          · rw [decide_eq_true hz, if_pos rfl]
            apply u64_eq_of_bv_eq
            have hle1 : (wvp.bv &&& 1).toNat ≤ 1 := by
              have := @Nat.and_le_right wvp.bv.toNat 1; simpa using this
            have hne0 : (wvp.bv &&& 1).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq e)
            exact BitVec.eq_of_toNat_eq (by change (wvp.bv &&& 1).toNat = 1; omega)
        have hV3 := VcpuRelA.upd_vppiA X4.vcpu X4.j.1.ksFit hCs hIdle4 hvc hkv4 (decide (wvp.bv &&& 1 ≠ 0))
        rw [← hbit] at hV3
        have X3 := X4.vc_nonlink_wr (v' := { v4 with vcpuVppiMasked := mk }) hCs (hcpu4.trans hcpu2 ▸ hcpu) hExt hSw hfa4 hsub hU
          (writesIn_wrA s4 (wa vc 16#u64) (wvp &&& 1#u64) hba)
          (fun q hq => by subst hq; exact ⟨hb_vc, hnl⟩) hvc hkv4 rfl rfl hV3
        refine ⟨_, ?_, X3, hms4.trans hms2,
          (L.ksb_wr _ _ _).trans (hksb4.trans hksb2),
          (L.cpu_wr _ _ _).trans (hcpu4.trans hcpu2),
          fun q hq => hfa4 q ((FootA_wr_eqA Z s4 _ _ q).1 hq), fun c hc => ?_⟩
        · unfold NonDet.when; rw [if_pos h3b]
          rw [hctl, hkctl] at hsp4
          rw [nd_bind_oneSc hsp4, nd_bind_oneSc (loadWordOffs_eqA (specPtr frame) vppiWord σ4 (al3_of_frameWinA X4.fmem hWin vppiWord (by unfold vppiWord; decide))),
              ← hwvp_bv, nd_bind_oneSc (getVcpu_eqA hkv4), setVcpu_eqA hkv4]
        · have hne_idle : L.nodeAt s4 c layout.node.IDLE_THREAD ≠ wa vc 16#u64 := fun e =>
            not_footA_of_vcNonLinkA X4.vcpu.place X4.j.1.ksFit hCs (hcpu4.trans hcpu2 ▸ hcpu) hExt hSw hb_vc hnl
              (e ▸ FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
          have hal_idle : Aligned (L.nodeAt s4 c layout.node.IDLE_THREAD) :=
            hfa4 _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
          rw [nodeAt_wrA, mem_wr_neA hba hal_idle hne_idle.symm]; exact hIdle4 c hc
      · have h3b : ¬ (mask.bv &&& smTimer ≠ 0) := fun hne => h3 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg h3, WP.spec_ok]
        exact ⟨σ2, by unfold NonDet.when; rw [if_neg h3b]; rfl, X2, hms2, hksb2, hcpu2, hfa2, hIdle2⟩
    rw [sm_timer_ok, bind_ok, lift_ok, bind_ok] at hStep3 ⊢
    refine WP.spec_bind hStep3 ?_
    rintro s3 ⟨σ3, hsp3, X3, hms3, hksb3, hcpu3, hfa3, hIdle3⟩
    -- Step 4: VGIC / VGIC_LR / GPRS
    rw [sm_vgic_ok, bind_ok, lift_ok, bind_ok]
    by_cases h4 : (mask &&& 8#u64 != 0#u64) = true
    · have h4b : mask.bv &&& smVgic ≠ 0 := fun e => by
        have : mask &&& 8#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h4
      have hvg_or : mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 := by
        intro hz; apply h4b
        have : (mask.bv &&& (smVgic ||| smVgicLr)) &&& smVgic = 0 := by rw [hz]; simp
        simpa [BitVec.and_assoc, smVgic, smVgicLr] using this
      obtain ⟨hvg1, hvg1_u32, hvg2_len, hvg2_arr⟩ := hVgic hvg_or
      rw [if_pos h4, vcpu_num_lrs_eqA hP a, bind_ok]
      obtain ⟨g, hga, hgb⟩ := hP.gic a
      rw [hga, bind_ok]
      have hdec : (decide (g = 3#u64)) = fl4GicV3 := hgb
      rcases vgic with ⟨vgHcr, vgArr⟩
      have hvhcr : fl4_abi.consts.vcpu_reg.VGIC_HCR.val = vrVgicHcr := by
        unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl
      have hvmcr : fl4_abi.consts.vcpu_reg.VGIC_VMCR.val = vrVgicVmcr := by
        unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR vrVgicVmcr; rfl
      have hap00 : fl4_abi.consts.vcpu_reg.VGIC_AP0R0.val = vrVgicAp0r0 := by
        unfold fl4_abi.consts.vcpu_reg.VGIC_AP0R0 vrVgicAp0r0; rfl
      have hap03 : fl4_abi.consts.vcpu_reg.VGIC_AP0R3.val = vrVgicAp0r3 := by
        unfold fl4_abi.consts.vcpu_reg.VGIC_AP0R3 vrVgicAp0r3; rfl
      have hap10 : fl4_abi.consts.vcpu_reg.VGIC_AP1R0.val = vrVgicAp1r0 := by
        unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R0 vrVgicAp1r0; rfl
      have hap13 : fl4_abi.consts.vcpu_reg.VGIC_AP1R3.val = vrVgicAp1r3 := by
        unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R3 vrVgicAp1r3; rfl
      -- Write VGIC_HCR
      obtain ⟨v3, hkv3, -, -⟩ := X3.vcpu.core.obj vc hvc
      refine WP.spec_bind (vcpu_reg_wr_oneA X3 hU hCs (hcpu3 ▸ hcpu) hExt hSw hfa3 hsub hIdle3 hvc hkv3
        (by rw [hvhcr]; unfold vrVgicHcr; decide) vgHcr (fun _ => by rw [hvg1]; exact hvg1_u32)) ?_
      rintro s4 ⟨hset4, X4, hms4, hksb4, hcpu4, hfa4, hIdle4⟩
      set σ4 := updKSc σ3 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet fl4_abi.consts.vcpu_reg.VGIC_HCR.val vgHcr.bv v3)))
      -- Write VGIC_VMCR
      rw [u64_mul_ok (by rw [hvmcr]; unfold vrVgicVmcr; decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
      have hm_vmcr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VGIC_VMCR.val * 8#u64.val)⟩ : U64) =
          ⟨BitVec.ofNat 64 (8 * vrVgicVmcr)⟩ := by congr 1; rw [hvmcr]; unfold vrVgicVmcr; rfl
      rw [hm_vmcr]
      obtain ⟨v4, hkv4, -, -⟩ := X4.vcpu.core.obj vc hvc
      have hw_vmcr : (L.mem s4 (wa frame ⟨BitVec.ofNat 64 (8 * vrVgicVmcr)⟩)).bv =
          loadWordAt σ4.machineState.underlyingMemory (bufAddr (specPtr frame) vrVgicVmcr) := by
        have h := X4.fmem.agree _ (hWin.2 vrVgicVmcr (by unfold vrVgicVmcr; decide))
        rw [specPtr_wa_wordA (by have := hWin.1; unfold vrVgicVmcr; omega)] at h; exact h
      refine WP.spec_bind (vcpu_reg_wr_oneA X4 hU hCs (hcpu4.trans hcpu3 ▸ hcpu) hExt hSw hfa4 hsub hIdle4 hvc hkv4
        (by rw [hvmcr]; unfold vrVgicVmcr; decide) _ (by intro h; rw [hvmcr] at h; unfold vrVgicVmcr vrVgicHcr at h; omega)) ?_
      rintro s5 ⟨hset5, X5, hms5, hksb5, hcpu5, hfa5, hIdle5⟩
      -- Write AP0R0..3
      refine WP.spec_bind (copy_reg_range_from_frame_refinesA X5 hU hCs (hcpu5.trans (hcpu4.trans hcpu3) ▸ hcpu)
        hExt hSw hfa5 hsub hIdle5 hvc hWin (by rw [hap00, hap03]; unfold vrVgicAp0r0 vrVgicAp0r3; decide)
        (by rw [hap03]; unfold vrVgicAp0r3; decide)
        (fun k h1 _ => by rw [hap00] at h1; unfold vrVgicAp0r0 vrVgicHcr at *; omega)) ?_
      rintro s6 ⟨σ6, hsp6, X6, hms6, hksb6, hcpu6, hfa6, hIdle6⟩
      -- Write AP1R0..3 if GICv3
      have hAp1Step : (if g = 3#u64 then
            vcpu.copy_reg_range_from_frame st s6 vc frame fl4_abi.consts.vcpu_reg.VGIC_AP1R0 fl4_abi.consts.vcpu_reg.VGIC_AP1R3
          else ok s6) ⦃ s7 =>
          ∃ σ7, (NonDet.when fl4GicV3 <| copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrVgicAp1r0 vrVgicAp1r3)) σ6 = ({((), σ7)}, False) ∧
            VcpuXferStateA (L := L) AR Z OS Ub m a s7 σ7 ∧
            σ7.machineState = σ.machineState ∧ L.ksb s7 = L.ksb s ∧ L.cpu s7 = L.cpu s ∧
            (∀ q, FootA (L := L) Z s7 q → Aligned q) ∧
            (∀ c ∈ Z.Cs, L.mem s7 (L.nodeAt s7 c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
        by_cases hg3 : g = 3#u64
        · have hfl : fl4GicV3 = true := by rw [← hdec, decide_eq_true hg3]
          rw [if_pos hg3]
          refine WP.spec_mono (copy_reg_range_from_frame_refinesA X6 hU hCs
            (hcpu6.trans (hcpu5.trans (hcpu4.trans hcpu3)) ▸ hcpu) hExt hSw hfa6 hsub hIdle6 hvc hWin
            (by rw [hap10, hap13]; unfold vrVgicAp1r0 vrVgicAp1r3; decide) (by rw [hap13]; unfold vrVgicAp1r3; decide)
            (fun k h1 _ => by rw [hap10] at h1; unfold vrVgicAp1r0 vrVgicHcr at *; omega)) ?_
          rintro s7 ⟨σ7, hsp7, X7, hms7, hksb7, hcpu7, hfa7, hIdle7⟩
          refine ⟨σ7, ?_, X7,
            hms7.trans (hms6.trans (hms5.trans (hms4.trans hms3))),
            hksb7.trans (hksb6.trans (hksb5.trans (hksb4.trans hksb3))),
            hcpu7.trans (hcpu6.trans (hcpu5.trans (hcpu4.trans hcpu3))), hfa7, hIdle7⟩
          unfold NonDet.when; rw [if_pos (by simp [hfl])]; rw [hap10, hap13] at hsp7; exact hsp7
        · have hfl : fl4GicV3 = false := by rw [← hdec, decide_eq_false hg3]
          rw [if_neg hg3, WP.spec_ok]
          refine ⟨σ6, by unfold NonDet.when; rw [if_neg (by simp [hfl])]; rfl, X6,
            hms6.trans (hms5.trans (hms4.trans hms3)),
            hksb6.trans (hksb5.trans (hksb4.trans hksb3)),
            hcpu6.trans (hcpu5.trans (hcpu4.trans hcpu3)), hfa6, hIdle6⟩
      refine WP.spec_bind hAp1Step ?_
      rintro s7 ⟨σ7, hsp7, X7, hms7, hksb7, hcpu7, hfa7, hIdle7⟩
      -- Write LR0..lrs-1
      refine WP.spec_bind (write_lrs_loop_refinesA X7 hU hCs (hcpu7 ▸ hcpu) hExt hSw hfa7 hsub hIdle7 hvc
        hvg2_len hvg2_arr) ?_
      rintro s8 ⟨σ8, hsp8, X8, hms8, hksb8, hcpu8, hfa8, hIdle8⟩
      -- sync_vgic_status
      obtain ⟨v8, hkv8, -, -⟩ := X8.vcpu.core.obj vc hvc
      rw [hdec]
      refine WP.spec_bind (sync_vgic_status_refinesA X8.vcpu X8.j.1.ksFit hCs hIdle8 hvc hkv8) ?_
      rintro s9 ⟨hV9, hW9⟩
      have hsync_meta := syncVgicStatus_pres_metaA v8 fl4NumLrs fl4GicV3
      have X9 := X8.vc_nonlink_wr hCs (hcpu8.trans hcpu7 ▸ hcpu) hExt hSw hfa8 hsub hU hW9
        (fun b hb => by
          rcases hb with rfl | rfl | rfl
          · exact ⟨vcpuRegWA_in_vcPage hvc (by unfold vrVgicElrsr; decide), fun q hq => vcpuRegWA_ne_hdrA X8.vcpu.place hvc (by unfold vrVgicElrsr; decide) hq⟩
          · exact ⟨vcpuRegWA_in_vcPage hvc (by unfold vrVgicEisr; decide), fun q hq => vcpuRegWA_ne_hdrA X8.vcpu.place hvc (by unfold vrVgicEisr; decide) hq⟩
          · exact ⟨vcpuRegWA_in_vcPage hvc (by unfold vrVgicMisr; decide), fun q hq => vcpuRegWA_ne_hdrA X8.vcpu.place hvc (by unfold vrVgicMisr; decide) hq⟩)
        hvc hkv8 hsync_meta.1 hsync_meta.2.2.1 hV9
      have hfa9 : ∀ q, FootA (L := L) Z s9 q → Aligned q := fun q hq =>
        hfa8 q ((FootA_of_ksb_cpuA Z hW9.1 hW9.2.1 q).1 hq)
      have hIdle9 : ∀ c ∈ Z.Cs, L.mem s9 (L.nodeAt s9 c layout.node.IDLE_THREAD) ∈ Z.T := by
        intro c hc
        have hks9 : L.ksb s9 = L.ksb s8 := hW9.1
        have hnd9 : L.nodeAt s9 c layout.node.IDLE_THREAD = L.nodeAt s8 c layout.node.IDLE_THREAD :=
          nodeAt_of_ksb hks9 c layout.node.IDLE_THREAD
        have hal_idle : Aligned (L.nodeAt s8 c layout.node.IDLE_THREAD) :=
          hfa8 _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
        rw [hnd9, hW9.2.2 _ hal_idle (fun h => by
          rcases h with h | h | h
          · exact not_footA_of_vcNonLinkA X8.vcpu.place X8.j.1.ksFit hCs (hcpu8.trans hcpu7 ▸ hcpu) hExt hSw
              (h ▸ vcpuRegWA_in_vcPage hvc (by unfold vrVgicElrsr; decide))
              (fun q hq => h ▸ vcpuRegWA_ne_hdrA X8.vcpu.place hvc (by unfold vrVgicElrsr; decide) hq)
              (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
          · exact not_footA_of_vcNonLinkA X8.vcpu.place X8.j.1.ksFit hCs (hcpu8.trans hcpu7 ▸ hcpu) hExt hSw
              (h ▸ vcpuRegWA_in_vcPage hvc (by unfold vrVgicEisr; decide))
              (fun q hq => h ▸ vcpuRegWA_ne_hdrA X8.vcpu.place hvc (by unfold vrVgicEisr; decide) hq)
              (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
          · exact not_footA_of_vcNonLinkA X8.vcpu.place X8.j.1.ksFit hCs (hcpu8.trans hcpu7 ▸ hcpu) hExt hSw
              (h ▸ vcpuRegWA_in_vcPage hvc (by unfold vrVgicMisr; decide))
              (fun q hq => h ▸ vcpuRegWA_ne_hdrA X8.vcpu.place hvc (by unfold vrVgicMisr; decide) hq)
              (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl)))))]
        exact hIdle8 c hc
      -- Trailing GPRS
      refine WP.spec_mono (hGprs_step s9 _ X9
        (hW9.1.trans (hksb8.trans hksb7)) (hW9.2.1.trans (hcpu8.trans hcpu7)) hfa9 hIdle9) ?_
      rintro s' ⟨σ', hsp', X'⟩
      refine ⟨σ', ?_, X'⟩
      -- Reconcile concrete VGIC order (HCR, VMCR, AP0R, AP1R, LRs) with spec order (HCR, LRs, VMCR, AP0R, AP1R)!
      unfold fl4WriteStateFromFrame
      rw [nd_bind_oneSc hsp1, nd_bind_oneSc hsp2, nd_bind_oneSc hsp3]
      have hbind_assoc : ∀ {α β γ} (m : SMonad Unit α) (f : α → SMonad Unit β) (g : β → SMonad Unit γ),
          (m >>= f) >>= g = m >>= fun x => f x >>= g := fun m f g => funext fun s => nd_bind_assocSc m f g s
      have hlrs_b : ∀ p ∈ (List.range fl4NumLrs).zip vgicSpec.2, p.1 < 16 := fun p hp => by
        have := (List.of_mem_zip hp).1; rw [List.mem_range] at this; have := fl4NumLrs_le_16; omega
      have hregs_all : (do
          copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVgicVmcr]
          copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3)
          NonDet.when fl4GicV3 <| copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrVgicAp1r0 vrVgicAp1r3)) =
        copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame)
          ([vrVgicVmcr] ++ idxRange vrVgicAp0r0 vrVgicAp0r3 ++
            if fl4GicV3 then idxRange vrVgicAp1r0 vrVgicAp1r3 else []) := by
        have hmap_app : ∀ (xs ys : List Nat),
            copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (xs ++ ys) =
            (copyRegsFromFrame (specPtr vc) (specPtr frame) xs >>= fun _ =>
              copyRegsFromFrame (specPtr vc) (specPtr frame) ys) :=
          fun xs ys => funext fun s0 => mapMx_appendA _ xs ys s0
        rw [hmap_app, hmap_app, hbind_assoc]
        congr 1; funext _; congr 1; funext _
        cases fl4GicV3
        · unfold NonDet.when copyRegsFromFrame; simp [NonDet.mapMx]
        · unfold NonDet.when; simp
      have hstep_comb : (do
          copyRegsFromFrame (specPtr vc) (specPtr frame)
            ([vrVgicVmcr] ++ idxRange vrVgicAp0r0 vrVgicAp0r3 ++
              if fl4GicV3 then idxRange vrVgicAp1r0 vrVgicAp1r3 else [])
          NonDet.mapMx (fun (i, w) => fl4VcpuSet (specPtr vc) (vrVgicLr0 + i) w) ((List.range fl4NumLrs).zip vgicSpec.2)) σ4 =
        ({((), σ8)}, False) := by
        rw [← hregs_all, nd_bind_assocSc]
        rw [hvmcr] at hset5
        rw [nd_bind_oneSc (by
          unfold copyRegsFromFrame NonDet.mapMx
          change ((do let w ← loadWordOffs (specPtr frame) vrVgicVmcr; fl4VcpuSet (specPtr vc) vrVgicVmcr w) >>= fun _ => NonDet.pure ()) σ4 = _
          rw [nd_bind_oneSc (by rw [nd_bind_oneSc (loadWordOffs_eqA (specPtr frame) vrVgicVmcr σ4 (al3_of_frameWinA X4.fmem hWin vrVgicVmcr (by unfold vrVgicVmcr; decide))), ← hw_vmcr]; exact hset5)]; rfl)]
        rw [nd_bind_assocSc]
        rw [hvmcr, hap00, hap03] at hsp6
        rw [nd_bind_oneSc hsp6, nd_bind_oneSc hsp7]; exact hsp8
      have hrs_lt48 : ∀ r ∈ ([vrVgicVmcr] ++ idxRange vrVgicAp0r0 vrVgicAp0r3 ++
          if fl4GicV3 then idxRange vrVgicAp1r0 vrVgicAp1r3 else []), r < 48 := by
        intro r hr
        cases fl4GicV3 <;> simp [idxRange, vrVgicVmcr, vrVgicAp0r0, vrVgicAp0r3, vrVgicAp1r0, vrVgicAp1r3] at hr <;> omega
      have hcomm := copyRegsFromFrame_lrs_commA hkv4 hrs_lt48
        (fun r hr => al3_of_frameWinA X4.fmem hWin r (by have := hrs_lt48 r hr; omega)) hlrs_b
      rw [← hregs_all] at hcomm hstep_comb
      have hcomm_s4 : (NonDet.mapMx (fun (i, w) => fl4VcpuSet (specPtr vc) (vrVgicLr0 + i) w) ((List.range fl4NumLrs).zip vgicSpec.2) >>= fun _ => do
          copyRegsFromFrame (specPtr vc) (specPtr frame) [vrVgicVmcr]
          copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3)
          NonDet.when fl4GicV3 <| copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrVgicAp1r0 vrVgicAp1r3)) σ4 =
        ({((), σ8)}, False) := hcomm.symm.trans hstep_comb
      have hcomm_k : ∀ (k : Unit → SMonad Unit Unit),
          (NonDet.mapMx (fun (i, w) => fl4VcpuSet (specPtr vc) (vrVgicLr0 + i) w) ((List.range fl4NumLrs).zip vgicSpec.2) >>= fun _ =>
            copyRegsFromFrame (specPtr vc) (specPtr frame) [vrVgicVmcr] >>= fun _ =>
            copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3) >>= fun _ =>
            NonDet.when fl4GicV3 (copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrVgicAp1r0 vrVgicAp1r3)) >>= k) σ4 =
          k () σ8 := by
        intro k
        have hlhs : (NonDet.mapMx (fun (i, w) => fl4VcpuSet (specPtr vc) (vrVgicLr0 + i) w) ((List.range fl4NumLrs).zip vgicSpec.2) >>= fun _ =>
            copyRegsFromFrame (specPtr vc) (specPtr frame) [vrVgicVmcr] >>= fun _ =>
            copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3) >>= fun _ =>
            NonDet.when fl4GicV3 (copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrVgicAp1r0 vrVgicAp1r3)) >>= k) =
          ((NonDet.mapMx (fun (i, w) => fl4VcpuSet (specPtr vc) (vrVgicLr0 + i) w) ((List.range fl4NumLrs).zip vgicSpec.2) >>= fun _ => do
            copyRegsFromFrame (specPtr vc) (specPtr frame) [vrVgicVmcr]
            copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3)
            NonDet.when fl4GicV3 <| copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrVgicAp1r0 vrVgicAp1r3)) >>= k) := by
          simp only [hbind_assoc]
        rw [hlhs, nd_bind_oneSc hcomm_s4]
      have hset4' : fl4VcpuSet (specPtr vc) vrVgicHcr vgicSpec.1 σ3 = ({((), σ4)}, False) := by
        rw [← hvg1]; dsimp only; rw [← hvhcr]; exact hset4
      dsimp only
      rw [if_pos h4b, nd_bind_assocSc, nd_bind_oneSc hset4', hcomm_k,
          nd_bind_oneSc (getVcpu_eqA hkv8), nd_bind_oneSc (setVcpu_eqA hkv8)]
      exact hsp'
    · have h4b : ¬ (mask.bv &&& smVgic ≠ 0) := fun hne => h4 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
      rw [if_neg h4, sm_vgic_lr_ok, bind_ok, lift_ok, bind_ok]
      by_cases h5 : (mask &&& 32#u64 != 0#u64) = true
      · have h5b : mask.bv &&& smVgicLr ≠ 0 := fun e => by
          have : mask &&& 32#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h5
        have hvg_or : mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 := by
          intro hz; apply h5b
          have : (mask.bv &&& (smVgic ||| smVgicLr)) &&& smVgicLr = 0 := by rw [hz]; simp
          simpa [BitVec.and_assoc, smVgic, smVgicLr] using this
        obtain ⟨hvg1, hvg1_u32, hvg2_len, hvg2_arr⟩ := hVgic hvg_or
        rw [if_pos h5, vcpu_num_lrs_eqA hP a, bind_ok]
        obtain ⟨g, hga, hgb⟩ := hP.gic a
        rw [hga, bind_ok]
        have hdec : (decide (g = 3#u64)) = fl4GicV3 := hgb
        rcases vgic with ⟨vgHcr, vgArr⟩
        have hvhcr : fl4_abi.consts.vcpu_reg.VGIC_HCR.val = vrVgicHcr := by
          unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl
        obtain ⟨v3, hkv3, -, -⟩ := X3.vcpu.core.obj vc hvc
        refine WP.spec_bind (vcpu_reg_wr_oneA X3 hU hCs (hcpu3 ▸ hcpu) hExt hSw hfa3 hsub hIdle3 hvc hkv3
          (by rw [hvhcr]; unfold vrVgicHcr; decide) vgHcr (fun _ => by rw [hvg1]; exact hvg1_u32)) ?_
        rintro s4 ⟨hset4, X4, hms4, hksb4, hcpu4, hfa4, hIdle4⟩
        -- `loop2` is definitionally identical to `loop0`!
        have hloop2 : vcpu.write_state_from_frame_loop2 st s4 vc vgArr ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 =
            vcpu.write_state_from_frame_loop0 st s4 vc vgArr ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 := by
          unfold vcpu.write_state_from_frame_loop2 vcpu.write_state_from_frame_loop0; congr 1
        rw [hloop2]
        refine WP.spec_bind (write_lrs_loop_refinesA X4 hU hCs (hcpu4.trans hcpu3 ▸ hcpu) hExt hSw hfa4 hsub hIdle4 hvc
          hvg2_len hvg2_arr) ?_
        rintro s5 ⟨σ5, hsp5, X5, hms5, hksb5, hcpu5, hfa5, hIdle5⟩
        obtain ⟨v5, hkv5, -, -⟩ := X5.vcpu.core.obj vc hvc
        rw [hdec]
        refine WP.spec_bind (sync_vgic_status_refinesA X5.vcpu X5.j.1.ksFit hCs hIdle5 hvc hkv5) ?_
        rintro s6 ⟨hV6, hW6⟩
        have hsync_meta := syncVgicStatus_pres_metaA v5 fl4NumLrs fl4GicV3
        have X6 := X5.vc_nonlink_wr hCs (hcpu5.trans (hcpu4.trans hcpu3) ▸ hcpu) hExt hSw hfa5 hsub hU hW6
          (fun b hb => by
            rcases hb with rfl | rfl | rfl
            · exact ⟨vcpuRegWA_in_vcPage hvc (by unfold vrVgicElrsr; decide), fun q hq => vcpuRegWA_ne_hdrA X5.vcpu.place hvc (by unfold vrVgicElrsr; decide) hq⟩
            · exact ⟨vcpuRegWA_in_vcPage hvc (by unfold vrVgicEisr; decide), fun q hq => vcpuRegWA_ne_hdrA X5.vcpu.place hvc (by unfold vrVgicEisr; decide) hq⟩
            · exact ⟨vcpuRegWA_in_vcPage hvc (by unfold vrVgicMisr; decide), fun q hq => vcpuRegWA_ne_hdrA X5.vcpu.place hvc (by unfold vrVgicMisr; decide) hq⟩)
          hvc hkv5 hsync_meta.1 hsync_meta.2.2.1 hV6
        have hfa6 : ∀ q, FootA (L := L) Z s6 q → Aligned q := fun q hq =>
          hfa5 q ((FootA_of_ksb_cpuA Z hW6.1 hW6.2.1 q).1 hq)
        have hIdle6 : ∀ c ∈ Z.Cs, L.mem s6 (L.nodeAt s6 c layout.node.IDLE_THREAD) ∈ Z.T := by
          intro c hc
          have hks6 : L.ksb s6 = L.ksb s5 := hW6.1
          have hnd6 : L.nodeAt s6 c layout.node.IDLE_THREAD = L.nodeAt s5 c layout.node.IDLE_THREAD :=
            nodeAt_of_ksb hks6 c layout.node.IDLE_THREAD
          have hal_idle : Aligned (L.nodeAt s5 c layout.node.IDLE_THREAD) :=
            hfa5 _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
          rw [hnd6, hW6.2.2 _ hal_idle (fun h => by
            rcases h with h | h | h
            · exact not_footA_of_vcNonLinkA X5.vcpu.place X5.j.1.ksFit hCs (hcpu5.trans (hcpu4.trans hcpu3) ▸ hcpu) hExt hSw
                (h ▸ vcpuRegWA_in_vcPage hvc (by unfold vrVgicElrsr; decide))
                (fun q hq => h ▸ vcpuRegWA_ne_hdrA X5.vcpu.place hvc (by unfold vrVgicElrsr; decide) hq)
                (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
            · exact not_footA_of_vcNonLinkA X5.vcpu.place X5.j.1.ksFit hCs (hcpu5.trans (hcpu4.trans hcpu3) ▸ hcpu) hExt hSw
                (h ▸ vcpuRegWA_in_vcPage hvc (by unfold vrVgicEisr; decide))
                (fun q hq => h ▸ vcpuRegWA_ne_hdrA X5.vcpu.place hvc (by unfold vrVgicEisr; decide) hq)
                (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
            · exact not_footA_of_vcNonLinkA X5.vcpu.place X5.j.1.ksFit hCs (hcpu5.trans (hcpu4.trans hcpu3) ▸ hcpu) hExt hSw
                (h ▸ vcpuRegWA_in_vcPage hvc (by unfold vrVgicMisr; decide))
                (fun q hq => h ▸ vcpuRegWA_ne_hdrA X5.vcpu.place hvc (by unfold vrVgicMisr; decide) hq)
                (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl)))))]
          exact hIdle5 c hc
        -- `loop3` is definitionally identical to `loop1`!
        have hloop3 : ∀ (s0 : S) (gb tp idx : U64),
            vcpu.write_state_from_frame_loop3 st s0 gb tp idx =
            vcpu.write_state_from_frame_loop1 st s0 gb tp idx := fun s0 gb tp idx => by
          unfold vcpu.write_state_from_frame_loop3 vcpu.write_state_from_frame_loop1; congr 1
        simp only [hloop3]
        refine WP.spec_mono (hGprs_step s6 _ X6
          (hW6.1.trans (hksb5.trans (hksb4.trans hksb3)))
          (hW6.2.1.trans (hcpu5.trans (hcpu4.trans hcpu3))) hfa6 hIdle6) ?_
        rintro s' ⟨σ', hsp', X'⟩
        refine ⟨σ', ?_, X'⟩
        unfold fl4WriteStateFromFrame
        rw [nd_bind_oneSc hsp1, nd_bind_oneSc hsp2, nd_bind_oneSc hsp3, if_neg h4b]
        rw [hvhcr] at hset4
        have hfn_lr : (fun (i, w) => fl4VcpuSet (Z := Unit) (specPtr vc) (vrVgicLr0 + i) w) =
            (fun p : Nat × Word => fl4VcpuSet (Z := Unit) (specPtr vc) (vrVgicLr0 + p.1) p.2) := by
          funext ⟨i, w⟩; rfl
        rw [hfn_lr, hvhcr] at hsp5
        rw [nd_bind_oneSc (by
          unfold NonDet.when; rw [if_pos h5b, ← hvg1]; dsimp only
          rw [nd_bind_assocSc, nd_bind_oneSc hset4, nd_bind_oneSc hsp5,
              nd_bind_oneSc (getVcpu_eqA hkv5), setVcpu_eqA hkv5])]
        exact hsp'
      · have h5b : ¬ (mask.bv &&& smVgicLr ≠ 0) := fun hne => h5 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg h5]
        -- `loop4` is definitionally identical to `loop1`!
        have hloop4 : ∀ (s0 : S) (gb tp idx : U64),
            vcpu.write_state_from_frame_loop4 st s0 gb tp idx =
            vcpu.write_state_from_frame_loop1 st s0 gb tp idx := fun s0 gb tp idx => by
          unfold vcpu.write_state_from_frame_loop4 vcpu.write_state_from_frame_loop1; congr 1
        simp only [hloop4]
        refine WP.spec_mono (hGprs_step s3 σ3 X3 hksb3 hcpu3 hfa3 hIdle3) ?_
        rintro s' ⟨σ', hsp', X'⟩
        refine ⟨σ', ?_, X'⟩
        unfold fl4WriteStateFromFrame
        rw [nd_bind_oneSc hsp1, nd_bind_oneSc hsp2, nd_bind_oneSc hsp3, if_neg h4b]
        rw [nd_bind_oneSc (by unfold NonDet.when; rw [if_neg h5b]; rfl)]
        exact hsp'

end write_state


end
end Fl4ProofsA64.P3.Vcpu
