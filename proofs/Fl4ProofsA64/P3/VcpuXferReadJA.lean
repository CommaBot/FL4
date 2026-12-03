/-
P3 (aarch64, A64-P3 S4 W3): **VCPU read-state-to-frame refinement** (`vcpu.copy_reg_range_to_frame`,
`vcpu.read_state_to_frame`).
-/
import Fl4ProofsA64.P3.VcpuXferBaseA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Section 2: `vcpu.copy_reg_range_to_frame` and `vcpu.read_state_to_frame` -/

section read_state
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

theorem inUserFrame_of_kheap {p : ObjRef} {σ σ' : State Unit}
    (hkh : σ'.kheap = σ.kheap) (h : inUserFrame p σ) : inUserFrame p σ' := by
  simpa [inUserFrame, hkh] using h

theorem u64_ofNat_val (r : U64) : (⟨BitVec.ofNat 64 r.val⟩ : U64) = r :=
  UScalar.eq_of_val_eq (by
    change (BitVec.ofNat 64 r.val).toNat = r.val
    rw [BitVec.toNat_ofNat]
    have := r.hBounds; simp only [UScalar.size, UScalarTy.numBits] at this
    exact Nat.mod_eq_of_lt this)

theorem vcpu_reg_get_u64_eqA (s : S) (vc r : U64) (hr : r.val < 64) :
    vcpu.reg_get st s vc r = ok (L.mem s (vcpuRegWA vc r.val)) := by
  have h := vcpu_reg_get_eqA (L := L) s vc hr
  rwa [u64_ofNat_val] at h

/-- Spec reduction of `copyRegsToFrame` over a list of register indices. -/
private theorem copyRegsToFrame_consA (vc frame : ObjRef) (r : Nat) (rs : List Nat)
    {σ : State Unit} {v : Vcpu} (hk : σ.kheap vc = some (.archObj (.vcpu v)))
    (hal : bufAddr frame r &&& mask 3 = 0) (huf : inUserFrame (bufAddr frame r) σ) :
    copyRegsToFrame vc frame (r :: rs) σ =
      copyRegsToFrame vc frame rs
        (setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr frame r) (fl4VcpuRegGet v r))) := by
  unfold copyRegsToFrame
  change ((do let w ← fl4VcpuGet vc r; storeWordOffs frame r w) >>= fun _ => NonDet.mapMx _ rs) σ = _
  rw [nd_bind_oneSc (by
    rw [nd_bind_oneSc (fl4VcpuGet_eqA r hk), storeWordOffs_eqA frame r (fl4VcpuRegGet v r) σ hal huf])]

/-- **`vcpu.copy_reg_range_to_frame` refines `copyRegsToFrame`**: for `start ≤ end_incl < 64`,
copies registers `start..end_incl` into `frame` and preserves `VcpuXferStateA`. -/
theorem copy_reg_range_to_frame_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc frame start end_incl : U64} (hvc : vc ∈ Z.V) (hWin : FrameWinA Ub frame)
    (huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ)
    (hle : start.val ≤ end_incl.val) (hend : end_incl.val < 64) :
    vcpu.copy_reg_range_to_frame st s vc frame start end_incl ⦃ s' =>
      ∃ σ', copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange start.val end_incl.val) σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
        σ'.kheap = σ.kheap ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
        (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
        (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
  unfold vcpu.copy_reg_range_to_frame vcpu.copy_reg_range_to_frame_loop
  let Inv : (S × U64) → Prop := fun (s1, r) =>
    start.val ≤ r.val ∧ r.val ≤ end_incl.val + 1 ∧
    ∃ σ1, copyRegsToFrame (specPtr vc) (specPtr frame) (List.range' start.val (r.val - start.val)) σ = ({((), σ1)}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 ∧
      σ1.kheap = σ.kheap ∧ L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
      (∀ q, FootA (L := L) Z s1 q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) ∈ Z.T)
  let Post : S → Prop := fun s' =>
    ∃ σ', copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange start.val end_incl.val) σ = ({((), σ')}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
      σ'.kheap = σ.kheap ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
      (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T)
  apply loop.spec_decr_nat (measure := fun p => end_incl.val + 1 - p.2.val) (inv := Inv) (post := Post)
  swap
  · exact ⟨le_rfl, by omega, σ, by simp [copyRegsToFrame, NonDet.mapMx]; rfl, X, rfl, rfl, rfl, hfa, hIdleT⟩
  rintro ⟨s1, r⟩ ⟨hsr, hre, σ1, hspec1, X1, hkh1, hksb1, hcpu1, hfa1, hIdle1⟩
  dsimp only
  unfold vcpu.copy_reg_range_to_frame_loop.body
  by_cases hle_r : r ≤ end_incl
  · have hle_rv : r.val ≤ end_incl.val := hle_r
    have hr_lt : r.val < 64 := by omega
    rw [if_pos hle_r, u64_mul_ok (by change r.val * 8 < 2 ^ 64; omega), bind_ok, lift_ok, bind_ok,
        vcpu_reg_get_u64_eqA s1 vc r hr_lt, bind_ok, L.write_eq, bind_ok,
        u64_add_ok (by change r.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
    obtain ⟨v, hkv, -, -⟩ := X1.vcpu.core.obj vc hvc
    have hreg_bv : (L.mem s1 (vcpuRegWA vc r.val)).bv = fl4VcpuRegGet v r.val :=
      X1.vcpu.regs vc hvc v hkv r.val hr_lt
    have hmul_eq : (⟨BitVec.ofNat 64 (r.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * r.val)⟩ := by
      congr 1; congr 1; change r.val * 8 = 8 * r.val; omega
    set b : U64 := wa frame ⟨BitVec.ofNat 64 (8 * r.val)⟩
    have hb : b ∈ Ub := hWin.2 r.val (by omega)
    have hsp_b : specPtr b = bufAddr (specPtr frame) r.val := specPtr_wa_wordA (by have := hWin.1; omega)
    have X2 := X1.ub_wr hU hCs (hcpu1 ▸ hcpu) hfa1 hsub hIdle1 hb (L.mem s1 (vcpuRegWA vc r.val))
    rw [hmul_eq]
    have hstep_spec : copyRegsToFrame (specPtr vc) (specPtr frame)
        (List.range' start.val (r.val + 1 - start.val)) σ =
        ({((), setUm σ1 (storeMem σ1.machineState.underlyingMemory (specPtr b) (L.mem s1 (vcpuRegWA vc r.val)).bv))}, False) := by
      have hrg : List.range' start.val (r.val + 1 - start.val) =
          List.range' start.val (r.val - start.val) ++ [r.val] := by
        have : r.val + 1 - start.val = (r.val - start.val) + 1 := by omega
        rw [this, List.range'_concat]; congr 1; congr 1; simp only [Nat.one_mul]; omega
      rw [hrg]; unfold copyRegsToFrame at hspec1 ⊢
      rw [mapMx_appendA, nd_bind_oneSc hspec1]
      unfold NonDet.mapMx
      change ((do let w ← fl4VcpuGet (specPtr vc) r.val; storeWordOffs (specPtr frame) r.val w) >>= fun _ => NonDet.pure ()) σ1 = _
      rw [nd_bind_oneSc (by
        rw [nd_bind_oneSc (fl4VcpuGet_eqA r.val hkv),
            storeWordOffs_eqA (specPtr frame) r.val (fl4VcpuRegGet v r.val) σ1
              (al3_of_frameWinA X1.fmem hWin r.val (by omega))
              (inUserFrame_of_kheap hkh1 (huf r.val (by omega)))])]
      rw [hsp_b, hreg_bv]; rfl
    have hr1_val : (⟨BitVec.ofNat 64 (r.val + 1#u64.val)⟩ : U64).val = r.val + 1 := by
      change (BitVec.ofNat 64 (r.val + 1)).toNat = r.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hba : Aligned b := X1.fmem.aligned b hb
    have hfa2 : ∀ q, FootA (L := L) Z (L.wr s1 b (L.mem s1 (vcpuRegWA vc r.val))) q → Aligned q := by
      intro q hq; exact hfa1 q (by simpa [FootA_wr_eqA] using hq)
    have hIdle2 : ∀ c ∈ Z.Cs,
        L.mem (L.wr s1 b (L.mem s1 (vcpuRegWA vc r.val)))
          (L.nodeAt (L.wr s1 b (L.mem s1 (vcpuRegWA vc r.val))) c layout.node.IDLE_THREAD) ∈ Z.T := by
      intro c hc
      have hne_idle : L.nodeAt s1 c layout.node.IDLE_THREAD ≠ b := by
        intro e
        have hnf := not_footA_of_ubA X1.vcpu.place X1.fmem hU X1.j.1.ksFit hCs (hcpu1 ▸ hcpu) hb
        exact hnf (e ▸ FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      have hal_idle : Aligned (L.nodeAt s1 c layout.node.IDLE_THREAD) :=
        hfa1 _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      rw [nodeAt_wrA, mem_wr_neA hba hal_idle hne_idle.symm]; exact hIdle1 c hc
    refine ⟨⟨by rw [hr1_val]; omega, by rw [hr1_val]; omega, _, by rw [hr1_val]; exact hstep_spec, X2, hkh1,
      by rw [L.ksb_wr]; exact hksb1, by rw [L.cpu_wr]; exact hcpu1, hfa2, hIdle2⟩, by dsimp only; rw [hr1_val]; omega⟩
  · rw [if_neg hle_r, WP.spec_ok]
    have hreq : r.val = end_incl.val + 1 := by
      have : ¬ r.val ≤ end_incl.val := hle_r; omega
    dsimp only [Post]
    refine ⟨σ1, ?_, X1, hkh1, hksb1, hcpu1, hfa1, hIdle1⟩
    unfold idxRange; rwa [← hreq]

/-- Helper: `vcpu.read_state_to_frame_loop0` (`VGIC_AP1R0..3`) refines the spec AP1R loop. -/
private theorem read_ap1r_loop_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc frame : U64} (hvc : vc ∈ Z.V) (hWin : FrameWinA Ub frame)
    (huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ) :
    vcpu.read_state_to_frame_loop0 st s vc frame fl4GicV3 fl4_abi.consts.vcpu_reg.VGIC_AP1R0 ⦃ s' =>
      ∃ σ', NonDet.mapMx (fun r => do
          let w ← if fl4GicV3 then fl4VcpuGet (specPtr vc) r else pure 0
          storeWordOffs (specPtr frame) r w) (idxRange vrVgicAp1r0 vrVgicAp1r3) σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
        σ'.kheap = σ.kheap ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
        (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
        (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
  have h44 : fl4_abi.consts.vcpu_reg.VGIC_AP1R0.val = vrVgicAp1r0 := by
    unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R0 vrVgicAp1r0; rfl
  have h47 : fl4_abi.consts.vcpu_reg.VGIC_AP1R3.val = vrVgicAp1r3 := by
    unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R3 vrVgicAp1r3; rfl
  unfold vcpu.read_state_to_frame_loop0
  let stepSpec : Nat → SMonad Unit Unit := fun r => do
    let w ← if fl4GicV3 then fl4VcpuGet (specPtr vc) r else pure 0
    storeWordOffs (specPtr frame) r w
  let Inv : (S × U64) → Prop := fun (s1, r) =>
    vrVgicAp1r0 ≤ r.val ∧ r.val ≤ vrVgicAp1r3 + 1 ∧
    ∃ σ1, NonDet.mapMx stepSpec (List.range' vrVgicAp1r0 (r.val - vrVgicAp1r0)) σ = ({((), σ1)}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 ∧
      σ1.kheap = σ.kheap ∧ L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
      (∀ q, FootA (L := L) Z s1 q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) ∈ Z.T)
  let Post : S → Prop := fun s' =>
    ∃ σ', NonDet.mapMx stepSpec (idxRange vrVgicAp1r0 vrVgicAp1r3) σ = ({((), σ')}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
      σ'.kheap = σ.kheap ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
      (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T)
  apply loop.spec_decr_nat (measure := fun p => vrVgicAp1r3 + 1 - p.2.val) (inv := Inv) (post := Post)
  swap
  · exact ⟨by omega, by unfold vrVgicAp1r0 vrVgicAp1r3 at *; omega, σ,
     by rw [h44]; simp [NonDet.mapMx]; rfl, X, rfl, rfl, rfl, hfa, hIdleT⟩
  rintro ⟨s1, r⟩ ⟨hsr, hre, σ1, hspec1, X1, hkh1, hksb1, hcpu1, hfa1, hIdle1⟩
  dsimp only
  unfold vcpu.read_state_to_frame_loop0.body
  by_cases hle_r : r ≤ fl4_abi.consts.vcpu_reg.VGIC_AP1R3
  · have hle_rv : r.val ≤ vrVgicAp1r3 := by
      have : r.val ≤ fl4_abi.consts.vcpu_reg.VGIC_AP1R3.val := hle_r; omega
    have hr_lt : r.val < 64 := by unfold vrVgicAp1r3 at *; omega
    obtain ⟨v, hkv, -, -⟩ := X1.vcpu.core.obj vc hvc
    have hval_ok : (if fl4GicV3 then vcpu.reg_get st s1 vc r else ok 0#u64) =
        ok (if fl4GicV3 then L.mem s1 (vcpuRegWA vc r.val) else 0#u64) := by
      cases fl4GicV3
      · rfl
      · exact vcpu_reg_get_u64_eqA s1 vc r hr_lt
    rw [if_pos hle_r, hval_ok, bind_ok, u64_mul_ok (by change r.val * 8 < 2 ^ 64; omega), bind_ok, lift_ok, bind_ok,
        L.write_eq, bind_ok, u64_add_ok (by change r.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
    set w : U64 := if fl4GicV3 then L.mem s1 (vcpuRegWA vc r.val) else 0#u64
    have hw_bv : w.bv = if fl4GicV3 then fl4VcpuRegGet v r.val else 0 := by
      dsimp only [w]; cases fl4GicV3
      · rfl
      · exact X1.vcpu.regs vc hvc v hkv r.val hr_lt
    have hmul_eq : (⟨BitVec.ofNat 64 (r.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * r.val)⟩ := by
      congr 1; congr 1; change r.val * 8 = 8 * r.val; omega
    set b : U64 := wa frame ⟨BitVec.ofNat 64 (8 * r.val)⟩
    have hb : b ∈ Ub := hWin.2 r.val (by omega)
    have hsp_b : specPtr b = bufAddr (specPtr frame) r.val := specPtr_wa_wordA (by have := hWin.1; omega)
    have X2 := X1.ub_wr hU hCs (hcpu1 ▸ hcpu) hfa1 hsub hIdle1 hb w
    rw [hmul_eq]
    have hstep_spec : NonDet.mapMx stepSpec (List.range' vrVgicAp1r0 (r.val + 1 - vrVgicAp1r0)) σ =
        ({((), setUm σ1 (storeMem σ1.machineState.underlyingMemory (specPtr b) w.bv))}, False) := by
      have hrg : List.range' vrVgicAp1r0 (r.val + 1 - vrVgicAp1r0) =
          List.range' vrVgicAp1r0 (r.val - vrVgicAp1r0) ++ [r.val] := by
        have : r.val + 1 - vrVgicAp1r0 = (r.val - vrVgicAp1r0) + 1 := by omega
        rw [this, List.range'_concat]; congr 1; congr 1; simp only [Nat.one_mul]; unfold vrVgicAp1r0 at *; omega
      rw [hrg, mapMx_appendA, nd_bind_oneSc hspec1]
      unfold NonDet.mapMx
      change (stepSpec r.val >>= fun _ => NonDet.pure ()) σ1 = _
      have h1 : stepSpec r.val σ1 =
          ({((), setUm σ1 (storeMem σ1.machineState.underlyingMemory (specPtr b) w.bv))}, False) := by
        dsimp only [stepSpec]
        cases hgv : fl4GicV3
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (NonDet.pure 0 >>= _) σ1 = _
          rw [nd_bind_oneSc (m := NonDet.pure 0) rfl,
              storeWordOffs_eqA _ _ _ _ (al3_of_frameWinA X1.fmem hWin r.val (by omega)) (inUserFrame_of_kheap hkh1 (huf r.val (by omega))),
              hsp_b, hw_bv]; simp [hgv]
        · simp only [↓reduceIte]
          rw [nd_bind_oneSc (fl4VcpuGet_eqA r.val hkv),
              storeWordOffs_eqA _ _ _ _ (al3_of_frameWinA X1.fmem hWin r.val (by omega)) (inUserFrame_of_kheap hkh1 (huf r.val (by omega))),
              hsp_b, hw_bv]; simp [hgv]
      rw [nd_bind_oneSc h1]; rfl
    have hr1_val : (⟨BitVec.ofNat 64 (r.val + 1#u64.val)⟩ : U64).val = r.val + 1 := by
      change (BitVec.ofNat 64 (r.val + 1)).toNat = r.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hba : Aligned b := X1.fmem.aligned b hb
    have hfa2 : ∀ q, FootA (L := L) Z (L.wr s1 b w) q → Aligned q := fun q hq =>
      hfa1 q (by simpa [FootA_wr_eqA] using hq)
    have hIdle2 : ∀ c ∈ Z.Cs,
        L.mem (L.wr s1 b w) (L.nodeAt (L.wr s1 b w) c layout.node.IDLE_THREAD) ∈ Z.T := by
      intro c hc
      have hne_idle : L.nodeAt s1 c layout.node.IDLE_THREAD ≠ b := fun e =>
        not_footA_of_ubA X1.vcpu.place X1.fmem hU X1.j.1.ksFit hCs (hcpu1 ▸ hcpu) hb
          (e ▸ FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      have hal_idle : Aligned (L.nodeAt s1 c layout.node.IDLE_THREAD) :=
        hfa1 _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      rw [nodeAt_wrA, mem_wr_neA hba hal_idle hne_idle.symm]; exact hIdle1 c hc
    refine ⟨⟨by rw [hr1_val]; omega, by rw [hr1_val]; omega, _, by rw [hr1_val]; exact hstep_spec, X2, hkh1,
      by rw [L.ksb_wr]; exact hksb1, by rw [L.cpu_wr]; exact hcpu1, hfa2, hIdle2⟩, by dsimp only; rw [hr1_val]; omega⟩
  · rw [if_neg hle_r, WP.spec_ok]
    have hreq : r.val = vrVgicAp1r3 + 1 := by
      have : ¬ r.val ≤ fl4_abi.consts.vcpu_reg.VGIC_AP1R3.val := hle_r; omega
    dsimp only [Post]
    refine ⟨σ1, ?_, X1, hkh1, hksb1, hcpu1, hfa1, hIdle1⟩
    unfold idxRange; rwa [← hreq]

/-- Helper: `vcpu.read_state_to_frame_loop1` (and identically `loop3`) refines the 16-LR read loop. -/
private theorem read_lrs_loop_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc frame : U64} (hvc : vc ∈ Z.V) (hWin : FrameWinA Ub frame)
    (huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ) :
    vcpu.read_state_to_frame_loop1 st s vc frame ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 ⦃ s' =>
      ∃ σ', NonDet.mapMx (fun i => do
          let w ← if i < fl4NumLrs then fl4VcpuGet (specPtr vc) (vrVgicLr0 + i) else pure 0
          storeWordOffs (specPtr frame) (vrVgicLr0 + i) w) (List.range 16) σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
        σ'.kheap = σ.kheap ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
        (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
        (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
  have hlrs16 : fl4NumLrs ≤ 16 := fl4NumLrs_le_16
  have hlrs_val : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val = fl4NumLrs := by
    change (BitVec.ofNat 64 fl4NumLrs).toNat = fl4NumLrs
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold vcpu.read_state_to_frame_loop1
  let stepSpec : Nat → SMonad Unit Unit := fun i => do
    let w ← if i < fl4NumLrs then fl4VcpuGet (specPtr vc) (vrVgicLr0 + i) else pure 0
    storeWordOffs (specPtr frame) (vrVgicLr0 + i) w
  let Inv : (S × U64) → Prop := fun (s1, i) =>
    i.val ≤ 16 ∧
    ∃ σ1, NonDet.mapMx stepSpec (List.range i.val) σ = ({((), σ1)}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 ∧
      σ1.kheap = σ.kheap ∧ L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
      (∀ q, FootA (L := L) Z s1 q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) ∈ Z.T)
  let Post : S → Prop := fun s' =>
    ∃ σ', NonDet.mapMx stepSpec (List.range 16) σ = ({((), σ')}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
      σ'.kheap = σ.kheap ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
      (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T)
  apply loop.spec_decr_nat (measure := fun p => 16 - p.2.val) (inv := Inv) (post := Post)
  swap
  · exact ⟨by decide, σ, by simp [NonDet.mapMx]; rfl, X, rfl, rfl, rfl, hfa, hIdleT⟩
  rintro ⟨s1, i⟩ ⟨hle16, σ1, hspec1, X1, hkh1, hksb1, hcpu1, hfa1, hIdle1⟩
  dsimp only
  unfold vcpu.read_state_to_frame_loop1.body
  by_cases hi16 : i < 16#u64
  · have hilt : i.val < 16 := hi16
    have hr_val : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val = vrVgicLr0 + i.val := by
      rw [wa_valP]
      have h48 : fl4_abi.consts.vcpu_reg.VGIC_LR0.val = 48 := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
      rw [h48]; unfold vrVgicLr0; exact Nat.mod_eq_of_lt (by omega)
    have hr_lt64 : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val < 64 := by rw [hr_val]; unfold vrVgicLr0; omega
    obtain ⟨v, hkv, -, -⟩ := X1.vcpu.core.obj vc hvc
    have hval_ok : (if i < ⟨BitVec.ofNat 64 fl4NumLrs⟩ then
          vcpu.reg_get st s1 vc (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i) else ok 0#u64) =
        ok (if i.val < fl4NumLrs then L.mem s1 (vcpuRegWA vc (vrVgicLr0 + i.val)) else 0#u64) := by
      by_cases hlt : i.val < fl4NumLrs
      · rw [if_pos (by change i.val < (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val; omega), if_pos hlt]
        rw [vcpu_reg_get_u64_eqA s1 vc _ hr_lt64, hr_val]
      · rw [if_neg (by change ¬ i.val < (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val; omega), if_neg hlt]
    rw [if_pos hi16, lift_ok, bind_ok, hval_ok, bind_ok,
        u64_mul_ok (by rw [hr_val]; change (vrVgicLr0 + i.val) * 8 < 2 ^ 64; unfold vrVgicLr0; omega), bind_ok, lift_ok, bind_ok, L.write_eq, bind_ok,
        u64_add_ok (by change i.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
    set w : U64 := if i.val < fl4NumLrs then L.mem s1 (vcpuRegWA vc (vrVgicLr0 + i.val)) else 0#u64
    have hw_bv : w.bv = if i.val < fl4NumLrs then fl4VcpuRegGet v (vrVgicLr0 + i.val) else 0 := by
      dsimp only [w]
      by_cases hlt : i.val < fl4NumLrs
      · rw [if_pos hlt, if_pos hlt]; exact X1.vcpu.regs vc hvc v hkv (vrVgicLr0 + i.val) (by unfold vrVgicLr0; omega)
      · rw [if_neg hlt, if_neg hlt]; rfl
    have hmul_eq : (⟨BitVec.ofNat 64 ((wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val * 8#u64.val)⟩ : U64) =
        ⟨BitVec.ofNat 64 (8 * (vrVgicLr0 + i.val))⟩ := by
      congr 1; rw [hr_val]; congr 1; change (vrVgicLr0 + i.val) * 8 = 8 * (vrVgicLr0 + i.val); omega
    set b : U64 := wa frame ⟨BitVec.ofNat 64 (8 * (vrVgicLr0 + i.val))⟩
    have hb : b ∈ Ub := hWin.2 (vrVgicLr0 + i.val) (by unfold vrVgicLr0; omega)
    have hsp_b : specPtr b = bufAddr (specPtr frame) (vrVgicLr0 + i.val) :=
      specPtr_wa_wordA (by have := hWin.1; unfold vrVgicLr0; omega)
    have X2 := X1.ub_wr hU hCs (hcpu1 ▸ hcpu) hfa1 hsub hIdle1 hb w
    rw [hmul_eq]
    have hstep_spec : NonDet.mapMx stepSpec (List.range (i.val + 1)) σ =
        ({((), setUm σ1 (storeMem σ1.machineState.underlyingMemory (specPtr b) w.bv))}, False) := by
      rw [List.range_succ, mapMx_appendA, nd_bind_oneSc hspec1]
      unfold NonDet.mapMx
      change (stepSpec i.val >>= fun _ => NonDet.pure ()) σ1 = _
      have h1 : stepSpec i.val σ1 =
          ({((), setUm σ1 (storeMem σ1.machineState.underlyingMemory (specPtr b) w.bv))}, False) := by
        dsimp only [stepSpec]
        have hal_lr := al3_of_frameWinA X1.fmem hWin (vrVgicLr0 + i.val) (by unfold vrVgicLr0; omega)
        have huf_lr := inUserFrame_of_kheap hkh1 (huf (vrVgicLr0 + i.val) (by unfold vrVgicLr0; omega))
        by_cases hlt : i.val < fl4NumLrs
        · rw [if_pos hlt, nd_bind_oneSc (fl4VcpuGet_eqA (vrVgicLr0 + i.val) hkv),
              storeWordOffs_eqA _ _ _ _ hal_lr huf_lr, hsp_b, hw_bv, if_pos hlt]
        · rw [if_neg hlt]
          change (NonDet.pure 0 >>= _) σ1 = _
          rw [nd_bind_oneSc (m := NonDet.pure 0) rfl,
              storeWordOffs_eqA _ _ _ _ hal_lr huf_lr, hsp_b, hw_bv, if_neg hlt]
      rw [nd_bind_oneSc h1]; rfl
    have hi1_val : (⟨BitVec.ofNat 64 (i.val + 1#u64.val)⟩ : U64).val = i.val + 1 := by
      change (BitVec.ofNat 64 (i.val + 1)).toNat = i.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hba : Aligned b := X1.fmem.aligned b hb
    have hfa2 : ∀ q, FootA (L := L) Z (L.wr s1 b w) q → Aligned q := fun q hq =>
      hfa1 q (by simpa [FootA_wr_eqA] using hq)
    have hIdle2 : ∀ c ∈ Z.Cs,
        L.mem (L.wr s1 b w) (L.nodeAt (L.wr s1 b w) c layout.node.IDLE_THREAD) ∈ Z.T := by
      intro c hc
      have hne_idle : L.nodeAt s1 c layout.node.IDLE_THREAD ≠ b := fun e =>
        not_footA_of_ubA X1.vcpu.place X1.fmem hU X1.j.1.ksFit hCs (hcpu1 ▸ hcpu) hb
          (e ▸ FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      have hal_idle : Aligned (L.nodeAt s1 c layout.node.IDLE_THREAD) :=
        hfa1 _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      rw [nodeAt_wrA, mem_wr_neA hba hal_idle hne_idle.symm]; exact hIdle1 c hc
    refine ⟨⟨by rw [hi1_val]; omega, _, by rw [hi1_val]; exact hstep_spec, X2, hkh1,
      by rw [L.ksb_wr]; exact hksb1, by rw [L.cpu_wr]; exact hcpu1, hfa2, hIdle2⟩, by dsimp only; rw [hi1_val]; omega⟩
  · rw [if_neg hi16, WP.spec_ok]
    have hieq : i.val = 16 := by have : ¬ i.val < 16 := hi16; omega
    dsimp only [Post]
    exact ⟨σ1, by rwa [← hieq], X1, hkh1, hksb1, hcpu1, hfa1, hIdle1⟩

/-- Helper: `fl4UserRegs` agrees with `idxRegA` at every index `i < 37`. -/
theorem fl4UserRegs_getElemA (i : Nat) (hi : i < 37) :
    fl4UserRegs[i]'(by simp [fl4UserRegs]; omega) = idxRegA i := by
  have : i < 37 := hi
  interval_cases i <;> rfl

theorem regIdxA_idxRegA (i : Nat) (hi : i < 37) :
    regIdxA (idxRegA i) = ⟨BitVec.ofNat 64 i⟩ := by
  interval_cases i <;> rfl

/-- Helper: `asUser t (getRegister r)` on a TCB `x`. -/
private theorem asUser_getReg_eqA {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (r : Register) :
    asUser t (getRegister r) σ = ({(x.tcbArch.tcbContext.userRegs r, σ)}, False) := by
  have hg : NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) := by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]; rfl
  have ho : getObject (Z := Unit) t σ = ({(.tcb x, σ)}, False) := by
    simp [getObject, NonDet.getsThe, readObject, hk, NonDet.assertOpt]; rfl
  have hsel : NonDet.selectF (getRegister r (archTcbContextGet x.tcbArch)) σ =
      ({((x.tcbArch.tcbContext.userRegs r, x.tcbArch.tcbContext), σ)}, False) := by
    have h1 : getRegister r (archTcbContextGet x.tcbArch) =
        ({(x.tcbArch.tcbContext.userRegs r, x.tcbArch.tcbContext)}, False) := rfl
    rw [h1]
    simp only [NonDet.selectF, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨Set.ext fun y => ?_, trivial⟩
    simp [Prod.ext_iff]
  have hso : setObject (Z := Unit) t (.tcb { x with tcbArch := archTcbContextSet x.tcbArch.tcbContext x.tcbArch }) σ =
      ({((), σ)}, False) := by
    unfold setObject
    rw [nd_bind_singleA ho, nd_bind_singleA (show (NonDet.assert (aType (.tcb x) = aType (.tcb _)) :
        NonDet (State Unit) Unit) σ = ({((), σ)}, False) by simp [NonDet.assert, aType]),
      nd_bind_singleA (show NonDet.get σ = ({(σ, σ)}, False) from rfl)]
    have hupd : { σ with kheap := Function.update σ.kheap t (some (.tcb x)) } = σ := by
      have hfe : Function.update σ.kheap t (some (.tcb x)) = σ.kheap := Function.update_eq_self_iff.2 hk.symm
      rw [hfe]
    exact congrArg (fun s => ({((), s)}, False)) hupd
  unfold asUser
  rw [nd_bind_oneA hg, nd_bind_oneA (show (pure (archTcbContextGet x.tcbArch) : SMonad Unit UserContext) σ = _ from rfl),
    nd_bind_oneA hsel]
  dsimp only
  rw [nd_bind_oneA (show (pure _ : SMonad Unit Tcb) σ = _ from rfl), nd_bind_oneA hso]
  rfl

/-- Helper: `vcpu.read_state_to_frame_loop2` (and identically `loop4`, `loop5`) refines the 37-GPR read loop. -/
private theorem read_gprs_loop_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc frame : U64} (hvc : vc ∈ Z.V) (hWin : FrameWinA Ub frame)
    (huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ)
    {v : Vcpu} (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu v))) :
    vcpu.read_state_to_frame_loop2 st s (wa frame 512#u64) (L.mem s vc) 0#u64 ⦃ s' =>
      ∃ σ', NonDet.mapMx (fun (i, r) => do
          let w ← match v.vcpuTcb with
            | some t => asUser t (getRegister r)
            | none => pure 0
          storeWordOffs (specPtr frame) (64 + i) w)
          (List.range fl4UserRegs.length |>.zip fl4UserRegs) σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
        σ'.kheap = σ.kheap ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
        (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
        (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
  have hcnt : layout.reg.COUNT.val = 37 := by unfold layout.reg.COUNT; rfl
  have hlen37 : fl4UserRegs.length = 37 := rfl
  set t_ptr : U64 := L.mem s vc
  have hvtcb : v.vcpuTcb = optRefA t_ptr := by
    obtain ⟨v0, hk0, ht0, -⟩ := X.vcpu.core.obj vc hvc
    rw [hkv] at hk0; cases hk0; exact ht0
  unfold vcpu.read_state_to_frame_loop2
  let stepSpec : Nat × Register → SMonad Unit Unit := fun (i, r) => do
    let w ← match v.vcpuTcb with
      | some t => asUser t (getRegister r)
      | none => pure 0
    storeWordOffs (specPtr frame) (64 + i) w
  let pairs : List (Nat × Register) := (List.range fl4UserRegs.length).zip fl4UserRegs
  have hpairs_len : pairs.length = 37 := by simp [pairs, hlen37]
  let Inv : (S × U64) → Prop := fun (s1, i) =>
    i.val ≤ 37 ∧
    ∃ σ1, NonDet.mapMx stepSpec (pairs.take i.val) σ = ({((), σ1)}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 ∧
      σ1.kheap = σ.kheap ∧ L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
      (∀ q, FootA (L := L) Z s1 q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) ∈ Z.T)
  let Post : S → Prop := fun s' =>
    ∃ σ', NonDet.mapMx stepSpec pairs σ = ({((), σ')}, False) ∧
      VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
      σ'.kheap = σ.kheap ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
      (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
      (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T)
  apply loop.spec_decr_nat (measure := fun p => 37 - p.2.val) (inv := Inv) (post := Post)
  swap
  · exact ⟨by decide, σ, by simp [NonDet.mapMx]; rfl, X, rfl, rfl, rfl, hfa, hIdleT⟩
  rintro ⟨s1, i⟩ ⟨hle37, σ1, hspec1, X1, hkh1, hksb1, hcpu1, hfa1, hIdle1⟩
  dsimp only
  unfold vcpu.read_state_to_frame_loop2.body
  by_cases hi37 : i < layout.reg.COUNT
  · have hilt : i.val < 37 := by have : i.val < layout.reg.COUNT.val := hi37; omega
    have hval_ok : (if t_ptr != 0#u64 then obj.Tcb.reg st t_ptr s1 i else ok 0#u64) =
        ok (if t_ptr != 0#u64 then L.mem s1 (Endp.regA t_ptr i) else 0#u64) := by
      by_cases hnz : (t_ptr != 0#u64) = true
      · rw [if_pos hnz, if_pos hnz]; exact eq_of_spec_fd (obj.Tcb.reg.spec s1 t_ptr i)
      · rw [if_neg hnz, if_neg hnz]
    rw [if_pos hi37, hval_ok, bind_ok, u64_mul_ok (by change i.val * 8 < 2 ^ 64; omega), bind_ok, lift_ok, bind_ok,
        L.write_eq, bind_ok, u64_add_ok (by change i.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
    set w : U64 := if t_ptr != 0#u64 then L.mem s1 (Endp.regA t_ptr i) else 0#u64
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
    set b : U64 := wa frame ⟨BitVec.ofNat 64 (8 * (64 + i.val))⟩
    have hb : b ∈ Ub := hWin.2 (64 + i.val) (by omega)
    have hsp_b : specPtr b = bufAddr (specPtr frame) (64 + i.val) :=
      specPtr_wa_wordA (by have := hWin.1; omega)
    have X2 := X1.ub_wr hU hCs (hcpu1 ▸ hcpu) hfa1 hsub hIdle1 hb w
    rw [hwa_eq]
    have hstep_spec : NonDet.mapMx stepSpec (pairs.take (i.val + 1)) σ =
        ({((), setUm σ1 (storeMem σ1.machineState.underlyingMemory (specPtr b) w.bv))}, False) := by
      have htake : pairs.take (i.val + 1) = pairs.take i.val ++ [(i.val, idxRegA i.val)] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
        congr 1; congr 1
        simp only [pairs, List.getElem_zip, List.getElem_range, fl4UserRegs_getElemA i.val hilt]
      rw [htake, mapMx_appendA, nd_bind_oneSc hspec1]
      unfold NonDet.mapMx
      change (stepSpec (i.val, idxRegA i.val) >>= fun _ => NonDet.pure ()) σ1 = _
      have h1 : stepSpec (i.val, idxRegA i.val) σ1 =
          ({((), setUm σ1 (storeMem σ1.machineState.underlyingMemory (specPtr b) w.bv))}, False) := by
        dsimp only [stepSpec]
        have hal_g := al3_of_frameWinA X1.fmem hWin (64 + i.val) (by omega)
        have huf_g := inUserFrame_of_kheap hkh1 (huf (64 + i.val) (by omega))
        by_cases hnz : t_ptr = 0#u64
        · have hbnz : (t_ptr != 0#u64) = false := by simp [hnz]
          have hv0 : v.vcpuTcb = none := by rw [hvtcb, hnz]; rfl
          rw [hv0]; dsimp only
          change (NonDet.pure 0 >>= _) σ1 = _
          rw [nd_bind_oneSc (m := NonDet.pure 0) rfl, storeWordOffs_eqA _ _ _ _ hal_g huf_g, hsp_b]
          simp [w, hbnz]
        · have hbnz : (t_ptr != 0#u64) = true := bne_iff_ne.2 hnz
          have hv1 : v.vcpuTcb = some (specPtr t_ptr) := by rw [hvtcb]; unfold optRefA; simp [hnz]
          obtain ⟨ht_in, -⟩ := X.vcpu.bind_v2t vc hvc t_ptr rfl hnz
          obtain ⟨xt, hkt, -⟩ := X1.j.1.sch.tcb t_ptr ht_in
          rw [hv1]; dsimp only
          rw [nd_bind_oneSc (asUser_getReg_eqA hkt (idxRegA i.val)), storeWordOffs_eqA _ _ _ _ hal_g huf_g, hsp_b]
          have hi_eq : i = regIdxA (idxRegA i.val) := by
            rw [regIdxA_idxRegA i.val hilt]
            exact UScalar.eq_of_val_eq (by
              change i.val = (BitVec.ofNat 64 i.val).toNat
              rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm)
          have hreg_eq : (L.mem s1 (Endp.regA t_ptr i)).bv = xt.tcbArch.tcbContext.userRegs (idxRegA i.val) := by
            have h1 := X1.regs t_ptr ht_in xt hkt (idxRegA i.val)
            rwa [← hi_eq] at h1
          simp [w, hbnz, hreg_eq]
      rw [nd_bind_oneSc h1]; rfl
    have hi1_val : (⟨BitVec.ofNat 64 (i.val + 1#u64.val)⟩ : U64).val = i.val + 1 := by
      change (BitVec.ofNat 64 (i.val + 1)).toNat = i.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hba : Aligned b := X1.fmem.aligned b hb
    have hfa2 : ∀ q, FootA (L := L) Z (L.wr s1 b w) q → Aligned q := fun q hq =>
      hfa1 q (by simpa [FootA_wr_eqA] using hq)
    have hIdle2 : ∀ c ∈ Z.Cs,
        L.mem (L.wr s1 b w) (L.nodeAt (L.wr s1 b w) c layout.node.IDLE_THREAD) ∈ Z.T := by
      intro c hc
      have hne_idle : L.nodeAt s1 c layout.node.IDLE_THREAD ≠ b := fun e =>
        not_footA_of_ubA X1.vcpu.place X1.fmem hU X1.j.1.ksFit hCs (hcpu1 ▸ hcpu) hb
          (e ▸ FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      have hal_idle : Aligned (L.nodeAt s1 c layout.node.IDLE_THREAD) :=
        hfa1 _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      rw [nodeAt_wrA, mem_wr_neA hba hal_idle hne_idle.symm]; exact hIdle1 c hc
    refine ⟨⟨by rw [hi1_val]; omega, _, by rw [hi1_val]; exact hstep_spec, X2, hkh1,
      by rw [L.ksb_wr]; exact hksb1, by rw [L.cpu_wr]; exact hcpu1, hfa2, hIdle2⟩, by dsimp only; rw [hi1_val]; omega⟩
  · rw [if_neg hi37, WP.spec_ok]
    have hieq : i.val = 37 := by have : ¬ i.val < layout.reg.COUNT.val := hi37; omega
    dsimp only [Post]
    refine ⟨σ1, ?_, X1, hkh1, hksb1, hcpu1, hfa1, hIdle1⟩
    rw [hieq, ← hpairs_len, List.take_length] at hspec1; exact hspec1

/-- Helper: single frame-word store refinement step. -/
private theorem frame_store_oneA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {frame : U64} (hWin : FrameWinA Ub frame)
    (huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ) {k : Nat} (hk : k < 128) (w : U64) :
    let b := wa frame ⟨BitVec.ofNat 64 (8 * k)⟩
    let σ' := setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr (specPtr frame) k) w.bv)
    storeWordOffs (Z := Unit) (specPtr frame) k w.bv σ = ({((), σ')}, False) ∧
    VcpuXferStateA (L := L) AR Z OS Ub m a (L.wr s b w) σ' ∧
    σ'.kheap = σ.kheap ∧ L.ksb (L.wr s b w) = L.ksb s ∧ L.cpu (L.wr s b w) = L.cpu s ∧
    (∀ q, FootA (L := L) Z (L.wr s b w) q → Aligned q) ∧
    (∀ c ∈ Z.Cs, L.mem (L.wr s b w) (L.nodeAt (L.wr s b w) c layout.node.IDLE_THREAD) ∈ Z.T) := by
  dsimp only
  set b : U64 := wa frame ⟨BitVec.ofNat 64 (8 * k)⟩
  have hb : b ∈ Ub := hWin.2 k hk
  have hsp : specPtr b = bufAddr (specPtr frame) k := specPtr_wa_wordA (by have := hWin.1; omega)
  have hba : Aligned b := X.fmem.aligned b hb
  have X' := X.ub_wr hU hCs hcpu hfa hsub hIdleT hb w
  rw [hsp] at X'
  refine ⟨storeWordOffs_eqA (specPtr frame) k w.bv σ (al3_of_frameWinA X.fmem hWin k hk) (huf k hk),
    X', rfl, L.ksb_wr _ _ _, L.cpu_wr _ _ _,
    fun q hq => hfa q (by simpa [FootA_wr_eqA] using hq), fun c hc => ?_⟩
  have hne_idle : L.nodeAt s c layout.node.IDLE_THREAD ≠ b := fun e =>
    not_footA_of_ubA X.vcpu.place X.fmem hU X.j.1.ksFit hCs hcpu hb
      (e ▸ FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
  have hal_idle : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
    hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
  rw [nodeAt_wrA, mem_wr_neA hba hal_idle hne_idle.symm]; exact hIdleT c hc

/-- **`vcpu.read_state_to_frame` refines `fl4ReadStateToFrame`** across all 6 mask bits
(`EL1_SYSREGS`, `HYP`, `TIMER`, `VGIC` / `VGIC_LR`, `GPRS`) and `mask = 0`, preserving
`VcpuXferStateA`. Reused by both label 67 (`vcpu_read_state_jA`) and W2b (`complete_run_refinesA`). -/
theorem read_state_to_frame_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hP : VcpuPlatAgreeA ar)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc frame mask : U64} (hvc : vc ∈ Z.V) (hWin : FrameWinA Ub frame)
    (huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ) :
    vcpu.read_state_to_frame st ar s a vc frame mask ⦃ s' =>
      ∃ σ', fl4ReadStateToFrame (specPtr vc) (specPtr frame) mask.bv σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
        σ'.kheap = σ.kheap ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
        (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
        (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
  unfold vcpu.read_state_to_frame
  by_cases hm0 : mask = 0#u64
  · rw [if_pos hm0, WP.spec_ok]
    refine ⟨σ, ?_, X, rfl, rfl, rfl, hfa, hIdleT⟩
    subst hm0
    unfold fl4ReadStateToFrame NonDet.when smEl1 smHyp smTimer smVgic smVgicLr smGprs
    have hz : ∀ c : Word, (0 : Word) &&& c = 0 := fun _ => BitVec.zero_and
    rw [show U64.bv 0#u64 = (0 : Word) from rfl]
    simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [nd_bind_oneSc (m := NonDet.pure ()) rfl, nd_bind_oneSc (m := NonDet.pure ()) rfl,
        nd_bind_oneSc (m := NonDet.pure ()) rfl, nd_bind_oneSc (m := NonDet.pure ()) rfl]; rfl
  · rw [if_neg hm0]
    -- Helper to run the trailing GPRS block (identical across loop2, loop4, loop5)
    have hGprs_step : ∀ (sG : S) (σG : State Unit)
        (XG : VcpuXferStateA (L := L) AR Z OS Ub m a sG σG)
        (hkhG : σG.kheap = σ.kheap) (hksbG : L.ksb sG = L.ksb s) (hcpuG : L.cpu sG = L.cpu s)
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
            vcpu.read_state_to_frame_loop2 st sG gprs_base t_ptr 0#u64
          else ok sG) ⦃ s' =>
          ∃ σ', (NonDet.when (mask.bv &&& smGprs ≠ 0) do
              let v ← getVcpu (specPtr vc)
              NonDet.mapMx (fun (i, r) => do
                let w ← match v.vcpuTcb with | some t => asUser t (getRegister r) | none => pure 0
                storeWordOffs (specPtr frame) (64 + i) w)
                (List.range fl4UserRegs.length |>.zip fl4UserRegs)) σG = ({((), σ')}, False) ∧
            VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
            σ'.kheap = σ.kheap ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
            (∀ q, FootA (L := L) Z s' q → Aligned q) ∧
            (∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
      intro sG σG XG hkhG hksbG hcpuG hfaG hIdleG
      rw [sm_gprs_ok, bind_ok, lift_ok, bind_ok]
      by_cases hg : (mask &&& 16#u64 != 0#u64) = true
      · have hgb : mask.bv &&& smGprs ≠ 0 := fun e => by
          have : mask &&& 16#u64 = 0#u64 := u64_eq_of_bv_eq e
          simp [this] at hg
        rw [if_pos hg, u64_mul_ok (by decide), bind_ok, lift_ok, bind_ok, lift_ok, bind_ok,
            L.read_eq, bind_ok]
        have hwa0 : wa vc vcpu.TCB = vc := by
          apply UScalar.eq_of_val_eq; rw [wa_valP]; unfold vcpu.TCB; simp [UScalar.hBounds]
        rw [hwa0]
        obtain ⟨v, hkv, -, -⟩ := XG.vcpu.core.obj vc hvc
        refine WP.spec_mono (read_gprs_loop_refinesA XG hU hCs (hcpuG ▸ hcpu) hfaG hsub hIdleG hvc hWin
          (fun k hk => inUserFrame_of_kheap hkhG (huf k hk)) hkv) ?_
        rintro s' ⟨σ', hsp', X', hkh', hksb', hcpu', hfa', hIdle'⟩
        refine ⟨σ', ?_, X', hkh'.trans hkhG, hksb'.trans hksbG, hcpu'.trans hcpuG, hfa', hIdle'⟩
        unfold NonDet.when; rw [if_pos hgb, nd_bind_oneSc (getVcpu_eqA hkv)]; exact hsp'
      · have hgb : ¬ (mask.bv &&& smGprs ≠ 0) := by
          intro hne; apply hg; exact bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e))
        rw [if_neg hg, WP.spec_ok]
        refine ⟨σG, ?_, XG, hkhG, hksbG, hcpuG, hfaG, hIdleG⟩
        unfold NonDet.when; rw [if_neg hgb]; rfl
    -- Step 1: EL1_SYSREGS
    have hStep1 : (do
        let i ← fl4_abi.consts.vcpu_state_mask.EL1_SYSREGS
        let i1 ← lift (mask &&& i)
        if i1 != 0#u64 then do
          let s2 ← vcpu.copy_reg_range_to_frame st s vc frame 0#u64 fl4_abi.consts.vcpu_reg.CSSELR_EL1
          vcpu.copy_reg_range_to_frame st s2 vc frame fl4_abi.consts.vcpu_reg.ACTLR_EL1 fl4_abi.consts.vcpu_reg.MDCCINT_EL1
        else ok s) ⦃ s1 =>
        ∃ σ1, (NonDet.when (mask.bv &&& smEl1 ≠ 0) do
            copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange 0 vrCsselr)
            copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange vrActlr vrMdccint)) σ = ({((), σ1)}, False) ∧
          VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 ∧
          σ1.kheap = σ.kheap ∧ L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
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
        refine WP.spec_bind (copy_reg_range_to_frame_refinesA X hU hCs hcpu hfa hsub hIdleT hvc hWin huf
          (by rw [hcs]; unfold vrCsselr; decide) (by rw [hcs]; unfold vrCsselr; decide)) ?_
        rintro s2 ⟨σ2, hsp2, X2, hkh2, hksb2, hcpu2, hfa2, hIdle2⟩
        refine WP.spec_mono (copy_reg_range_to_frame_refinesA X2 hU hCs (hcpu2 ▸ hcpu) hfa2 hsub hIdle2 hvc hWin
          (fun k hk => inUserFrame_of_kheap hkh2 (huf k hk))
          (by rw [hact, hmdc]; unfold vrActlr vrMdccint; decide) (by rw [hmdc]; unfold vrMdccint; decide)) ?_
        rintro s1 ⟨σ1, hsp1, X1, hkh1, hksb1, hcpu1, hfa1, hIdle1⟩
        refine ⟨σ1, ?_, X1, hkh1.trans hkh2, hksb1.trans hksb2, hcpu1.trans hcpu2, hfa1, hIdle1⟩
        unfold NonDet.when; rw [if_pos h1b]
        rw [show (0#u64 : U64).val = 0 from rfl, hcs] at hsp2; rw [hact, hmdc] at hsp1
        rw [nd_bind_oneSc hsp2]; exact hsp1
      · have h1b : ¬ (mask.bv &&& smEl1 ≠ 0) := fun hne => h1 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg h1, WP.spec_ok]
        exact ⟨σ, by unfold NonDet.when; rw [if_neg h1b]; rfl, X, rfl, rfl, rfl, hfa, hIdleT⟩
    -- Bind Step 1 -> Step 2 (HYP) -> Step 3 (TIMER) -> Step 4 (VGIC / VGIC_LR / GPRS)
    rw [sm_el1_ok, bind_ok, lift_ok, bind_ok] at hStep1 ⊢
    refine WP.spec_bind hStep1 ?_
    rintro s1 ⟨σ1, hsp1, X1, hkh1, hksb1, hcpu1, hfa1, hIdle1⟩
    -- Step 2: HYP
    have hStep2 : (do
        let i2 ← fl4_abi.consts.vcpu_state_mask.HYP
        let i3 ← lift (mask &&& i2)
        if i3 != 0#u64 then do
          let i4 ← fl4_abi.consts.vcpu_reg.VMPIDR_EL2 * 8#u64
          let i5 ← lift (wa frame i4)
          let i6 ← vcpu.reg_get st s1 vc fl4_abi.consts.vcpu_reg.VMPIDR_EL2
          let s3 ← st.write s1 i5 i6
          let i7 ← fl4_abi.consts.vcpu_reg.VDISR_EL2 * 8#u64
          let i8 ← lift (wa frame i7)
          let i9 ← vcpu.reg_get st s3 vc fl4_abi.consts.vcpu_reg.VDISR_EL2
          let s4 ← st.write s3 i8 i9
          let s5 ← vcpu.copy_reg_range_to_frame st s4 vc frame fl4_abi.consts.vcpu_reg.VPIDR_EL2 fl4_abi.consts.vcpu_reg.VSESR_EL2
          vcpu.copy_reg_range_to_frame st s5 vc frame fl4_abi.consts.vcpu_reg.FAR_EL2 fl4_abi.consts.vcpu_reg.ESR_EL2
        else ok s1) ⦃ s2 =>
        ∃ σ2, (NonDet.when (mask.bv &&& smHyp ≠ 0) do
            copyRegsToFrame (specPtr vc) (specPtr frame) [vrVmpidr, vrVdisr]
            copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange vrVpidr vrVsesr)
            copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange vrFarEl2 vrEsrEl2)) σ1 = ({((), σ2)}, False) ∧
          VcpuXferStateA (L := L) AR Z OS Ub m a s2 σ2 ∧
          σ2.kheap = σ.kheap ∧ L.ksb s2 = L.ksb s ∧ L.cpu s2 = L.cpu s ∧
          (∀ q, FootA (L := L) Z s2 q → Aligned q) ∧
          (∀ c ∈ Z.Cs, L.mem s2 (L.nodeAt s2 c layout.node.IDLE_THREAD) ∈ Z.T) ⦄ := by
      rw [sm_hyp_ok, bind_ok, lift_ok, bind_ok]
      by_cases h2 : (mask &&& 2#u64 != 0#u64) = true
      · have h2b : mask.bv &&& smHyp ≠ 0 := fun e => by
          have : mask &&& 2#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h2
        rw [if_pos h2]
        have hvmp : fl4_abi.consts.vcpu_reg.VMPIDR_EL2.val = vrVmpidr := by
          unfold fl4_abi.consts.vcpu_reg.VMPIDR_EL2 vrVmpidr; rfl
        have hvdi : fl4_abi.consts.vcpu_reg.VDISR_EL2.val = vrVdisr := by
          unfold fl4_abi.consts.vcpu_reg.VDISR_EL2 vrVdisr; rfl
        have hvpi : fl4_abi.consts.vcpu_reg.VPIDR_EL2.val = vrVpidr := by
          unfold fl4_abi.consts.vcpu_reg.VPIDR_EL2 vrVpidr; rfl
        have hvse : fl4_abi.consts.vcpu_reg.VSESR_EL2.val = vrVsesr := by
          unfold fl4_abi.consts.vcpu_reg.VSESR_EL2 vrVsesr; rfl
        have hfar : fl4_abi.consts.vcpu_reg.FAR_EL2.val = vrFarEl2 := by
          unfold fl4_abi.consts.vcpu_reg.FAR_EL2 vrFarEl2; rfl
        have hesr : fl4_abi.consts.vcpu_reg.ESR_EL2.val = vrEsrEl2 := by
          unfold fl4_abi.consts.vcpu_reg.ESR_EL2 vrEsrEl2; rfl
        rw [u64_mul_ok (by rw [hvmp]; unfold vrVmpidr; decide), bind_ok, lift_ok, bind_ok,
            vcpu_reg_get_u64_eqA s1 vc _ (by rw [hvmp]; unfold vrVmpidr; decide), bind_ok, L.write_eq, bind_ok]
        obtain ⟨v, hkv1, -, -⟩ := X1.vcpu.core.obj vc hvc
        have hm1 : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VMPIDR_EL2.val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vrVmpidr)⟩ := by congr 1; rw [hvmp]; unfold vrVmpidr; rfl
        rw [hm1, hvmp]
        obtain ⟨hst_vmp, Xs3, hkhs3, hksbs3, hcpus3, hfas3, hIdles3⟩ :=
          frame_store_oneA X1 hU hCs (hcpu1 ▸ hcpu) hfa1 hsub hIdle1 hWin
            (fun k hk => inUserFrame_of_kheap hkh1 (huf k hk)) (k := vrVmpidr) (by unfold vrVmpidr; decide)
            (L.mem s1 (vcpuRegWA vc vrVmpidr))
        set s3 := L.wr s1 (wa frame ⟨BitVec.ofNat 64 (8 * vrVmpidr)⟩) (L.mem s1 (vcpuRegWA vc vrVmpidr))
        set σs3 := setUm σ1 (storeMem σ1.machineState.underlyingMemory (bufAddr (specPtr frame) vrVmpidr)
          (L.mem s1 (vcpuRegWA vc vrVmpidr)).bv)
        rw [u64_mul_ok (by rw [hvdi]; unfold vrVdisr; decide), bind_ok, lift_ok, bind_ok,
            vcpu_reg_get_u64_eqA s3 vc _ (by rw [hvdi]; unfold vrVdisr; decide), bind_ok, L.write_eq, bind_ok]
        have hm2 : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VDISR_EL2.val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vrVdisr)⟩ := by congr 1; rw [hvdi]; unfold vrVdisr; rfl
        rw [hm2, hvdi]
        obtain ⟨hst_vdi, Xs4, hkhs4, hksbs4, hcpus4, hfas4, hIdles4⟩ :=
          frame_store_oneA Xs3 hU hCs (hcpus3.trans hcpu1 ▸ hcpu) hfas3 hsub hIdles3 hWin
            (fun k hk => inUserFrame_of_kheap (hkhs3.trans hkh1) (huf k hk)) (k := vrVdisr) (by unfold vrVdisr; decide)
            (L.mem s3 (vcpuRegWA vc vrVdisr))
        set s4 := L.wr s3 (wa frame ⟨BitVec.ofNat 64 (8 * vrVdisr)⟩) (L.mem s3 (vcpuRegWA vc vrVdisr))
        set σs4 := setUm σs3 (storeMem σs3.machineState.underlyingMemory (bufAddr (specPtr frame) vrVdisr)
          (L.mem s3 (vcpuRegWA vc vrVdisr)).bv)
        have hkv3 : σs3.kheap (specPtr vc) = some (.archObj (.vcpu v)) := by rw [hkhs3]; exact hkv1
        have hreg_vmp : (L.mem s1 (vcpuRegWA vc vrVmpidr)).bv = fl4VcpuRegGet v vrVmpidr :=
          X1.vcpu.regs vc hvc v hkv1 vrVmpidr (by unfold vrVmpidr; decide)
        have hreg_vdi : (L.mem s3 (vcpuRegWA vc vrVdisr)).bv = fl4VcpuRegGet v vrVdisr :=
          Xs3.vcpu.regs vc hvc v hkv3 vrVdisr (by unfold vrVdisr; decide)
        have hpair_spec : copyRegsToFrame (specPtr vc) (specPtr frame) [vrVmpidr, vrVdisr] σ1 = ({((), σs4)}, False) := by
          rw [copyRegsToFrame_consA _ _ vrVmpidr [vrVdisr] hkv1
                (al3_of_frameWinA X1.fmem hWin vrVmpidr (by unfold vrVmpidr; decide))
                (inUserFrame_of_kheap hkh1 (huf vrVmpidr (by unfold vrVmpidr; decide))), ← hreg_vmp,
              copyRegsToFrame_consA _ _ vrVdisr [] hkv3
                (al3_of_frameWinA Xs3.fmem hWin vrVdisr (by unfold vrVdisr; decide))
                (inUserFrame_of_kheap (hkhs3.trans hkh1) (huf vrVdisr (by unfold vrVdisr; decide))), ← hreg_vdi]
          simp [copyRegsToFrame, NonDet.mapMx]; rfl
        refine WP.spec_bind (copy_reg_range_to_frame_refinesA Xs4 hU hCs (hcpus4.trans (hcpus3.trans hcpu1) ▸ hcpu)
          hfas4 hsub hIdles4 hvc hWin (fun k hk => inUserFrame_of_kheap (hkhs4.trans (hkhs3.trans hkh1)) (huf k hk))
          (by rw [hvpi, hvse]; unfold vrVpidr vrVsesr; decide)
          (by rw [hvse]; unfold vrVsesr; decide)) ?_
        rintro s5 ⟨σ5, hsp5, X5, hkh5, hksb5, hcpu5, hfa5, hIdle5⟩
        refine WP.spec_mono (copy_reg_range_to_frame_refinesA X5 hU hCs
          (hcpu5.trans (hcpus4.trans (hcpus3.trans hcpu1)) ▸ hcpu) hfa5 hsub hIdle5 hvc hWin
          (fun k hk => inUserFrame_of_kheap (hkh5.trans (hkhs4.trans (hkhs3.trans hkh1))) (huf k hk))
          (by rw [hfar, hesr]; unfold vrFarEl2 vrEsrEl2; decide) (by rw [hesr]; unfold vrEsrEl2; decide)) ?_
        rintro s2 ⟨σ2, hsp2, X2, hkh2, hksb2, hcpu2, hfa2, hIdle2⟩
        refine ⟨σ2, ?_, X2,
          hkh2.trans (hkh5.trans (hkhs4.trans (hkhs3.trans hkh1))),
          hksb2.trans (hksb5.trans (hksbs4.trans (hksbs3.trans hksb1))),
          hcpu2.trans (hcpu5.trans (hcpus4.trans (hcpus3.trans hcpu1))), hfa2, hIdle2⟩
        unfold NonDet.when; rw [if_pos h2b, nd_bind_oneSc hpair_spec]
        rw [hvpi, hvse] at hsp5; rw [hfar, hesr] at hsp2
        rw [nd_bind_oneSc hsp5]; exact hsp2
      · have h2b : ¬ (mask.bv &&& smHyp ≠ 0) := fun hne => h2 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg h2, WP.spec_ok]
        exact ⟨σ1, by unfold NonDet.when; rw [if_neg h2b]; rfl, X1, hkh1, hksb1, hcpu1, hfa1, hIdle1⟩
    rw [sm_hyp_ok, bind_ok, lift_ok, bind_ok] at hStep2 ⊢
    refine WP.spec_bind hStep2 ?_
    rintro s2 ⟨σ2, hsp2, X2, hkh2, hksb2, hcpu2, hfa2, hIdle2⟩
    -- Step 3: TIMER
    have hStep3 : (do
        let i4 ← fl4_abi.consts.vcpu_state_mask.TIMER
        let i5 ← lift (mask &&& i4)
        if i5 != 0#u64 then do
          let s4 ← vcpu.copy_reg_range_to_frame st s2 vc frame fl4_abi.consts.vcpu_reg.CNTV_CTL fl4_abi.consts.vcpu_reg.CNTKCTL_EL1
          let i6 ← 64#u64 + 37#u64
          let i7 ← i6 * 8#u64
          let vppi_addr ← lift (wa frame i7)
          let i8 ← lift (wa vc vcpu.VPPI_MASKED)
          let i9 ← st.read s4 i8
          st.write s4 vppi_addr i9
        else ok s2) ⦃ s3 =>
        ∃ σ3, (NonDet.when (mask.bv &&& smTimer ≠ 0) do
            copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange vrCntvCtl vrCntkctl)
            let v ← getVcpu (specPtr vc)
            storeWordOffs (specPtr frame) vppiWord (if v.vcpuVppiMasked .vppiEventIRQ_VTimer then 1 else 0)) σ2 = ({((), σ3)}, False) ∧
          VcpuXferStateA (L := L) AR Z OS Ub m a s3 σ3 ∧
          σ3.kheap = σ.kheap ∧ L.ksb s3 = L.ksb s ∧ L.cpu s3 = L.cpu s ∧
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
        refine WP.spec_bind (copy_reg_range_to_frame_refinesA X2 hU hCs (hcpu2 ▸ hcpu) hfa2 hsub hIdle2 hvc hWin
          (fun k hk => inUserFrame_of_kheap hkh2 (huf k hk))
          (by rw [hctl, hkctl]; unfold vrCntvCtl vrCntkctl; decide) (by rw [hkctl]; unfold vrCntkctl; decide)) ?_
        rintro s4 ⟨σ4, hsp4, X4, hkh4, hksb4, hcpu4, hfa4, hIdle4⟩
        rw [u64_add_ok (by decide), bind_ok, u64_mul_ok (by decide), bind_ok, lift_ok, bind_ok,
            lift_ok, bind_ok, L.read_eq, bind_ok, L.write_eq, WP.spec_ok]
        have hvppi_off : wa vc vcpu.VPPI_MASKED = wa vc 16#u64 := by unfold vcpu.VPPI_MASKED; rfl
        rw [hvppi_off]
        obtain ⟨v, hkv4, -, -⟩ := X4.vcpu.core.obj vc hvc
        have hvppi_bv : (L.mem s4 (wa vc 16#u64)).bv = if v.vcpuVppiMasked .vppiEventIRQ_VTimer then 1 else 0 := by
          have h := X4.vcpu.vppi vc hvc v hkv4
          cases hv : v.vcpuVppiMasked .vppiEventIRQ_VTimer <;> simp [hv] at h ⊢ <;> rw [h] <;> rfl
        obtain ⟨hst_vp, X3, hkh3, hksb3, hcpu3, hfa3, hIdle3⟩ :=
          frame_store_oneA X4 hU hCs (hcpu4.trans hcpu2 ▸ hcpu) hfa4 hsub hIdle4 hWin
            (fun k hk => inUserFrame_of_kheap (hkh4.trans hkh2) (huf k hk))
            (k := vppiWord) (by unfold vppiWord; decide) (L.mem s4 (wa vc 16#u64))
        refine ⟨_, ?_, X3, hkh3.trans (hkh4.trans hkh2), hksb3.trans (hksb4.trans hksb2),
          hcpu3.trans (hcpu4.trans hcpu2), hfa3, hIdle3⟩
        unfold NonDet.when; rw [if_pos h3b]
        rw [hctl, hkctl] at hsp4
        rw [nd_bind_oneSc hsp4, nd_bind_oneSc (getVcpu_eqA hkv4), ← hvppi_bv]
        exact hst_vp
      · have h3b : ¬ (mask.bv &&& smTimer ≠ 0) := fun hne => h3 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg h3, WP.spec_ok]
        exact ⟨σ2, by unfold NonDet.when; rw [if_neg h3b]; rfl, X2, hkh2, hksb2, hcpu2, hfa2, hIdle2⟩
    rw [sm_timer_ok, bind_ok, lift_ok, bind_ok] at hStep3 ⊢
    refine WP.spec_bind hStep3 ?_
    rintro s3 ⟨σ3, hsp3, X3, hkh3, hksb3, hcpu3, hfa3, hIdle3⟩
    -- Step 4: VGIC / VGIC_LR / GPRS
    rw [sm_vgic_ok, bind_ok, lift_ok, bind_ok]
    by_cases h4 : (mask &&& 8#u64 != 0#u64) = true
    · have h4b : mask.bv &&& smVgic ≠ 0 := fun e => by
        have : mask &&& 8#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h4
      rw [if_pos h4, vcpu_num_lrs_eqA hP a, bind_ok]
      obtain ⟨g, hga, hgb⟩ := hP.gic a
      rw [hga, bind_ok]
      have hgvtr : fl4_abi.consts.vcpu_reg.VGIC_VTR.val = vrVgicVtr := by
        unfold fl4_abi.consts.vcpu_reg.VGIC_VTR vrVgicVtr; rfl
      have hvhcr : fl4_abi.consts.vcpu_reg.VGIC_HCR.val = vrVgicHcr := by
        unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl
      have hap03 : fl4_abi.consts.vcpu_reg.VGIC_AP0R3.val = vrVgicAp0r3 := by
        unfold fl4_abi.consts.vcpu_reg.VGIC_AP0R3 vrVgicAp0r3; rfl
      have hdec : (decide (g = 3#u64)) = fl4GicV3 := hgb
      rw [u64_mul_ok (by rw [hgvtr]; unfold vrVgicVtr; decide), bind_ok, lift_ok, bind_ok,
          hP.vtr a, bind_ok, hdec, vcpu_abi_vgic_vtr_eqA hP a, bind_ok, L.write_eq, bind_ok]
      have hm_vtr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VGIC_VTR.val * 8#u64.val)⟩ : U64) =
          ⟨BitVec.ofNat 64 (8 * vrVgicVtr)⟩ := by congr 1; rw [hgvtr]; unfold vrVgicVtr; rfl
      rw [hm_vtr]
      obtain ⟨hst_vtr, Xs4, hkhs4, hksbs4, hcpus4, hfas4, hIdles4⟩ :=
        frame_store_oneA X3 hU hCs (hcpu3 ▸ hcpu) hfa3 hsub hIdle3 hWin
          (fun k hk => inUserFrame_of_kheap hkh3 (huf k hk))
          (k := vrVgicVtr) (by unfold vrVgicVtr; decide) ⟨abiVgicVtr⟩
      refine WP.spec_bind (copy_reg_range_to_frame_refinesA Xs4 hU hCs (hcpus4.trans hcpu3 ▸ hcpu)
        hfas4 hsub hIdles4 hvc hWin (fun k hk => inUserFrame_of_kheap (hkhs4.trans hkh3) (huf k hk))
        (by rw [hvhcr, hap03]; unfold vrVgicHcr vrVgicAp0r3; decide)
        (by rw [hap03]; unfold vrVgicAp0r3; decide)) ?_
      rintro s5 ⟨σ5, hsp5, X5, hkh5, hksb5, hcpu5, hfa5, hIdle5⟩
      refine WP.spec_bind (read_ap1r_loop_refinesA X5 hU hCs (hcpu5.trans (hcpus4.trans hcpu3) ▸ hcpu)
        hfa5 hsub hIdle5 hvc hWin (fun k hk => inUserFrame_of_kheap (hkh5.trans (hkhs4.trans hkh3)) (huf k hk))) ?_
      rintro s6 ⟨σ6, hsp6, X6, hkh6, hksb6, hcpu6, hfa6, hIdle6⟩
      refine WP.spec_bind (read_lrs_loop_refinesA X6 hU hCs
        (hcpu6.trans (hcpu5.trans (hcpus4.trans hcpu3)) ▸ hcpu) hfa6 hsub hIdle6 hvc hWin
        (fun k hk => inUserFrame_of_kheap (hkh6.trans (hkh5.trans (hkhs4.trans hkh3))) (huf k hk))) ?_
      rintro s7 ⟨σ7, hsp7, X7, hkh7, hksb7, hcpu7, hfa7, hIdle7⟩
      refine WP.spec_mono (hGprs_step s7 σ7 X7
        (hkh7.trans (hkh6.trans (hkh5.trans (hkhs4.trans hkh3))))
        (hksb7.trans (hksb6.trans (hksb5.trans (hksbs4.trans hksb3))))
        (hcpu7.trans (hcpu6.trans (hcpu5.trans (hcpus4.trans hcpu3)))) hfa7 hIdle7) ?_
      rintro s' ⟨σ', hsp', X', hkh', hksb', hcpu', hfa', hIdle'⟩
      refine ⟨σ', ?_, X', hkh', hksb', hcpu', hfa', hIdle'⟩
      unfold fl4ReadStateToFrame
      rw [nd_bind_oneSc hsp1, nd_bind_oneSc hsp2, nd_bind_oneSc hsp3, if_pos h4b,
          nd_bind_oneSc hst_vtr]
      rw [hvhcr, hap03] at hsp5
      rw [nd_bind_oneSc hsp5, nd_bind_oneSc hsp6, nd_bind_oneSc hsp7]; exact hsp'
    · have h4b : ¬ (mask.bv &&& smVgic ≠ 0) := fun hne => h4 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
      rw [if_neg h4, sm_vgic_lr_ok, bind_ok, lift_ok, bind_ok]
      by_cases h5 : (mask &&& 32#u64 != 0#u64) = true
      · have h5b : mask.bv &&& smVgicLr ≠ 0 := fun e => by
          have : mask &&& 32#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h5
        rw [if_pos h5, vcpu_num_lrs_eqA hP a, bind_ok]
        have hvhcr : fl4_abi.consts.vcpu_reg.VGIC_HCR.val = vrVgicHcr := by
          unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl
        have helrsr : fl4_abi.consts.vcpu_reg.VGIC_ELRSR.val = vrVgicElrsr := by
          unfold fl4_abi.consts.vcpu_reg.VGIC_ELRSR vrVgicElrsr; rfl
        rw [u64_mul_ok (by rw [hvhcr]; unfold vrVgicHcr; decide), bind_ok, lift_ok, bind_ok,
            vcpu_reg_get_u64_eqA s3 vc _ (by rw [hvhcr]; unfold vrVgicHcr; decide), bind_ok, L.write_eq, bind_ok]
        obtain ⟨v, hkv3, -, -⟩ := X3.vcpu.core.obj vc hvc
        have hm_hcr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VGIC_HCR.val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vrVgicHcr)⟩ := by congr 1; rw [hvhcr]; unfold vrVgicHcr; rfl
        rw [hm_hcr, hvhcr]
        obtain ⟨hst_hcr, Xs4, hkhs4, hksbs4, hcpus4, hfas4, hIdles4⟩ :=
          frame_store_oneA X3 hU hCs (hcpu3 ▸ hcpu) hfa3 hsub hIdle3 hWin
            (fun k hk => inUserFrame_of_kheap hkh3 (huf k hk))
            (k := vrVgicHcr) (by unfold vrVgicHcr; decide) (L.mem s3 (vcpuRegWA vc vrVgicHcr))
        set s4 := L.wr s3 (wa frame ⟨BitVec.ofNat 64 (8 * vrVgicHcr)⟩) (L.mem s3 (vcpuRegWA vc vrVgicHcr))
        set σs4 := setUm σ3 (storeMem σ3.machineState.underlyingMemory (bufAddr (specPtr frame) vrVgicHcr)
          (L.mem s3 (vcpuRegWA vc vrVgicHcr)).bv)
        rw [u64_mul_ok (by rw [helrsr]; unfold vrVgicElrsr; decide), bind_ok, lift_ok, bind_ok,
            vcpu_reg_get_u64_eqA s4 vc _ (by rw [helrsr]; unfold vrVgicElrsr; decide), bind_ok, L.write_eq, bind_ok]
        have hm_elr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VGIC_ELRSR.val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vrVgicElrsr)⟩ := by congr 1; rw [helrsr]; unfold vrVgicElrsr; rfl
        rw [hm_elr, helrsr]
        obtain ⟨hst_elr, Xs5, hkhs5, hksbs5, hcpus5, hfas5, hIdles5⟩ :=
          frame_store_oneA Xs4 hU hCs (hcpus4.trans hcpu3 ▸ hcpu) hfas4 hsub hIdles4 hWin
            (fun k hk => inUserFrame_of_kheap (hkhs4.trans hkh3) (huf k hk))
            (k := vrVgicElrsr) (by unfold vrVgicElrsr; decide) (L.mem s4 (vcpuRegWA vc vrVgicElrsr))
        set s5 := L.wr s4 (wa frame ⟨BitVec.ofNat 64 (8 * vrVgicElrsr)⟩) (L.mem s4 (vcpuRegWA vc vrVgicElrsr))
        set σs5 := setUm σs4 (storeMem σs4.machineState.underlyingMemory (bufAddr (specPtr frame) vrVgicElrsr)
          (L.mem s4 (vcpuRegWA vc vrVgicElrsr)).bv)
        have hkv4 : σs4.kheap (specPtr vc) = some (.archObj (.vcpu v)) := by rw [hkhs4]; exact hkv3
        have hreg_hcr : (L.mem s3 (vcpuRegWA vc vrVgicHcr)).bv = fl4VcpuRegGet v vrVgicHcr :=
          X3.vcpu.regs vc hvc v hkv3 vrVgicHcr (by unfold vrVgicHcr; decide)
        have hreg_elr : (L.mem s4 (vcpuRegWA vc vrVgicElrsr)).bv = fl4VcpuRegGet v vrVgicElrsr :=
          Xs4.vcpu.regs vc hvc v hkv4 vrVgicElrsr (by unfold vrVgicElrsr; decide)
        have hpair_spec : copyRegsToFrame (specPtr vc) (specPtr frame) [vrVgicHcr, vrVgicElrsr] σ3 = ({((), σs5)}, False) := by
          rw [copyRegsToFrame_consA _ _ vrVgicHcr [vrVgicElrsr] hkv3
                (al3_of_frameWinA X3.fmem hWin vrVgicHcr (by unfold vrVgicHcr; decide))
                (inUserFrame_of_kheap hkh3 (huf vrVgicHcr (by unfold vrVgicHcr; decide))), ← hreg_hcr,
              copyRegsToFrame_consA _ _ vrVgicElrsr [] hkv4
                (al3_of_frameWinA Xs4.fmem hWin vrVgicElrsr (by unfold vrVgicElrsr; decide))
                (inUserFrame_of_kheap (hkhs4.trans hkh3) (huf vrVgicElrsr (by unfold vrVgicElrsr; decide))), ← hreg_elr]
          simp [copyRegsToFrame, NonDet.mapMx]; rfl
        -- `loop3` is definitionally identical to `loop1`!
        have hloop3 : vcpu.read_state_to_frame_loop3 st s5 vc frame ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 =
            vcpu.read_state_to_frame_loop1 st s5 vc frame ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 := by
          unfold vcpu.read_state_to_frame_loop3 vcpu.read_state_to_frame_loop1; congr 1
        rw [hloop3]
        refine WP.spec_bind (read_lrs_loop_refinesA Xs5 hU hCs
          (hcpus5.trans (hcpus4.trans hcpu3) ▸ hcpu) hfas5 hsub hIdles5 hvc hWin
          (fun k hk => inUserFrame_of_kheap (hkhs5.trans (hkhs4.trans hkh3)) (huf k hk))) ?_
        rintro s6 ⟨σ6, hsp6, X6, hkh6, hksb6, hcpu6, hfa6, hIdle6⟩
        -- `loop4` is definitionally identical to `loop2`!
        refine WP.spec_mono (hGprs_step s6 σ6 X6
          (hkh6.trans (hkhs5.trans (hkhs4.trans hkh3)))
          (hksb6.trans (hksbs5.trans (hksbs4.trans hksb3)))
          (hcpu6.trans (hcpus5.trans (hcpus4.trans hcpu3))) hfa6 hIdle6) ?_
        rintro s' ⟨σ', hsp', X', hkh', hksb', hcpu', hfa', hIdle'⟩
        refine ⟨σ', ?_, X', hkh', hksb', hcpu', hfa', hIdle'⟩
        unfold fl4ReadStateToFrame
        rw [nd_bind_oneSc hsp1, nd_bind_oneSc hsp2, nd_bind_oneSc hsp3, if_neg h4b]
        rw [nd_bind_oneSc (by unfold NonDet.when; rw [if_pos h5b, nd_bind_oneSc hpair_spec]; exact hsp6)]
        exact hsp'
      · have h5b : ¬ (mask.bv &&& smVgicLr ≠ 0) := fun hne => h5 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg h5]
        -- `loop5` is definitionally identical to `loop2`!
        refine WP.spec_mono (hGprs_step s3 σ3 X3 hkh3 hksb3 hcpu3 hfa3 hIdle3) ?_
        rintro s' ⟨σ', hsp', X', hkh', hksb', hcpu', hfa', hIdle'⟩
        refine ⟨σ', ?_, X', hkh', hksb', hcpu', hfa', hIdle'⟩
        unfold fl4ReadStateToFrame
        rw [nd_bind_oneSc hsp1, nd_bind_oneSc hsp2, nd_bind_oneSc hsp3, if_neg h4b]
        rw [nd_bind_oneSc (by unfold NonDet.when; rw [if_neg h5b]; rfl)]
        exact hsp'

end read_state


end
end Fl4ProofsA64.P3.Vcpu
