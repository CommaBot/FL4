/-
P3 (aarch64, A64-P3 S4 W1): **User-frame memory relation (`FrameMemRelA`, D6), lockstep
`storeWordOffs` preservation (`storeWordOffs_frameMemA`), and `vcpu.sync_vgic_status` loop
refinement (`sync_vgic_status_refinesA`)**.

No new named premise.
-/
import Fl4ProofsA64.P3.VcpuRelA
import Fl4ProofsA64.P3.EpRelA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## `FrameMemRelA` (contract §4.2, D6) -/

/-- Page size in bits for FL4's `Frame` cap size encoding (`Small` = 4 KiB, `Large` = 2 MiB, `Huge` = 1 GiB). -/
def frameBitsA : capability.FrameSize → Nat
  | .Small => 12
  | .Large => 21
  | .Huge => 30

/-- **D6 `FrameMemRelA`**: every word in the non-device user-frame set `Ub` is 8-byte aligned and
agrees with `σ.machineState.underlyingMemory` (`loadWordAtA`), every non-device `Cap::Frame` in
`OS` has all its aligned words in `Ub`, and `Ub` is disjoint from kernel slots/objects. -/
structure FrameMemRelA (Z : XSetsA) (OS Ub : Set U64) (ksb : U64)
    (mem : U64 → U64) (um : Word → Word8) : Prop where
  aligned : ∀ b ∈ Ub, Aligned b
  agree : ∀ b ∈ Ub, (mem b).bv = loadWordAtA um (specPtr b)
  frames : ∀ y ∈ OS, ∀ ptr sz r mp s2 asid va,
    capAtA mem y = .Frame ptr sz r false mp s2 asid va →
    ptr.val % 2 ^ frameBitsA sz = 0 ∧ ptr.val + 2 ^ frameBitsA sz ≤ 2 ^ 64 ∧
    ∀ o : U64, o.val < 2 ^ frameBitsA sz → o.val % 8 = 0 → wa ptr o ∈ Ub
  disj_os : ∀ b ∈ Ub, ∀ y ∈ OS, b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64
  disj_slots : ∀ b ∈ Ub, ∀ y, IsSlotA Z.th y → b ≠ y ∧ b ≠ wa y 8#u64
  disj_tcb : ∀ b ∈ Ub, ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → b ≠ wa t o
  disj_sc : ∀ b ∈ Ub, ∀ c ∈ Z.C, ∀ o : U64, o.val < 4096 → b ≠ wa c o
  disj_ks : ∀ b ∈ Ub, ¬ (ksb.val ≤ b.val ∧ b.val < ksb.val + ksSizeA)

theorem loadWordAtA_eq_loadWordAt (um : Word → Word8) (p : Word) :
    loadWordAtA um p = loadWordAt um p := rfl

theorem specPtr_wa_wordA {frame : U64} {k : Nat} (_hfit : frame.val + 8 * k < 2 ^ 64) :
    specPtr (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) = bufAddr (specPtr frame) k := by
  have hwa : (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).bv = frame.bv + BitVec.ofNat 64 (8 * k) := by
    apply BitVec.eq_of_toNat_eq
    change (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).val = _
    rw [wa_valP, BitVec.toNat_add, BitVec.toNat_ofNat]
    rfl
  unfold specPtr bufAddr wordSize
  rw [hwa, Nat.mul_comm k 8, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * k)) pptrShiftA, ← BitVec.add_assoc]

private theorem specPtr_al8 {b : U64} (hb : Aligned b) : (specPtr b).toNat % 8 = 0 := by
  rw [show (8 : Nat) = 2 ^ 3 from rfl, specPtr_mod b (by omega)]
  exact hb

/-- **Lockstep user-frame word store (`storeWordOffs_frameMemA`)**: writing `w` at `b ∈ Ub` in `s`
and `storeMem um (specPtr b) w.bv` in `um` preserves `FrameMemRelA` AND updates every word in `Ub`
(including any overlapping IPC buffer `Bf` inside `Ub`) in lockstep. -/
theorem storeWordOffs_frameMemA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {OS Ub : Set U64} {s : S} {um : Word → Word8}
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) um)
    (hOS_al : ∀ y ∈ OS, Aligned y)
    {b : U64} (hb : b ∈ Ub) (w : U64) :
    FrameMemRelA Z OS Ub (L.ksb (L.wr s b w)) (L.mem (L.wr s b w)) (storeMem um (specPtr b) w.bv) := by
  have hba : Aligned b := hF.aligned b hb
  have hcap : ∀ y ∈ OS, capAtA (L.mem (L.wr s b w)) y = capAtA (L.mem s) y := by
    intro y hy
    obtain ⟨h1, h2, -, -⟩ := hF.disj_os b hb y hy
    unfold capAtA
    rw [mem_wr_neA hba (hOS_al y hy) h1, mem_wr_neA hba (aligned_wa (hOS_al y hy) 8#u64 (by decide)) h2]
  have hal_b : (specPtr b).toNat % 8 = 0 := specPtr_al8 hba
  refine ⟨hF.aligned, ?_, ?_, hF.disj_os, hF.disj_slots, hF.disj_tcb, hF.disj_sc, ?_⟩
  · intro q hq
    by_cases hqb : q = b
    · subst hqb
      rw [L.mem_wr_same hba, loadWordAtA_eq_loadWordAt, load_store_same]
    · rw [mem_wr_neA hba (hF.aligned q hq) (Ne.symm hqb)]
      have hsp : specPtr q ≠ specPtr b := fun h => hqb (specPtr_inj h)
      have hal_q : (specPtr q).toNat % 8 = 0 := specPtr_al8 (hF.aligned q hq)
      rw [loadWordAtA_eq_loadWordAt, load_store_other um w.bv hal_b hal_q hsp]
      exact hF.agree q hq
  · intro y hy ptr sz r mp s2 asid va hc
    rw [hcap y hy] at hc
    exact hF.frames y hy ptr sz r mp s2 asid va hc
  · rw [L.ksb_wr]; exact hF.disj_ks

/-- Writing a user-frame word `b ∈ Ub` paired with `setUm σ (storeMem um (specPtr b) w.bv)`
preserves `VcpuRelA` (since `VcPage Z.V` is disjoint from `Ub`). -/
theorem VcpuRelA.frame_ub_wrA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {OS Ub : Set U64} {s : S} {σ : State Unit}
    (hV : VcpuRelA (L := L) Z OS Ub s σ)
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) σ.machineState.underlyingMemory)
    (hksFit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {b : U64} (hb : b ∈ Ub) (w : U64) :
    VcpuRelA (L := L) Z OS Ub (L.wr s b w)
      (setUm σ (storeMem σ.machineState.underlyingMemory (specPtr b) w.bv)) := by
  have hba : Aligned b := hF.aligned b hb
  have hne_vc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → b ≠ wa v o := by
    intro v hv o ho hal heq
    exact hV.place.disj_ub b (heq ▸ vcpuHdr_in_vcPage hv ho hal) hb
  have hne_vc0 : ∀ v ∈ Z.V, b ≠ v := by
    intro v hv
    have h0 := hne_vc v hv 0#u64 (by decide) (by decide)
    have hwa0 : wa v 0#u64 = v := by
      apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
    rwa [hwa0] at h0
  have hne_tcb : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → b ≠ wa t o :=
    fun t ht o ho => hF.disj_tcb b hb t ht o ho
  have hcap_os : ∀ y ∈ OS, capAtA (L.mem (L.wr s b w)) y = capAtA (L.mem s) y := by
    intro y hy
    obtain ⟨h1, h2, -, -⟩ := hF.disj_os b hb y hy
    unfold capAtA
    rw [mem_wr_neA hba (hV.place.al_os y hy) h1,
        mem_wr_neA hba (aligned_wa (hV.place.al_os y hy) 8#u64 (by decide)) h2]
  have hcap_sl : ∀ y, IsSlotA Z.th y → capAtA (L.mem (L.wr s b w)) y = capAtA (L.mem s) y := by
    intro y hy
    obtain ⟨h1, h2⟩ := hF.disj_slots b hb y hy
    unfold capAtA
    rw [mem_wr_neA hba (hV.place.al_slot y hy) h1,
        mem_wr_neA hba (aligned_wa (hV.place.al_slot y hy) 8#u64 (by decide)) h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hV.arch, ?_⟩
  · refine ⟨?_, hV.core.back, ?_, ?_⟩
    · intro v hv
      obtain ⟨xv, hkv, htv, hrv⟩ := hV.core.obj v hv
      exact ⟨xv, hkv,
        by rw [mem_wr_neA hba (hV.place.vc_al hv) (hne_vc0 v hv)]; exact htv,
        by rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 24#u64 (by decide)) (hne_vc v hv 24#u64 (by decide) (by decide))]; exact hrv⟩
    · intro t ht
      obtain ⟨xt, hkt, htv, htr⟩ := hV.core.tcb t ht
      exact ⟨xt, hkt,
        by rw [mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3664#u64 (by decide)) (hne_tcb t ht 3664#u64 (by decide))]; exact htv,
        by rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3672#u64 (by decide)) (hne_tcb t ht 3672#u64 (by decide))]; exact htr⟩
    · intro y hy p hc
      rw [hcap_sl y hy] at hc; exact hV.core.cap y hy p hc
  · intro v hv
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 8#u64 (by decide)) (hne_vc v hv 8#u64 (by decide) (by decide))]
    exact hV.owner v hv
  · intro v hv xv hkv
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 16#u64 (by decide)) (hne_vc v hv 16#u64 (by decide) (by decide))]
    exact hV.vppi v hv xv hkv
  · intro v hv xv hkv
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 32#u64 (by decide)) (hne_vc v hv 32#u64 (by decide) (by decide))]
    exact hV.runOff v hv xv hkv
  · intro v hv xv hkv
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 40#u64 (by decide)) (hne_vc v hv 40#u64 (by decide) (by decide))]
    exact hV.runOut v hv xv hkv
  · intro v hv xv hkv j hj
    rw [mem_wr_neA hba (hV.place.vcPage_al (vcpuRegWA_in_vcPage hv hj))
        (hne_vc v hv (vcpuRegOffA j) (by rw [vcpuRegOffA_val hj]; omega)
          (by rw [vcpuRegOffA_val hj]; omega))]
    exact hV.regs v hv xv hkv j hj
  · intro v hv t ht hne
    rw [mem_wr_neA hba (hV.place.vc_al hv) (hne_vc0 v hv)] at ht
    obtain ⟨htT, htv⟩ := hV.bind_v2t v hv t ht hne
    exact ⟨htT, by rw [mem_wr_neA hba (aligned_wa (hV.place.al_t t htT) 3664#u64 (by decide)) (hne_tcb t htT 3664#u64 (by decide))]; exact htv⟩
  · intro t ht v hv hne
    rw [mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3664#u64 (by decide)) (hne_tcb t ht 3664#u64 (by decide))] at hv
    obtain ⟨hvV, hvt⟩ := hV.bind_t2v t ht v hv hne
    exact ⟨hvV, by rw [mem_wr_neA hba (hV.place.vc_al hvV) (hne_vc0 v hvV)]; exact hvt⟩
  · intro v hv c hc hne
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 24#u64 (by decide)) (hne_vc v hv 24#u64 (by decide) (by decide))] at hc
    obtain ⟨hcT, hcv⟩ := hV.run_v2c v hv c hc hne
    exact ⟨hcT, by rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t c hcT) 3672#u64 (by decide)) (hne_tcb c hcT 3672#u64 (by decide))]; exact hcv⟩
  · intro c hc v hv hne
    rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t c hc) 3672#u64 (by decide)) (hne_tcb c hc 3672#u64 (by decide))] at hv
    obtain ⟨hvV, hvc⟩ := hV.run_c2v c hc v hv hne
    exact ⟨hvV, by rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hvV) 24#u64 (by decide)) (hne_vc v hvV 24#u64 (by decide) (by decide))]; exact hvc⟩
  · intro c hc hne
    rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t c hc) 3672#u64 (by decide)) (hne_tcb c hc 3672#u64 (by decide))] at hne
    rw [stA_eq_wa, mem_wr_neA hba (aligned_wa (hV.place.al_t c hc) 3328#u64 (by decide)) (hne_tcb c hc 3328#u64 (by decide))]
    rw [← stA_eq_wa]; exact hV.run_state c hc hne
  · intro t ht hne
    rw [mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3664#u64 (by decide)) (hne_tcb t ht 3664#u64 (by decide))] at hne
    rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3672#u64 (by decide)) (hne_tcb t ht 3672#u64 (by decide))]
    exact hV.bind_run_disj t ht hne
  · intro c hc
    have hnd : L.nodeAt (L.wr s b w) c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD := by
      simp [LawfulStore.nodeAt, L.ksb_wr]
    rw [hnd]
    have hne_nd : b ≠ L.nodeAt s c layout.node.IDLE_THREAD := by
      intro heq
      apply hF.disj_ks b hb
      rw [heq]
      have hval : (L.nodeAt s c layout.node.IDLE_THREAD).val =
          (L.ksb s).val + 223488 + c.val * 4288 + (layout.node.IDLE_THREAD).val := by
        have hk := (L.ksb s).hBounds
        have hc' := c.hBounds
        have hc128 := hCs c hc
        simp only [ksSizeA] at hksFit
        simp [LawfulStore.nodeAt, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
          U64.size_def, U64.numBits, UScalar.size] at hk hc' ⊢
        omega
      rw [hval]
      have hc128 := hCs c hc
      simp only [ksSizeA]
      have hid : (layout.node.IDLE_THREAD).val < 4288 := by unfold layout.node.IDLE_THREAD; decide
      omega
    rw [mem_wr_neA hba (hV.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)) hne_nd]
    have hit := hIdleT c hc
    obtain ⟨h1, h2⟩ := hV.idle_no_vcpu c hc
    exact ⟨by rw [mem_wr_neA hba (aligned_wa (hV.place.al_t _ hit) 3664#u64 (by decide)) (hne_tcb _ hit 3664#u64 (by decide))]; exact h1,
           by rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t _ hit) 3672#u64 (by decide)) (hne_tcb _ hit 3672#u64 (by decide))]; exact h2⟩
  · intro v hv hor
    rw [mem_wr_neA hba (hV.place.vc_al hv) (hne_vc0 v hv),
        mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 24#u64 (by decide)) (hne_vc v hv 24#u64 (by decide) (by decide))] at hor
    obtain ⟨y, hy, hc⟩ := hV.live v hv hor
    exact ⟨y, hy, by rw [hcap_os y hy]; exact hc⟩
  · rw [L.ksb_wr]; exact hV.place

/-! ## `vcpu.sync_vgic_status` loop refinement (`sync_vgic_status_refinesA`) -/

section sync_vgic
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private def syncStepSpec (x : Fl4SpecA64.Vcpu) (gicV3 : Bool)
    (acc : Word × Word × Nat × Bool) (i : Nat) : Word × Word × Nat × Bool :=
  let (elrsr, eisr, valid, pend) := acc
  let (state, hw, eoi) := lrFields (fl4VcpuRegGet x (vrVgicLr0 + i)) gicV3
  if state = 0 ∧ (hw ≠ 0 ∨ eoi = 0) then (elrsr ||| (1 <<< i), eisr, valid, pend)
  else if state = 0 ∧ hw = 0 ∧ eoi ≠ 0 then (elrsr, eisr ||| (1 <<< i), valid, pend)
  else (elrsr, eisr, valid + 1, pend || decide (state = 1))

private theorem u64_shl_one_eq (i : Nat) (hi : i < 64) :
    (1#u64 <<< (⟨BitVec.ofNat 64 i⟩ : U64)) = ok ⟨(1 : Word) <<< i⟩ := by
  have hival : (⟨BitVec.ofNat 64 i⟩ : U64).val = i := by
    change (BitVec.ofNat 64 i).toNat = i
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [u64_shl_ok (by rw [hival]; exact hi), hival]; rfl

private theorem range'_zero_eq_range (n : Nat) : List.range' 0 n = List.range n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [List.range'_concat, ih, Nat.zero_add, Nat.one_mul, List.range_succ]

private theorem sync_vgic_loop_refinesA (s : S) (vc : U64) (x : Fl4SpecA64.Vcpu)
    (lrs : Nat) (hlrs : lrs ≤ 16) (gicV3 : Bool)
    (hregs : ∀ i < lrs, (L.mem s (vcpuRegWA vc (vrVgicLr0 + i))).bv = fl4VcpuRegGet x (vrVgicLr0 + i)) :
    vcpu.sync_vgic_status_loop st s vc ⟨BitVec.ofNat 64 lrs⟩ gicV3 0#u64 0#u64 0#u64 false 0#u64 =
      ok (let res := (List.range lrs).foldl (syncStepSpec x gicV3) (0, 0, 0, false)
          (⟨res.1⟩, ⟨res.2.1⟩, ⟨BitVec.ofNat 64 res.2.2.1⟩, res.2.2.2)) := by
  apply eq_of_spec_fd
  unfold vcpu.sync_vgic_status_loop
  have hlrsv : (⟨BitVec.ofNat 64 lrs⟩ : U64).val = lrs := by
    change (BitVec.ofNat 64 lrs).toNat = lrs
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply loop.spec_decr_nat
    (measure := fun st5 => lrs - st5.2.2.2.2.val)
    (inv := fun st5 =>
      let (elrsr, eisr, valid_lrs, pend, i) := st5
      i.val ≤ lrs ∧ valid_lrs.val ≤ i.val ∧
      (List.range' i.val (lrs - i.val)).foldl (syncStepSpec x gicV3)
        (elrsr.bv, eisr.bv, valid_lrs.val, pend) =
      (List.range lrs).foldl (syncStepSpec x gicV3) (0, 0, 0, false))
  · rintro ⟨elrsrU, eisrU, validU, pend, iU⟩ ⟨hk, hvalid, hinv⟩
    dsimp only at hk hvalid hinv ⊢
    unfold vcpu.sync_vgic_status_loop.body
    by_cases hlt_u : iU < ⟨BitVec.ofNat 64 lrs⟩
    · rw [if_pos hlt_u]
      set k := iU.val
      set elrsr := elrsrU.bv
      set eisr := eisrU.bv
      set valid := validU.val
      have hklt : k < lrs := by
        have : iU.val < (⟨BitVec.ofNat 64 lrs⟩ : U64).val := hlt_u
        rw [hlrsv] at this; exact this
      have hk64 : k < 64 := by omega
      have hiU_eq : iU = ⟨BitVec.ofNat 64 k⟩ := by
        apply UScalar.eq_of_val_eq
        change k = (BitVec.ofNat 64 k).toNat
        rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
      have hvalidU_eq : validU = ⟨BitVec.ofNat 64 valid⟩ := by
        apply UScalar.eq_of_val_eq
        change valid = (BitVec.ofNat 64 valid).toNat
        rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
      have helrsrU_eq : elrsrU = ⟨elrsr⟩ := rfl
      have heisrU_eq : eisrU = ⟨eisr⟩ := rfl
      have hwa_lr : wa fl4_abi.consts.vcpu_reg.VGIC_LR0 iU =
          ⟨BitVec.ofNat 64 (vrVgicLr0 + k)⟩ := by
        apply UScalar.eq_of_val_eq
        rw [wa_valP]
        have h48 : (fl4_abi.consts.vcpu_reg.VGIC_LR0).val = 48 := by
          unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
        rw [h48]
        change (48 + k) % 2 ^ 64 = (BitVec.ofNat 64 (48 + k)).toNat
        rw [BitVec.toNat_ofNat]
      rw [show lift (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 iU) =
            ok (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 iU) from rfl,
          bind_ok, hwa_lr, vcpu_reg_get_eqA s vc (by unfold vrVgicLr0; omega), bind_ok]
      have hlr_bv : (L.mem s (vcpuRegWA vc (vrVgicLr0 + k))).bv = fl4VcpuRegGet x (vrVgicLr0 + k) :=
        hregs k hklt
      set f := lrFields (fl4VcpuRegGet x (vrVgicLr0 + k)) gicV3
      have hfields :
          (if gicV3 then do
            let i2 ← L.mem s (vcpuRegWA vc (vrVgicLr0 + k)) >>> 62#i32
            let i3 ← lift (i2 &&& 3#u64)
            let i4 ← L.mem s (vcpuRegWA vc (vrVgicLr0 + k)) >>> 61#i32
            let i5 ← lift (i4 &&& 1#u64)
            let i6 ← L.mem s (vcpuRegWA vc (vrVgicLr0 + k)) >>> 41#i32
            let i7 ← lift (i6 &&& 1#u64)
            ok (i3, i5, i7)
          else do
            let i2 ← L.mem s (vcpuRegWA vc (vrVgicLr0 + k)) >>> 28#i32
            let i3 ← lift (i2 &&& 3#u64)
            let i4 ← L.mem s (vcpuRegWA vc (vrVgicLr0 + k)) >>> 31#i32
            let i5 ← lift (i4 &&& 1#u64)
            let i6 ← L.mem s (vcpuRegWA vc (vrVgicLr0 + k)) >>> 19#i32
            let i7 ← lift (i6 &&& 1#u64)
            ok (i3, i5, i7)) =
          ok ((⟨f.1⟩ : U64), (⟨f.2.1⟩ : U64), (⟨f.2.2⟩ : U64)) := by
        have hshr : ∀ (u : U64) (sh : I32) (n : Nat) (hsh : 0 ≤ sh.val ∧ sh.val < 64)
            (hn : sh.val.toNat = n), u >>> sh = ok ⟨u.bv >>> n⟩ :=
          fun _ _ _ hsh hn => by rw [u64_shr_i32_ok hsh.1 hsh.2, hn]
        cases gicV3
        · simp only [Bool.false_eq_true, ↓reduceIte, f, lrFields]
          rw [hshr _ 28#i32 28 (by decide) rfl,
              hshr _ 31#i32 31 (by decide) rfl,
              hshr _ 19#i32 19 (by decide) rfl]
          simp only [lift, bind_ok, hlr_bv]; rfl
        · simp only [↓reduceIte, f, lrFields]
          rw [hshr _ 62#i32 62 (by decide) rfl,
              hshr _ 61#i32 61 (by decide) rfl,
              hshr _ 41#i32 41 (by decide) rfl]
          simp only [lift, bind_ok, hlr_bv]; rfl
      rw [hfields, bind_ok]
      set stW := f.1
      set hwW := f.2.1
      set eoiW := f.2.2
      rw [hiU_eq, hvalidU_eq, helrsrU_eq, heisrU_eq]
      change (do
        let (elrsr1, eisr1, valid_lrs1, has_pend1) ←
          if (⟨stW⟩ : U64) = 0#u64 then
            if (⟨hwW⟩ : U64) != 0#u64 then do
              let i2 ← 1#u64 <<< (⟨BitVec.ofNat 64 k⟩ : U64)
              let elrsr2 ← lift ((⟨elrsr⟩ : U64) ||| i2)
              ok (elrsr2, (⟨eisr⟩ : U64), (⟨BitVec.ofNat 64 valid⟩ : U64), pend)
            else if (⟨eoiW⟩ : U64) = 0#u64 then do
              let i2 ← 1#u64 <<< (⟨BitVec.ofNat 64 k⟩ : U64)
              let elrsr2 ← lift ((⟨elrsr⟩ : U64) ||| i2)
              ok (elrsr2, (⟨eisr⟩ : U64), (⟨BitVec.ofNat 64 valid⟩ : U64), pend)
            else do
              let (i2, i3, b) ←
                if (⟨stW⟩ : U64) = 0#u64 then
                  if (⟨hwW⟩ : U64) = 0#u64 then
                    if (⟨eoiW⟩ : U64) != 0#u64 then do
                      let i4 ← 1#u64 <<< (⟨BitVec.ofNat 64 k⟩ : U64)
                      let eisr2 ← lift ((⟨eisr⟩ : U64) ||| i4)
                      ok (eisr2, (⟨BitVec.ofNat 64 valid⟩ : U64), pend)
                    else do
                      let valid_lrs2 ← (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64
                      let b1 ← if (⟨stW⟩ : U64) = 1#u64 then ok true else ok pend
                      ok ((⟨eisr⟩ : U64), valid_lrs2, b1)
                  else do
                    let valid_lrs2 ← (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64
                    let b1 ← if (⟨stW⟩ : U64) = 1#u64 then ok true else ok pend
                    ok ((⟨eisr⟩ : U64), valid_lrs2, b1)
                else do
                  let valid_lrs2 ← (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64
                  let b1 ← if (⟨stW⟩ : U64) = 1#u64 then ok true else ok pend
                  ok ((⟨eisr⟩ : U64), valid_lrs2, b1)
              ok ((⟨elrsr⟩ : U64), i2, i3, b)
          else do
            let (i2, i3, b) ←
              if (⟨stW⟩ : U64) = 0#u64 then
                if (⟨hwW⟩ : U64) = 0#u64 then
                  if (⟨eoiW⟩ : U64) != 0#u64 then do
                    let i4 ← 1#u64 <<< (⟨BitVec.ofNat 64 k⟩ : U64)
                    let eisr2 ← lift ((⟨eisr⟩ : U64) ||| i4)
                    ok (eisr2, (⟨BitVec.ofNat 64 valid⟩ : U64), pend)
                  else do
                    let valid_lrs2 ← (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64
                    let b1 ← if (⟨stW⟩ : U64) = 1#u64 then ok true else ok pend
                    ok ((⟨eisr⟩ : U64), valid_lrs2, b1)
                else do
                  let valid_lrs2 ← (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64
                  let b1 ← if (⟨stW⟩ : U64) = 1#u64 then ok true else ok pend
                  ok ((⟨eisr⟩ : U64), valid_lrs2, b1)
              else do
                let valid_lrs2 ← (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64
                let b1 ← if (⟨stW⟩ : U64) = 1#u64 then ok true else ok pend
                ok ((⟨eisr⟩ : U64), valid_lrs2, b1)
            ok ((⟨elrsr⟩ : U64), i2, i3, b)
        let i2 ← (⟨BitVec.ofNat 64 k⟩ : U64) + 1#u64
        ok (ControlFlow.cont (elrsr1, eisr1, valid_lrs1, has_pend1, i2))) ⦃ _ ⦄
      have hstep_body :
          let next := syncStepSpec x gicV3 (elrsr, eisr, valid, pend) k
          (if (⟨stW⟩ : U64) = 0#u64 then
            if (⟨hwW⟩ : U64) != 0#u64 then do
              let i2 ← 1#u64 <<< (⟨BitVec.ofNat 64 k⟩ : U64)
              let elrsr2 ← lift ((⟨elrsr⟩ : U64) ||| i2)
              ok (elrsr2, (⟨eisr⟩ : U64), (⟨BitVec.ofNat 64 valid⟩ : U64), pend)
            else if (⟨eoiW⟩ : U64) = 0#u64 then do
              let i2 ← 1#u64 <<< (⟨BitVec.ofNat 64 k⟩ : U64)
              let elrsr2 ← lift ((⟨elrsr⟩ : U64) ||| i2)
              ok (elrsr2, (⟨eisr⟩ : U64), (⟨BitVec.ofNat 64 valid⟩ : U64), pend)
            else do
              let (i2, i3, b) ←
                if (⟨stW⟩ : U64) = 0#u64 then
                  if (⟨hwW⟩ : U64) = 0#u64 then
                    if (⟨eoiW⟩ : U64) != 0#u64 then do
                      let i4 ← 1#u64 <<< (⟨BitVec.ofNat 64 k⟩ : U64)
                      let eisr2 ← lift ((⟨eisr⟩ : U64) ||| i4)
                      ok (eisr2, (⟨BitVec.ofNat 64 valid⟩ : U64), pend)
                    else do
                      let valid_lrs2 ← (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64
                      let b1 ← if (⟨stW⟩ : U64) = 1#u64 then ok true else ok pend
                      ok ((⟨eisr⟩ : U64), valid_lrs2, b1)
                  else do
                    let valid_lrs2 ← (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64
                    let b1 ← if (⟨stW⟩ : U64) = 1#u64 then ok true else ok pend
                    ok ((⟨eisr⟩ : U64), valid_lrs2, b1)
                else do
                  let valid_lrs2 ← (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64
                  let b1 ← if (⟨stW⟩ : U64) = 1#u64 then ok true else ok pend
                  ok ((⟨eisr⟩ : U64), valid_lrs2, b1)
              ok ((⟨elrsr⟩ : U64), i2, i3, b)
          else do
            let (i2, i3, b) ←
              if (⟨stW⟩ : U64) = 0#u64 then
                if (⟨hwW⟩ : U64) = 0#u64 then
                  if (⟨eoiW⟩ : U64) != 0#u64 then do
                    let i4 ← 1#u64 <<< (⟨BitVec.ofNat 64 k⟩ : U64)
                    let eisr2 ← lift ((⟨eisr⟩ : U64) ||| i4)
                    ok (eisr2, (⟨BitVec.ofNat 64 valid⟩ : U64), pend)
                  else do
                    let valid_lrs2 ← (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64
                    let b1 ← if (⟨stW⟩ : U64) = 1#u64 then ok true else ok pend
                    ok ((⟨eisr⟩ : U64), valid_lrs2, b1)
                else do
                  let valid_lrs2 ← (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64
                  let b1 ← if (⟨stW⟩ : U64) = 1#u64 then ok true else ok pend
                  ok ((⟨eisr⟩ : U64), valid_lrs2, b1)
              else do
                let valid_lrs2 ← (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64
                let b1 ← if (⟨stW⟩ : U64) = 1#u64 then ok true else ok pend
                ok ((⟨eisr⟩ : U64), valid_lrs2, b1)
            ok ((⟨elrsr⟩ : U64), i2, i3, b)) =
          ok ((⟨next.1⟩ : U64), (⟨next.2.1⟩ : U64), (⟨BitVec.ofNat 64 next.2.2.1⟩ : U64), next.2.2.2) ∧
          next.2.2.1 ≤ k + 1 := by
        have hadd_v : (⟨BitVec.ofNat 64 valid⟩ : U64) + 1#u64 = ok ⟨BitVec.ofNat 64 (valid + 1)⟩ := by
          have hv_val : (⟨BitVec.ofNat 64 valid⟩ : U64).val = valid := by
            change (BitVec.ofNat 64 valid).toNat = valid
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have hlt : (⟨BitVec.ofNat 64 valid⟩ : U64).val + (1#u64 : U64).val < 2 ^ 64 := by
            rw [hv_val]; change _ + 1 < _; omega
          rw [u64_add_ok hlt, hv_val]; rfl
        unfold syncStepSpec
        dsimp only [stW, hwW, eoiW]
        set rhsStep :=
          if f.1 = 0 ∧ (f.2.1 ≠ 0 ∨ f.2.2 = 0) then (elrsr ||| (1 <<< k), eisr, valid, pend)
          else if f.1 = 0 ∧ f.2.1 = 0 ∧ f.2.2 ≠ 0 then (elrsr, eisr ||| (1 <<< k), valid, pend)
          else (elrsr, eisr, valid + 1, pend || decide (f.1 = 1))
        change (if (⟨f.1⟩ : U64) = 0#u64 then _ else _) =
          ok ((⟨rhsStep.1⟩ : U64), (⟨rhsStep.2.1⟩ : U64), (⟨BitVec.ofNat 64 rhsStep.2.2.1⟩ : U64), rhsStep.2.2.2) ∧
          rhsStep.2.2.1 ≤ k + 1
        by_cases hst0 : f.1 = 0
        · have hst0' : (⟨f.1⟩ : U64) = 0#u64 := u64_eq_of_bv_eq hst0
          rw [if_pos hst0']
          by_cases hhw0 : f.2.1 = 0
          · have hhw0' : (⟨f.2.1⟩ : U64) = 0#u64 := u64_eq_of_bv_eq hhw0
            have hhw0b : ((⟨f.2.1⟩ : U64) != 0#u64) = false := by rw [hhw0']; decide
            rw [if_neg (by rw [hhw0b]; decide)]
            by_cases heoi0 : f.2.2 = 0
            · have heoi0' : (⟨f.2.2⟩ : U64) = 0#u64 := u64_eq_of_bv_eq heoi0
              have hrhs : rhsStep = (elrsr ||| (1 <<< k), eisr, valid, pend) := if_pos ⟨hst0, Or.inr heoi0⟩
              rw [if_pos heoi0', hrhs, u64_shl_one_eq k hk64, bind_ok]
              simp only [lift, bind_ok]
              exact ⟨rfl, by omega⟩
            · have heoi0' : (⟨f.2.2⟩ : U64) ≠ 0#u64 := fun h => heoi0 (congrArg UScalar.bv h)
              have hrhs : rhsStep = (elrsr, eisr ||| (1 <<< k), valid, pend) := by
                change (if f.1 = 0 ∧ (f.2.1 ≠ 0 ∨ f.2.2 = 0) then _ else _) = _
                rw [if_neg (fun h => h.2.elim (fun h1 => h1 hhw0) heoi0), if_pos ⟨hst0, hhw0, heoi0⟩]
              rw [if_neg heoi0', if_pos hst0', if_pos hhw0', if_pos (bne_iff_ne.2 heoi0'),
                  hrhs, u64_shl_one_eq k hk64, bind_ok]
              simp only [lift, bind_ok]
              exact ⟨rfl, by omega⟩
          · have hhw0' : (⟨f.2.1⟩ : U64) ≠ 0#u64 := fun h => hhw0 (congrArg UScalar.bv h)
            have hrhs : rhsStep = (elrsr ||| (1 <<< k), eisr, valid, pend) := if_pos ⟨hst0, Or.inl hhw0⟩
            rw [if_pos (bne_iff_ne.2 hhw0'), hrhs, u64_shl_one_eq k hk64, bind_ok]
            simp only [lift, bind_ok]
            exact ⟨rfl, by omega⟩
        · have hst0' : (⟨f.1⟩ : U64) ≠ 0#u64 := fun h => hst0 (congrArg UScalar.bv h)
          have hrhs : rhsStep = (elrsr, eisr, valid + 1, pend || decide (f.1 = 1)) := by
            change (if f.1 = 0 ∧ (f.2.1 ≠ 0 ∨ f.2.2 = 0) then _ else _) = _
            rw [if_neg (fun h => hst0 h.1), if_neg (fun h => hst0 h.1)]
          rw [if_neg hst0', if_neg hst0', hrhs, hadd_v, bind_ok]
          by_cases hst1 : f.1 = 1
          · have hst1' : (⟨f.1⟩ : U64) = 1#u64 := u64_eq_of_bv_eq hst1
            rw [if_pos hst1', bind_ok, bind_ok, decide_eq_true hst1, Bool.or_true]
            exact ⟨rfl, by dsimp only; omega⟩
          · have hst1' : (⟨f.1⟩ : U64) ≠ 1#u64 := fun h => hst1 (congrArg UScalar.bv h)
            rw [if_neg hst1', bind_ok, bind_ok, decide_eq_false hst1, Bool.or_false]
            exact ⟨rfl, by dsimp only; omega⟩
      obtain ⟨hbody, hval_next⟩ := hstep_body
      rw [hbody, bind_ok]
      have hkv : (⟨BitVec.ofNat 64 k⟩ : U64).val = k := by
        change (BitVec.ofNat 64 k).toNat = k
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hadd_k : (⟨BitVec.ofNat 64 k⟩ : U64) + 1#u64 = ok ⟨BitVec.ofNat 64 (k + 1)⟩ := by
        have hlt : (⟨BitVec.ofNat 64 k⟩ : U64).val + (1#u64 : U64).val < 2 ^ 64 := by
          rw [hkv]; change _ + 1 < _; omega
        rw [u64_add_ok hlt, hkv]; rfl
      change (do
        let i2 ← (⟨BitVec.ofNat 64 k⟩ : U64) + 1#u64
        ok (ControlFlow.cont (
          (⟨(syncStepSpec x gicV3 (elrsr, eisr, valid, pend) k).1⟩ : U64),
          (⟨(syncStepSpec x gicV3 (elrsr, eisr, valid, pend) k).2.1⟩ : U64),
          (⟨BitVec.ofNat 64 (syncStepSpec x gicV3 (elrsr, eisr, valid, pend) k).2.2.1⟩ : U64),
          (syncStepSpec x gicV3 (elrsr, eisr, valid, pend) k).2.2.2, i2))) ⦃ _ ⦄
      rw [hadd_k, bind_ok, WP.spec_ok]
      have hk1v : (⟨BitVec.ofNat 64 (k + 1)⟩ : U64).val = k + 1 := by
        change (BitVec.ofNat 64 (k + 1)).toNat = k + 1
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hnv : (⟨BitVec.ofNat 64 (syncStepSpec x gicV3 (elrsr, eisr, valid, pend) k).2.2.1⟩ : U64).val =
          (syncStepSpec x gicV3 (elrsr, eisr, valid, pend) k).2.2.1 := by
        change (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨by rw [hk1v]; omega, by rw [hnv, hk1v]; exact hval_next, ?_⟩, by rw [hk1v]; omega⟩
      rw [hk1v, hnv]
      have hrange : List.range' k (lrs - k) = k :: List.range' (k + 1) (lrs - (k + 1)) := by
        have hm : lrs - k = (lrs - (k + 1)) + 1 := by omega
        rw [hm, List.range'_succ]
      rw [← hinv, hrange, List.foldl_cons]
    · rw [if_neg hlt_u, WP.spec_ok]
      have hkeq : iU.val = lrs := by
        have : ¬ (iU.val < (⟨BitVec.ofNat 64 lrs⟩ : U64).val) := hlt_u
        rw [hlrsv] at this; omega
      rw [hkeq, Nat.sub_self, List.range'_zero, List.foldl_nil] at hinv
      have h1 : elrsrU = ⟨((List.range lrs).foldl (syncStepSpec x gicV3) (0, 0, 0, false)).1⟩ := by
        apply u64_eq_of_bv_eq; exact congrArg Prod.fst hinv
      have h2 : eisrU = ⟨((List.range lrs).foldl (syncStepSpec x gicV3) (0, 0, 0, false)).2.1⟩ := by
        apply u64_eq_of_bv_eq; exact congrArg (fun p => p.2.1) hinv
      have h3 : validU = ⟨BitVec.ofNat 64 ((List.range lrs).foldl (syncStepSpec x gicV3) (0, 0, 0, false)).2.2.1⟩ := by
        apply UScalar.eq_of_val_eq
        have hv := congrArg (fun p => p.2.2.1) hinv
        rw [← hv]
        change validU.val = (BitVec.ofNat 64 validU.val).toNat
        rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
      have h4 : pend = ((List.range lrs).foldl (syncStepSpec x gicV3) (0, 0, 0, false)).2.2.2 :=
        congrArg (fun p => p.2.2.2) hinv
      simp only [h1, h2, h3, h4]
  · refine ⟨by change 0 ≤ lrs; omega, by change 0 ≤ 0; omega, ?_⟩
    change (List.range' 0 (lrs - 0)).foldl (syncStepSpec x gicV3) (0, 0, 0, false) = _
    rw [Nat.sub_zero, range'_zero_eq_range]

private def misrBit (b : Nat) (c : Bool) : Word := if c then (1 : Word) <<< b else 0

private def calcMisrSpec (eisrW hcrW vmcrW : Word) (valid : Nat) (pend : Bool) : Word :=
  misrBit 0 (eisrW ≠ 0) ||| misrBit 1 (hcrW &&& 2 ≠ 0 ∧ valid ≤ 1) |||
  misrBit 2 (hcrW &&& 4 ≠ 0 ∧ (hcrW >>> 27) &&& 0x1f ≠ 0) ||| misrBit 3 (hcrW &&& 8 ≠ 0 ∧ ¬pend) |||
  misrBit 4 (hcrW &&& 16 ≠ 0 ∧ vmcrW &&& 1 ≠ 0) ||| misrBit 5 (hcrW &&& 32 ≠ 0 ∧ vmcrW &&& 1 = 0) |||
  misrBit 6 (hcrW &&& 64 ≠ 0 ∧ vmcrW &&& 2 ≠ 0) ||| misrBit 7 (hcrW &&& 128 ≠ 0 ∧ vmcrW &&& 2 = 0)

private theorem u64_or_bit_true (m : Word) (sh : Nat) {p : Prop} [Decidable p] (hp : p) :
    ((⟨m⟩ : U64) ||| ⟨(1 : Word) <<< sh⟩) = ⟨m ||| misrBit sh (decide p)⟩ := by
  apply u64_eq_of_bv_eq; unfold misrBit; rw [decide_eq_true hp]; rfl

private theorem u64_or_bit_false (m : Word) (sh : Nat) {p : Prop} [Decidable p] (hp : ¬p) :
    (⟨m⟩ : U64) = ⟨m ||| misrBit sh (decide p)⟩ := by
  apply u64_eq_of_bv_eq; unfold misrBit; rw [decide_eq_false hp]; exact BitVec.or_zero.symm

private theorem calcMisr_bind_eqA {α : Type} (eisrW hcrW vmcrW : Word) (valid : Nat) (hvalid : valid ≤ 16)
    (pend : Bool) (k : U64 → Result α) :
    (do
      let misr ← if (⟨eisrW⟩ : U64) != 0#u64 then do
        let i ← 1#u64 <<< 0#i32; ok (0#u64 ||| i) else ok 0#u64
      let i ← 1#u64 <<< 1#i32
      let i1 ← lift ((⟨hcrW⟩ : U64) &&& i)
      let misr1 ← if i1 != 0#u64 then if (⟨BitVec.ofNat 64 valid⟩ : U64) <= 1#u64 then ok (misr ||| i) else ok misr else ok misr
      let i2 ← 1#u64 <<< 2#i32
      let i3 ← lift ((⟨hcrW⟩ : U64) &&& i2)
      let misr2 ← if i3 != 0#u64 then do
        let i4 ← (⟨hcrW⟩ : U64) >>> 27#i32
        let i5 ← lift (i4 &&& 31#u64)
        if i5 != 0#u64 then ok (misr1 ||| i2) else ok misr1 else ok misr1
      let i4 ← 1#u64 <<< 3#i32
      let i5 ← lift ((⟨hcrW⟩ : U64) &&& i4)
      let misr3 ← if i5 != 0#u64 then if pend then ok misr2 else ok (misr2 ||| i4) else ok misr2
      let i6 ← 1#u64 <<< 4#i32
      let i7 ← lift ((⟨hcrW⟩ : U64) &&& i6)
      let misr4 ← if i7 != 0#u64 then do
        let i8 ← 1#u64 <<< 0#i32
        let i9 ← lift ((⟨vmcrW⟩ : U64) &&& i8)
        if i9 != 0#u64 then ok (misr3 ||| i6) else ok misr3 else ok misr3
      let i8 ← 1#u64 <<< 5#i32
      let i9 ← lift ((⟨hcrW⟩ : U64) &&& i8)
      let misr5 ← if i9 != 0#u64 then do
        let i10 ← 1#u64 <<< 0#i32
        let i11 ← lift ((⟨vmcrW⟩ : U64) &&& i10)
        if i11 = 0#u64 then ok (misr4 ||| i8) else ok misr4 else ok misr4
      let i10 ← 1#u64 <<< 6#i32
      let i11 ← lift ((⟨hcrW⟩ : U64) &&& i10)
      let misr6 ← if i11 != 0#u64 then do
        let i12 ← lift ((⟨vmcrW⟩ : U64) &&& i)
        if i12 != 0#u64 then ok (misr5 ||| i10) else ok misr5 else ok misr5
      let i12 ← 1#u64 <<< 7#i32
      let i13 ← lift ((⟨hcrW⟩ : U64) &&& i12)
      let misr7 ← if i13 != 0#u64 then do
        let i14 ← lift ((⟨vmcrW⟩ : U64) &&& i)
        if i14 = 0#u64 then ok (misr6 ||| i12) else ok misr6 else ok misr6
      k misr7) = k ⟨calcMisrSpec eisrW hcrW vmcrW valid pend⟩ := by
  have hshl : ∀ (k : I32) (n : Nat) (hk : 0 ≤ k.val ∧ k.val < 64) (hn : k.val.toNat = n),
      (1#u64 <<< k) = ok ⟨(1 : Word) <<< n⟩ :=
    fun _ _ hk hn => by rw [u64_shl_i32_ok hk.1 hk.2, hn]; rfl
  have hshr27 : (⟨hcrW⟩ : U64) >>> 27#i32 = ok ⟨hcrW >>> 27⟩ :=
    u64_shr_i32_ok (by decide) (by decide)
  have hval_le1 : ((⟨BitVec.ofNat 64 valid⟩ : U64) ≤ 1#u64) ↔ (valid ≤ 1) := by
    change (BitVec.ofNat 64 valid).toNat ≤ 1 ↔ valid ≤ 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb0 : (if (⟨eisrW⟩ : U64) != 0#u64 then do let i ← 1#u64 <<< 0#i32; ok (0#u64 ||| i) else ok 0#u64) =
      ok ⟨misrBit 0 (eisrW ≠ 0)⟩ := by
    by_cases h : eisrW ≠ 0
    · rw [if_pos (bne_iff_ne.2 (fun e => h (congrArg UScalar.bv e))), hshl 0#i32 0 (by decide) rfl, bind_ok]
      congr 1; apply u64_eq_of_bv_eq; unfold misrBit; rw [decide_eq_true h]; exact BitVec.zero_or
    · have hf : ((⟨eisrW⟩ : U64) != 0#u64) = false := by
        rw [bne_eq_false_iff_eq]; exact u64_eq_of_bv_eq (not_not.1 h)
      rw [if_neg (by rw [hf]; decide)]
      congr 1; apply u64_eq_of_bv_eq; unfold misrBit; rw [decide_eq_false h]; rfl
  rw [hb0, bind_ok]
  unfold calcMisrSpec
  generalize misrBit 0 (eisrW ≠ 0) = m0
  rw [hshl 1#i32 1 (by decide) rfl, bind_ok]
  rw [show lift ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩) = ok ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩) from rfl, bind_ok]
  have h1 : (if (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩) != 0#u64) then
      if (⟨BitVec.ofNat 64 valid⟩ : U64) <= 1#u64 then ok ((⟨m0⟩ : U64) ||| ⟨(1 : Word) <<< 1⟩) else ok (⟨m0⟩ : U64)
      else ok (⟨m0⟩ : U64)) = ok ⟨m0 ||| misrBit 1 (hcrW &&& 2 ≠ 0 ∧ valid ≤ 1)⟩ := by
    by_cases c1 : hcrW &&& 2 ≠ 0
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩) != 0#u64) = true :=
        bne_iff_ne.2 (fun e => c1 (congrArg UScalar.bv e))
      rw [if_pos c1']
      by_cases c2 : valid ≤ 1
      · rw [if_pos (hval_le1.2 c2)]; congr 1; exact u64_or_bit_true m0 1 ⟨c1, c2⟩
      · rw [if_neg (mt hval_le1.1 c2)]; congr 1; exact u64_or_bit_false m0 1 (fun h => c2 h.2)
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩) != 0#u64) = false := by
        rw [bne_eq_false_iff_eq]; exact u64_eq_of_bv_eq (not_not.1 c1)
      rw [if_neg (by rw [c1']; decide)]; congr 1; exact u64_or_bit_false m0 1 (fun h => c1 h.1)
  rw [h1, bind_ok]
  generalize m0 ||| misrBit 1 (hcrW &&& 2 ≠ 0 ∧ valid ≤ 1) = m1
  rw [hshl 2#i32 2 (by decide) rfl, bind_ok]
  rw [show lift ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 2⟩) = ok ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 2⟩) from rfl, bind_ok]
  have h2 : (if (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 2⟩) != 0#u64) then do
      let i4 ← (⟨hcrW⟩ : U64) >>> 27#i32
      let i5 ← lift (i4 &&& 31#u64)
      if i5 != 0#u64 then ok ((⟨m1⟩ : U64) ||| ⟨(1 : Word) <<< 2⟩) else ok (⟨m1⟩ : U64)
      else ok (⟨m1⟩ : U64)) = ok ⟨m1 ||| misrBit 2 (hcrW &&& 4 ≠ 0 ∧ (hcrW >>> 27) &&& 0x1f ≠ 0)⟩ := by
    by_cases c1 : hcrW &&& 4 ≠ 0
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 2⟩) != 0#u64) = true :=
        bne_iff_ne.2 (fun e => c1 (congrArg UScalar.bv e))
      rw [if_pos c1', hshr27, bind_ok]; rw [show lift ((⟨hcrW >>> 27⟩ : U64) &&& 31#u64) = ok ((⟨hcrW >>> 27⟩ : U64) &&& 31#u64) from rfl, bind_ok]
      by_cases c2 : (hcrW >>> 27) &&& 0x1f ≠ 0
      · rw [if_pos (bne_iff_ne.2 (fun e => c2 (congrArg UScalar.bv e)))]
        congr 1; exact u64_or_bit_true m1 2 ⟨c1, c2⟩
      · have c2' : (((⟨hcrW >>> 27⟩ : U64) &&& 31#u64) != 0#u64) = false := by
          rw [bne_eq_false_iff_eq]; exact u64_eq_of_bv_eq (not_not.1 c2)
        rw [if_neg (by rw [c2']; decide)]; congr 1; exact u64_or_bit_false m1 2 (fun h => c2 h.2)
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 2⟩) != 0#u64) = false := by
        rw [bne_eq_false_iff_eq]; exact u64_eq_of_bv_eq (not_not.1 c1)
      rw [if_neg (by rw [c1']; decide)]; congr 1; exact u64_or_bit_false m1 2 (fun h => c1 h.1)
  rw [h2, bind_ok]
  generalize m1 ||| misrBit 2 (hcrW &&& 4 ≠ 0 ∧ (hcrW >>> 27) &&& 0x1f ≠ 0) = m2
  rw [hshl 3#i32 3 (by decide) rfl, bind_ok]
  rw [show lift ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 3⟩) = ok ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 3⟩) from rfl, bind_ok]
  have h3 : (if (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 3⟩) != 0#u64) then
      if pend then ok (⟨m2⟩ : U64) else ok ((⟨m2⟩ : U64) ||| ⟨(1 : Word) <<< 3⟩) else ok (⟨m2⟩ : U64)) =
      ok ⟨m2 ||| misrBit 3 (hcrW &&& 8 ≠ 0 ∧ ¬pend)⟩ := by
    by_cases c1 : hcrW &&& 8 ≠ 0
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 3⟩) != 0#u64) = true :=
        bne_iff_ne.2 (fun e => c1 (congrArg UScalar.bv e))
      rw [if_pos c1']
      cases pend
      · rw [if_neg (by decide)]; congr 1; exact u64_or_bit_true m2 3 ⟨c1, by decide⟩
      · rw [if_pos rfl]; congr 1; exact u64_or_bit_false m2 3 (fun h => h.2 rfl)
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 3⟩) != 0#u64) = false := by
        rw [bne_eq_false_iff_eq]; exact u64_eq_of_bv_eq (not_not.1 c1)
      rw [if_neg (by rw [c1']; decide)]; congr 1; exact u64_or_bit_false m2 3 (fun h => c1 h.1)
  rw [h3, bind_ok]
  generalize m2 ||| misrBit 3 (hcrW &&& 8 ≠ 0 ∧ ¬pend) = m3
  rw [hshl 4#i32 4 (by decide) rfl, bind_ok]
  rw [show lift ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 4⟩) = ok ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 4⟩) from rfl, bind_ok]
  have h4 : (if (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 4⟩) != 0#u64) then do
      let i8 ← 1#u64 <<< 0#i32
      let i9 ← lift ((⟨vmcrW⟩ : U64) &&& i8)
      if i9 != 0#u64 then ok ((⟨m3⟩ : U64) ||| ⟨(1 : Word) <<< 4⟩) else ok (⟨m3⟩ : U64) else ok (⟨m3⟩ : U64)) =
      ok ⟨m3 ||| misrBit 4 (hcrW &&& 16 ≠ 0 ∧ vmcrW &&& 1 ≠ 0)⟩ := by
    by_cases c1 : hcrW &&& 16 ≠ 0
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 4⟩) != 0#u64) = true :=
        bne_iff_ne.2 (fun e => c1 (congrArg UScalar.bv e))
      rw [if_pos c1', hshl 0#i32 0 (by decide) rfl, bind_ok]; rw [show lift ((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 0⟩) = ok ((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 0⟩) from rfl, bind_ok]
      by_cases c2 : vmcrW &&& 1 ≠ 0
      · rw [if_pos (bne_iff_ne.2 (fun e => c2 (congrArg UScalar.bv e)))]
        congr 1; exact u64_or_bit_true m3 4 ⟨c1, c2⟩
      · have c2' : (((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 0⟩) != 0#u64) = false := by
          rw [bne_eq_false_iff_eq]; exact u64_eq_of_bv_eq (not_not.1 c2)
        rw [if_neg (by rw [c2']; decide)]; congr 1; exact u64_or_bit_false m3 4 (fun h => c2 h.2)
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 4⟩) != 0#u64) = false := by
        rw [bne_eq_false_iff_eq]; exact u64_eq_of_bv_eq (not_not.1 c1)
      rw [if_neg (by rw [c1']; decide)]; congr 1; exact u64_or_bit_false m3 4 (fun h => c1 h.1)
  rw [h4, bind_ok]
  generalize m3 ||| misrBit 4 (hcrW &&& 16 ≠ 0 ∧ vmcrW &&& 1 ≠ 0) = m4
  rw [hshl 5#i32 5 (by decide) rfl, bind_ok]
  rw [show lift ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 5⟩) = ok ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 5⟩) from rfl, bind_ok]
  have h5 : (if (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 5⟩) != 0#u64) then do
      let i10 ← 1#u64 <<< 0#i32
      let i11 ← lift ((⟨vmcrW⟩ : U64) &&& i10)
      if i11 = 0#u64 then ok ((⟨m4⟩ : U64) ||| ⟨(1 : Word) <<< 5⟩) else ok (⟨m4⟩ : U64) else ok (⟨m4⟩ : U64)) =
      ok ⟨m4 ||| misrBit 5 (hcrW &&& 32 ≠ 0 ∧ vmcrW &&& 1 = 0)⟩ := by
    by_cases c1 : hcrW &&& 32 ≠ 0
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 5⟩) != 0#u64) = true :=
        bne_iff_ne.2 (fun e => c1 (congrArg UScalar.bv e))
      rw [if_pos c1', hshl 0#i32 0 (by decide) rfl, bind_ok]; rw [show lift ((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 0⟩) = ok ((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 0⟩) from rfl, bind_ok]
      by_cases c2 : vmcrW &&& 1 = 0
      · rw [if_pos (u64_eq_of_bv_eq (show (((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 0⟩) : U64).bv = (0#u64 : U64).bv from c2))]
        congr 1; exact u64_or_bit_true m4 5 ⟨c1, c2⟩
      · rw [if_neg (fun e => c2 (congrArg UScalar.bv e))]; congr 1; exact u64_or_bit_false m4 5 (fun h => c2 h.2)
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 5⟩) != 0#u64) = false := by
        rw [bne_eq_false_iff_eq]; exact u64_eq_of_bv_eq (not_not.1 c1)
      rw [if_neg (by rw [c1']; decide)]; congr 1; exact u64_or_bit_false m4 5 (fun h => c1 h.1)
  rw [h5, bind_ok]
  generalize m4 ||| misrBit 5 (hcrW &&& 32 ≠ 0 ∧ vmcrW &&& 1 = 0) = m5
  rw [hshl 6#i32 6 (by decide) rfl, bind_ok]
  rw [show lift ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 6⟩) = ok ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 6⟩) from rfl, bind_ok]
  have h6 : (if (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 6⟩) != 0#u64) then do
      let i12 ← lift ((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩)
      if i12 != 0#u64 then ok ((⟨m5⟩ : U64) ||| ⟨(1 : Word) <<< 6⟩) else ok (⟨m5⟩ : U64) else ok (⟨m5⟩ : U64)) =
      ok ⟨m5 ||| misrBit 6 (hcrW &&& 64 ≠ 0 ∧ vmcrW &&& 2 ≠ 0)⟩ := by
    by_cases c1 : hcrW &&& 64 ≠ 0
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 6⟩) != 0#u64) = true :=
        bne_iff_ne.2 (fun e => c1 (congrArg UScalar.bv e))
      rw [if_pos c1']; rw [show lift ((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩) = ok ((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩) from rfl, bind_ok]
      by_cases c2 : vmcrW &&& 2 ≠ 0
      · rw [if_pos (bne_iff_ne.2 (fun e => c2 (congrArg UScalar.bv e)))]
        congr 1; exact u64_or_bit_true m5 6 ⟨c1, c2⟩
      · have c2' : (((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩) != 0#u64) = false := by
          rw [bne_eq_false_iff_eq]; exact u64_eq_of_bv_eq (not_not.1 c2)
        rw [if_neg (by rw [c2']; decide)]; congr 1; exact u64_or_bit_false m5 6 (fun h => c2 h.2)
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 6⟩) != 0#u64) = false := by
        rw [bne_eq_false_iff_eq]; exact u64_eq_of_bv_eq (not_not.1 c1)
      rw [if_neg (by rw [c1']; decide)]; congr 1; exact u64_or_bit_false m5 6 (fun h => c1 h.1)
  rw [h6, bind_ok]
  generalize m5 ||| misrBit 6 (hcrW &&& 64 ≠ 0 ∧ vmcrW &&& 2 ≠ 0) = m6
  rw [hshl 7#i32 7 (by decide) rfl, bind_ok]
  rw [show lift ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 7⟩) = ok ((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 7⟩) from rfl, bind_ok]
  have h7 : (if (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 7⟩) != 0#u64) then do
      let i14 ← lift ((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩)
      if i14 = 0#u64 then ok ((⟨m6⟩ : U64) ||| ⟨(1 : Word) <<< 7⟩) else ok (⟨m6⟩ : U64) else ok (⟨m6⟩ : U64)) =
      ok ⟨m6 ||| misrBit 7 (hcrW &&& 128 ≠ 0 ∧ vmcrW &&& 2 = 0)⟩ := by
    by_cases c1 : hcrW &&& 128 ≠ 0
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 7⟩) != 0#u64) = true :=
        bne_iff_ne.2 (fun e => c1 (congrArg UScalar.bv e))
      rw [if_pos c1']; rw [show lift ((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩) = ok ((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩) from rfl, bind_ok]
      by_cases c2 : vmcrW &&& 2 = 0
      · rw [if_pos (u64_eq_of_bv_eq (show (((⟨vmcrW⟩ : U64) &&& ⟨(1 : Word) <<< 1⟩) : U64).bv = (0#u64 : U64).bv from c2))]
        congr 1; exact u64_or_bit_true m6 7 ⟨c1, c2⟩
      · rw [if_neg (fun e => c2 (congrArg UScalar.bv e))]; congr 1; exact u64_or_bit_false m6 7 (fun h => c2 h.2)
    · have c1' : (((⟨hcrW⟩ : U64) &&& ⟨(1 : Word) <<< 7⟩) != 0#u64) = false := by
        rw [bne_eq_false_iff_eq]; exact u64_eq_of_bv_eq (not_not.1 c1)
      rw [if_neg (by rw [c1']; decide)]; congr 1; exact u64_or_bit_false m6 7 (fun h => c1 h.1)
  rw [h7, bind_ok]

/-- **`vcpu.sync_vgic_status` refinement**: computes the exact same `ELRSR`, `EISR`, `MISR` words
as `Fl4SpecA64.syncVgicStatus`, writing strictly to registers 39, 38, 37 and preserving `VcpuRelA`. -/
theorem sync_vgic_status_refinesA {Z : XSetsA} {OS Ub : Set U64} {s : S} {σ : State Unit}
    (hV : VcpuRelA (L := L) Z OS Ub s σ)
    (hksFit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc : U64} (hvc : vc ∈ Z.V) {x : Fl4SpecA64.Vcpu}
    (hk : σ.kheap (specPtr vc) = some (.archObj (.vcpu x))) :
    vcpu.sync_vgic_status st s vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ fl4GicV3 ⦃ s' =>
      VcpuRelA (L := L) Z OS Ub s'
        (updKSc σ (specPtr vc) (.archObj (.vcpu (syncVgicStatus x fl4NumLrs fl4GicV3)))) ∧
      WritesIn st s s' (fun b =>
        b = vcpuRegWA vc vrVgicElrsr ∨ b = vcpuRegWA vc vrVgicEisr ∨ b = vcpuRegWA vc vrVgicMisr) ⦄ := by
  have hlrs16 : fl4NumLrs ≤ 16 := fl4NumLrs_le_16
  have hregs : ∀ i < fl4NumLrs, (L.mem s (vcpuRegWA vc (vrVgicLr0 + i))).bv =
      fl4VcpuRegGet x (vrVgicLr0 + i) :=
    fun i hi => hV.regs vc hvc x hk (vrVgicLr0 + i) (by unfold vrVgicLr0; omega)
  have hloop := sync_vgic_loop_refinesA s vc x fl4NumLrs hlrs16 fl4GicV3 hregs
  unfold vcpu.sync_vgic_status
  rw [hloop, bind_ok]
  set acc := (List.range fl4NumLrs).foldl (syncStepSpec x fl4GicV3) (0, 0, 0, false)
  have hhcr_eq : vcpu.reg_get st s vc fl4_abi.consts.vcpu_reg.VGIC_HCR = ok (L.mem s (vcpuRegWA vc vrVgicHcr)) := by
    rw [show fl4_abi.consts.vcpu_reg.VGIC_HCR = ⟨BitVec.ofNat 64 vrVgicHcr⟩ by
      unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl]
    exact vcpu_reg_get_eqA s vc (i := vrVgicHcr) (by unfold vrVgicHcr; omega)
  have hvmcr_eq : vcpu.reg_get st s vc fl4_abi.consts.vcpu_reg.VGIC_VMCR = ok (L.mem s (vcpuRegWA vc vrVgicVmcr)) := by
    rw [show fl4_abi.consts.vcpu_reg.VGIC_VMCR = ⟨BitVec.ofNat 64 vrVgicVmcr⟩ by
      unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR vrVgicVmcr; rfl]
    exact vcpu_reg_get_eqA s vc (i := vrVgicVmcr) (by unfold vrVgicVmcr; omega)
  have hhcr_u : L.mem s (vcpuRegWA vc vrVgicHcr) = ⟨fl4VcpuRegGet x vrVgicHcr⟩ :=
    u64_eq_of_bv_eq (hV.regs vc hvc x hk vrVgicHcr (by unfold vrVgicHcr; omega))
  have hvmcr_u : L.mem s (vcpuRegWA vc vrVgicVmcr) = ⟨fl4VcpuRegGet x vrVgicVmcr⟩ :=
    u64_eq_of_bv_eq (hV.regs vc hvc x hk vrVgicVmcr (by unfold vrVgicVmcr; omega))
  set hcrW := fl4VcpuRegGet x vrVgicHcr
  set vmcrW := fl4VcpuRegGet x vrVgicVmcr
  change (do
    let hcr ← vcpu.reg_get st s vc fl4_abi.consts.vcpu_reg.VGIC_HCR
    let vmcr ← vcpu.reg_get st s vc fl4_abi.consts.vcpu_reg.VGIC_VMCR
    let misr ← if (⟨acc.2.1⟩ : U64) != 0#u64 then do
      let i ← 1#u64 <<< 0#i32; ok (0#u64 ||| i) else ok 0#u64
    let i ← 1#u64 <<< 1#i32
    let i1 ← lift (hcr &&& i)
    let misr1 ← if i1 != 0#u64 then if (⟨BitVec.ofNat 64 acc.2.2.1⟩ : U64) <= 1#u64 then ok (misr ||| i) else ok misr else ok misr
    let i2 ← 1#u64 <<< 2#i32
    let i3 ← lift (hcr &&& i2)
    let misr2 ← if i3 != 0#u64 then do
      let i4 ← hcr >>> 27#i32
      let i5 ← lift (i4 &&& 31#u64)
      if i5 != 0#u64 then ok (misr1 ||| i2) else ok misr1 else ok misr1
    let i4 ← 1#u64 <<< 3#i32
    let i5 ← lift (hcr &&& i4)
    let misr3 ← if i5 != 0#u64 then if acc.2.2.2 then ok misr2 else ok (misr2 ||| i4) else ok misr2
    let i6 ← 1#u64 <<< 4#i32
    let i7 ← lift (hcr &&& i6)
    let misr4 ← if i7 != 0#u64 then do
      let i8 ← 1#u64 <<< 0#i32
      let i9 ← lift (vmcr &&& i8)
      if i9 != 0#u64 then ok (misr3 ||| i6) else ok misr3 else ok misr3
    let i8 ← 1#u64 <<< 5#i32
    let i9 ← lift (hcr &&& i8)
    let misr5 ← if i9 != 0#u64 then do
      let i10 ← 1#u64 <<< 0#i32
      let i11 ← lift (vmcr &&& i10)
      if i11 = 0#u64 then ok (misr4 ||| i8) else ok misr4 else ok misr4
    let i10 ← 1#u64 <<< 6#i32
    let i11 ← lift (hcr &&& i10)
    let misr6 ← if i11 != 0#u64 then do
      let i12 ← lift (vmcr &&& i)
      if i12 != 0#u64 then ok (misr5 ||| i10) else ok misr5 else ok misr5
    let i12 ← 1#u64 <<< 7#i32
    let i13 ← lift (hcr &&& i12)
    let misr7 ← if i13 != 0#u64 then do
      let i14 ← lift (vmcr &&& i)
      if i14 = 0#u64 then ok (misr6 ||| i12) else ok misr6 else ok misr6
    let s1 ← vcpu.reg_set st s vc fl4_abi.consts.vcpu_reg.VGIC_ELRSR ⟨acc.1⟩
    let s2 ← vcpu.reg_set st s1 vc fl4_abi.consts.vcpu_reg.VGIC_EISR ⟨acc.2.1⟩
    vcpu.reg_set st s2 vc fl4_abi.consts.vcpu_reg.VGIC_MISR misr7) ⦃ _ ⦄
  rw [hhcr_eq, bind_ok, hvmcr_eq, bind_ok, hhcr_u, hvmcr_u]
  have hvalid_le : acc.2.2.1 ≤ 16 := by
    have hfold : ∀ (xs : List Nat) (a : Word × Word × Nat × Bool),
        (xs.foldl (syncStepSpec x fl4GicV3) a).2.2.1 ≤ a.2.2.1 + xs.length := by
      intro xs
      induction xs with
      | nil => intro a; simp
      | cons hd tl ih =>
        intro a
        simp only [List.foldl_cons, List.length_cons]
        have h1 : (syncStepSpec x fl4GicV3 a hd).2.2.1 ≤ a.2.2.1 + 1 := by
          rcases a with ⟨elrsr, eisr, valid, pend⟩
          unfold syncStepSpec; dsimp only; split_ifs <;> dsimp only <;> omega
        have h2 := ih (syncStepSpec x fl4GicV3 a hd)
        omega
    have h0 := hfold (List.range fl4NumLrs) (0, 0, 0, false)
    rw [List.length_range] at h0
    dsimp only at h0
    change ((List.range fl4NumLrs).foldl (syncStepSpec x fl4GicV3) (0, 0, 0, false)).2.2.1 ≤ 16
    omega
  have hmisr_step := calcMisr_bind_eqA acc.2.1 hcrW vmcrW acc.2.2.1 hvalid_le acc.2.2.2
    (fun misr7 => do
      let s1 ← vcpu.reg_set st s vc fl4_abi.consts.vcpu_reg.VGIC_ELRSR ⟨acc.1⟩
      let s2 ← vcpu.reg_set st s1 vc fl4_abi.consts.vcpu_reg.VGIC_EISR ⟨acc.2.1⟩
      vcpu.reg_set st s2 vc fl4_abi.consts.vcpu_reg.VGIC_MISR misr7)
  have hset1 : vcpu.reg_set st s vc fl4_abi.consts.vcpu_reg.VGIC_ELRSR ⟨acc.1⟩ =
      ok (L.wr s (vcpuRegWA vc vrVgicElrsr) ⟨acc.1⟩) := by
    rw [show fl4_abi.consts.vcpu_reg.VGIC_ELRSR = ⟨BitVec.ofNat 64 vrVgicElrsr⟩ by
      unfold fl4_abi.consts.vcpu_reg.VGIC_ELRSR vrVgicElrsr; rfl]
    exact vcpu_reg_set_eqA s vc (i := vrVgicElrsr) (by unfold vrVgicElrsr; omega) _
  have hset2 : ∀ s1, vcpu.reg_set st s1 vc fl4_abi.consts.vcpu_reg.VGIC_EISR ⟨acc.2.1⟩ =
      ok (L.wr s1 (vcpuRegWA vc vrVgicEisr) ⟨acc.2.1⟩) := fun s1 => by
    rw [show fl4_abi.consts.vcpu_reg.VGIC_EISR = ⟨BitVec.ofNat 64 vrVgicEisr⟩ by
      unfold fl4_abi.consts.vcpu_reg.VGIC_EISR vrVgicEisr; rfl]
    exact vcpu_reg_set_eqA s1 vc (i := vrVgicEisr) (by unfold vrVgicEisr; omega) _
  have hset3 : ∀ s2 m, vcpu.reg_set st s2 vc fl4_abi.consts.vcpu_reg.VGIC_MISR m =
      ok (L.wr s2 (vcpuRegWA vc vrVgicMisr) m) := fun s2 m => by
    rw [show fl4_abi.consts.vcpu_reg.VGIC_MISR = ⟨BitVec.ofNat 64 vrVgicMisr⟩ by
      unfold fl4_abi.consts.vcpu_reg.VGIC_MISR vrVgicMisr; rfl]
    exact vcpu_reg_set_eqA s2 vc (i := vrVgicMisr) (by unfold vrVgicMisr; omega) m
  rw [hmisr_step, hset1, bind_ok, hset2, bind_ok, hset3, WP.spec_ok]
  -- Apply `VcpuRelA.upd_regA` 3 times (registers 39, 38, 37)
  have h1 := hV.upd_regA hksFit hCs hIdleT hvc hk (i := vrVgicElrsr) (by unfold vrVgicElrsr; omega) ⟨acc.1⟩
    (fun h => by simp [vrVgicElrsr, vrVgicHcr] at h)
  have hks1 : (L.ksb (L.wr s (vcpuRegWA vc vrVgicElrsr) ⟨acc.1⟩)).val + ksSizeA ≤ 2 ^ 64 := by
    rw [L.ksb_wr]; exact hksFit
  have hidle1 : ∀ c ∈ Z.Cs, L.mem (L.wr s (vcpuRegWA vc vrVgicElrsr) ⟨acc.1⟩)
      (L.nodeAt (L.wr s (vcpuRegWA vc vrVgicElrsr) ⟨acc.1⟩) c layout.node.IDLE_THREAD) ∈ Z.T := by
    intro c hc
    have hnd : L.nodeAt (L.wr s (vcpuRegWA vc vrVgicElrsr) ⟨acc.1⟩) c layout.node.IDLE_THREAD =
        L.nodeAt s c layout.node.IDLE_THREAD := by simp [LawfulStore.nodeAt, L.ksb_wr]
    rw [hnd, mem_wr_neA (hV.place.vcPage_al (vcpuRegWA_in_vcPage hvc (by unfold vrVgicElrsr; omega)))
      (hV.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide))
      (hV.place.disj_node hksFit (vcpuRegWA_in_vcPage hvc (by unfold vrVgicElrsr; omega))
      (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide))]
    exact hIdleT c hc
  have h2 := h1.upd_regA hks1 hCs hidle1 hvc (updKSc_same _ _ _) (i := vrVgicEisr)
    (by unfold vrVgicEisr; omega) ⟨acc.2.1⟩ (fun h => by simp [vrVgicEisr, vrVgicHcr] at h)
  have hks2 : (L.ksb (L.wr (L.wr s (vcpuRegWA vc vrVgicElrsr) ⟨acc.1⟩) (vcpuRegWA vc vrVgicEisr) ⟨acc.2.1⟩)).val + ksSizeA ≤ 2 ^ 64 := by
    rw [L.ksb_wr]; exact hks1
  have hidle2 : ∀ c ∈ Z.Cs, L.mem (L.wr (L.wr s (vcpuRegWA vc vrVgicElrsr) ⟨acc.1⟩) (vcpuRegWA vc vrVgicEisr) ⟨acc.2.1⟩)
      (L.nodeAt (L.wr (L.wr s (vcpuRegWA vc vrVgicElrsr) ⟨acc.1⟩) (vcpuRegWA vc vrVgicEisr) ⟨acc.2.1⟩) c layout.node.IDLE_THREAD) ∈ Z.T := by
    intro c hc
    have hnd : L.nodeAt (L.wr (L.wr s (vcpuRegWA vc vrVgicElrsr) ⟨acc.1⟩) (vcpuRegWA vc vrVgicEisr) ⟨acc.2.1⟩) c layout.node.IDLE_THREAD =
        L.nodeAt (L.wr s (vcpuRegWA vc vrVgicElrsr) ⟨acc.1⟩) c layout.node.IDLE_THREAD := by simp [LawfulStore.nodeAt, L.ksb_wr]
    rw [hnd, mem_wr_neA (h1.place.vcPage_al (vcpuRegWA_in_vcPage hvc (by unfold vrVgicEisr; omega)))
      (h1.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide))
      (h1.place.disj_node hks1 (vcpuRegWA_in_vcPage hvc (by unfold vrVgicEisr; omega))
      (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide))]
    exact hidle1 c hc
  have h3 := h2.upd_regA hks2 hCs hidle2 hvc (updKSc_same _ _ _) (i := vrVgicMisr)
    (by unfold vrVgicMisr; omega) ⟨calcMisrSpec acc.2.1 hcrW vmcrW acc.2.2.1 acc.2.2.2⟩
    (fun h => by simp [vrVgicMisr, vrVgicHcr] at h)
  have hsync_eq : ∀ (n : Nat) (g : Bool),
      let a := (List.range n).foldl (syncStepSpec x g) (0, 0, 0, false)
      fl4VcpuRegSet vrVgicMisr (calcMisrSpec a.2.1 hcrW vmcrW a.2.2.1 a.2.2.2)
        (fl4VcpuRegSet vrVgicEisr a.2.1 (fl4VcpuRegSet vrVgicElrsr a.1 x)) =
      syncVgicStatus x n g := fun _ _ => rfl
  have hupd_eq : updKSc (updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicElrsr acc.1 x))))
      (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicEisr acc.2.1 (fl4VcpuRegSet vrVgicElrsr acc.1 x)))))
      (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicMisr (calcMisrSpec acc.2.1 hcrW vmcrW acc.2.2.1 acc.2.2.2) (fl4VcpuRegSet vrVgicEisr acc.2.1 (fl4VcpuRegSet vrVgicElrsr acc.1 x))))) =
      updKSc σ (specPtr vc) (.archObj (.vcpu (syncVgicStatus x fl4NumLrs fl4GicV3))) := by
    rw [updKSc_updKSc, updKSc_updKSc, hsync_eq fl4NumLrs fl4GicV3]
  rw [hupd_eq] at h3
  refine ⟨h3, by simp [L.ksb_wr], by simp [L.cpu_wr], fun b hba hnot => ?_⟩
  rw [mem_wr_neA (hV.place.vcPage_al (vcpuRegWA_in_vcPage hvc (by unfold vrVgicMisr; omega))) hba
        (fun h => hnot (Or.inr (Or.inr h.symm))),
      mem_wr_neA (hV.place.vcPage_al (vcpuRegWA_in_vcPage hvc (by unfold vrVgicEisr; omega))) hba
        (fun h => hnot (Or.inr (Or.inl h.symm))),
      mem_wr_neA (hV.place.vcPage_al (vcpuRegWA_in_vcPage hvc (by unfold vrVgicElrsr; omega))) hba
        (fun h => hnot (Or.inl h.symm))]

end sync_vgic

end

end Fl4ProofsA64.P3.Vcpu
