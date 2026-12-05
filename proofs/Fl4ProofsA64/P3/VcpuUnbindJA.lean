/-
P3 (aarch64, A64-P3 S4 W2b-2): **VCPU unbind, finalise, detach, and `ARMVCPUSetTCB` (label 60)
refinement**.

Provides:
- `regs_sanitise_spsr_eqA`: `regs.sanitise layout.reg.SPSR_EL1 v` matches `sanitiseRegister false .spsrEl1 v.bv`.
- `VcpuXferStateA.dissoc_bind`: lockstep clearing of `vc.TCB := 0`, `vc.OWNER_CPU := 0`, `t.VCPU := 0`,
  and `t.SPSR_EL1` sanitisation (`fl4DissociateVcpuTcb`).
- `VcpuXferStateA.assoc_bind`: lockstep setting of `vc.TCB := t` and `t.VCPU := vc`.
- `unbind_refinesA`: `vcpu.unbind` refines `fl4VcpuEndRun` + optional `fl4DissociateVcpuTcb`.
- `fin_vcpu_jA`: `vcpu.finalise` refines `fl4VcpuEndRun` + optional `fl4DissociateVcpuTcb`.
- `detach_vcpu_jA`: `vcpu.detach` refines `fl4CancelRun` + optional `unbind`.
- `vcpu_set_tcb_jA`: label 60 `ARMVCPUSetTCB` (`vcpu.decode_set_tcb`) on `VcpuTopPostA`
  (both `t = cur` and `t ≠ cur`, updating `Z.hw` via `VcpuVmRootA`).

Named premises: `[P] VcpuPlatAgreeA ar`, `[P] VcpuArchKeepsA ar AR`, `[P] VcpuVmRootA st ar AR`,
`[S]` local-core `remote_tcb_stall` affinity.
-/
import Fl4ProofsA64.P3.VcpuRunLinkJA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Section 1: `regs.sanitise` on `SPSR_EL1` -/

/-- `regs.sanitise layout.reg.SPSR_EL1 v` matches `sanitiseRegister false .spsrEl1 v.bv`. -/
theorem regs_sanitise_spsr_eqA (v : U64) :
    regs.sanitise layout.reg.SPSR_EL1 v = ok ⟨sanitiseRegister false .spsrEl1 v.bv⟩ := by
  unfold regs.sanitise
  rw [if_pos rfl, lift_ok, bind_ok]
  have hpu : regs.PSTATE_USER = ok 320#u64 := by
    unfold regs.PSTATE_USER
    rw [u64_shl_i32_ok (by decide) (by decide), bind_ok,
        u64_shl_i32_ok (by decide) (by decide), bind_ok]
    congr 1
  rw [hpu, bind_ok]
  congr 1
  apply u64_eq_of_bv_eq
  unfold sanitiseRegister regs.PSTATE_FLAGS
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  rfl

/-! ## Section 2: Lockstep `dissoc_bind` and `assoc_bind` on `VcpuXferStateA` -/

section bind_ops
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- Lockstep dissociation of `(vc, t)`: clearing `vc.TCB := 0`, `vc.OWNER_CPU := 0`, `t.VCPU := 0`,
and sanitising `t.SPSR_EL1` matches `fl4DissociateVcpuTcb (specPtr vc) (specPtr t)` and
preserves `VcpuXferStateA`. -/
theorem VcpuXferStateA.dissoc_bind {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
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
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {vc t : U64} (hvc : vc ∈ Z.V) (ht : t ∈ Z.T)
    (hlink : L.mem s vc = t) (hback : L.mem s (wa t 3664#u64) = vc)
    {v : Vcpu} {x : Tcb}
    (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu v)))
    (hkt : σ.kheap (specPtr t) = some (.tcb x)) :
    let s1 := L.wr s vc 0#u64
    let s2 := L.wr s1 (wa vc 8#u64) 0#u64
    let s3 := L.wr s2 (wa t 3664#u64) 0#u64
    let spsr' : U64 := ⟨sanitiseRegister false .spsrEl1 (L.mem s3 (Endp.regA t (regIdxA .spsrEl1))).bv⟩
    let s4 := L.wr s3 (Endp.regA t (regIdxA .spsrEl1)) spsr'
    let σ4 := updKSc (updKSc σ (specPtr t) (.tcb (dissociateTcbA x))) (specPtr vc)
      (.archObj (.vcpu { v with vcpuTcb := none, vcpuExt := { v.vcpuExt with ownerCpu := 0 } }))
    VcpuXferStateA (L := L) AR Z OS Ub m a s4 σ4 := by
  dsimp only
  set s1 := L.wr s vc 0#u64
  set s2 := L.wr s1 (wa vc 8#u64) 0#u64
  set s3 := L.wr s2 (wa t 3664#u64) 0#u64
  set spsr' : U64 := ⟨sanitiseRegister false .spsrEl1 (L.mem s3 (Endp.regA t (regIdxA .spsrEl1))).bv⟩
  set s4 := L.wr s3 (Endp.regA t (regIdxA .spsrEl1)) spsr'
  set σ3 := updKSc (updKSc σ (specPtr t) (.tcb { x with tcbArch := { x.tcbArch with tcbVcpu := none } }))
    (specPtr vc) (.archObj (.vcpu { v with vcpuTcb := none, vcpuExt := { v.vcpuExt with ownerCpu := 0 } }))
  set σ4 := updKSc (updKSc σ (specPtr t) (.tcb (dissociateTcbA x))) (specPtr vc)
    (.archObj (.vcpu { v with vcpuTcb := none, vcpuExt := { v.vcpuExt with ownerCpu := 0 } }))
  have hne_vc_t : specPtr vc ≠ specPtr t := fun e => by rw [e, hkt] at hkv; cases hkv
  have hwa0 : ∀ v' : U64, wa v' 0#u64 = v' := fun v' => by
    apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  have hal_v0 : Aligned vc := X.vcpu.place.vc_al hvc
  have hal_v8 : Aligned (wa vc 8#u64) := X.vcpu.place.vcPage_al (vcpuHdr_in_vcPage hvc (by decide) (by decide))
  have hta_t := hU.tcb_al t ht
  have hal_tv : Aligned (wa t 3664#u64) := aligned_wa (by unfold Aligned; have := hta_t.align; omega) 3664#u64 (by decide)
  have hksb3 : L.ksb s3 = L.ksb s := by simp [s3, s2, s1, L.ksb_wr]
  have hcpu3 : L.cpu s3 = L.cpu s := by simp [s3, s2, s1, L.cpu_wr]
  have hmem3 : ∀ b, Aligned b → b ≠ vc → b ≠ wa vc 8#u64 → b ≠ wa t 3664#u64 → L.mem s3 b = L.mem s b := by
    intro b hb h1 h2 h3
    rw [mem_wr_neA hal_tv hb h3.symm, mem_wr_neA hal_v8 hb h2.symm, mem_wr_neA hal_v0 hb h1.symm]
  -- First prove `X3 : VcpuXferStateA ... s3 σ3`, then apply `X3.tcb_reg_wr` for `SPSR_EL1`!
  have hvp0 : VcPage Z.V vc := by rw [← hwa0 vc]; exact vcpuHdr_in_vcPage hvc (by decide) (by decide)
  have hvp8 : VcPage Z.V (wa vc 8#u64) := vcpuHdr_in_vcPage hvc (by decide) (by decide)
  have hnd_eq : ∀ c : U64, c.val < 128 → ∀ k : U64, k.val < 128 → k.val % 8 = 0 →
      L.mem s3 (L.nodeAt s c k) = L.mem s (L.nodeAt s c k) := fun c hc k hk hk8 => by
    obtain ⟨o, ho, heq⟩ := nodeAt_eq_wa_ksbA (L := L) s c k hc (by omega)
    exact hmem3 _ (X.vcpu.place.node_al c k hk8)
      (X.vcpu.place.disj_node X.j.1.ksFit hvp0 hc (by omega)).symm
      (X.vcpu.place.disj_node X.j.1.ksFit hvp8 hc (by omega)).symm
      (by rw [heq]; exact (hLD.offKs t ht 3664#u64 (Or.inl rfl) o ho).symm)
  have hspec_tcb3 : ∀ u ∈ Z.T, ∀ xu, σ.kheap (specPtr u) = some (.tcb xu) →
      ∃ x', σ3.kheap (specPtr u) = some (.tcb x') ∧
        x'.tcbState = xu.tcbState ∧ x'.tcbSchedContext = xu.tcbSchedContext ∧
        x'.tcbDomain = xu.tcbDomain ∧ x'.tcbPriority = xu.tcbPriority ∧
        (∀ i < tcbSlotsA, Fl4SpecA64.tcbCnodeMap x' (Fl4SpecA64.tcbCnodeIndex i) =
          Fl4SpecA64.tcbCnodeMap xu (Fl4SpecA64.tcbCnodeIndex i)) := by
    intro u hu xu hku
    by_cases eu : u = t
    · subst u; rw [hkt] at hku; cases hku
      refine ⟨{ x with tcbArch := { x.tcbArch with tcbVcpu := none } }, ?_, ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
      rw [updKSc_other _ hne_vc_t.symm, updKSc_same]
    · have hne1 : specPtr u ≠ specPtr vc := fun e => by rw [e, hkv] at hku; cases hku
      have hne2 : specPtr u ≠ specPtr t := fun e => eu (specPtr_inj e)
      exact ⟨xu, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hku, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have hspec_ty3 : TyKeepA σ σ3 := by
    refine ⟨fun o r cs ho => ?_, fun o y ho => ?_⟩
    · have h1 : o ≠ specPtr vc := fun e => by subst e; rw [updKSc_same] at ho; cases ho
      have h2 : o ≠ specPtr t := fun e => by subst e; rw [updKSc_other _ hne_vc_t.symm, updKSc_same] at ho; cases ho
      rw [updKSc_other _ h1, updKSc_other _ h2] at ho; exact ⟨cs, ho⟩
    · by_cases e2 : o = specPtr t
      · subst e2; exact ⟨x, hkt⟩
      · have h1 : o ≠ specPtr vc := fun e => by subst e; rw [updKSc_same] at ho; cases ho
        rw [updKSc_other _ h1, updKSc_other _ e2] at ho; exact ⟨y, ho⟩
  obtain ⟨hJ3, hS23, hHV3, hTr3, hCar3, hF3⟩ := jAtZA_of_vcpuLinkStepA (σ' := σ3) X hksb3 hcpu3
    (fun y hy => by
      obtain ⟨a0, a8, a16, a24⟩ := hSw _ hvp0 y hy
      obtain ⟨b0, b8, b16, b24⟩ := hSw _ hvp8 y hy
      obtain ⟨c0, c8, c16, c24⟩ := hLD.offSlot t ht 3664#u64 (Or.inl rfl) y hy
      exact ⟨hmem3 _ (hfa _ (.slot y _ hy (Or.inl rfl))) a0.symm b0.symm c0.symm,
        hmem3 _ (hfa _ (.slot y _ hy (Or.inr (Or.inl rfl)))) a8.symm b8.symm c8.symm,
        hmem3 _ (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inl rfl))))) a16.symm b16.symm c16.symm,
        hmem3 _ (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inr rfl))))) a24.symm b24.symm c24.symm⟩)
    (fun y hy => by
      have hya := hU.al_os y hy
      have a := X.vcpu.place.disj_os _ hvp0 y hy
      have b := X.vcpu.place.disj_os _ hvp8 y hy
      obtain ⟨c0, c8, c16, c24⟩ := hOS_tcb t ht 3664#u64 (Or.inl rfl) y hy
      exact ⟨hmem3 _ hya a.1.symm b.1.symm c0.symm,
        hmem3 _ (aligned_wa hya 8#u64 (by decide)) a.2.1.symm b.2.1.symm c8.symm,
        hmem3 _ (aligned_wa hya 16#u64 (by decide)) a.2.2.1.symm b.2.2.1.symm c16.symm,
        hmem3 _ (aligned_wa hya 24#u64 (by decide)) a.2.2.2.symm b.2.2.2.symm c24.symm⟩)
    (fun c hc => ⟨hnd_eq c (hCs c hc) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide) (by unfold layout.node.CUR_THREAD; decide),
      hnd_eq c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide),
      hnd_eq c (hCs c hc) layout.node.CUR_SC (by unfold layout.node.CUR_SC; decide) (by unfold layout.node.CUR_SC; decide),
      hnd_eq c (hCs c hc) layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide) (by unfold layout.node.IDLE_SC; decide)⟩)
    (fun u hu => by
      have hua := hU.tcb_al u hu
      exact ⟨hmem3 _ (by rw [stA_eq]; exact aligned_wa (X.vcpu.place.al_t u hu) 3328#u64 (by decide))
              (by rw [stA_eq, ← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3328#u64 (by decide) (by decide)).symm)
              (by rw [stA_eq]; exact (X.vcpu.place.disj_tcb vc hvc u hu 8#u64 3328#u64 (by decide) (by decide)).symm)
              (by rw [stA_eq]; exact (field_ne hta_t hua (by decide) (by decide) (fun _ => by decide)).symm),
        hmem3 _ (by unfold scA; exact aligned_wa (X.vcpu.place.al_t u hu) 3464#u64 (by decide))
              (by unfold scA; rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3464#u64 (by decide) (by decide)).symm)
              (by unfold scA; exact (X.vcpu.place.disj_tcb vc hvc u hu 8#u64 3464#u64 (by decide) (by decide)).symm)
              (by unfold scA; exact (field_ne hta_t hua (by decide) (by decide) (fun _ => by decide)).symm),
        hmem3 _ (by unfold affA; exact aligned_wa (X.vcpu.place.al_t u hu) 3520#u64 (by decide))
              (by unfold affA; rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3520#u64 (by decide) (by decide)).symm)
              (by unfold affA; exact (X.vcpu.place.disj_tcb vc hvc u hu 8#u64 3520#u64 (by decide) (by decide)).symm)
              (by unfold affA; exact (field_ne hta_t hua (by decide) (by decide) (fun _ => by decide)).symm),
        hmem3 _ (hfa _ (.nslot _ (.tcb2 u _ hu (Or.inl rfl))))
              (by unfold prioA; rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3448#u64 (by decide) (by decide)).symm)
              (by unfold prioA; exact (X.vcpu.place.disj_tcb vc hvc u hu 8#u64 3448#u64 (by decide) (by decide)).symm)
              (by unfold prioA; exact (field_ne hta_t hua (by decide) (by decide) (fun _ => by decide)).symm),
        hmem3 _ (hfa _ (.nslot _ (.tcb2 u _ hu (Or.inr rfl))))
              (by unfold domA; rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3432#u64 (by decide) (by decide)).symm)
              (by unfold domA; exact (X.vcpu.place.disj_tcb vc hvc u hu 8#u64 3432#u64 (by decide) (by decide)).symm)
              (by unfold domA; exact (field_ne hta_t hua (by decide) (by decide) (fun _ => by decide)).symm)⟩)
    (fun c hc => by
      obtain ⟨c24, c32⟩ := hLD.offSc t ht 3664#u64 (Or.inl rfl) c hc
      exact ⟨hmem3 _ (hfa _ (.nslot _ (.sc c hc)))
              (by rw [← hwa0 vc]; exact (X.vcpu.place.disj_sc vc hvc c hc 0#u64 24#u64 (by decide) (by decide)).symm)
              (X.vcpu.place.disj_sc vc hvc c hc 8#u64 24#u64 (by decide) (by decide)).symm c24.symm,
        hmem3 _ (hfa _ (.nslot _ (.sc2 c hc)))
              (by rw [← hwa0 vc]; exact (X.vcpu.place.disj_sc vc hvc c hc 0#u64 72#u64 (by decide) (by decide)).symm)
              (X.vcpu.place.disj_sc vc hvc c hc 8#u64 72#u64 (by decide) (by decide)).symm c32.symm⟩)
    ⟨hnd_eq (L.cpu s) hcpu layout.node.SCHED_ACTION (by unfold layout.node.SCHED_ACTION; decide) (by unfold layout.node.SCHED_ACTION; decide),
     hnd_eq (L.cpu s) hcpu layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) (by unfold layout.node.CUR_TIME; decide),
     hnd_eq (L.cpu s) hcpu layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) (by unfold layout.node.CONSUMED; decide),
     hnd_eq (L.cpu s) hcpu layout.node.REPROGRAM (by unfold layout.node.REPROGRAM; decide) (by unfold layout.node.REPROGRAM; decide)⟩
    ⟨hmem3 _ (hfa _ (.nslot _ (.glob _ (Or.inl rfl))))
       (vc_disj_ksA X.vcpu.place X.j.1.ksFit hvp0 8#u64 (by unfold ksSizeA; decide)).symm
       (vc_disj_ksA X.vcpu.place X.j.1.ksFit hvp8 8#u64 (by unfold ksSizeA; decide)).symm
       (hLD.offKs t ht 3664#u64 (Or.inl rfl) 8#u64 (by unfold ksSizeA; decide)).symm,
     hmem3 _ (hfa _ (.nslot _ (.glob _ (Or.inr rfl))))
       (vc_disj_ksA X.vcpu.place X.j.1.ksFit hvp0 16#u64 (by unfold ksSizeA; decide)).symm
       (vc_disj_ksA X.vcpu.place X.j.1.ksFit hvp8 16#u64 (by unfold ksSizeA; decide)).symm
       (hLD.offKs t ht 3664#u64 (Or.inl rfl) 16#u64 (by unfold ksSizeA; decide)).symm⟩
    (fun i hi => by
      have ho : (irqOffA i).val < ksSizeA := by
        unfold irqOffA ksSizeA
        simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
          UScalar.size, UScalarTy.numBits]
        have h16 : (224#u64).val = 224 := rfl
        have h8 : (8#u64).val = 8 := rfl
        rw [h16, h8]; omega
      exact hmem3 _ (hfa _ (.nslot _ (.irq i hi)))
        (vc_disj_ksA X.vcpu.place X.j.1.ksFit hvp0 (irqOffA i) ho).symm
        (vc_disj_ksA X.vcpu.place X.j.1.ksFit hvp8 (irqOffA i) ho).symm
        (hLD.offKs t ht 3664#u64 (Or.inl rfl) (irqOffA i) ho).symm)
    (fun b hb => hmem3 _ (hfa _ (.nslot _ (.vs b hb)))
      (fun e => X.vcpu.place.disj_vs _ hvp0 (e.symm ▸ hb))
      (fun e => X.vcpu.place.disj_vs _ hvp8 (e.symm ▸ hb))
      (fun e => hLD.offVs t ht 3664#u64 (Or.inl rfl) (e.symm ▸ hb)))
    (fun b hb => hmem3 _ (hfa _ (.nslot _ (.ext b hb)))
      (fun e => hExt _ hvp0 (e.symm ▸ hb))
      (fun e => hExt _ hvp8 (e.symm ▸ hb))
      (fun e => hLD.offExt t ht 3664#u64 (Or.inl rfl) (e.symm ▸ hb)))
    (fun b hb => hmem3 _ (X.fmem.aligned b hb)
      (vc_disj_ubA X.vcpu.place hvp0 hb).symm
      (vc_disj_ubA X.vcpu.place hvp8 hb).symm
      (fun e => X.fmem.disj_tcb b hb t ht 3664#u64 (by decide) e))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩ rfl rfl ⟨rfl, rfl⟩
    (fun p hnv hnt => by
      rw [updKSc_other _ (fun e => hnv vc hvc e.symm), updKSc_other _ (fun e => hnt t ht e.symm)])
    hspec_tcb3 hspec_ty3
    (fun p es hp => by
      have h1 : p ≠ specPtr vc := fun e => by subst e; rw [updKSc_same] at hp; cases hp
      have h2 : p ≠ specPtr t := fun e => by subst e; rw [updKSc_other _ hne_vc_t.symm, updKSc_same] at hp; cases hp
      rw [updKSc_other _ h1, updKSc_other _ h2] at hp; exact hp)
    (fun p l1 hp => by
      have h1 : p ≠ specPtr vc := fun e => by subst e; rw [updKSc_same] at hp; cases hp
      have h2 : p ≠ specPtr t := fun e => by subst e; rw [updKSc_other _ hne_vc_t.symm, updKSc_same] at hp; cases hp
      rw [updKSc_other _ h1, updKSc_other _ h2] at hp; exact hp)
    hsub
  have hvc_mem3 : ∀ v' ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (v' ≠ vc ∨ (o ≠ 0#u64 ∧ o ≠ 8#u64)) → L.mem s3 (wa v' o) = L.mem s (wa v' o) := fun v' hv' o ho ho8 hne => by
    have h1 : wa v' o ≠ vc := by
      rw [← hwa0 vc]
      by_cases ev : v' = vc
      · subst ev
        rcases hne with hvne | ⟨ho0, -⟩
        · exact absurd rfl hvne
        · exact X.vcpu.place.same_vcpu_ne hvc ho (by decide) ho0
      · exact X.vcpu.place.disj_vcpu hv' hvc ev ho (by decide)
    have h2 : wa v' o ≠ wa vc 8#u64 := by
      by_cases ev : v' = vc
      · subst ev
        rcases hne with hvne | ⟨-, ho8'⟩
        · exact absurd rfl hvne
        · exact X.vcpu.place.same_vcpu_ne hvc ho (by decide) ho8'
      · exact X.vcpu.place.disj_vcpu hv' hvc ev ho (by decide)
    have h3 : wa v' o ≠ wa t 3664#u64 := X.vcpu.place.disj_tcb v' hv' t ht o 3664#u64 ho (by decide)
    exact hmem3 _ (aligned_wa (X.vcpu.place.vc_al hv') o ho8) h1 h2 h3
  have hv0_same : L.mem s3 vc = 0#u64 := by
    have hne80 : wa vc 8#u64 ≠ vc := by
      have h := X.vcpu.place.same_vcpu_ne hvc (o₁ := 8#u64) (o₂ := 0#u64) (by decide) (by decide) (by decide)
      rwa [hwa0] at h
    rw [mem_wr_neA hal_tv hal_v0 (by rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc t ht 0#u64 3664#u64 (by decide) (by decide)).symm),
        mem_wr_neA hal_v8 hal_v0 hne80,
        L.mem_wr_same hal_v0]
  have hv8_same : L.mem s3 (wa vc 8#u64) = 0#u64 := by
    rw [mem_wr_neA hal_tv hal_v8 (X.vcpu.place.disj_tcb vc hvc t ht 8#u64 3664#u64 (by decide) (by decide)).symm,
        L.mem_wr_same hal_v8]
  have htv_same : L.mem s3 (wa t 3664#u64) = 0#u64 := L.mem_wr_same hal_tv
  have htv_ne : ∀ u ∈ Z.T, u ≠ t → L.mem s3 (wa u 3664#u64) = L.mem s (wa u 3664#u64) := fun u hu hne =>
    hmem3 _ (aligned_wa (X.vcpu.place.al_t u hu) 3664#u64 (by decide))
      (by rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3664#u64 (by decide) (by decide)).symm)
      (X.vcpu.place.disj_tcb vc hvc u hu 8#u64 3664#u64 (by decide) (by decide)).symm
      (field_ne (hU.tcb_al u hu) hta_t (by decide) (by decide) (fun e => absurd e hne))
  have hrv_all : ∀ u ∈ Z.T, L.mem s3 (runVcpuA u) = L.mem s (runVcpuA u) := fun u hu => by
    have hreq : runVcpuA u = wa u 3672#u64 := by unfold runVcpuA; rfl
    rw [hreq]
    exact hmem3 _ (aligned_wa (X.vcpu.place.al_t u hu) 3672#u64 (by decide))
      (by rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3672#u64 (by decide) (by decide)).symm)
      (X.vcpu.place.disj_tcb vc hvc u hu 8#u64 3672#u64 (by decide) (by decide)).symm
      (field_ne (hU.tcb_al u hu) hta_t (by decide) (by decide) (fun _ => by decide))
  have hVcore3 : VcpuCoreA (L := L) Z s3 σ3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v' hv'
      by_cases ev : v' = vc
      · subst v'
        refine ⟨{ v with vcpuTcb := none, vcpuExt := { v.vcpuExt with ownerCpu := 0 } }, updKSc_same _ _ _,
          by rw [hv0_same]; rfl, ?_⟩
        rw [hvc_mem3 vc hvc 24#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)]
        obtain ⟨v0, hkv0, -, hr0⟩ := X.vcpu.core.obj vc hvc; rw [hkv] at hkv0; cases hkv0; exact hr0
      · have hne1 : specPtr v' ≠ specPtr vc := fun e => ev (specPtr_inj e)
        have hne2 : specPtr v' ≠ specPtr t := fun e => by
          obtain ⟨v0, hkv0, -, -⟩ := X.vcpu.core.obj v' hv'; rw [e, hkt] at hkv0; cases hkv0
        obtain ⟨v0, hkv0, ht0, hr0⟩ := X.vcpu.core.obj v' hv'
        exact ⟨v0, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hkv0,
          by rw [← hwa0 v', hvc_mem3 v' hv' 0#u64 (by decide) (by decide) (Or.inl ev), hwa0]; exact ht0,
          by rw [hvc_mem3 v' hv' 24#u64 (by decide) (by decide) (Or.inl ev)]; exact hr0⟩
    · intro p xv hkp
      by_cases ep : p = specPtr vc
      · subst ep; exact ⟨vc, hvc, rfl⟩
      · have hne2 : p ≠ specPtr t := fun e => by subst e; rw [updKSc_other _ ep, updKSc_same] at hkp; cases hkp
        rw [updKSc_other _ ep, updKSc_other _ hne2] at hkp
        exact X.vcpu.core.back p xv hkp
    · intro u hu
      by_cases eu : u = t
      · subst u
        refine ⟨{ x with tcbArch := { x.tcbArch with tcbVcpu := none } },
          by rw [updKSc_other _ hne_vc_t.symm, updKSc_same], by rw [htv_same]; rfl, ?_⟩
        rw [hrv_all t ht]
        obtain ⟨x0, hkt0, -, hr0⟩ := X.vcpu.core.tcb t ht; rw [hkt] at hkt0; cases hkt0; exact hr0
      · have hne1 : specPtr u ≠ specPtr vc := fun e => by
          obtain ⟨x0, hkt0, -, -⟩ := X.vcpu.core.tcb u hu; rw [e, hkv] at hkt0; cases hkt0
        have hne2 : specPtr u ≠ specPtr t := fun e => eu (specPtr_inj e)
        obtain ⟨x0, hkt0, hv0, hr0⟩ := X.vcpu.core.tcb u hu
        exact ⟨x0, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hkt0,
          by rw [htv_ne u hu eu]; exact hv0, by rw [hrv_all u hu]; exact hr0⟩
    · intro y hy p hcap
      have hc' : capAtA (L.mem s3) y = capAtA (L.mem s) y := by
        obtain ⟨a0, a8, -, -⟩ := hSw _ hvp0 y (Or.inl hy)
        obtain ⟨b0, b8, -, -⟩ := hSw _ hvp8 y (Or.inl hy)
        obtain ⟨c0, c8, -, -⟩ := hLD.offSlot t ht 3664#u64 (Or.inl rfl) y (Or.inl hy)
        unfold capAtA
        rw [hmem3 _ (hfa _ (.slot y _ (Or.inl hy) (Or.inl rfl))) a0.symm b0.symm c0.symm,
            hmem3 _ (hfa _ (.slot y _ (Or.inl hy) (Or.inr (Or.inl rfl)))) a8.symm b8.symm c8.symm]
      rw [hc'] at hcap; exact X.vcpu.core.cap y hy p hcap
  have hkv_cases3 : ∀ v' ∈ Z.V, ∀ x', σ3.kheap (specPtr v') = some (.archObj (.vcpu x')) →
      (v' = vc ∧ x' = { v with vcpuTcb := none, vcpuExt := { v.vcpuExt with ownerCpu := 0 } }) ∨
      (v' ≠ vc ∧ σ.kheap (specPtr v') = some (.archObj (.vcpu x'))) := by
    intro v' hv' x' hkx
    by_cases ev : v' = vc
    · subst v'; rw [updKSc_same] at hkx; cases hkx; exact Or.inl ⟨rfl, rfl⟩
    · have hne1 : specPtr v' ≠ specPtr vc := fun e => ev (specPtr_inj e)
      have hne2 : specPtr v' ≠ specPtr t := fun e => by
        obtain ⟨v0, hkv0, -, -⟩ := X.vcpu.core.obj v' hv'; rw [e, hkt] at hkv0; cases hkv0
      rw [updKSc_other _ hne1, updKSc_other _ hne2] at hkx; exact Or.inr ⟨ev, hkx⟩
  have hVrel3 : VcpuRelA (L := L) Z OS Ub s3 σ3 := by
    refine ⟨hVcore3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, X.vcpu.arch, by rw [hksb3]; exact X.vcpu.place⟩
    · intro v' hv'
      by_cases ev : v' = vc
      · subst v'; rw [hv8_same]; decide
      · rw [hvc_mem3 v' hv' 8#u64 (by decide) (by decide) (Or.inl ev)]; exact X.vcpu.owner v' hv'
    · intro v' hv' x' hkx
      rw [hvc_mem3 v' hv' 16#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)]
      rcases hkv_cases3 v' hv' x' hkx with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · exact X.vcpu.vppi v' hv' v hkv
      · exact X.vcpu.vppi v' hv' x' h0
    · intro v' hv' x' hkx
      rw [hvc_mem3 v' hv' 32#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)]
      rcases hkv_cases3 v' hv' x' hkx with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · exact X.vcpu.runOff v' hv' v hkv
      · exact X.vcpu.runOff v' hv' x' h0
    · intro v' hv' x' hkx
      rw [hvc_mem3 v' hv' 40#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)]
      rcases hkv_cases3 v' hv' x' hkx with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · exact X.vcpu.runOut v' hv' v hkv
      · exact X.vcpu.runOut v' hv' x' h0
    · intro v' hv' x' hkx i hi
      have hlt : (vcpuRegOffA i).val < 4096 := by rw [vcpuRegOffA_val hi]; omega
      have h8 : (vcpuRegOffA i).val % 8 = 0 := by rw [vcpuRegOffA_val hi]; omega
      have hne08 : vcpuRegOffA i ≠ 0#u64 ∧ vcpuRegOffA i ≠ 8#u64 := ⟨
        fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; have : (0#u64).val = 0 := rfl; omega,
        fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; have : (8#u64).val = 8 := rfl; omega⟩
      rw [vcpuRegWA, hvc_mem3 v' hv' (vcpuRegOffA i) hlt h8 (Or.inr hne08)]
      rcases hkv_cases3 v' hv' x' hkx with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · exact X.vcpu.regs v' hv' v hkv i hi
      · exact X.vcpu.regs v' hv' x' h0 i hi
    · intro v' hv' u hu hne
      by_cases ev : v' = vc
      · subst v'; rw [hv0_same] at hu; exact absurd hu.symm hne
      · rw [← hwa0 v', hvc_mem3 v' hv' 0#u64 (by decide) (by decide) (Or.inl ev), hwa0] at hu
        obtain ⟨huT, huv⟩ := X.vcpu.bind_v2t v' hv' u hu hne
        have hne_u : u ≠ t := fun eu => by subst eu; rw [hback] at huv; exact ev huv.symm
        exact ⟨huT, by rw [htv_ne u huT hne_u]; exact huv⟩
    · intro u hu v' hv' hne
      by_cases eu : u = t
      · subst u; rw [htv_same] at hv'; exact absurd hv'.symm hne
      · rw [htv_ne u hu eu] at hv'
        obtain ⟨hvV, hvu⟩ := X.vcpu.bind_t2v u hu v' hv' hne
        have hne_v : v' ≠ vc := fun ev => by subst ev; rw [hlink] at hvu; exact eu hvu.symm
        exact ⟨hvV, by rw [← hwa0 v', hvc_mem3 v' hvV 0#u64 (by decide) (by decide) (Or.inl hne_v), hwa0]; exact hvu⟩
    · intro v' hv' c hc hne
      rw [hvc_mem3 v' hv' 24#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)] at hc
      obtain ⟨hcT, hcv⟩ := X.vcpu.run_v2c v' hv' c hc hne
      exact ⟨hcT, by rw [hrv_all c hcT]; exact hcv⟩
    · intro c hc v' hv' hne
      rw [hrv_all c hc] at hv'
      obtain ⟨hvV, hvc'⟩ := X.vcpu.run_c2v c hc v' hv' hne
      exact ⟨hvV, by rw [hvc_mem3 v' hvV 24#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)]; exact hvc'⟩
    · intro c hc hne
      rw [hrv_all c hc] at hne
      have hst_eq' : L.mem s3 (stA c) = L.mem s (stA c) :=
        hmem3 _ (by rw [stA_eq]; exact aligned_wa (X.vcpu.place.al_t c hc) 3328#u64 (by decide))
          (by rw [stA_eq, ← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc c hc 0#u64 3328#u64 (by decide) (by decide)).symm)
          (by rw [stA_eq]; exact (X.vcpu.place.disj_tcb vc hvc c hc 8#u64 3328#u64 (by decide) (by decide)).symm)
          (by rw [stA_eq]; exact (field_ne hta_t (hU.tcb_al c hc) (by decide) (by decide) (fun _ => by decide)).symm)
      rw [hst_eq']; exact X.vcpu.run_state c hc hne
    · intro u hu hne
      by_cases eu : u = t
      · subst u; rw [htv_same] at hne; exact absurd rfl hne
      · rw [htv_ne u hu eu] at hne; rw [hrv_all u hu]; exact X.vcpu.bind_run_disj u hu hne
    · intro c hc
      have hni : L.nodeAt s3 c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD := by
        unfold LawfulStore.nodeAt; rw [hksb3]
      rw [hni, hnd_eq c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide)]
      have hidT := hIdleT c hc
      refine ⟨?_, by rw [hrv_all _ hidT]; exact (X.vcpu.idle_no_vcpu c hc).2⟩
      by_cases eu : L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) = t
      · rw [eu]; exact htv_same
      · rw [htv_ne _ hidT eu]; exact (X.vcpu.idle_no_vcpu c hc).1
    · intro v' hv' hor
      have hor0 : L.mem s v' ≠ 0#u64 ∨ L.mem s (wa v' 24#u64) ≠ 0#u64 := by
        rcases hor with h | h
        · by_cases ev : v' = vc
          · subst v'; rw [hv0_same] at h; exact absurd rfl h
          · rw [← hwa0 v', hvc_mem3 v' hv' 0#u64 (by decide) (by decide) (Or.inl ev), hwa0] at h; exact Or.inl h
        · rw [hvc_mem3 v' hv' 24#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)] at h; exact Or.inr h
      obtain ⟨y, hy, hcap⟩ := X.vcpu.live v' hv' hor0
      refine ⟨y, hy, ?_⟩
      have hya := hU.al_os y hy
      have a := X.vcpu.place.disj_os _ hvp0 y hy
      have b := X.vcpu.place.disj_os _ hvp8 y hy
      obtain ⟨c0, c8, -, -⟩ := hOS_tcb t ht 3664#u64 (Or.inl rfl) y hy
      unfold capAtA
      rw [hmem3 _ hya a.1.symm b.1.symm c0.symm,
          hmem3 _ (aligned_wa hya 8#u64 (by decide)) a.2.1.symm b.2.1.symm c8.symm]
      exact hcap
  have hRegs3 : TcbRegsRelA (L.mem s3) σ3 Z.T := by
    intro u hu xu hku r
    obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA u r
    have hlt := regIdxA_lt r
    have hua := hU.tcb_al u hu
    have hal_r : Aligned (Endp.regA u (regIdxA r)) := by
      rw [hreg_eq]; exact aligned_wa (by unfold Aligned; have := hua.align; omega) _ (by omega)
    rw [hmem3 _ hal_r
      (by rw [hreg_eq, ← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 _ (by decide) (by omega)).symm)
      (by rw [hreg_eq]; exact (X.vcpu.place.disj_tcb vc hvc u hu 8#u64 _ (by decide) (by omega)).symm)
      (by rw [hreg_eq]; exact field_ne hua hta_t (by omega) (by decide) (fun _ => by have h3664 : (3664#u64 : U64).val = 3664 := rfl; omega))]
    by_cases eu : u = t
    · subst u; rw [updKSc_other _ hne_vc_t.symm, updKSc_same] at hku; cases hku
      exact X.regs t ht x hkt r
    · have hne1 : specPtr u ≠ specPtr vc := fun e => by
        obtain ⟨x0, hkt0, -, -⟩ := X.vcpu.core.tcb u hu; rw [e, hkv] at hkt0; cases hkt0
      have hne2 : specPtr u ≠ specPtr t := fun e => eu (specPtr_inj e)
      rw [updKSc_other _ hne1, updKSc_other _ hne2] at hku
      exact X.regs u hu xu hku r
  have X3 : VcpuXferStateA (L := L) AR Z OS Ub m a s3 σ3 :=
    ⟨⟨hJ3, hVcore3, hS23, hHV3⟩, hTr3, hCar3, hVrel3, hF3, hRegs3⟩
  -- Now apply `X3.tcb_reg_wr` for `.spsrEl1` with `spsr'`!
  have hkt3 : σ3.kheap (specPtr t) = some (.tcb { x with tcbArch := { x.tcbArch with tcbVcpu := none } }) := by
    rw [updKSc_other _ hne_vc_t.symm, updKSc_same]
  have X4 := X3.tcb_reg_wr hU hCs (by rw [hcpu3]; exact hcpu)
    (fun q hq => hfa q (footA_of_ksb_cpuA hksb3 hcpu3 hq)) hsub
    (fun c hc => X3.j.1.idleT c hc) (by rw [hksb3]; exact hksTcb) hSlotTcb ht hkt3 .spsrEl1 spsr'
  -- Show `ctxUpdA σ3 (specPtr t) _ _ = σ4`
  have hspsr_eq : (L.mem s3 (Endp.regA t (regIdxA .spsrEl1))).bv = x.tcbArch.tcbContext.userRegs .spsrEl1 :=
    X3.regs t ht _ hkt3 .spsrEl1
  have hσ4_eq : ctxUpdA σ3 (specPtr t) { x with tcbArch := { x.tcbArch with tcbVcpu := none } }
      { x.tcbArch.tcbContext with userRegs := Function.update x.tcbArch.tcbContext.userRegs .spsrEl1 spsr'.bv } = σ4 := by
    have hspsr_bv : spsr'.bv = sanitiseRegister false .spsrEl1 (x.tcbArch.tcbContext.userRegs .spsrEl1) := by
      change sanitiseRegister false .spsrEl1 (L.mem s3 (Endp.regA t (regIdxA .spsrEl1))).bv = _
      rw [hspsr_eq]
    have huc_eq : ({ x.tcbArch.tcbContext with userRegs := Function.update x.tcbArch.tcbContext.userRegs .spsrEl1 spsr'.bv } : UserContext) =
        ⟨x.tcbArch.tcbContext.userFpuState,
          Function.update x.tcbArch.tcbContext.userRegs .spsrEl1 (sanitiseRegister false .spsrEl1 (x.tcbArch.tcbContext.userRegs .spsrEl1))⟩ := by
      rw [hspsr_bv]
    have hkh : (ctxUpdA σ3 (specPtr t) { x with tcbArch := { x.tcbArch with tcbVcpu := none } }
        { x.tcbArch.tcbContext with userRegs := Function.update x.tcbArch.tcbContext.userRegs .spsrEl1 spsr'.bv }).kheap = σ4.kheap := by
      funext p
      unfold ctxUpdA setObjA σ4 σ3 dissociateTcbA updKSc
      dsimp only
      by_cases ep : p = specPtr t
      · subst ep; simp [Function.update, hne_vc_t.symm, huc_eq]
      · by_cases ev : p = specPtr vc
        · subst ev; simp [Function.update, hne_vc_t]
        · simp [Function.update, ep, ev]
    cases σ with
    | mk a ex =>
      cases a
      unfold ctxUpdA setObjA σ4 σ3 dissociateTcbA updKSc at hkh ⊢
      dsimp only at hkh ⊢
      rw [hkh]
  exact hσ4_eq ▸ X4

/-- Lockstep association of `(vc, t)`: given `vc` unbound (`L.mem s vc = 0`), `t` unbound
(`L.mem s (wa t 3664) = 0`), `t` not running a VM (`L.mem s (runVcpuA t) = 0`), `t` not an idle
thread, and a live `.Vcpu vc` cap in `OS`, writing `vc.TCB := t` and `t.VCPU := vc` preserves
`VcpuXferStateA`. -/
theorem VcpuXferStateA.assoc_bind {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {vc t : U64} (hvc : vc ∈ Z.V) (ht : t ∈ Z.T)
    (hvc_nz : vc ≠ 0#u64) (ht_nz : t ≠ 0#u64)
    (hvc_free : L.mem s vc = 0#u64) (ht_free : L.mem s (wa t 3664#u64) = 0#u64)
    (ht_norun : L.mem s (runVcpuA t) = 0#u64)
    (ht_not_idle : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ≠ t)
    (hvc_cap : ∃ y ∈ OS, capAtA (L.mem s) y = .Vcpu vc)
    {v : Vcpu} {x : Tcb}
    (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu v)))
    (hkt : σ.kheap (specPtr t) = some (.tcb x)) :
    let s1 := L.wr s vc t
    let s2 := L.wr s1 (wa t 3664#u64) vc
    let σ2 := updKSc (updKSc σ (specPtr t) (.tcb { x with tcbArch := { x.tcbArch with tcbVcpu := some (specPtr vc) } }))
      (specPtr vc) (.archObj (.vcpu { v with vcpuTcb := some (specPtr t) }))
    VcpuXferStateA (L := L) AR Z OS Ub m a s2 σ2 := by
  dsimp only
  set s1 := L.wr s vc t
  set s2 := L.wr s1 (wa t 3664#u64) vc
  set σ2 := updKSc (updKSc σ (specPtr t) (.tcb { x with tcbArch := { x.tcbArch with tcbVcpu := some (specPtr vc) } }))
    (specPtr vc) (.archObj (.vcpu { v with vcpuTcb := some (specPtr t) }))
  have hne_vc_t : specPtr vc ≠ specPtr t := fun e => by rw [e, hkt] at hkv; cases hkv
  have hwa0 : ∀ v' : U64, wa v' 0#u64 = v' := fun v' => by
    apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  have hal_v0 : Aligned vc := X.vcpu.place.vc_al hvc
  have hta_t := hU.tcb_al t ht
  have hal_tv : Aligned (wa t 3664#u64) := aligned_wa (by unfold Aligned; have := hta_t.align; omega) 3664#u64 (by decide)
  have hksb2 : L.ksb s2 = L.ksb s := by simp [s2, s1, L.ksb_wr]
  have hcpu2 : L.cpu s2 = L.cpu s := by simp [s2, s1, L.cpu_wr]
  have hmem2 : ∀ b, Aligned b → b ≠ vc → b ≠ wa t 3664#u64 → L.mem s2 b = L.mem s b := by
    intro b hb h1 h2; rw [mem_wr_neA hal_tv hb h2.symm, mem_wr_neA hal_v0 hb h1.symm]
  have hvp0 : VcPage Z.V vc := by rw [← hwa0 vc]; exact vcpuHdr_in_vcPage hvc (by decide) (by decide)
  have hnd_eq : ∀ c : U64, c.val < 128 → ∀ k : U64, k.val < 128 → k.val % 8 = 0 →
      L.mem s2 (L.nodeAt s c k) = L.mem s (L.nodeAt s c k) := fun c hc k hk hk8 => by
    obtain ⟨o, ho, heq⟩ := nodeAt_eq_wa_ksbA (L := L) s c k hc (by omega)
    exact hmem2 _ (X.vcpu.place.node_al c k hk8)
      (X.vcpu.place.disj_node X.j.1.ksFit hvp0 hc (by omega)).symm
      (by rw [heq]; exact (hLD.offKs t ht 3664#u64 (Or.inl rfl) o ho).symm)
  have hspec_tcb : ∀ u ∈ Z.T, ∀ xu, σ.kheap (specPtr u) = some (.tcb xu) →
      ∃ x', σ2.kheap (specPtr u) = some (.tcb x') ∧
        x'.tcbState = xu.tcbState ∧ x'.tcbSchedContext = xu.tcbSchedContext ∧
        x'.tcbDomain = xu.tcbDomain ∧ x'.tcbPriority = xu.tcbPriority ∧
        (∀ i < tcbSlotsA, Fl4SpecA64.tcbCnodeMap x' (Fl4SpecA64.tcbCnodeIndex i) =
          Fl4SpecA64.tcbCnodeMap xu (Fl4SpecA64.tcbCnodeIndex i)) := by
    intro u hu xu hku
    by_cases eu : u = t
    · subst u; rw [hkt] at hku; cases hku
      refine ⟨{ x with tcbArch := { x.tcbArch with tcbVcpu := some (specPtr vc) } }, ?_, ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
      rw [updKSc_other _ hne_vc_t.symm, updKSc_same]
    · have hne1 : specPtr u ≠ specPtr vc := fun e => by rw [e, hkv] at hku; cases hku
      have hne2 : specPtr u ≠ specPtr t := fun e => eu (specPtr_inj e)
      exact ⟨xu, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hku, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have hspec_ty : TyKeepA σ σ2 := by
    refine ⟨fun o r cs ho => ?_, fun o y ho => ?_⟩
    · have h1 : o ≠ specPtr vc := fun e => by subst e; rw [updKSc_same] at ho; cases ho
      have h2 : o ≠ specPtr t := fun e => by subst e; rw [updKSc_other _ hne_vc_t.symm, updKSc_same] at ho; cases ho
      rw [updKSc_other _ h1, updKSc_other _ h2] at ho; exact ⟨cs, ho⟩
    · by_cases e2 : o = specPtr t
      · subst e2; exact ⟨x, hkt⟩
      · have h1 : o ≠ specPtr vc := fun e => by subst e; rw [updKSc_same] at ho; cases ho
        rw [updKSc_other _ h1, updKSc_other _ e2] at ho; exact ⟨y, ho⟩
  obtain ⟨hJ, hS2, hHV, hTr, hCar, hF⟩ := jAtZA_of_vcpuLinkStepA (σ' := σ2) X hksb2 hcpu2
    (fun y hy => by
      obtain ⟨a0, a8, a16, a24⟩ := hSw _ hvp0 y hy
      obtain ⟨c0, c8, c16, c24⟩ := hLD.offSlot t ht 3664#u64 (Or.inl rfl) y hy
      exact ⟨hmem2 _ (hfa _ (.slot y _ hy (Or.inl rfl))) a0.symm c0.symm,
        hmem2 _ (hfa _ (.slot y _ hy (Or.inr (Or.inl rfl)))) a8.symm c8.symm,
        hmem2 _ (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inl rfl))))) a16.symm c16.symm,
        hmem2 _ (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inr rfl))))) a24.symm c24.symm⟩)
    (fun y hy => by
      have hya := hU.al_os y hy
      have a := X.vcpu.place.disj_os _ hvp0 y hy
      obtain ⟨c0, c8, c16, c24⟩ := hOS_tcb t ht 3664#u64 (Or.inl rfl) y hy
      exact ⟨hmem2 _ hya a.1.symm c0.symm,
        hmem2 _ (aligned_wa hya 8#u64 (by decide)) a.2.1.symm c8.symm,
        hmem2 _ (aligned_wa hya 16#u64 (by decide)) a.2.2.1.symm c16.symm,
        hmem2 _ (aligned_wa hya 24#u64 (by decide)) a.2.2.2.symm c24.symm⟩)
    (fun c hc => ⟨hnd_eq c (hCs c hc) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide) (by unfold layout.node.CUR_THREAD; decide),
      hnd_eq c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide),
      hnd_eq c (hCs c hc) layout.node.CUR_SC (by unfold layout.node.CUR_SC; decide) (by unfold layout.node.CUR_SC; decide),
      hnd_eq c (hCs c hc) layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide) (by unfold layout.node.IDLE_SC; decide)⟩)
    (fun u hu => by
      have hua := hU.tcb_al u hu
      exact ⟨hmem2 _ (by rw [stA_eq]; exact aligned_wa (X.vcpu.place.al_t u hu) 3328#u64 (by decide))
              (by rw [stA_eq, ← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3328#u64 (by decide) (by decide)).symm)
              (by rw [stA_eq]; exact (field_ne hta_t hua (by decide) (by decide) (fun _ => by decide)).symm),
        hmem2 _ (by unfold scA; exact aligned_wa (X.vcpu.place.al_t u hu) 3464#u64 (by decide))
              (by unfold scA; rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3464#u64 (by decide) (by decide)).symm)
              (by unfold scA; exact (field_ne hta_t hua (by decide) (by decide) (fun _ => by decide)).symm),
        hmem2 _ (by unfold affA; exact aligned_wa (X.vcpu.place.al_t u hu) 3520#u64 (by decide))
              (by unfold affA; rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3520#u64 (by decide) (by decide)).symm)
              (by unfold affA; exact (field_ne hta_t hua (by decide) (by decide) (fun _ => by decide)).symm),
        hmem2 _ (hfa _ (.nslot _ (.tcb2 u _ hu (Or.inl rfl))))
              (by unfold prioA; rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3448#u64 (by decide) (by decide)).symm)
              (by unfold prioA; exact (field_ne hta_t hua (by decide) (by decide) (fun _ => by decide)).symm),
        hmem2 _ (hfa _ (.nslot _ (.tcb2 u _ hu (Or.inr rfl))))
              (by unfold domA; rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3432#u64 (by decide) (by decide)).symm)
              (by unfold domA; exact (field_ne hta_t hua (by decide) (by decide) (fun _ => by decide)).symm)⟩)
    (fun c hc => by
      obtain ⟨c24, c32⟩ := hLD.offSc t ht 3664#u64 (Or.inl rfl) c hc
      exact ⟨hmem2 _ (hfa _ (.nslot _ (.sc c hc)))
              (by rw [← hwa0 vc]; exact (X.vcpu.place.disj_sc vc hvc c hc 0#u64 24#u64 (by decide) (by decide)).symm) c24.symm,
        hmem2 _ (hfa _ (.nslot _ (.sc2 c hc)))
              (by rw [← hwa0 vc]; exact (X.vcpu.place.disj_sc vc hvc c hc 0#u64 72#u64 (by decide) (by decide)).symm) c32.symm⟩)
    ⟨hnd_eq (L.cpu s) hcpu layout.node.SCHED_ACTION (by unfold layout.node.SCHED_ACTION; decide) (by unfold layout.node.SCHED_ACTION; decide),
     hnd_eq (L.cpu s) hcpu layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) (by unfold layout.node.CUR_TIME; decide),
     hnd_eq (L.cpu s) hcpu layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) (by unfold layout.node.CONSUMED; decide),
     hnd_eq (L.cpu s) hcpu layout.node.REPROGRAM (by unfold layout.node.REPROGRAM; decide) (by unfold layout.node.REPROGRAM; decide)⟩
    ⟨hmem2 _ (hfa _ (.nslot _ (.glob _ (Or.inl rfl))))
       (vc_disj_ksA X.vcpu.place X.j.1.ksFit hvp0 8#u64 (by unfold ksSizeA; decide)).symm
       (hLD.offKs t ht 3664#u64 (Or.inl rfl) 8#u64 (by unfold ksSizeA; decide)).symm,
     hmem2 _ (hfa _ (.nslot _ (.glob _ (Or.inr rfl))))
       (vc_disj_ksA X.vcpu.place X.j.1.ksFit hvp0 16#u64 (by unfold ksSizeA; decide)).symm
       (hLD.offKs t ht 3664#u64 (Or.inl rfl) 16#u64 (by unfold ksSizeA; decide)).symm⟩
    (fun i hi => by
      have ho : (irqOffA i).val < ksSizeA := by
        unfold irqOffA ksSizeA
        simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
          UScalar.size, UScalarTy.numBits]
        have h16 : (224#u64).val = 224 := rfl
        have h8 : (8#u64).val = 8 := rfl
        rw [h16, h8]; omega
      exact hmem2 _ (hfa _ (.nslot _ (.irq i hi)))
        (vc_disj_ksA X.vcpu.place X.j.1.ksFit hvp0 (irqOffA i) ho).symm
        (hLD.offKs t ht 3664#u64 (Or.inl rfl) (irqOffA i) ho).symm)
    (fun b hb => hmem2 _ (hfa _ (.nslot _ (.vs b hb)))
      (fun e => X.vcpu.place.disj_vs _ hvp0 (e.symm ▸ hb))
      (fun e => hLD.offVs t ht 3664#u64 (Or.inl rfl) (e.symm ▸ hb)))
    (fun b hb => hmem2 _ (hfa _ (.nslot _ (.ext b hb)))
      (fun e => hExt _ hvp0 (e.symm ▸ hb))
      (fun e => hLD.offExt t ht 3664#u64 (Or.inl rfl) (e.symm ▸ hb)))
    (fun b hb => hmem2 _ (X.fmem.aligned b hb)
      (vc_disj_ubA X.vcpu.place hvp0 hb).symm
      (fun e => X.fmem.disj_tcb b hb t ht 3664#u64 (by decide) e))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩ rfl rfl ⟨rfl, rfl⟩
    (fun p hnv hnt => by
      rw [updKSc_other _ (fun e => hnv vc hvc e.symm), updKSc_other _ (fun e => hnt t ht e.symm)])
    hspec_tcb hspec_ty
    (fun p es hp => by
      have h1 : p ≠ specPtr vc := fun e => by subst e; rw [updKSc_same] at hp; cases hp
      have h2 : p ≠ specPtr t := fun e => by subst e; rw [updKSc_other _ hne_vc_t.symm, updKSc_same] at hp; cases hp
      rw [updKSc_other _ h1, updKSc_other _ h2] at hp; exact hp)
    (fun p l1 hp => by
      have h1 : p ≠ specPtr vc := fun e => by subst e; rw [updKSc_same] at hp; cases hp
      have h2 : p ≠ specPtr t := fun e => by subst e; rw [updKSc_other _ hne_vc_t.symm, updKSc_same] at hp; cases hp
      rw [updKSc_other _ h1, updKSc_other _ h2] at hp; exact hp)
    hsub
  have hvc_mem2 : ∀ v' ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (v' ≠ vc ∨ o ≠ 0#u64) → L.mem s2 (wa v' o) = L.mem s (wa v' o) := fun v' hv' o ho ho8 hne => by
    have h1 : wa v' o ≠ vc := by
      rw [← hwa0 vc]
      by_cases ev : v' = vc
      · subst ev
        rcases hne with hvne | ho0
        · exact absurd rfl hvne
        · exact X.vcpu.place.same_vcpu_ne hvc ho (by decide) ho0
      · exact X.vcpu.place.disj_vcpu hv' hvc ev ho (by decide)
    exact hmem2 _ (aligned_wa (X.vcpu.place.vc_al hv') o ho8) h1
      (X.vcpu.place.disj_tcb v' hv' t ht o 3664#u64 ho (by decide))
  have hv0_same : L.mem s2 vc = t := by
    rw [mem_wr_neA hal_tv hal_v0 (by rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc t ht 0#u64 3664#u64 (by decide) (by decide)).symm),
        L.mem_wr_same hal_v0]
  have htv_same : L.mem s2 (wa t 3664#u64) = vc := L.mem_wr_same hal_tv
  have htv_ne : ∀ u ∈ Z.T, u ≠ t → L.mem s2 (wa u 3664#u64) = L.mem s (wa u 3664#u64) := fun u hu hne =>
    hmem2 _ (aligned_wa (X.vcpu.place.al_t u hu) 3664#u64 (by decide))
      (by rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3664#u64 (by decide) (by decide)).symm)
      (field_ne (hU.tcb_al u hu) hta_t (by decide) (by decide) (fun e => absurd e hne))
  have hrv_all : ∀ u ∈ Z.T, L.mem s2 (runVcpuA u) = L.mem s (runVcpuA u) := fun u hu => by
    have hreq : runVcpuA u = wa u 3672#u64 := by unfold runVcpuA; rfl
    rw [hreq]
    exact hmem2 _ (aligned_wa (X.vcpu.place.al_t u hu) 3672#u64 (by decide))
      (by rw [← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3672#u64 (by decide) (by decide)).symm)
      (field_ne (hU.tcb_al u hu) hta_t (by decide) (by decide) (fun _ => by decide))
  have hVcore : VcpuCoreA (L := L) Z s2 σ2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v' hv'
      by_cases ev : v' = vc
      · subst v'
        refine ⟨{ v with vcpuTcb := some (specPtr t) }, updKSc_same _ _ _,
          by rw [hv0_same]; unfold optRefA; rw [if_neg ht_nz], ?_⟩
        rw [hvc_mem2 vc hvc 24#u64 (by decide) (by decide) (Or.inr (by decide))]
        obtain ⟨v0, hkv0, -, hr0⟩ := X.vcpu.core.obj vc hvc; rw [hkv] at hkv0; cases hkv0; exact hr0
      · have hne1 : specPtr v' ≠ specPtr vc := fun e => ev (specPtr_inj e)
        have hne2 : specPtr v' ≠ specPtr t := fun e => by
          obtain ⟨v0, hkv0, -, -⟩ := X.vcpu.core.obj v' hv'; rw [e, hkt] at hkv0; cases hkv0
        obtain ⟨v0, hkv0, ht0, hr0⟩ := X.vcpu.core.obj v' hv'
        exact ⟨v0, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hkv0,
          by rw [← hwa0 v', hvc_mem2 v' hv' 0#u64 (by decide) (by decide) (Or.inl ev), hwa0]; exact ht0,
          by rw [hvc_mem2 v' hv' 24#u64 (by decide) (by decide) (Or.inl ev)]; exact hr0⟩
    · intro p xv hkp
      by_cases ep : p = specPtr vc
      · subst ep; exact ⟨vc, hvc, rfl⟩
      · have hne2 : p ≠ specPtr t := fun e => by subst e; rw [updKSc_other _ ep, updKSc_same] at hkp; cases hkp
        rw [updKSc_other _ ep, updKSc_other _ hne2] at hkp
        exact X.vcpu.core.back p xv hkp
    · intro u hu
      by_cases eu : u = t
      · subst u
        refine ⟨{ x with tcbArch := { x.tcbArch with tcbVcpu := some (specPtr vc) } },
          by rw [updKSc_other _ hne_vc_t.symm, updKSc_same],
          by rw [htv_same]; unfold optRefA; rw [if_neg hvc_nz], ?_⟩
        rw [hrv_all t ht]
        obtain ⟨x0, hkt0, -, hr0⟩ := X.vcpu.core.tcb t ht; rw [hkt] at hkt0; cases hkt0; exact hr0
      · have hne1 : specPtr u ≠ specPtr vc := fun e => by
          obtain ⟨x0, hkt0, -, -⟩ := X.vcpu.core.tcb u hu; rw [e, hkv] at hkt0; cases hkt0
        have hne2 : specPtr u ≠ specPtr t := fun e => eu (specPtr_inj e)
        obtain ⟨x0, hkt0, hv0, hr0⟩ := X.vcpu.core.tcb u hu
        exact ⟨x0, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hkt0,
          by rw [htv_ne u hu eu]; exact hv0, by rw [hrv_all u hu]; exact hr0⟩
    · intro y hy p hcap
      obtain ⟨a0, a8, -, -⟩ := hSw _ hvp0 y (Or.inl hy)
      obtain ⟨c0, c8, -, -⟩ := hLD.offSlot t ht 3664#u64 (Or.inl rfl) y (Or.inl hy)
      have hc' : capAtA (L.mem s2) y = capAtA (L.mem s) y := by
        unfold capAtA
        rw [hmem2 _ (hfa _ (.slot y _ (Or.inl hy) (Or.inl rfl))) a0.symm c0.symm,
            hmem2 _ (hfa _ (.slot y _ (Or.inl hy) (Or.inr (Or.inl rfl)))) a8.symm c8.symm]
      rw [hc'] at hcap; exact X.vcpu.core.cap y hy p hcap
  have hkv_cases : ∀ v' ∈ Z.V, ∀ x', σ2.kheap (specPtr v') = some (.archObj (.vcpu x')) →
      (v' = vc ∧ x' = { v with vcpuTcb := some (specPtr t) }) ∨
      (v' ≠ vc ∧ σ.kheap (specPtr v') = some (.archObj (.vcpu x'))) := by
    intro v' hv' x' hkx
    by_cases ev : v' = vc
    · subst v'; rw [updKSc_same] at hkx; cases hkx; exact Or.inl ⟨rfl, rfl⟩
    · have hne1 : specPtr v' ≠ specPtr vc := fun e => ev (specPtr_inj e)
      have hne2 : specPtr v' ≠ specPtr t := fun e => by
        obtain ⟨v0, hkv0, -, -⟩ := X.vcpu.core.obj v' hv'; rw [e, hkt] at hkv0; cases hkv0
      rw [updKSc_other _ hne1, updKSc_other _ hne2] at hkx; exact Or.inr ⟨ev, hkx⟩
  have hVrel : VcpuRelA (L := L) Z OS Ub s2 σ2 := by
    refine ⟨hVcore, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, X.vcpu.arch, by rw [hksb2]; exact X.vcpu.place⟩
    · intro v' hv'; rw [hvc_mem2 v' hv' 8#u64 (by decide) (by decide) (Or.inr (by decide))]; exact X.vcpu.owner v' hv'
    · intro v' hv' x' hkx
      rw [hvc_mem2 v' hv' 16#u64 (by decide) (by decide) (Or.inr (by decide))]
      rcases hkv_cases v' hv' x' hkx with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · exact X.vcpu.vppi v' hv' v hkv
      · exact X.vcpu.vppi v' hv' x' h0
    · intro v' hv' x' hkx
      rw [hvc_mem2 v' hv' 32#u64 (by decide) (by decide) (Or.inr (by decide))]
      rcases hkv_cases v' hv' x' hkx with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · exact X.vcpu.runOff v' hv' v hkv
      · exact X.vcpu.runOff v' hv' x' h0
    · intro v' hv' x' hkx
      rw [hvc_mem2 v' hv' 40#u64 (by decide) (by decide) (Or.inr (by decide))]
      rcases hkv_cases v' hv' x' hkx with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · exact X.vcpu.runOut v' hv' v hkv
      · exact X.vcpu.runOut v' hv' x' h0
    · intro v' hv' x' hkx i hi
      have hlt : (vcpuRegOffA i).val < 4096 := by rw [vcpuRegOffA_val hi]; omega
      have h8 : (vcpuRegOffA i).val % 8 = 0 := by rw [vcpuRegOffA_val hi]; omega
      have hne0 : vcpuRegOffA i ≠ 0#u64 := fun e => by
        have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; have : (0#u64).val = 0 := rfl; omega
      rw [vcpuRegWA, hvc_mem2 v' hv' (vcpuRegOffA i) hlt h8 (Or.inr hne0)]
      rcases hkv_cases v' hv' x' hkx with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · exact X.vcpu.regs v' hv' v hkv i hi
      · exact X.vcpu.regs v' hv' x' h0 i hi
    · intro v' hv' u hu hne
      by_cases ev : v' = vc
      · subst v'; rw [hv0_same] at hu; subst hu; exact ⟨ht, htv_same⟩
      · rw [← hwa0 v', hvc_mem2 v' hv' 0#u64 (by decide) (by decide) (Or.inl ev), hwa0] at hu
        obtain ⟨huT, huv⟩ := X.vcpu.bind_v2t v' hv' u hu hne
        have hne_u : u ≠ t := fun eu => by subst eu; rw [ht_free] at huv; exact absurd huv.symm (X.vcpu.place.al v' hv').1
        exact ⟨huT, by rw [htv_ne u huT hne_u]; exact huv⟩
    · intro u hu v' hv' hne
      by_cases eu : u = t
      · subst u; rw [htv_same] at hv'; subst hv'; exact ⟨hvc, hv0_same⟩
      · rw [htv_ne u hu eu] at hv'
        obtain ⟨hvV, hvu⟩ := X.vcpu.bind_t2v u hu v' hv' hne
        have hne_v : v' ≠ vc := fun ev => by
          subst ev; rw [hvc_free] at hvu
          exact (hU.tcb_al u hu).ne0 (by rw [← hvu]; rfl)
        exact ⟨hvV, by rw [← hwa0 v', hvc_mem2 v' hvV 0#u64 (by decide) (by decide) (Or.inl hne_v), hwa0]; exact hvu⟩
    · intro v' hv' c hc hne
      rw [hvc_mem2 v' hv' 24#u64 (by decide) (by decide) (Or.inr (by decide))] at hc
      obtain ⟨hcT, hcv⟩ := X.vcpu.run_v2c v' hv' c hc hne
      exact ⟨hcT, by rw [hrv_all c hcT]; exact hcv⟩
    · intro c hc v' hv' hne
      rw [hrv_all c hc] at hv'
      obtain ⟨hvV, hvc'⟩ := X.vcpu.run_c2v c hc v' hv' hne
      exact ⟨hvV, by rw [hvc_mem2 v' hvV 24#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hvc'⟩
    · intro c hc hne
      rw [hrv_all c hc] at hne
      have hst_eq' : L.mem s2 (stA c) = L.mem s (stA c) :=
        hmem2 _ (by rw [stA_eq]; exact aligned_wa (X.vcpu.place.al_t c hc) 3328#u64 (by decide))
          (by rw [stA_eq, ← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc c hc 0#u64 3328#u64 (by decide) (by decide)).symm)
          (by rw [stA_eq]; exact (field_ne hta_t (hU.tcb_al c hc) (by decide) (by decide) (fun _ => by decide)).symm)
      rw [hst_eq']; exact X.vcpu.run_state c hc hne
    · intro u hu hne
      by_cases eu : u = t
      · subst u; rw [hrv_all t ht]; exact ht_norun
      · rw [htv_ne u hu eu] at hne; rw [hrv_all u hu]; exact X.vcpu.bind_run_disj u hu hne
    · intro c hc
      have hni : L.nodeAt s2 c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD := by
        unfold LawfulStore.nodeAt; rw [hksb2]
      rw [hni, hnd_eq c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide)]
      have hidT := hIdleT c hc
      exact ⟨by rw [htv_ne _ hidT (ht_not_idle c hc)]; exact (X.vcpu.idle_no_vcpu c hc).1,
        by rw [hrv_all _ hidT]; exact (X.vcpu.idle_no_vcpu c hc).2⟩
    · intro v' hv' hor
      by_cases ev : v' = vc
      · subst v'
        obtain ⟨y, hy, hcap⟩ := hvc_cap
        refine ⟨y, hy, ?_⟩
        have hya := hU.al_os y hy
        have a := X.vcpu.place.disj_os _ hvp0 y hy
        obtain ⟨c0, c8, -, -⟩ := hOS_tcb t ht 3664#u64 (Or.inl rfl) y hy
        unfold capAtA
        rw [hmem2 _ hya a.1.symm c0.symm, hmem2 _ (aligned_wa hya 8#u64 (by decide)) a.2.1.symm c8.symm]
        exact hcap
      · have hor0 : L.mem s v' ≠ 0#u64 ∨ L.mem s (wa v' 24#u64) ≠ 0#u64 := by
          rcases hor with h | h
          · rw [← hwa0 v', hvc_mem2 v' hv' 0#u64 (by decide) (by decide) (Or.inl ev), hwa0] at h; exact Or.inl h
          · rw [hvc_mem2 v' hv' 24#u64 (by decide) (by decide) (Or.inl ev)] at h; exact Or.inr h
        obtain ⟨y, hy, hcap⟩ := X.vcpu.live v' hv' hor0
        refine ⟨y, hy, ?_⟩
        have hya := hU.al_os y hy
        have a := X.vcpu.place.disj_os _ hvp0 y hy
        obtain ⟨c0, c8, -, -⟩ := hOS_tcb t ht 3664#u64 (Or.inl rfl) y hy
        unfold capAtA
        rw [hmem2 _ hya a.1.symm c0.symm, hmem2 _ (aligned_wa hya 8#u64 (by decide)) a.2.1.symm c8.symm]
        exact hcap
  have hRegs : TcbRegsRelA (L.mem s2) σ2 Z.T := by
    intro u hu xu hku r
    obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA u r
    have hlt := regIdxA_lt r
    have hua := hU.tcb_al u hu
    have hal_r : Aligned (Endp.regA u (regIdxA r)) := by
      rw [hreg_eq]; exact aligned_wa (by unfold Aligned; have := hua.align; omega) _ (by omega)
    rw [hmem2 _ hal_r
      (by rw [hreg_eq, ← hwa0 vc]; exact (X.vcpu.place.disj_tcb vc hvc u hu 0#u64 _ (by decide) (by omega)).symm)
      (by rw [hreg_eq]; exact field_ne hua hta_t (by omega) (by decide) (fun _ => by have h3664 : (3664#u64 : U64).val = 3664 := rfl; omega))]
    by_cases eu : u = t
    · subst u; rw [updKSc_other _ hne_vc_t.symm, updKSc_same] at hku; cases hku
      exact X.regs t ht x hkt r
    · have hne1 : specPtr u ≠ specPtr vc := fun e => by
        obtain ⟨x0, hkt0, -, -⟩ := X.vcpu.core.tcb u hu; rw [e, hkv] at hkt0; cases hkt0
      have hne2 : specPtr u ≠ specPtr t := fun e => eu (specPtr_inj e)
      rw [updKSc_other _ hne1, updKSc_other _ hne2] at hku
      exact X.regs u hu xu hku r
  exact ⟨⟨hJ, hVcore, hS2, hHV⟩, hTr, hCar, hVrel, hF, hRegs⟩

/-! ## Section 3: `vcpu.unbind`, `vcpu.finalise`, `vcpu.detach` refinement -/

/-- Spec helper: the abstract action of `vcpu.unbind` (`fl4VcpuEndRun` followed by
`fl4DissociateVcpuTcb` if the VCPU is bound). -/
def fl4VcpuUnbindExt (vc : ObjRef) : SMonad Unit Unit := do
  fl4VcpuEndRun vc
  let v ← getVcpu vc
  match v.vcpuTcb with
  | some t => fl4DissociateVcpuTcb vc t
  | none => pure ()

set_option maxHeartbeats 400000 in
/-- **`vcpu.unbind` refines `fl4VcpuUnbindExt`**, preserving `VcpuXferStateA` (with updated `Z.hw`
if `complete_run` or `unbind` restores the current thread's VM root). -/
theorem unbind_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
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
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {vc : U64} (hvc : vc ∈ Z.V)
    (hStall : ∀ t ∈ Z.T, ∀ s' a', smp.remote_tcb_stall st ar s' a' t = ok (s', a'))
    (hBufNotS2 : ∀ t ∈ Z.T, ∀ p sz r d mp asid va,
      capAtA (L.mem s) (sbWordA t) ≠ .Frame p sz r d mp true asid va)
    (hRunSched : ∀ t ∈ Z.T, L.mem s (runVcpuA t) ≠ 0#u64 →
      L.mem s (scA t) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA t)) ≠ 0#u64 ∧
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr t ∉ σ.releaseQueue ∧
      Aligned (maxA (L.mem s (scA t))) ∧ stA t ≠ maxA (L.mem s (scA t)))
    (hSlotSt : ∀ t ∈ Z.T, ∀ y, SlotWA Z.th y → stA t ≠ y ∧ stA t ≠ wa y 8#u64 ∧ stA t ≠ wa y 16#u64 ∧ stA t ≠ wa y 24#u64)
    (hOS_st : ∀ t ∈ Z.T, ∀ y ∈ OS, stA t ≠ y ∧ stA t ≠ wa y 8#u64 ∧ stA t ≠ wa y 16#u64 ∧ stA t ≠ wa y 24#u64)
    (hKs_st : ∀ t ∈ Z.T, ∀ o : U64, o.val < ksSizeA → stA t ≠ wa (L.ksb s) o)
    (hSc_st : ∀ t ∈ Z.T, ∀ c ∈ Z.C, stA t ≠ wa c 24#u64 ∧ stA t ≠ wa c 72#u64)
    (hVs_st : ∀ t ∈ Z.T, ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA t))
    (hExt_st : ∀ t ∈ Z.T, ¬ ExtFootE Z.X Z.Y Z.T2 (stA t)) :
    vcpu.unbind st ar s a vc ⦃ res =>
      ∃ hw' σ',
        fl4VcpuUnbindExt (specPtr vc) σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR { Z with hw := hw' } OS Ub m res.2 res.1 σ' ∧
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        L.mem res.1 vc = 0#u64 ∧ L.mem res.1 (wa vc 24#u64) = 0#u64 ∧
        (∀ v' ∈ Z.V, v' ≠ vc → L.mem res.1 v' = L.mem s v') ∧
        (L.mem s vc ≠ 0#u64 → L.mem res.1 (wa (L.mem s vc) 3664#u64) = 0#u64) ∧
        VcpuRunPresA L Z OS s res.1 σ σ' ⦄ := by
  unfold vcpu.unbind
  rw [lift_ok, bind_ok, L.read_eq, bind_ok]
  set caller := L.mem s (wa vc vcpu.RUN_CALLER)
  have hcaller_def : caller = L.mem s (wa vc 24#u64) := by unfold caller vcpu.RUN_CALLER; rfl
  obtain ⟨v, hkv, hvt_spec, hrc_spec⟩ := X.vcpu.core.obj vc hvc
  -- Step 1: end run (`fl4VcpuEndRun`), then Step 2: dissociate TCB if `vc.TCB ≠ 0`
  refine WP.spec_bind (Pₘ := fun r1 =>
      ∃ hw1 σ1,
        fl4VcpuEndRun (Z := Unit) (specPtr vc) σ = ({((), σ1)}, False) ∧
        VcpuXferStateA (L := L) AR { Z with hw := hw1 } OS Ub m r1.2 r1.1 σ1 ∧
        L.ksb r1.1 = L.ksb s ∧ L.cpu r1.1 = L.cpu s ∧
        L.mem r1.1 (wa vc 24#u64) = 0#u64 ∧
        (∀ v' ∈ Z.V, L.mem r1.1 v' = L.mem s v') ∧
        VcpuRunPresA L Z OS s r1.1 σ σ1) ?_ ?_
  · by_cases hcnz : (caller != 0#u64) = true
    · have hc_ne0 : caller ≠ 0#u64 := fun e => by rw [e] at hcnz; exact absurd hcnz (by decide)
      rw [if_pos hcnz]
      obtain ⟨hcallerT, hback⟩ := X.vcpu.run_v2c vc hvc caller hcaller_def.symm hc_ne0
      obtain ⟨xc, hkc, -, -⟩ := X.vcpu.core.tcb caller hcallerT
      rw [hStall caller hcallerT s a, bind_ok]
      have hst_ok : obj.Tcb.state st caller s = ok (L.mem s (stA caller)) := by
        unfold obj.Tcb.state stA; rw [lift_ok, bind_ok, L.read_eq]
      show (do let i1 ← obj.Tcb.state st caller s; if i1 = sched.TS_RUNNING_VM then _ else _) ⦃ _ ⦄
      rw [hst_ok, bind_ok]
      have hst_vm : L.mem s (stA caller) = sched.TS_RUNNING_VM :=
        X.vcpu.run_state caller hcallerT (by rw [hback]; exact (X.vcpu.place.al vc hvc).1)
      rw [if_pos hst_vm]
      have hxc_vm : xc.tcbState = .ext .runningVM := by
        obtain ⟨xt0, hkt0, hst_rel, _⟩ := X.j.1.sch.tcb caller hcallerT
        have hx_eq : xt0 = xc := KernelObject.tcb.inj (Option.some.inj (hkt0.symm.trans hkc))
        rw [hx_eq, hst_vm] at hst_rel
        cases hst_x : xc.tcbState with
        | ext e => cases e <;> simp [hst_x, tsCodeA] at hst_rel ⊢
        | _ => simp [hst_x, tsCodeA] at hst_rel
      have hsome_rc : v.vcpuExt.runCaller = some (specPtr caller) := by
        rw [hrc_spec, ← hcaller_def]; unfold optRefA; rw [if_neg hc_ne0]
      have hint_bv : fl4_abi.consts.vcpu_run_stop.INTERRUPT.bv = RunStop.interrupt.word := by
        unfold fl4_abi.consts.vcpu_run_stop.INTERRUPT RunStop.word; rfl
      refine WP.spec_mono (complete_run_refinesA X hP hAK hVR hU hLD hUbUser hCs hcpu hExt hSw hfa hsub
        hIdleT hksTcb hSlotTcb hOS_tcb hcallerT (hBufNotS2 caller hcallerT) (hRunSched caller hcallerT)
        (hRunSched caller hcallerT (by rw [hback]; exact (X.vcpu.place.al vc hvc).1)).2.2.2.1
        (hSlotSt caller hcallerT) (hOS_st caller hcallerT) (hKs_st caller hcallerT)
        (hSc_st caller hcallerT) (hVs_st caller hcallerT) (hExt_st caller hcallerT)
        hint_bv 0#u64 0#u64 0#u64) ?_
      rintro ⟨s1, a1⟩ ⟨hw1, σ1, hsp1, X1, hksb1, hcpu1, -, hrc1, hv_pres1, -, hpres1⟩
      have hrc1' : L.mem s1 (wa vc 24#u64) = 0#u64 := by
        have h := hrc1 (by rw [hback]; exact (X.vcpu.place.al vc hvc).1)
        rwa [hback] at h
      refine ⟨hw1, σ1, ?_, X1, hksb1, hcpu1, hrc1', hv_pres1, hpres1⟩
      rw [fl4VcpuEndRun_runningVmA hkv hkc hsome_rc hxc_vm]; exact hsp1
    · have hc_eq0 : caller = 0#u64 := by
        by_contra hne; exact hcnz (bne_iff_ne.2 hne)
      rw [if_neg hcnz, WP.spec_ok]
      have hnone_rc : v.vcpuExt.runCaller = none := by
        rw [hrc_spec, ← hcaller_def]; change optRefA caller = none; rw [hc_eq0]; rfl
      exact ⟨Z.hw, σ, fl4VcpuEndRun_noneA hkv hnone_rc, X, rfl, rfl, by rw [← hcaller_def]; exact hc_eq0,
        fun _ _ => rfl, VcpuRunPresA.refl L Z OS s σ⟩
  rintro ⟨s1, a1⟩ ⟨hw1, σ1, hsp1, X1, hksb1, hcpu1, hrc1, hv_pres1, hpres1⟩
  show (do let i1 ← lift (wa vc vcpu.TCB); let t_ptr ← st.read s1 i1; if t_ptr = 0#u64 then _ else _) ⦃ _ ⦄
  have htcb_const : vcpu.TCB = 0#u64 := by unfold vcpu.TCB; rfl
  have hwa0 : wa vc 0#u64 = vc := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  rw [htcb_const, lift_ok, bind_ok, hwa0, L.read_eq, bind_ok]
  obtain ⟨v1, hkv1, hvt1_spec, -⟩ := X1.vcpu.core.obj vc hvc
  by_cases ht0 : L.mem s1 vc = 0#u64
  · rw [if_pos ht0, WP.spec_ok]
    have hnone_vt : v1.vcpuTcb = none := by rw [hvt1_spec, ht0]; rfl
    have hsp_full : fl4VcpuUnbindExt (specPtr vc) σ = ({((), σ1)}, False) := by
      unfold fl4VcpuUnbindExt
      rw [nd_bind_oneSc hsp1, nd_bind_oneSc (getVcpu_eqA hkv1), hnone_vt]; rfl
    exact ⟨hw1, σ1, hsp_full, X1, hksb1, hcpu1, ht0, hrc1, fun v' hv' _ => hv_pres1 v' hv',
      fun h => absurd (by rw [← hv_pres1 vc hvc]; exact ht0) h, hpres1⟩
  · rw [if_neg ht0]
    set t := L.mem s1 vc
    obtain ⟨htT, hback1⟩ := X1.vcpu.bind_v2t vc hvc t rfl ht0
    obtain ⟨xt1, hkt1, htv1_spec, -⟩ := X1.vcpu.core.tcb t htT
    rw [hStall t htT s1 a1, bind_ok]
    refine WP.spec_bind (hAK.vcpu_flush a1 hw1 vc X1.j.1.ar) ?_
    intro a3 hAR3
    have X1_a3 : VcpuXferStateA (L := L) AR { Z with hw := hw1 } OS Ub m a3 s1 σ1 := X1.of_hw hAR3
    have hown_const : vcpu.OWNER_CPU = 8#u64 := by unfold vcpu.OWNER_CPU; rfl
    rw [bind_ok, L.write_eq, bind_ok,
        hown_const, lift_ok, bind_ok, L.write_eq, bind_ok]
    have hset_bound : vcpu.set_bound st (L.wr (L.wr s1 vc 0#u64) (wa vc 8#u64) 0#u64) t 0#u64 =
        ok (L.wr (L.wr (L.wr s1 vc 0#u64) (wa vc 8#u64) 0#u64) (wa t 3664#u64) 0#u64) := by
      unfold vcpu.set_bound; rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec, bind_ok, lift_ok, bind_ok, L.write_eq]
    rw [hset_bound, bind_ok]
    set s3 := L.wr (L.wr (L.wr s1 vc 0#u64) (wa vc 8#u64) 0#u64) (wa t 3664#u64) 0#u64
    have hspsr_idx : regIdxA .spsrEl1 = layout.reg.SPSR_EL1 := by unfold regIdxA layout.reg.SPSR_EL1; rfl
    have hreg_ok : obj.Tcb.reg st t s3 layout.reg.SPSR_EL1 = ok (L.mem s3 (Endp.regA t (regIdxA .spsrEl1))) := by
      rw [hspsr_idx]; unfold obj.Tcb.reg Endp.regA; rw [lift_ok, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok, L.read_eq]
    rw [hreg_ok, bind_ok, regs_sanitise_spsr_eqA, bind_ok]
    set spsr' : U64 := ⟨sanitiseRegister false .spsrEl1 (L.mem s3 (Endp.regA t (regIdxA .spsrEl1))).bv⟩
    have hset_spsr : obj.Tcb.set_reg st t s3 layout.reg.SPSR_EL1 spsr' =
        ok (L.wr s3 (Endp.regA t (regIdxA .spsrEl1)) spsr') := by
      rw [hspsr_idx]; unfold obj.Tcb.set_reg Endp.regA; rw [lift_ok, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok, L.write_eq]
    rw [hset_spsr, bind_ok]
    have hU1 : UbFootDisjA { Z with hw := hw1 } OS Ub :=
      ⟨hU.al_os, hU.disj_slotW, hU.disj_vs, hU.disj_ext, hU.tcb_al, hU.tcb_offVs, hU.tcb_offExt,
       hU.tcb_offOs, hU.tcb_offKs, hU.tcb_offSc⟩
    have hLD1 : TcbLinkDisjA { Z with hw := hw1 } (L.ksb s1) := by
      rw [hksb1]; exact ⟨hLD.offSlot, hLD.offKs, hLD.offSc, hLD.offVs, hLD.offExt⟩
    have hfa1 : ∀ q, FootA (L := L) { Z with hw := hw1 } s1 q → Aligned q := fun q hq => by
      have hq' : FootA (L := L) Z s1 q := by
        match hq with
        | .slot y _ hy hw => exact .slot y q hy hw
        | .nslot _ hn =>
          refine .nslot q ?_
          match hn with
          | .node c _ hc ho => exact .node c q hc ho
          | .cur _ ho => exact .cur q ho
          | .tcb t _ ht ho => exact .tcb t q ht ho
          | .sc c hc => exact .sc c hc
          | .vcpu v _ hv ho => exact .vcpu v q hv ho
          | .irq i hi => exact .irq i hi
          | .cur2 _ ho => exact .cur2 q ho
          | .glob _ ho => exact .glob q ho
          | .tcb2 t _ ht ho => exact .tcb2 t q ht ho
          | .sc2 c hc => exact .sc2 c hc
          | .vs _ hv => exact .vs q hv
          | .ext _ he => exact .ext q he
      exact hfa q (footA_of_ksb_cpuA hksb1 hcpu1 hq')
    have X4 := X1_a3.dissoc_bind hU1 hLD1 hCs (by rw [hcpu1]; exact hcpu)
      hExt hSw hfa1 hsub (fun c hc => X1_a3.j.1.idleT c hc)
      (by rw [hksb1]; exact hksTcb) hSlotTcb hOS_tcb hvc htT rfl hback1 hkv1 hkt1
    set s4 := L.wr s3 (Endp.regA t (regIdxA .spsrEl1)) spsr'
    set σ4 := updKSc (updKSc σ1 (specPtr t) (.tcb (dissociateTcbA xt1))) (specPtr vc)
      (.archObj (.vcpu { v1 with vcpuTcb := none, vcpuExt := { v1.vcpuExt with ownerCpu := 0 } }))
    have hsome_vt : v1.vcpuTcb = some (specPtr t) := by rw [hvt1_spec]; unfold optRefA; rw [if_neg ht0]
    have hsome_tv : xt1.tcbArch.tcbVcpu = some (specPtr vc) := by
      rw [htv1_spec, hback1]; unfold optRefA; rw [if_neg (X.vcpu.place.al vc hvc).1]
    have hsp_full : fl4VcpuUnbindExt (specPtr vc) σ = ({((), σ4)}, False) := by
      unfold fl4VcpuUnbindExt
      rw [nd_bind_oneSc hsp1, nd_bind_oneSc (getVcpu_eqA hkv1), hsome_vt]; dsimp only
      exact fl4DissociateVcpuTcb_eqA X1.vcpu.arch hkv1 hkt1 hsome_vt hsome_tv
    have hksb4 : L.ksb s4 = L.ksb s := by simp [s4, s3, L.ksb_wr, hksb1]
    have hcpu4 : L.cpu s4 = L.cpu s := by simp [s4, s3, L.cpu_wr, hcpu1]
    have hv0_4 : L.mem s4 vc = 0#u64 := by
      obtain ⟨v4, hkv4, hvt4, -⟩ := X4.vcpu.core.obj vc hvc
      rw [updKSc_same] at hkv4; cases hkv4
      by_contra hne; unfold optRefA at hvt4; rw [if_neg hne] at hvt4; cases hvt4
    have hrc_4 : L.mem s4 (wa vc 24#u64) = 0#u64 := by
      obtain ⟨v4, hkv4, -, hrc4⟩ := X4.vcpu.core.obj vc hvc
      rw [updKSc_same] at hkv4; cases hkv4
      obtain ⟨v1', hkv1', -, hrc1'⟩ := X1.vcpu.core.obj vc hvc
      rw [hkv1] at hkv1'; cases hkv1'; rw [hrc1] at hrc1'
      by_contra hne; rw [hrc1'] at hrc4; unfold optRefA at hrc4; rw [if_neg hne] at hrc4; cases hrc4
    have hpres2 : VcpuRunPresA L Z OS s1 s4 σ1 σ4 := by
      have hta_t := hU.tcb_al t htT
      have hal_vc0 : Aligned vc := X.vcpu.place.vc_al hvc
      have hal_vc8 : Aligned (wa vc 8#u64) := X.vcpu.place.vcPage_al (vcpuHdr_in_vcPage hvc (o := 8#u64) (by decide) (by decide))
      have hal_tv : Aligned (wa t 3664#u64) := aligned_wa (by unfold Aligned; have := hta_t.align; omega) 3664#u64 (by decide)
      obtain ⟨hKval_spsr, hreg_spsr⟩ := regA_eq_wa_KA t .spsrEl1
      have hlt_spsr := regIdxA_lt .spsrEl1
      have hal_spsr : Aligned (Endp.regA t (regIdxA .spsrEl1)) := by
        rw [hreg_spsr]; exact aligned_wa (by unfold Aligned; have := hta_t.align; omega) _ (by omega)
      have hmem4 : ∀ q, Aligned q → vc ≠ q → wa vc 8#u64 ≠ q → wa t 3664#u64 ≠ q →
          Endp.regA t (regIdxA .spsrEl1) ≠ q → L.mem s4 q = L.mem s1 q := fun q hq h1 h2 h3 h4 => by
        change L.mem (L.wr (L.wr (L.wr (L.wr s1 vc 0#u64) (wa vc 8#u64) 0#u64) (wa t 3664#u64) 0#u64) (Endp.regA t (regIdxA .spsrEl1)) spsr') q = L.mem s1 q
        rw [mem_wr_neA hal_spsr hq h4, mem_wr_neA hal_tv hq h3, mem_wr_neA hal_vc8 hq h2, mem_wr_neA hal_vc0 hq h1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy
        have hya := hU.al_os y hy
        have hvp0 : VcPage Z.V vc := by rw [← hwa0]; exact vcpuHdr_in_vcPage hvc (o := 0#u64) (by decide) (by decide)
        have hvp8 : VcPage Z.V (wa vc 8#u64) := vcpuHdr_in_vcPage hvc (o := 8#u64) (by decide) (by decide)
        have d0 := X.vcpu.place.disj_os _ hvp0 y hy
        have d8 := X.vcpu.place.disj_os _ hvp8 y hy
        have dtv := hOS_tcb t htT 3664#u64 (Or.inl rfl) y hy
        have dspsr : Endp.regA t (regIdxA .spsrEl1) ≠ y ∧ Endp.regA t (regIdxA .spsrEl1) ≠ wa y 8#u64 ∧
            Endp.regA t (regIdxA .spsrEl1) ≠ wa y 16#u64 ∧ Endp.regA t (regIdxA .spsrEl1) ≠ wa y 24#u64 := by
          rw [hreg_spsr]; exact hU.tcb_offOs t htT _ (by omega) (by omega) y hy
        exact ⟨hmem4 y hya d0.1 d8.1 dtv.1 dspsr.1,
          hmem4 (wa y 8#u64) (aligned_wa hya 8#u64 (by decide)) d0.2.1 d8.2.1 dtv.2.1 dspsr.2.1,
          hmem4 (wa y 16#u64) (aligned_wa hya 16#u64 (by decide)) d0.2.2.1 d8.2.2.1 dtv.2.2.1 dspsr.2.2.1,
          hmem4 (wa y 24#u64) (aligned_wa hya 24#u64 (by decide)) d0.2.2.2 d8.2.2.2 dtv.2.2.2 dspsr.2.2.2⟩
      · intro u hu
        have hta_u := hU.tcb_al u hu
        have hu_al : Aligned u := by unfold Aligned; have := hta_u.align; omega
        have hu_field : ∀ o : U64, (o = 3592#u64 ∨ o = 3464#u64) → L.mem s4 (wa u o) = L.mem s1 (wa u o) := fun o ho => by
          have ho_lt : o.val < 4096 := by rcases ho with rfl | rfl <;> decide
          have ho_8 : o.val % 8 = 0 := by rcases ho with rfl | rfl <;> decide
          refine hmem4 (wa u o) (aligned_wa hu_al o ho_8)
            (by rw [← hwa0]; exact X.vcpu.place.disj_tcb vc hvc u hu 0#u64 o (by decide) ho_lt)
            (X.vcpu.place.disj_tcb vc hvc u hu 8#u64 o (by decide) ho_lt)
            (field_ne hta_t hta_u (by decide) ho_lt (fun _ e => by rcases ho with rfl | rfl <;> exact absurd e (by decide)))
            (by rw [hreg_spsr]
                have h3592 : (3592#u64 : U64).val = 3592 := rfl
                have h3464 : (3464#u64 : U64).val = 3464 := rfl
                exact field_ne hta_t hta_u (by omega) ho_lt (fun _ e => by rcases ho with rfl | rfl <;> omega))
        exact ⟨by unfold inqA; exact hu_field 3592#u64 (Or.inl rfl),
               by unfold scA; exact hu_field 3464#u64 (Or.inr rfl)⟩
      · intro c hc
        have hma_al : Aligned (maxA c) := by
          rw [maxA_eqA]; exact hfa _ (.nslot _ (.sc2 c hc))
        refine hmem4 (maxA c) hma_al
          (by rw [← hwa0, maxA_eqA]; exact X.vcpu.place.disj_sc vc hvc c hc 0#u64 72#u64 (by decide) (by decide))
          (by rw [maxA_eqA]; exact X.vcpu.place.disj_sc vc hvc c hc 8#u64 72#u64 (by decide) (by decide))
          (by rw [maxA_eqA]; exact (hLD.offSc t htT 3664#u64 (Or.inl rfl) c hc).2)
          (by rw [hreg_spsr, maxA_eqA]; exact hU.tcb_offSc t htT _ (by omega) (by omega) c hc 72#u64 (by decide))
      · intro c hc
        have hnd_eq : L.nodeAt s4 c layout.node.IDLE_THREAD = L.nodeAt s1 c layout.node.IDLE_THREAD := by
          unfold LawfulStore.nodeAt; rw [hksb4, hksb1]
        rw [hnd_eq]
        have hnd_al : Aligned (L.nodeAt s1 c layout.node.IDLE_THREAD) :=
          X1.vcpu.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)
        have hnd_lt : (layout.node.IDLE_THREAD : U64).val < 4288 := by unfold layout.node.IDLE_THREAD; decide
        have hc128 := hCs c hc
        have hksFit1 := X1.j.1.ksFit
        have hnd_val : (L.nodeAt s1 c layout.node.IDLE_THREAD).val =
            (L.ksb s1).val + 223488 + c.val * 4288 + (layout.node.IDLE_THREAD : U64).val := by
          have hk := (L.ksb s1).hBounds; have hc' := c.hBounds
          simp only [ksSizeA] at hksFit1
          simp [LawfulStore.nodeAt, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
            U64.size_def, U64.numBits, UScalar.size] at hk hc' ⊢; omega
        let kOff : U64 := ⟨BitVec.ofNat 64 (223488 + c.val * 4288 + (layout.node.IDLE_THREAD : U64).val)⟩
        have hkOff_val : kOff.val = 223488 + c.val * 4288 + (layout.node.IDLE_THREAD : U64).val := by
          change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hks_lt : kOff.val < ksSizeA := by rw [hkOff_val]; unfold ksSizeA; omega
        have hnd_wa : L.nodeAt s1 c layout.node.IDLE_THREAD = wa (L.ksb s) kOff := by
          apply UScalar.eq_of_val_eq; rw [hnd_val, hksb1, wa_valP, hkOff_val]
          rw [hksb1] at hksFit1; simp only [ksSizeA] at hksFit1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hvp0 : VcPage Z.V vc := by rw [← hwa0]; exact vcpuHdr_in_vcPage hvc (o := 0#u64) (by decide) (by decide)
        have hvp8 : VcPage Z.V (wa vc 8#u64) := vcpuHdr_in_vcPage hvc (o := 8#u64) (by decide) (by decide)
        refine hmem4 (L.nodeAt s1 c layout.node.IDLE_THREAD) hnd_al
          (X1.vcpu.place.disj_node hksFit1 hvp0 hc128 hnd_lt)
          (X1.vcpu.place.disj_node hksFit1 hvp8 hc128 hnd_lt)
          (by rw [hnd_wa]; exact hLD.offKs t htT 3664#u64 (Or.inl rfl) kOff hks_lt)
          (by rw [hreg_spsr, hnd_wa]; exact hksTcb t htT _ (by omega) (by omega) kOff hks_lt)
      · intro q hq
        have hq2 := inUserFrame_updKScA (o1 := .tcb (dissociateTcbA xt1)) hkt1 (fun _ h => by cases h) hq
        have hne_vc_t' : specPtr vc ≠ specPtr t := fun e => by rw [e, hkt1] at hkv1; cases hkv1
        exact inUserFrame_updKScA (by rw [updKSc_other _ hne_vc_t']; exact hkv1) (fun _ h => by cases h) hq2
      · intro u hu hne
        have hta_u := hU.tcb_al u hu
        have hrv_eq : L.mem s4 (runVcpuA u) = L.mem s1 (runVcpuA u) :=
          hmem4 (runVcpuA u) (by unfold runVcpuA; exact aligned_wa (by unfold Aligned; have := hta_u.align; omega) 3672#u64 (by decide))
            (by rw [← hwa0]; unfold runVcpuA; exact X.vcpu.place.disj_tcb vc hvc u hu 0#u64 3672#u64 (by decide) (by decide))
            (by unfold runVcpuA; exact X.vcpu.place.disj_tcb vc hvc u hu 8#u64 3672#u64 (by decide) (by decide))
            (by unfold runVcpuA; exact field_ne hta_t hta_u (by decide) (by decide) (fun _ => by decide))
            (by rw [hreg_spsr]; unfold runVcpuA
                have h3672 : (3672#u64 : U64).val = 3672 := rfl
                exact field_ne hta_t hta_u (by omega) (by decide) (fun _ => by omega))
        rwa [hrv_eq] at hne
    have hv_other4 : ∀ v' ∈ Z.V, v' ≠ vc → L.mem s4 v' = L.mem s v' := fun v' hv' hne => by
      have hta_t := hU.tcb_al t htT
      have hal_vc0 : Aligned vc := X.vcpu.place.vc_al hvc
      have hal_vc8 : Aligned (wa vc 8#u64) := X.vcpu.place.vcPage_al (vcpuHdr_in_vcPage hvc (o := 8#u64) (by decide) (by decide))
      have hal_tv : Aligned (wa t 3664#u64) := aligned_wa (by unfold Aligned; have := hta_t.align; omega) 3664#u64 (by decide)
      obtain ⟨hKval_spsr, hreg_spsr⟩ := regA_eq_wa_KA t .spsrEl1
      have hlt_spsr := regIdxA_lt .spsrEl1
      have hal_spsr : Aligned (Endp.regA t (regIdxA .spsrEl1)) := by
        rw [hreg_spsr]; exact aligned_wa (by unfold Aligned; have := hta_t.align; omega) _ (by omega)
      have hwa0' : wa v' 0#u64 = v' := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
      rw [← hv_pres1 v' hv']
      change L.mem (L.wr (L.wr (L.wr (L.wr s1 vc 0#u64) (wa vc 8#u64) 0#u64) (wa t 3664#u64) 0#u64) (Endp.regA t (regIdxA .spsrEl1)) spsr') v' = L.mem s1 v'
      rw [mem_wr_neA hal_spsr (X.vcpu.place.vc_al hv') (by rw [hreg_spsr, ← hwa0']; exact (X.vcpu.place.disj_tcb v' hv' t htT 0#u64 _ (by decide) (by omega)).symm),
          mem_wr_neA hal_tv (X.vcpu.place.vc_al hv') (by rw [← hwa0']; exact (X.vcpu.place.disj_tcb v' hv' t htT 0#u64 3664#u64 (by decide) (by decide)).symm),
          mem_wr_neA hal_vc8 (X.vcpu.place.vc_al hv') (by rw [← hwa0']; exact X.vcpu.place.disj_vcpu hvc hv' hne.symm (by decide) (by decide)),
          mem_wr_neA hal_vc0 (X.vcpu.place.vc_al hv') hne.symm]
    have htv_clr4 : L.mem s vc ≠ 0#u64 → L.mem s4 (wa (L.mem s vc) 3664#u64) = 0#u64 := fun _ => by
      have ht_eq : L.mem s vc = t := (hv_pres1 vc hvc).symm
      rw [ht_eq]
      obtain ⟨xt4, hkt4, htv4, -⟩ := X4.vcpu.core.tcb t htT
      have hne_vc_t' : specPtr vc ≠ specPtr t := fun e => by rw [e, hkt1] at hkv1; cases hkv1
      rw [updKSc_other _ hne_vc_t'.symm, updKSc_same] at hkt4; cases hkt4
      by_contra hne; unfold optRefA at htv4; rw [if_neg hne] at htv4; cases htv4
    have hpres4 : VcpuRunPresA L Z OS s s4 σ σ4 := hpres1.trans hpres2
    have hcur_ok : sched.cur_thread st s4 = ok (L.curW s4) := eq_of_spec_fd (sched.cur_thread.spec s4)
    have heq_ok : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t (L.curW s4) = ok (decide (t = L.curW s4)) := by
      unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; rfl
    rw [hcur_ok, bind_ok, heq_ok, bind_ok]
    by_cases hcur_eq : t = L.curW s4
    · rw [if_pos (by simp [hcur_eq])]
      refine WP.spec_mono (hVR.set_vm_root s4 a3 hw1 t X4.j.1.ar) ?_
      rintro ⟨s5, a5⟩ ⟨hs5, hw5, hAR5⟩
      dsimp only at hs5; subst hs5
      exact ⟨hw5, σ4, hsp_full, X4.of_hw hAR5, hksb4, hcpu4, hv0_4, hrc_4, hv_other4, htv_clr4, hpres4⟩
    · rw [if_neg (by simp [hcur_eq]), WP.spec_ok]
      exact ⟨hw1, σ4, hsp_full, X4, hksb4, hcpu4, hv0_4, hrc_4, hv_other4, htv_clr4, hpres4⟩

/-- **`vcpu.finalise` refines `fl4VcpuUnbindExt`** (`unbind` + `vcpu_flush`). -/
theorem fin_vcpu_jA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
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
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {vc : U64} (hvc : vc ∈ Z.V)
    (hStall : ∀ t ∈ Z.T, ∀ s' a', smp.remote_tcb_stall st ar s' a' t = ok (s', a'))
    (hBufNotS2 : ∀ t ∈ Z.T, ∀ p sz r d mp asid va,
      capAtA (L.mem s) (sbWordA t) ≠ .Frame p sz r d mp true asid va)
    (hRunSched : ∀ t ∈ Z.T, L.mem s (runVcpuA t) ≠ 0#u64 →
      L.mem s (scA t) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA t)) ≠ 0#u64 ∧
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr t ∉ σ.releaseQueue ∧
      Aligned (maxA (L.mem s (scA t))) ∧ stA t ≠ maxA (L.mem s (scA t)))
    (hSlotSt : ∀ t ∈ Z.T, ∀ y, SlotWA Z.th y → stA t ≠ y ∧ stA t ≠ wa y 8#u64 ∧ stA t ≠ wa y 16#u64 ∧ stA t ≠ wa y 24#u64)
    (hOS_st : ∀ t ∈ Z.T, ∀ y ∈ OS, stA t ≠ y ∧ stA t ≠ wa y 8#u64 ∧ stA t ≠ wa y 16#u64 ∧ stA t ≠ wa y 24#u64)
    (hKs_st : ∀ t ∈ Z.T, ∀ o : U64, o.val < ksSizeA → stA t ≠ wa (L.ksb s) o)
    (hSc_st : ∀ t ∈ Z.T, ∀ c ∈ Z.C, stA t ≠ wa c 24#u64 ∧ stA t ≠ wa c 72#u64)
    (hVs_st : ∀ t ∈ Z.T, ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA t))
    (hExt_st : ∀ t ∈ Z.T, ¬ ExtFootE Z.X Z.Y Z.T2 (stA t)) :
    vcpu.finalise st ar s a vc ⦃ res =>
      ∃ hw' σ',
        fl4VcpuUnbindExt (specPtr vc) σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR { Z with hw := hw' } OS Ub m res.2 res.1 σ' ∧
        L.mem res.1 vc = 0#u64 ∧ L.mem res.1 (wa vc 24#u64) = 0#u64 ⦄ := by
  unfold vcpu.finalise
  refine WP.spec_bind (unbind_refinesA X hP hAK hVR hU hLD hUbUser hCs hcpu hExt hSw hfa hsub
    hIdleT hksTcb hSlotTcb hOS_tcb hvc hStall hBufNotS2 hRunSched hSlotSt hOS_st hKs_st hSc_st hVs_st hExt_st) ?_
  rintro ⟨s1, a1⟩ ⟨hw1, σ1, hsp1, X1, -, -, hv0, hrc0, -, -, -⟩
  refine WP.spec_bind (hAK.vcpu_flush a1 hw1 vc X1.j.1.ar) ?_
  intro a2 hAR2
  rw [WP.spec_ok]
  exact ⟨hw1, σ1, hsp1, X1.of_hw hAR2, hv0, hrc0⟩

/-- **Architect E4 `DeadExtA` J2 corollary (`isFinalCap` post of `vcpu::finalise`)**:
for a `.Vcpu vc` slot `x`, if `isFinal = true` then `vcpu.finalise` dissociates `vc`
(`v'.vcpuTcb = none`), and if `isFinal = false` another `.Vcpu vc` cap exists in `OS \ {x}`. -/
theorem fin_vcpu_live_or_dissocA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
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
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {vc x : U64} (hvc : vc ∈ Z.V) (isFinal : Bool)
    (hNonFinal : isFinal = false → ∃ y ∈ OS, y ≠ x ∧ capAtA (L.mem s) y = .Vcpu vc)
    (hStall : ∀ t ∈ Z.T, ∀ s' a', smp.remote_tcb_stall st ar s' a' t = ok (s', a'))
    (hBufNotS2 : ∀ t ∈ Z.T, ∀ p sz r d mp asid va,
      capAtA (L.mem s) (sbWordA t) ≠ .Frame p sz r d mp true asid va)
    (hRunSched : ∀ t ∈ Z.T, L.mem s (runVcpuA t) ≠ 0#u64 →
      L.mem s (scA t) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA t)) ≠ 0#u64 ∧
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr t ∉ σ.releaseQueue ∧
      Aligned (maxA (L.mem s (scA t))) ∧ stA t ≠ maxA (L.mem s (scA t)))
    (hSlotSt : ∀ t ∈ Z.T, ∀ y, SlotWA Z.th y → stA t ≠ y ∧ stA t ≠ wa y 8#u64 ∧ stA t ≠ wa y 16#u64 ∧ stA t ≠ wa y 24#u64)
    (hOS_st : ∀ t ∈ Z.T, ∀ y ∈ OS, stA t ≠ y ∧ stA t ≠ wa y 8#u64 ∧ stA t ≠ wa y 16#u64 ∧ stA t ≠ wa y 24#u64)
    (hKs_st : ∀ t ∈ Z.T, ∀ o : U64, o.val < ksSizeA → stA t ≠ wa (L.ksb s) o)
    (hSc_st : ∀ t ∈ Z.T, ∀ c ∈ Z.C, stA t ≠ wa c 24#u64 ∧ stA t ≠ wa c 72#u64)
    (hVs_st : ∀ t ∈ Z.T, ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA t))
    (hExt_st : ∀ t ∈ Z.T, ¬ ExtFootE Z.X Z.Y Z.T2 (stA t)) :
    (if isFinal then vcpu.finalise st ar s a vc else ok (s, a)) ⦃ res =>
      ∃ hw' σ' v',
        VcpuXferStateA (L := L) AR { Z with hw := hw' } OS Ub m res.2 res.1 σ' ∧
        σ'.kheap (specPtr vc) = some (.archObj (.vcpu v')) ∧
        (v'.vcpuTcb = none ∨ (∃ y ∈ OS, y ≠ x ∧ capAtA (L.mem res.1) y = .Vcpu vc)) ⦄ := by
  cases isFinal with
  | false =>
    rw [if_neg (by decide), WP.spec_ok]
    obtain ⟨v0, hkv0, -, -⟩ := X.vcpu.core.obj vc hvc
    exact ⟨Z.hw, σ, v0, X, hkv0, Or.inr (hNonFinal rfl)⟩
  | true =>
    rw [if_pos rfl]
    refine WP.spec_mono (fin_vcpu_jA X hP hAK hVR hU hLD hUbUser hCs hcpu hExt hSw hfa hsub
      hIdleT hksTcb hSlotTcb hOS_tcb hvc hStall hBufNotS2 hRunSched hSlotSt hOS_st hKs_st hSc_st hVs_st hExt_st) ?_
    rintro ⟨s1, a1⟩ ⟨hw1, σ1, -, X1, hv0, -⟩
    obtain ⟨v1, hkv1, hvt1, -⟩ := X1.vcpu.core.obj vc hvc
    exact ⟨hw1, σ1, v1, X1, hkv1, Or.inl (by rw [hvt1, hv0]; rfl)⟩

/-- Spec helper for `vcpu.detach`: `fl4CancelRun` followed by `fl4VcpuUnbindExt` on any bound VCPU. -/
def fl4VcpuDetachExt (t : ObjRef) : SMonad Unit Unit := do
  fl4CancelRun t
  let vOpt ← archThreadGet ArchTcb.tcbVcpu t
  match vOpt with
  | some vc => fl4VcpuUnbindExt vc
  | none => pure ()

/-- **`vcpu.detach` refines `fl4VcpuDetachExt`** (`cancel_run` + conditional `unbind`). -/
theorem detach_vcpu_jA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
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
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {t : U64} (ht : t ∈ Z.T)
    (hStall : ∀ u ∈ Z.T, ∀ s' a', smp.remote_tcb_stall st ar s' a' u = ok (s', a'))
    (hBufNotS2 : ∀ u ∈ Z.T, ∀ p sz r d mp asid va,
      capAtA (L.mem s) (sbWordA u) ≠ .Frame p sz r d mp true asid va)
    (hRunSched : ∀ u ∈ Z.T, L.mem s (runVcpuA u) ≠ 0#u64 →
      L.mem s (scA u) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA u)) ≠ 0#u64 ∧
      (L.mem s (inqA u) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr u ∉ σ.releaseQueue ∧
      Aligned (maxA (L.mem s (scA u))) ∧ stA u ≠ maxA (L.mem s (scA u)))
    (hSlotSt : ∀ u ∈ Z.T, ∀ y, SlotWA Z.th y → stA u ≠ y ∧ stA u ≠ wa y 8#u64 ∧ stA u ≠ wa y 16#u64 ∧ stA u ≠ wa y 24#u64)
    (hOS_st : ∀ u ∈ Z.T, ∀ y ∈ OS, stA u ≠ y ∧ stA u ≠ wa y 8#u64 ∧ stA u ≠ wa y 16#u64 ∧ stA u ≠ wa y 24#u64)
    (hKs_st : ∀ u ∈ Z.T, ∀ o : U64, o.val < ksSizeA → stA u ≠ wa (L.ksb s) o)
    (hSc_st : ∀ u ∈ Z.T, ∀ c ∈ Z.C, stA u ≠ wa c 24#u64 ∧ stA u ≠ wa c 72#u64)
    (hVs_st : ∀ u ∈ Z.T, ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA u))
    (hExt_st : ∀ u ∈ Z.T, ¬ ExtFootE Z.X Z.Y Z.T2 (stA u)) :
    vcpu.detach st ar s a t ⦃ res =>
      ∃ hw' σ',
        fl4VcpuDetachExt (specPtr t) σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR { Z with hw := hw' } OS Ub m res.2 res.1 σ' ⦄ := by
  unfold vcpu.detach
  refine WP.spec_bind (cancel_run_refinesA X hU hLD hCs hcpu hExt hSw hfa hsub hIdleT hOS_tcb ht) ?_
  rintro ⟨s1, a1⟩ ⟨ha1, -, -, hquiet, -, σ1, hsp1, X1⟩
  dsimp only at ha1 ⊢; subst ha1
  have hbound_ok : vcpu.bound st s1 t = ok (L.mem s1 (wa t 3664#u64)) := by
    unfold vcpu.bound; rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec, bind_ok, lift_ok, bind_ok, L.read_eq]
  show (do let v ← vcpu.bound st s1 t; if (v != 0#u64) = true then _ else _) ⦃ _ ⦄
  rw [hbound_ok, bind_ok]
  obtain ⟨xt1, hkt1, htv1_spec, -⟩ := X1.vcpu.core.tcb t ht
  have hatg : archThreadGet (Z := Unit) ArchTcb.tcbVcpu (specPtr t) σ1 = ({(xt1.tcbArch.tcbVcpu, σ1)}, False) := by
    unfold archThreadGet; exact threadGet_eqSc _ hkt1
  by_cases hvnz : (L.mem s1 (wa t 3664#u64) != 0#u64) = true
  · have hv_ne0 : L.mem s1 (wa t 3664#u64) ≠ 0#u64 := fun e => by rw [e] at hvnz; exact absurd hvnz (by decide)
    rw [if_pos hvnz]
    set v := L.mem s1 (wa t 3664#u64)
    obtain ⟨hvV, -⟩ := X1.vcpu.bind_t2v t ht v rfl hv_ne0
    have hsome_tv : xt1.tcbArch.tcbVcpu = some (specPtr v) := by rw [htv1_spec]; unfold optRefA; rw [if_neg hv_ne0]
    have hno_run0 : L.mem s (runVcpuA t) = 0#u64 := by
      by_contra hr_nz
      have htv0 : L.mem s (wa t 3664#u64) = 0#u64 := by
        by_contra htv_nz; exact hr_nz (X.vcpu.bind_run_disj t ht htv_nz)
      obtain ⟨xt0, hkt0, htv0_sp, hrv0_sp⟩ := X.vcpu.core.tcb t ht
      set v0 := L.mem s (runVcpuA t)
      obtain ⟨hv0V, -⟩ := X.vcpu.run_c2v t ht v0 rfl hr_nz
      obtain ⟨xv0, hkv0, -, -⟩ := X.vcpu.core.obj v0 hv0V
      have hsome0 : xt0.tcbExt.tcbRunVcpu = some (specPtr v0) := by
        rw [hrv0_sp]; unfold optRefA; rw [if_neg hr_nz]
      have hsp1' := fl4CancelRun_someA hkt0 hkv0 hsome0
      rw [hsp1'] at hsp1
      have hσ1_eq := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hsp1).1)).2
      have hxt1_eq : xt1 = { xt0 with tcbExt := { xt0.tcbExt with tcbRunVcpu := none } } := by
        rw [← hσ1_eq, updKSc_same] at hkt1; exact KernelObject.tcb.inj (Option.some.inj hkt1.symm)
      rw [hxt1_eq, htv0_sp, htv0] at hsome_tv; cases hsome_tv
    have hs1_eq : s1 = s := hquiet hno_run0
    have hσ1_eq : σ1 = σ := by
      obtain ⟨xt0, hkt0, -, hrv0_sp⟩ := X.vcpu.core.tcb t ht
      have hnone0 : xt0.tcbExt.tcbRunVcpu = none := by rw [hrv0_sp, hno_run0]; rfl
      rw [fl4CancelRun_noneA hkt0 hnone0] at hsp1
      exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hsp1).1)).2.symm
    subst hs1_eq; subst hσ1_eq
    refine WP.spec_mono (unbind_refinesA X hP hAK hVR hU hLD hUbUser hCs hcpu hExt hSw hfa hsub
      hIdleT hksTcb hSlotTcb hOS_tcb hvV hStall hBufNotS2 hRunSched hSlotSt hOS_st hKs_st hSc_st hVs_st hExt_st) ?_
    rintro ⟨s2, a2⟩ ⟨hw2, σ2, hsp2, X2, -, -, -, -, -, -, -⟩
    refine ⟨hw2, σ2, ?_, X2⟩
    unfold fl4VcpuDetachExt
    rw [nd_bind_oneSc hsp1, nd_bind_oneSc hatg, hsome_tv]; exact hsp2
  · have hv_eq0 : L.mem s1 (wa t 3664#u64) = 0#u64 := by
      by_contra hne; exact hvnz (bne_iff_ne.2 hne)
    rw [if_neg hvnz, WP.spec_ok]
    have hnone_tv : xt1.tcbArch.tcbVcpu = none := by rw [htv1_spec, hv_eq0]; rfl
    have hsp_full : fl4VcpuDetachExt (specPtr t) σ = ({((), σ1)}, False) := by
      unfold fl4VcpuDetachExt
      rw [nd_bind_oneSc hsp1, nd_bind_oneSc hatg, hnone_tv]; rfl
    exact ⟨Z.hw, σ1, hsp_full, X1⟩

end bind_ops

end

end Fl4ProofsA64.P3.Vcpu
