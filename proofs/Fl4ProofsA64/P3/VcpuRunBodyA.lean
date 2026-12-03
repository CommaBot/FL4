import Fl4ProofsA64.P3.VcpuRunBaseA

/-! # AArch64 P3 VCPU Run Perform Body (`vcpu_run_bodyA`) -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem runVcpuA_eq (t : U64) : runVcpuA t = wa t 3672#u64 := rfl

private theorem wa_zeroA (x : U64) : wa x 0#u64 = x := by
  apply UScalar.eq_of_val_eq; rw [wa_valP]; have := x.bv.isLt; simp [Nat.mod_eq_of_lt this]

private theorem updKSc_idemA (σ : State Unit) (p : ObjRef) (o1 o2 : KernelObject) :
    updKSc (updKSc σ p o1) p o2 = updKSc σ p o2 := by
  cases σ with
  | mk a ext =>
    cases a
    simp only [updKSc, State.mk.injEq, AbstractState.mk.injEq, true_and, and_true]
    funext q; by_cases h : q = p <;> simp [Function.update, h]

/-! ## Section 4: Label 69 (`ARMVCPURun`, `vcpu.decode_run`) on `VcpuTopPostA` -/

section decode_run
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

theorem getCap_tcbIpcframe_runA {σ : State Unit} {c : ObjRef} {xc : Tcb}
    (hkc : σ.kheap c = some (.tcb xc)) :
    getCap (Z := Unit) (c, tcbCnodeIndex 2) σ = ({(xc.tcbIpcframe, σ)}, False) := by
  unfold getCap; dsimp only
  have hobj : getObject (Z := Unit) c σ = ({(.tcb xc, σ)}, False) := by
    unfold getObject NonDet.getsThe readObject
    simp [NonDet.gets, hkc, NonDet.assertOpt]; rfl
  have hmap2 : tcbCnodeMap xc (tcbCnodeIndex 2) = some xc.tcbIpcframe := by
    unfold tcbCnodeMap tcbCnodeIndex; rfl
  rw [nd_bind_oneSc hobj]; dsimp only
  rw [nd_bind_oneSc (m := pure (tcbCnodeMap xc)) rfl, hmap2]; rfl

theorem lift_vcpu_run_errA {σ : State Unit} {e : SyscallError}
    {m : SEMonad Unit Fl4VcpuInvocation}
    (hm : m.run σ = ({(.error e, σ)}, False)) :
    (NonDetE.liftME Fl4ArchInvocation.vcpu m).run σ = ({(.error e, σ)}, False) :=
  liftME_vcpu_errA hm

theorem lift_vcpu_run_okA {σ : State Unit} {inv : Fl4VcpuInvocation}
    {m : SEMonad Unit Fl4VcpuInvocation}
    (hm : m.run σ = ({(.ok inv, σ)}, False)) :
    (.ok (.vcpu inv), σ) ∈ ((NonDetE.liftME Fl4ArchInvocation.vcpu m).run σ).1 :=
  (liftME_vcpu_okA hm).1

theorem ndE_pure_bindA {E α β : Type} (x : α) (f : α → NonDetE (State Unit) E β) (σ : State Unit) :
    (ExceptT.run ((pure x : NonDetE (State Unit) E α) >>= f) σ) = (f x).run σ := by
  change ((NonDet.pure (Except.ok x) >>= ExceptT.bindCont f) σ) = (f x).run σ
  rw [nd_bind_oneSc (m := NonDet.pure (Except.ok x)) rfl]; rfl

set_option maxHeartbeats 800000 in
theorem vcpu_run_bodyA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (C : VcpuDecCtxA (L := L) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (hVR : VcpuVmRootA st ar AR) (hS2R : VcpuStage2RootA st ar AR)
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) σ.machineState.underlyingMemory)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hBufNotS2 : ∀ p sz r d mp asid va,
      capAtA (L.mem s) (sbWordA (L.curW s)) ≠ .Frame p sz r d mp true asid va)
    (hCurNoRun : L.mem s (runVcpuA (L.curW s)) = 0#u64)
    (hCurNotIdle : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ≠ L.curW s)
    (hCurSched : L.mem s (scA (L.curW s)) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA (L.curW s))) ≠ 0#u64 ∧
      (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr (L.curW s) ∉ σ.releaseQueue)
    (hSlotSt : ∀ y, SlotWA Z.th y → stA (L.curW s) ≠ y ∧ stA (L.curW s) ≠ wa y 8#u64 ∧
      stA (L.curW s) ≠ wa y 16#u64 ∧ stA (L.curW s) ≠ wa y 24#u64)
    (hOS_st : ∀ y ∈ OS, stA (L.curW s) ≠ y ∧ stA (L.curW s) ≠ wa y 8#u64 ∧
      stA (L.curW s) ≠ wa y 16#u64 ∧ stA (L.curW s) ≠ wa y 24#u64)
    (hKs_st : ∀ o : U64, o.val < ksSizeA → stA (L.curW s) ≠ wa (L.ksb s) o)
    (hSc_st : ∀ c ∈ Z.C, stA (L.curW s) ≠ wa c 24#u64 ∧ stA (L.curW s) ≠ wa c 72#u64 ∧
      stA (L.curW s) ≠ maxA c ∧ Aligned (maxA c))
    (hSc_reg : ∀ c ∈ Z.C, Endp.regA (L.curW s) layout.reg.FAULT_IP ≠ maxA c)
    (hVs_st : ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA (L.curW s)))
    (hExt_st : ¬ ExtFootE Z.X Z.Y Z.T2 (stA (L.curW s)))
    (hNtfn : ∀ xct, σ.kheap (specPtr (L.curW s)) = some (.tcb xct) →
      FinishNotificationA (st := st) s σ (L.curW s) xct ∧
      (∀ n, L.mem s (boundA (L.curW s)) = n → n ≠ 0#u64 →
        NtfnStateWordDisjA Z OS Ub (L.ksb s) n ∧ Aligned (ntfnBdA n) ∧
        (∀ b, (∃ i, i < 64 ∧ b = vcpuRegWA vc i) → b ≠ epTSA n ∧ b ≠ ntfnBdA n) ∧
        (∀ v_tcb ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa v_tcb K ≠ epTSA n ∧ wa v_tcb K ≠ ntfnBdA n) ∧
        (∀ b, VcPage Z.V b → b ≠ epTSA n ∧ b ≠ ntfnBdA n) ∧
        (∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → wa t K ≠ epTSA n ∧ wa t K ≠ ntfnBdA n)))
    {args : List U64} {a0 a1 a2 frame : U64}
    (hm2_0 : ¬ (a2.bv &&& ~~~smAll ≠ 0))
    (hcurT : L.curW s ∈ Z.T)
    {xct : Tcb} (hkct : σ.kheap (specPtr (L.curW s)) = some (.tcb xct))
    (hsb_os : sbWordA (L.curW s) ∈ OS)
    {v0 : Vcpu} (hkv0 : σ.kheap (specPtr vc) = some (.archObj (.vcpu v0)))
    (hvt0 : v0.vcpuTcb = optRefA (L.mem s vc))
    (hvt_eq0 : L.mem s vc ≠ 0#u64) (hvt_ct : L.mem s vc ≠ L.curW s)
    (hct_v0 : L.mem s (wa (L.curW s) 3664#u64) = 0#u64)
    (hrc_eq0 : L.mem s (wa vc 24#u64) = 0#u64)
    (hrc_off : vcpu.RUN_CALLER = 24#u64)
    (hWin : FrameWinA Ub frame)
    (hvtT : L.mem s vc ∈ Z.T)
    (hCs128 : ∀ c ∈ Z.Cs, c.val < 128) (hcpu128 : (L.cpu s).val < 128)
    (hX0 : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hst_restart : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ (specPtr (L.curW s)) xct .restart)}, False))
    (vgic_c : U64 × Array U64 16#usize) (vgic_s : Word × List Word)
    (hVgic : a1.bv &&& (smVgic ||| smVgicLr) ≠ 0 →
      vgic_c.1.bv = vgic_s.1 ∧ vgic_s.1 >>> 32 = 0 ∧
      vgic_s.2.length = fl4NumLrs ∧ ∀ j, j < fl4NumLrs → (vgic_c.2.val[j]!).bv = vgic_s.2[j]!)
    (hd_ok : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
      ({(.ok (.run (specPtr vc) (specPtr (L.curW s)) (specPtr frame) a0.bv a1.bv a2.bv vgic_s), σ)}, False))
    (a3 : A) (hAR3 : AR a3 Z.hw) :
    (do
      let i21 ← lift (wa vc vcpu.OWNER_CPU)
      let s3 ← st.write s i21 (wa (L.cpu s) 1#u64)
      let s4 ← vcpu.write_state_from_frame st ar s3 a3 vc frame a1 vgic_c
      let i22 ← lift (wa vc vcpu.RUN_CALLER)
      let s5 ← st.write s4 i22 (L.curW s)
      let i23 ← lift (wa vc vcpu.RUN_OFFSET)
      let s6 ← st.write s5 i23 a0
      let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
      let s7 ← st.write s6 i24 a2
      let i25 ← layout.tcb.RUN_VCPU
      let i26 ← lift (wa (L.curW s) i25)
      let s8 ← st.write s7 i26 vc
      let (s9, a4) ← vspace.set_stage2_root st ar s8 a3 (L.mem s vc)
      let s10 ← sched.set_thread_state st s9 (L.curW s) sched.TS_RUNNING_VM
      let (s11, a5) ← vcpu.check st ar s10 a4 (L.curW s)
      ok (core.result.Result.Ok (), s11, a5)) ⦃ res =>
      VcpuTopPostA (L := L) AR Z OS m true σ
        ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
          decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ) s res ⦄ := by
  set ct := L.curW s
  set v_tcb := L.mem s vc
  set σ_r := stUpdA σ (specPtr ct) xct .restart
  have how_off : vcpu.OWNER_CPU = 8#u64 := by unfold vcpu.OWNER_CPU; rfl
  rw [how_off, lift_ok, bind_ok, L.write_eq, bind_ok]
  have X_a3 : VcpuXferStateA (L := L) AR Z OS Ub m a3 s σ := hX0.of_hw hAR3
  obtain ⟨X3, hpres3⟩ := X_a3.write_owner_cpu hCs128 hcpu128 C.hExt C.hSw C.hfa C.hsub (fun c hc => X_a3.j.1.idleT c hc) C.hvc
  set s3 := L.wr s (wa vc 8#u64) (wa (L.cpu s) 1#u64)
  have hksb3 : L.ksb s3 = L.ksb s := L.ksb_wr _ _ _
  have hcpu3 : L.cpu s3 = L.cpu s := L.cpu_wr _ _ _
  have hfa3 : ∀ q, FootA (L := L) Z s3 q → Aligned q := fun q hq => C.hfa q (footA_of_ksb_cpuA hksb3 hcpu3 hq)
  have hvc_tcb3 : L.mem s3 vc = v_tcb := by
    rw [← wa_zeroA vc, mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 8#u64 (by decide))
      (aligned_wa (C.hV.place.vc_al C.hvc) 0#u64 (by decide))
      (vc_off_ne C.hV.place C.hvc C.hvc (by decide) (by decide) (fun _ => by decide)), wa_zeroA]
  have hne_reg_vc : ∀ i, i < 64 → vcpuRegWA vc i ≠ vc := fun i hi => by
    unfold vcpuRegWA; conv_rhs => rw [← wa_zeroA vc]
    exact vc_off_ne C.hV.place C.hvc C.hvc (o1 := vcpuRegOffA i) (o2 := 0#u64) (by rw [vcpuRegOffA_val hi]; omega) (by decide)
      (fun _ e => by have h0 : (0#u64).val = 0 := rfl; have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi, h0] at this; omega)
  have hne_tcb_vc : ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa v_tcb K ≠ vc := fun K _ hK => by
    rw [← wa_zeroA vc]; exact (C.hV.place.disj_tcb vc C.hvc v_tcb hvtT 0#u64 K (by decide) (by omega)).symm
  -- Combine `write_state_from_frame_refinesA` with `write_state_from_frame_writesInA`
  have hWsf_both : vcpu.write_state_from_frame st ar s3 a3 vc frame a1 vgic_c ⦃ s4 =>
      (∃ σ4, fl4WriteStateFromFrame (specPtr vc) (specPtr frame) a1.bv vgic_s σ = ({((), σ4)}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a3 s4 σ4) ∧
      WritesIn st s3 s4 (VcpuWriteFrameSetA vc v_tcb) ⦄ :=
    WP.spec_and
      (write_state_from_frame_refinesA X3 hP hU hCs128 (hcpu3 ▸ hcpu128) C.hExt C.hSw hfa3 C.hsub
        (fun c hc => X3.j.1.idleT c hc) (by rw [hksb3]; exact hksTcb) hSlotTcb C.hvc hWin hVgic)
      (write_state_from_frame_writesInA hP (C.hV.place.vc_al C.hvc) (hU.tcb_al v_tcb hvtT) hvc_tcb3 hne_reg_vc hne_tcb_vc)
  refine WP.spec_bind hWsf_both ?_
  rintro s4 ⟨⟨σ4, hsp4, X4⟩, hw4⟩
  have hksb4 : L.ksb s4 = L.ksb s := hw4.1.trans hksb3
  have hcpu4 : L.cpu s4 = L.cpu s := hw4.2.1.trans hcpu3
  have hfa4 : ∀ q, FootA (L := L) Z s4 q → Aligned q := fun q hq => C.hfa q (footA_of_ksb_cpuA hksb4 hcpu4 hq)
  -- Show `s4` preserves `vc.RUN_CALLER = 0`, `ct.VCPU = 0`, `ct.RUN_VCPU = 0`, `scA ct`, `inqA ct`, `maxA`, `IDLE_THREAD`, `OS`
  have hnot_wsf_vc24 : ¬ VcpuWriteFrameSetA vc v_tcb (wa vc 24#u64) := fun h => by
    rcases h with heq | ⟨i, hi, heq⟩ | ⟨K, _, hK, heq⟩
    · exact vc_off_ne C.hV.place C.hvc C.hvc (by decide) (by decide) (fun _ => by decide) heq
    · exact vc_off_ne C.hV.place C.hvc C.hvc (by decide) (by rw [vcpuRegOffA_val hi]; omega)
        (fun _ e => by have h24 : (24#u64).val = 24 := rfl; have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi, h24] at this; omega) heq
    · exact C.hV.place.disj_tcb vc C.hvc v_tcb hvtT 24#u64 K (by decide) (by omega) heq
  have hnot_wsf_tcb : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → (t = v_tcb → o.val < 256 ∨ 3328 ≤ o.val) →
      ¬ VcpuWriteFrameSetA vc v_tcb (wa t o) := fun t ht o ho hne h => by
    rcases h with heq | ⟨i, hi, heq⟩ | ⟨K, hK1, hK2, heq⟩
    · exact C.hV.place.disj_tcb vc C.hvc t ht 16#u64 o (by decide) ho heq.symm
    · exact C.hV.place.disj_tcb vc C.hvc t ht (vcpuRegOffA i) o (by rw [vcpuRegOffA_val hi]; omega) ho heq.symm
    · exact field_ne (hU.tcb_al t ht) (hU.tcb_al v_tcb hvtT) ho (by omega)
        (fun e => by subst e; intro eq; rcases hne rfl with h1 | h2 <;> omega) heq
  have hrc4 : L.mem s4 (wa vc 24#u64) = 0#u64 := by
    have h3 : L.mem s3 (wa vc 24#u64) = 0#u64 := by
      rw [mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 8#u64 (by decide))
        (aligned_wa (C.hV.place.vc_al C.hvc) 24#u64 (by decide))
        (vc_off_ne C.hV.place C.hvc C.hvc (by decide) (by decide) (fun _ => by decide))]; exact hrc_eq0
    rw [hw4.2.2 _ (aligned_wa (C.hV.place.vc_al C.hvc) 24#u64 (by decide)) hnot_wsf_vc24]; exact h3
  have hct_eq4 : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s4 (wa ct o) = L.mem s (wa ct o) := fun o ho ho8 => by
    rw [hw4.2.2 _ (aligned_wa (C.hV.place.al_t ct hcurT) o ho8)
      (hnot_wsf_tcb ct hcurT o ho (fun e => absurd e.symm hvt_ct))]
    exact mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 8#u64 (by decide))
      (aligned_wa (C.hV.place.al_t ct hcurT) o ho8)
      (C.hV.place.disj_tcb vc C.hvc ct hcurT 8#u64 o (by decide) ho)
  have htv4 : L.mem s4 (wa ct 3664#u64) = 0#u64 := by
    rw [hct_eq4 3664#u64 (by decide) (by decide)]; exact hct_v0
  have hrv4 : L.mem s4 (runVcpuA ct) = 0#u64 := by
    rw [runVcpuA_eq, hct_eq4 3672#u64 (by decide) (by decide), ← runVcpuA_eq]; exact hCurNoRun
  have hsc4 : L.mem s4 (scA ct) = L.mem s (scA ct) := by
    rw [scA_eq, hct_eq4 3464#u64 (by decide) (by decide), ← scA_eq]
  have hiq4 : L.mem s4 (inqA ct) = L.mem s (inqA ct) := by
    rw [inqA_eq, hct_eq4 3592#u64 (by decide) (by decide), ← inqA_eq]
  have hmax4 : ∀ c ∈ Z.C, L.mem s4 (maxA c) = L.mem s (maxA c) := fun c hc => by
    rw [hw4.2.2 _ (hSc_st c hc).2.2.2 (fun h => by
      rcases h with heq | ⟨i, hi, heq⟩ | ⟨K, _, hK, heq⟩
      · rw [maxA_eqA] at heq
        exact C.hV.place.disj_sc vc C.hvc c hc 16#u64 72#u64 (by decide) (by decide) heq.symm
      · rw [maxA_eqA] at heq
        exact C.hV.place.disj_sc vc C.hvc c hc (vcpuRegOffA i) 72#u64 (by rw [vcpuRegOffA_val hi]; omega) (by decide) heq.symm
      · rw [maxA_eqA] at heq
        exact hU.tcb_offSc v_tcb hvtT K (by omega) (by omega) c hc 72#u64 (by decide) heq.symm)]
    exact hpres3.sc_max c hc
  have hidle4 : ∀ c ∈ Z.Cs, L.mem s4 (L.nodeAt s4 c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) := fun c hc => by
    rw [nodeAt_ksb hw4.1, hw4.2.2 _ (X3.vcpu.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)) (fun h => by
      have hnd3 : L.nodeAt s3 c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD := nodeAt_ksb hksb3 _ _
      rw [hnd3] at h
      obtain ⟨o, ho, heq_ks⟩ := nodeAt_eq_wa_ksbA (L := L) s c layout.node.IDLE_THREAD (hCs128 c hc) (by unfold layout.node.IDLE_THREAD; decide)
      rcases h with heq | ⟨i, hi, heq⟩ | ⟨K, hK1, hK2, heq⟩
      · have hfit := C.E.j.1.ksFit
        have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
        exact C.hV.place.disj_ks _ ⟨vc, C.hvc, 16#u64, by decide, by decide, rfl⟩ (by rw [← heq, heq_ks, hv]; omega)
      · have hfit := C.E.j.1.ksFit
        have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
        exact C.hV.place.disj_ks _ (vcpuRegWA_in_vcPage C.hvc hi) (by rw [← heq, heq_ks, hv]; omega)
      · exact hksTcb v_tcb hvtT K hK1 hK2 o ho (heq.symm.trans heq_ks))]
    exact hpres3.idle c hc
  have hos4 : OSKeep st OS s s4 := fun y hy => by
    have hal_y := C.hV.place.al_os y hy
    have hdisj : ∀ q, q = y ∨ q = wa y 8#u64 ∨ q = wa y 16#u64 ∨ q = wa y 24#u64 →
        ¬ VcpuWriteFrameSetA vc v_tcb q := fun q hq hw => by
      rcases hw with heq | ⟨i, hi, heq⟩ | ⟨K, hK1, hK2, heq⟩
      · have hd := C.hV.place.disj_os _ ⟨vc, C.hvc, 16#u64, by decide, by decide, rfl⟩ y hy
        rcases hq with rfl | rfl | rfl | rfl
        · exact hd.1 heq.symm
        · exact hd.2.1 heq.symm
        · exact hd.2.2.1 heq.symm
        · exact hd.2.2.2 heq.symm
      · have hd := C.hV.place.disj_os _ (vcpuRegWA_in_vcPage C.hvc hi) y hy
        rcases hq with rfl | rfl | rfl | rfl
        · exact hd.1 heq.symm
        · exact hd.2.1 heq.symm
        · exact hd.2.2.1 heq.symm
        · exact hd.2.2.2 heq.symm
      · have hd := hU.tcb_offOs v_tcb hvtT K (by omega) (by omega) y hy
        rcases hq with rfl | rfl | rfl | rfl
        · exact hd.1 heq.symm
        · exact hd.2.1 heq.symm
        · exact hd.2.2.1 heq.symm
        · exact hd.2.2.2 heq.symm
    exact ⟨(hw4.2.2 _ hal_y (hdisj _ (Or.inl rfl))).trans (hpres3.os y hy).1,
           (hw4.2.2 _ (aligned_wa hal_y 8#u64 (by decide)) (hdisj _ (Or.inr (Or.inl rfl)))).trans (hpres3.os y hy).2.1,
           (hw4.2.2 _ (aligned_wa hal_y 16#u64 (by decide)) (hdisj _ (Or.inr (Or.inr (Or.inl rfl))))).trans (hpres3.os y hy).2.2.1,
           (hw4.2.2 _ (aligned_wa hal_y 24#u64 (by decide)) (hdisj _ (Or.inr (Or.inr (Or.inr rfl))))).trans (hpres3.os y hy).2.2.2⟩
  -- Apply `fl4WriteStateFromFrame_comm_updA` to commute `.restart` past `fl4WriteStateFromFrame`!
  have hvt0_some : v0.vcpuTcb = some (specPtr v_tcb) := by
    rw [hvt0]; unfold optRefA; rw [if_neg hvt_eq0]
  have hne_ct_vc : specPtr ct ≠ specPtr vc := fun e => by rw [e, hkv0] at hkct; cases hkct
  have hne_ct_vt : specPtr ct ≠ specPtr v_tcb := fun e => hvt_ct (specPtr_inj e).symm
  obtain ⟨hkh4_other, -, hrel4, huf4, hsp4_r⟩ :=
    fl4WriteStateFromFrame_comm_updA (x1 := { xct with tcbState := .restart }) hne_ct_vc hne_ct_vt hkv0 hvt0_some hsp4
  have hkt4 : σ4.kheap (specPtr ct) = some (.tcb xct) := by
    rw [hkh4_other (specPtr ct) hne_ct_vc hne_ct_vt]; exact hkct
  obtain ⟨v4, hkv4, -, -⟩ := X4.vcpu.core.obj vc C.hvc
  have hcur4_eq : L.curW s4 = ct := by
    unfold LawfulStore.curW; rw [hcpu4, nodeAt_ksb hw4.1, hw4.2.2 _ (X3.vcpu.place.node_al (L.cpu s) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide)) (fun h => by
      rw [nodeAt_ksb hksb3] at h
      obtain ⟨o, ho, heq_ks⟩ := nodeAt_eq_wa_ksbA (L := L) s (L.cpu s) layout.node.CUR_THREAD hcpu128 (by unfold layout.node.CUR_THREAD; decide)
      rcases h with heq | ⟨i, hi, heq⟩ | ⟨K, hK1, hK2, heq⟩
      · have hfit := C.E.j.1.ksFit
        have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
        exact C.hV.place.disj_ks _ ⟨vc, C.hvc, 16#u64, by decide, by decide, rfl⟩ (by rw [← heq, heq_ks, hv]; omega)
      · have hfit := C.E.j.1.ksFit
        have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
        exact C.hV.place.disj_ks _ (vcpuRegWA_in_vcPage C.hvc hi) (by rw [← heq, heq_ks, hv]; omega)
      · exact hksTcb v_tcb hvtT K hK1 hK2 o ho (heq.symm.trans heq_ks))]
    rw [nodeAt_ksb hksb3]
    obtain ⟨o, ho, heq_ks⟩ := nodeAt_eq_wa_ksbA (L := L) s (L.cpu s) layout.node.CUR_THREAD hcpu128 (by unfold layout.node.CUR_THREAD; decide)
    exact mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 8#u64 (by decide))
      (C.hV.place.node_al (L.cpu s) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide))
      (fun e => by
        have hfit := C.E.j.1.ksFit
        have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
        exact C.hV.place.disj_ks _ ⟨vc, C.hvc, 8#u64, by decide, by decide, rfl⟩ (by rw [e, heq_ks, hv]; omega))
  -- Now write `RUN_CALLER`, `RUN_OFFSET`, `RUN_OUT_MASK`, `RUN_VCPU`, `set_stage2_root`, `TS_RUNNING_VM`!
  have hro_off : vcpu.RUN_OFFSET = 32#u64 := by unfold vcpu.RUN_OFFSET; rfl
  have hrm_off : vcpu.RUN_OUT_MASK = 40#u64 := by unfold vcpu.RUN_OUT_MASK; rfl
  rw [hrc_off, lift_ok, bind_ok, L.write_eq, bind_ok,
      hro_off, lift_ok, bind_ok, L.write_eq, bind_ok,
      hrm_off, lift_ok, bind_ok, L.write_eq, bind_ok,
      layout_tcb_run_vcpu_eqA, bind_ok, lift_ok, bind_ok, ← runVcpuA_eq, L.write_eq, bind_ok]
  refine WP.spec_bind (hS2R.set_stage2_root _ a3 Z.hw v_tcb X4.j.1.ar) ?_
  rintro ⟨s9, a4⟩ ⟨hs9, hAR4⟩
  dsimp only at hs9; subst hs9
  have X4_a4 : VcpuXferStateA (L := L) AR Z OS Ub m a4 s4 σ4 := X4.of_hw hAR4
  have hscC : L.mem s (scA ct) ∈ Z.C := C.E.j.1.rest.scMem ct hcurT hCurSched.1
  obtain ⟨hsts_ok, hsp_enter, X10, hos10, hmeta10, hmax10, hidle10⟩ :=
    X4_a4.enter_run_vm (offset := a0) hU (by rw [hksb4]; exact hLD) hCs128 (hcpu4 ▸ hcpu128)
      C.hExt C.hSw hfa4 C.hsub (fun c hc => X4_a4.j.1.idleT c hc) hOS_tcb
      (by rw [hcur4_eq]; exact hSlotSt) (by rw [hcur4_eq]; exact hOS_st)
      (by rw [hcur4_eq, hksb4]; exact hKs_st) (by rw [hcur4_eq]; exact hSc_st)
      (by rw [hcur4_eq, hksb4]; exact hVs_st) (by rw [hcur4_eq]; exact hExt_st)
      hcur4_eq.symm C.hvc hcurT hrc4 htv4 hrv4
      (fun c hc => by rw [hidle4 c hc]; exact hCurNotIdle c hc)
      (hsc4 ▸ hCurSched.1)
      (by show L.mem s4 (maxA (L.mem s4 (scA ct))) ≠ 0#u64; rw [hsc4, hmax4 _ hscC]; exact hCurSched.2.1)
       (hiq4 ▸ hCurSched.2.2.1) (by rw [hrel4]; exact hCurSched.2.2.2)
       (Classical.not_not.mp hm2_0)
       (by obtain ⟨y, hy, hc⟩ := C.hV.live vc C.hvc (Or.inl hvt_eq0); exact ⟨y, hy, by unfold capAtA; rw [(hos4 y hy).1, (hos4 y hy).2.1]; exact hc⟩)
       hkv4 hkt4
  refine WP.spec_bind (Pₘ := fun r => r = L.wr (L.wr (L.wr (L.wr (L.wr s4 (wa vc 24#u64) ct) (wa vc 32#u64) a0) (wa vc 40#u64) a2) (runVcpuA ct) vc) (stA ct) sched.TS_RUNNING_VM)
    (by rw [hsts_ok]; exact (WP.spec_ok _).2 rfl) ?_
  rintro _ rfl
  set s10 := L.wr (L.wr (L.wr (L.wr (L.wr s4 (wa vc 24#u64) ct) (wa vc 32#u64) a0) (wa vc 40#u64) a2) (runVcpuA ct) vc) (stA ct) sched.TS_RUNNING_VM
  set v10 := { v4 with vcpuExt := { v4.vcpuExt with runCaller := some (specPtr ct), runOffset := a0.bv, runOutMask := a2.bv } }
  set x10 : Tcb := { xct with tcbState := .ext .runningVM, tcbExt := { xct.tcbExt with tcbRunVcpu := some (specPtr vc) } }
  set σ10 := updKSc (updKSc σ4 (specPtr vc) (.archObj (.vcpu v10))) (specPtr ct) (.tcb x10)
  have hksb10 : L.ksb s10 = L.ksb s := by simp [s10, L.ksb_wr, hksb4]
  have hcpu10 : L.cpu s10 = L.cpu s := by simp [s10, L.cpu_wr, hcpu4]
  have hfa10 : ∀ q, FootA (L := L) Z s10 q → Aligned q := fun q hq => C.hfa q (footA_of_ksb_cpuA hksb10 hcpu10 hq)
  have hUb10 : ∀ q ∈ Ub, inUserFrame (specPtr q) σ10 := fun q hq =>
    inUserFrame_updKScA (by rw [updKSc_other _ hne_ct_vc]; exact hkt4) (fun _ e => by cases e)
      (inUserFrame_updKScA hkv4 (fun _ e => by cases e) (huf4 _ (hUbUser q hq)))
  have hBuf10 : ∀ p sz r d mp asid va,
      capAtA (L.mem s10) (sbWordA ct) ≠ .Frame p sz r d mp true asid va := by
    have hcap10 : capAtA (L.mem s10) (sbWordA ct) = capAtA (L.mem s) (sbWordA ct) := by
      unfold capAtA; rw [(hos10 _ hsb_os).1, (hos10 _ hsb_os).2.1, (hos4 _ hsb_os).1, (hos4 _ hsb_os).2.1]
    rw [hcap10]; exact hBufNotS2
  have hVm10 : L.mem s10 (stA ct) = sched.TS_RUNNING_VM →
      L.mem s10 (scA ct) ≠ 0#u64 ∧ L.rmax s10 (L.mem s10 (scA ct)) ≠ 0#u64 ∧
      (L.mem s10 (inqA ct) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr ct ∉ σ10.releaseQueue ∧
      Aligned (maxA (L.mem s10 (scA ct))) ∧ stA ct ≠ maxA (L.mem s10 (scA ct)) := fun _ => by
    rw [(hmeta10 ct hcurT).2, (hmeta10 ct hcurT).1, hsc4, hiq4]
    refine ⟨hCurSched.1, ?_, hCurSched.2.2.1, by change specPtr ct ∉ σ4.releaseQueue; rw [hrel4]; exact hCurSched.2.2.2,
      (hSc_st _ hscC).2.2.2, (hSc_st _ hscC).2.2.1⟩
    show L.mem s10 (maxA (L.mem s (scA ct))) ≠ 0#u64
    rw [hmax10 _ hscC, hmax4 _ hscC]; exact hCurSched.2.1
  -- Notification preservation from `(s, σ)` to `(s10, σ10)` for `vcpu_check_refinesA`
  have hNtfn10 : ∀ xct', σ10.kheap (specPtr ct) = some (.tcb xct') →
      L.mem s10 (stA ct) = sched.TS_RUNNING_VM → L.mem s10 (runVcpuA ct) ≠ 0#u64 →
      FinishNotificationA (st := st) s10 σ10 ct xct' ∧
      (∀ n, L.mem s10 (boundA ct) = n → n ≠ 0#u64 → NtfnStateWordDisjA Z OS Ub (L.ksb s10) n) := by
    intro xct' hkx' _ _
    rw [updKSc_same] at hkx'; cases hkx'
    obtain ⟨hFN0, hND0⟩ := hNtfn xct hkct
    have hta := hU.tcb_al ct hcurT
    have hal_t : Aligned ct := by unfold Aligned; have := hta.align; omega
    have hbd_eq : boundA ct = wa ct 3368#u64 := by unfold boundA; rfl
    have hbd10 : L.mem s10 (boundA ct) = L.mem s (boundA ct) := by
      rw [hbd_eq]
      have hal_b : Aligned (wa ct 3368#u64) := aligned_wa hal_t 3368#u64 (by decide)
      have h1 : L.mem s10 (wa ct 3368#u64) = L.mem s4 (wa ct 3368#u64) := by
        simp only [s10]
        rw [mem_wr_neA (by rw [stA_eq]; exact aligned_wa hal_t 3328#u64 (by decide)) hal_b
              (by rw [stA_eq]; exact field_ne hta hta (by decide) (by decide) (fun _ => by decide)),
            mem_wr_neA (by rw [runVcpuA_eq]; exact aligned_wa hal_t 3672#u64 (by decide)) hal_b
              (by rw [runVcpuA_eq]; exact field_ne hta hta (by decide) (by decide) (fun _ => by decide)),
            mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 40#u64 (by decide)) hal_b
              (C.hV.place.disj_tcb vc C.hvc ct hcurT 40#u64 3368#u64 (by decide) (by decide)),
            mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 32#u64 (by decide)) hal_b
              (C.hV.place.disj_tcb vc C.hvc ct hcurT 32#u64 3368#u64 (by decide) (by decide)),
            mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 24#u64 (by decide)) hal_b
              (C.hV.place.disj_tcb vc C.hvc ct hcurT 24#u64 3368#u64 (by decide) (by decide))]
      rw [h1, hct_eq4 3368#u64 (by decide) (by decide)]
    refine ⟨?_, fun n hn hnz => by rw [hksb10]; exact (hND0 n (hbd10 ▸ hn) hnz).1⟩
    refine ⟨by rw [hbd10]; exact hFN0.1, fun n hn hnz => ?_⟩
    rw [hbd10] at hn
    obtain ⟨ntfn, hkn0, hobj0⟩ := hFN0.2 n hn hnz
    obtain ⟨hnd_n, hal_msg, hne_vreg, hne_vtcb, hne_vpage, hne_tcb⟩ := hND0 n hn hnz
    have hne_n_ct : specPtr n ≠ specPtr ct := fun e => by rw [e, hkct] at hkn0; cases hkn0
    have hne_n_vc : specPtr n ≠ specPtr vc := fun e => by rw [e, hkv0] at hkn0; cases hkn0
    have hne_n_vt : specPtr n ≠ specPtr v_tcb := fun e => by
      obtain ⟨xvt, hkt_vt, -, -⟩ := C.hV.core.tcb v_tcb hvtT; rw [e, hkt_vt] at hkn0; cases hkn0
    have hkn10 : σ10.kheap (specPtr n) = some (.notification ntfn) := by
      rw [updKSc_other _ hne_n_ct, updKSc_other _ hne_n_vc, hkh4_other _ hne_n_vc hne_n_vt]; exact hkn0
    have hep_eq : L.mem s10 (epTSA n) = L.mem s (epTSA n) := by
      have h1 : L.mem s10 (epTSA n) = L.mem s4 (epTSA n) := by
        simp only [s10]
        rw [mem_wr_neA (by rw [stA_eq]; exact aligned_wa hal_t 3328#u64 (by decide)) hnd_n.al (by rw [stA_eq]; exact (hne_tcb ct hcurT 3328#u64 (by decide)).1),
            mem_wr_neA (by rw [runVcpuA_eq]; exact aligned_wa hal_t 3672#u64 (by decide)) hnd_n.al (by rw [runVcpuA_eq]; exact (hne_tcb ct hcurT 3672#u64 (by decide)).1),
            mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 40#u64 (by decide)) hnd_n.al (hne_vpage _ ⟨vc, C.hvc, 40#u64, by decide, by decide, rfl⟩).1,
            mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 32#u64 (by decide)) hnd_n.al (hne_vpage _ ⟨vc, C.hvc, 32#u64, by decide, by decide, rfl⟩).1,
            mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 24#u64 (by decide)) hnd_n.al (hne_vpage _ ⟨vc, C.hvc, 24#u64, by decide, by decide, rfl⟩).1]
      rw [h1, hw4.mem_eq hnd_n.al (fun h => by
        rcases h with heq | ⟨i, hi, heq⟩ | ⟨K, hK1, hK2, heq⟩
        · exact (hne_vpage _ ⟨vc, C.hvc, 16#u64, by decide, by decide, rfl⟩).1 heq.symm
        · exact (hne_vreg _ ⟨i, hi, rfl⟩).1 heq.symm
        · exact (hne_vtcb v_tcb hvtT K hK1 hK2).1 heq.symm)]
      exact mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 8#u64 (by decide)) hnd_n.al
        (hne_vpage _ ⟨vc, C.hvc, 8#u64, by decide, by decide, rfl⟩).1
    have hmsg_eq : L.mem s10 (ntfnBdA n) = L.mem s (ntfnBdA n) := by
      have h1 : L.mem s10 (ntfnBdA n) = L.mem s4 (ntfnBdA n) := by
        simp only [s10]
        rw [mem_wr_neA (by rw [stA_eq]; exact aligned_wa hal_t 3328#u64 (by decide)) hal_msg (by rw [stA_eq]; exact (hne_tcb ct hcurT 3328#u64 (by decide)).2),
            mem_wr_neA (by rw [runVcpuA_eq]; exact aligned_wa hal_t 3672#u64 (by decide)) hal_msg (by rw [runVcpuA_eq]; exact (hne_tcb ct hcurT 3672#u64 (by decide)).2),
            mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 40#u64 (by decide)) hal_msg (hne_vpage _ ⟨vc, C.hvc, 40#u64, by decide, by decide, rfl⟩).2,
            mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 32#u64 (by decide)) hal_msg (hne_vpage _ ⟨vc, C.hvc, 32#u64, by decide, by decide, rfl⟩).2,
            mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 24#u64 (by decide)) hal_msg (hne_vpage _ ⟨vc, C.hvc, 24#u64, by decide, by decide, rfl⟩).2]
      rw [h1, hw4.mem_eq hal_msg (fun h => by
        rcases h with heq | ⟨i, hi, heq⟩ | ⟨K, hK1, hK2, heq⟩
        · exact (hne_vpage _ ⟨vc, C.hvc, 16#u64, by decide, by decide, rfl⟩).2 heq.symm
        · exact (hne_vreg _ ⟨i, hi, rfl⟩).2 heq.symm
        · exact (hne_vtcb v_tcb hvtT K hK1 hK2).2 heq.symm)]
      exact mem_wr_neA (aligned_wa (C.hV.place.vc_al C.hvc) 8#u64 (by decide)) hal_msg
        (hne_vpage _ ⟨vc, C.hvc, 8#u64, by decide, by decide, rfl⟩).2
    refine ⟨ntfn, hkn10, ?_⟩
    cases hno : ntfn.ntfnObj <;> rw [hno] at hobj0 <;> simp only [LawfulStore.epState, hep_eq, hmsg_eq] at hobj0 ⊢ <;> exact hobj0
  -- Step: `vcpu.check st ar s10 a4 ct`
  refine WP.spec_bind (vcpu_check_refinesA X10 hP hAK hVR hU (by rw [hksb10]; exact hLD)
    hUb10 hCs128 (hcpu10 ▸ hcpu128) C.hExt C.hSw hfa10 C.hsub (fun c hc => X10.j.1.idleT c hc)
    (by rw [hksb10]; exact hksTcb) hSlotTcb hOS_tcb hcurT hBuf10 hVm10
    (by change specPtr ct ∉ σ4.releaseQueue; rw [hrel4]; exact hCurSched.2.2.2) hSlotSt hOS_st (by rw [hksb10]; exact hKs_st)
    hSc_st hSc_reg (by rw [hksb10]; exact hVs_st) hExt_st hNtfn10) ?_
  rintro ⟨s11, a5⟩ ⟨hw11, σ11, hsp11, X11, -, -, -⟩
  refine (WP.spec_ok (core.result.Result.Ok (), s11, a5)).2 ?_
  -- Show `fl4PerformVcpuInv (.run ...) σ_r = ({([], σ11)}, False)`!
  have hperf_r : fl4PerformVcpuInv (Z := Unit) (.run (specPtr vc) (specPtr ct) (specPtr frame) a0.bv a1.bv a2.bv vgic_s) σ_r =
      ({([], σ11)}, False) := by
    unfold fl4PerformVcpuInv; dsimp only
    have hfl : fl4VcpuFlush (Z := Unit) (specPtr vc) σ_r = ({((), σ_r)}, False) := by
      unfold fl4VcpuFlush NonDet.when
      rw [nd_bind_oneSc (m := NonDet.gets _) rfl]
      have hcur : σ_r.archState.armCurrentVcpu = none := C.hV.arch
      rw [hcur]; rfl
    rw [nd_bind_oneSc hfl]
    have hσ_r_eq : σ_r = updKSc σ (specPtr ct) (.tcb { xct with tcbState := .restart }) := rfl
    rw [hσ_r_eq, nd_bind_oneSc hsp4_r]
    -- Now `fl4VcpuExtUpdate` + `setRunVcpu` + `setThreadState ct (.ext .runningVM)` from `updKSc σ4 ct (.tcb { xct with tcbState := .restart })`
    -- reaches the EXACT same `σ10` as from `σ4`!
    have hkv4_r : (updKSc σ4 (specPtr ct) (.tcb { xct with tcbState := .restart })).kheap (specPtr vc) =
        some (.archObj (.vcpu v4)) := by rw [updKSc_other _ hne_ct_vc.symm]; exact hkv4
    have hkt4_r : (updKSc (updKSc σ4 (specPtr ct) (.tcb { xct with tcbState := .restart })) (specPtr vc) (.archObj (.vcpu v10))).kheap (specPtr ct) =
        some (.tcb { xct with tcbState := .restart }) := by
      rw [updKSc_other _ hne_ct_vc, updKSc_same]
    have hcomm_v : updKSc (updKSc (updKSc σ4 (specPtr ct) (.tcb { xct with tcbState := .restart }))
        (specPtr vc) (.archObj (.vcpu v10))) (specPtr ct)
        (.tcb { xct with tcbState := .restart, tcbExt := { xct.tcbExt with tcbRunVcpu := some (specPtr vc) } }) =
        updKSc (updKSc σ4 (specPtr vc) (.archObj (.vcpu v10))) (specPtr ct)
        (.tcb { xct with tcbState := .restart, tcbExt := { xct.tcbExt with tcbRunVcpu := some (specPtr vc) } }) := by
      rw [updKSc_commA σ4 hne_ct_vc, updKSc_idemA]
    rw [nd_bind_oneSc (fl4VcpuExtUpdate_eqA _ hkv4_r),
        nd_bind_oneSc (setRunVcpu_eqA _ hkt4_r), hcomm_v]
    -- `setThreadState ct (.ext .runningVM)` overwrites `.restart` to `.ext .runningVM`, giving `σ10`!
    have hsts10_r : setThreadState (Z := Unit) (specPtr ct) (.ext .runningVM)
        (updKSc (updKSc σ4 (specPtr vc) (.archObj (.vcpu v10))) (specPtr ct)
          (.tcb { xct with tcbState := .restart, tcbExt := { xct.tcbExt with tcbRunVcpu := some (specPtr vc) } })) =
        ({((), σ10)}, False) := by
      have hst_eq' : setObjA (updKSc (updKSc σ4 (specPtr vc) (.archObj (.vcpu v10))) (specPtr ct)
          (.tcb { xct with tcbState := .restart, tcbExt := { xct.tcbExt with tcbRunVcpu := some (specPtr vc) } }))
          (specPtr ct) (.tcb { { xct with tcbState := .restart, tcbExt := { xct.tcbExt with tcbRunVcpu := some (specPtr vc) } } with tcbState := .ext .runningVM }) = σ10 := by
        unfold setObjA; exact updKSc_idemA _ _ _ _
      rw [← hst_eq']
      apply setThreadState_eqA _ (specPtr ct) _ (updKSc_same _ _ _) (.ext .runningVM)
      intro _ _
      -- Reuse `isSchedulable σ10` from `hsp_enter`!
      have hsc_some : xct.tcbSchedContext = some (scRenA m (L.mem s (scA ct))) := by
        obtain ⟨x0', hk0', -, hsc0⟩ := C.E.j.1.sch.tcb ct hcurT
        rw [hkct] at hk0'; cases hk0'; rw [hsc0]; unfold optScA; rw [if_neg hCurSched.1]
      obtain ⟨y, n, hy, hrm_eq⟩ := C.E.j.1.rest.refillMax _ hscC
      have hne_sc_vc : scRenA m (L.mem s (scA ct)) ≠ specPtr vc := fun e => by rw [e, hkv0] at hy; cases hy
      have hne_sc_ct : scRenA m (L.mem s (scA ct)) ≠ specPtr ct := fun e => by rw [e, hkct] at hy; cases hy
      have hne_sc_vt : scRenA m (L.mem s (scA ct)) ≠ specPtr v_tcb := fun e => by
        obtain ⟨xvt, hkt_vt, -, -⟩ := C.hV.core.tcb v_tcb hvtT; rw [e, hkt_vt] at hy; cases hy
      have hy10 : σ10.kheap (scRenA m (L.mem s (scA ct))) = some (.schedContext y n) := by
        rw [updKSc_other _ hne_sc_ct, updKSc_other _ hne_sc_vc, hkh4_other _ hne_sc_vc hne_sc_vt]; exact hy
      have hpos : 0 < y.scRefillMax := by
        rw [hrm_eq]; by_contra h0; apply hCurSched.2.1; apply UScalar.eq_of_val_eq
        unfold LawfulStore.rmax; rw [maxA_eqA]; exact Nat.eq_zero_of_not_pos h0
      rw [hst_eq']
      exact schedulable_ofA (updKSc_same _ _ _) rfl hsc_some hy10 hpos
        (by change specPtr ct ∉ σ4.releaseQueue; rw [hrel4]; exact hCurSched.2.2.2)
    rw [nd_bind_oneSc hsts10_r, nd_bind_oneSc hsp11]; rfl
  have hperf_mem : (.ok ([] : List Data), σ11) ∈
      ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.run (specPtr vc) (specPtr ct) (specPtr frame) a0.bv a1.bv a2.bv vgic_s))).run σ_r).1 := by
    unfold fl4ArchPerformInvocation NonDetE.liftE
    change (Except.ok [], σ11) ∈ ((fl4PerformVcpuInv _ >>= _) _).1
    rw [nd_bind_oneSc hperf_r]; exact Set.mem_singleton _
  exact ⟨.vcpu (.run (specPtr vc) (specPtr ct) (specPtr frame) a0.bv a1.bv a2.bv vgic_s),
    liftME_vcpu_okA hd_ok, σ_r, hst_restart, σ11, [], hperf_mem,
    Or.inl ⟨{ Z with hw := hw11 }, X11.j, X11.tr, fun _ => X11.car⟩⟩

end decode_run

end
end Fl4ProofsA64.P3.Vcpu
