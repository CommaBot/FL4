import Fl4ProofsA64.P3.VcpuRunBodyA

/-! # AArch64 P3 VCPU Run (`vcpu_run_jA`) -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem wa_zeroA (x : U64) : wa x 0#u64 = x := by
  apply UScalar.eq_of_val_eq; rw [wa_valP]; have := x.bv.isLt; simp [Nat.mod_eq_of_lt this]

private theorem frameSize_bits_eqA (sz : capability.FrameSize) :
    capability.FrameSize.bits sz = ok ⟨BitVec.ofNat 64 (frameBitsA sz)⟩ ∧
    frameBitsA sz = pageBitsForSize (frameSizeOfA sz) ∧
    frameBitsA sz < 64 := by
  cases sz <;>
    exact ⟨by unfold capability.FrameSize.bits frameBitsA; rfl,
           by unfold frameBitsA frameSizeOfA pageBitsForSize; rfl,
           by unfold frameBitsA; decide⟩

section decode_run
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

set_option maxHeartbeats 800000 in
/-- **Label 69 (`ARMVCPURun`) refinement on `VcpuTopPostA`**:
`vcpu.decode_run` refines `decodeVcpuRun` + `fl4PerformVcpuInv (.run ...)` (including
`write_state_from_frame`, `RUN_CALLER`/`RUN_OFFSET`/`RUN_OUT_MASK`/`RUN_VCPU`,
`vspace.set_stage2_root`, `TS_RUNNING_VM`, and `vcpu.check`). -/
theorem vcpu_run_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (C : VcpuDecCtxA (L := L) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    (hCar : CarryA Z (L.mem s) σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (hVR : VcpuVmRootA st ar AR) (hS2R : VcpuStage2RootA st ar AR) (hAR : AR a Z.hw)
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) σ.machineState.underlyingMemory)
    (hR : TcbRegsRelA (L.mem s) σ Z.T)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hStall : ∀ t ∈ Z.T, ∀ s' a', smp.remote_tcb_stall st ar s' a' t = ok (s', a'))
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
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (Pl : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    {length buf : U64} {args : List U64}
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) (w : U64), args[i.val]? = some w → msg.syscall_arg st s (L.curW s) buf i = ok w)
    (call : Bool) :
    vcpu.decode_run st ar s a vc length call buf ⦃ res =>
      VcpuTopPostA (L := L) AR Z OS m call σ
        ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
          decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) call).run σ) s res ⦄ := by
  unfold vcpu.decode_run
  cases call with
  | false =>
    rw [ite_eq_right (by decide)]; unfold error.illegal; rw [bind_ok, WP.spec_ok]
    have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) false).run σ =
        ({(.error .illegalOperation, σ)}, False) := by
      unfold decodeVcpuRun NonDetE.unlessE; rw [ite_eq_right (by decide)]; exact ndE_throw_bind _ _ _
    exact ⟨rfl, hAR, .illegalOperation, lift_vcpu_run_errA hd, Or.inl trivial⟩
  | true =>
    rw [ite_eq_left rfl]
    by_cases hlt3 : length < 3#u64
    · rw [ite_eq_left hlt3]; unfold error.truncated; rw [bind_ok, WP.spec_ok]
      have hlen3 : (args.map UScalar.bv).length < 3 := by rw [List.length_map, ← hlen]; exact hlt3
      have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
          ({(.error .truncatedMessage, σ)}, False) := by
        unfold decodeVcpuRun NonDetE.unlessE; rw [ite_eq_left (by decide), ndE_pure_bindA]
        exact ndE_whenE_true hlen3 _ _ _
      exact ⟨rfl, hAR, .truncatedMessage, lift_vcpu_run_errA hd, Or.inl trivial⟩
    · rw [ite_eq_right hlt3]
      have hge3 : 3 ≤ args.length := by change ¬ length.val < 3 at hlt3; omega
      obtain ⟨a0, a1, a2, rest, hargs_eq⟩ : ∃ a0 a1 a2 rest, args = a0 :: a1 :: a2 :: rest := by
        match args, hge3 with
        | a0 :: a1 :: a2 :: rest, _ => exact ⟨a0, a1, a2, rest, rfl⟩
      have hct_ok : sched.cur_thread st s = ok (L.curW s) := eq_of_spec_fd (sched.cur_thread.spec s)
      have ha0 := hargs 0#u64 a0 (by simp [hargs_eq])
      have ha1 := hargs 1#u64 a1 (by simp [hargs_eq])
      have ha2 := hargs 2#u64 a2 (by simp [hargs_eq])
      have hsm_all : fl4_abi.consts.vcpu_state_mask.ALL = ok 63#u64 := by
        simp only [fl4_abi.consts.vcpu_state_mask.ALL, fl4_abi.consts.vcpu_state_mask.EL1_SYSREGS,
          fl4_abi.consts.vcpu_state_mask.HYP, fl4_abi.consts.vcpu_state_mask.TIMER,
          fl4_abi.consts.vcpu_state_mask.VGIC, fl4_abi.consts.vcpu_state_mask.GPRS,
          fl4_abi.consts.vcpu_state_mask.VGIC_LR,
          u64_shl_i32_ok (x := 1#u64) (y := 0#i32) (by decide) (by decide),
          u64_shl_i32_ok (x := 1#u64) (y := 1#i32) (by decide) (by decide),
          u64_shl_i32_ok (x := 1#u64) (y := 2#i32) (by decide) (by decide),
          u64_shl_i32_ok (x := 1#u64) (y := 3#i32) (by decide) (by decide),
          u64_shl_i32_ok (x := 1#u64) (y := 4#i32) (by decide) (by decide),
          u64_shl_i32_ok (x := 1#u64) (y := 5#i32) (by decide) (by decide),
          bind_ok, lift_ok]
        rfl
      have hsmAll_bv : smAll = (63#u64).bv := rfl
      rw [hct_ok, bind_ok, ha0, bind_ok, ha1, bind_ok, ha2, bind_ok, hsm_all, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok]
      set ct := L.curW s
      have hcurT : ct ∈ Z.T := C.E.j.1.curT (L.cpu s) C.E.j.1.sch.cpuCs
      have hct_spec : σ.curThread = specPtr ct := C.E.j.1.sch.curThread
      have hd_prefix :
          (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
            ((do NonDetE.whenE (a1.bv &&& ~~~smAll ≠ 0) <| NonDetE.throwError (.invalidArgument 1)
                 NonDetE.whenE (a2.bv &&& ~~~smAll ≠ 0) <| NonDetE.throwError (.invalidArgument 2)
                 let buf ← NonDetE.liftE <| getCap (specPtr ct, tcbCnodeIndex 2)
                 match frameRightsDev buf, stateWindow buf a0.bv with
                 | some (R, dev), some w => do
                   NonDetE.whenE (dev ∨ R ≠ vmReadWrite) <| NonDetE.throwError .illegalOperation
                   match w with
                   | none => NonDetE.throwError (.invalidArgument 0)
                   | some frame => do
                     let v ← NonDetE.liftE <| getVcpu (specPtr vc)
                     let ctVcpu ← NonDetE.liftE <| archThreadGet ArchTcb.tcbVcpu (specPtr ct)
                     NonDetE.whenE (v.vcpuTcb = none ∨ v.vcpuTcb = some (specPtr ct) ∨ ctVcpu ≠ none) <|
                       NonDetE.throwError .illegalOperation
                     NonDetE.whenE (v.vcpuExt.runCaller ≠ none) <| NonDetE.throwError .deleteFirst
                     if a1.bv &&& (smVgic ||| smVgicLr) ≠ 0 then do
                       let vg ← NonDetE.liftE <| readVgicFrame frame
                       match vg with
                       | some vg => NonDetE.returnOk (.run (specPtr vc) (specPtr ct) frame a0.bv a1.bv a2.bv vg)
                       | none => NonDetE.throwError (.invalidArgument 1)
                     else NonDetE.returnOk (.run (specPtr vc) (specPtr ct) frame a0.bv a1.bv a2.bv (0, []))
                 | _, _ => NonDetE.throwError .illegalOperation : SEMonad Unit Fl4VcpuInvocation)).run σ := by
        unfold decodeVcpuRun
        rw [NonDetE.unlessE, ite_eq_left (by decide), ndE_pure_bindA,
            NonDetE.whenE, ite_eq_right (by rw [List.length_map, ← hlen]; exact hlt3), ndE_pure_bindA]
        unfold NonDetE.liftE
        change ((NonDet.gets (fun s : State Unit => s.curThread) >>= fun t => NonDet.pure (Except.ok t)) >>= _) σ = _
        rw [nd_bind_assocSc, nd_bind_oneSc (m := NonDet.gets _) rfl, nd_bind_oneSc (m := NonDet.pure _) rfl]
        dsimp only [ExceptT.bindCont]
        rw [hct_spec, hargs_eq]
        simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the]; rfl
      by_cases hmask1 : (a1 &&& ~~~63#u64 != 0#u64) = true
      · rw [ite_eq_left hmask1]; unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
        have hm1 : a1.bv &&& ~~~smAll ≠ 0 := fun e => by
          rw [hsmAll_bv] at e
          have h0 : a1 &&& ~~~63#u64 = 0#u64 := u64_eq_of_bv_eq e
          rw [h0] at hmask1; revert hmask1; decide
        have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
            ({(.error (.invalidArgument 1), σ)}, False) := by
          rw [hd_prefix]
          exact ndE_whenE_true hm1 _ _ _
        exact ⟨rfl, hAR, .invalidArgument 1, lift_vcpu_run_errA hd, Or.inl rfl⟩
      · rw [ite_eq_right hmask1, lift_ok, bind_ok, lift_ok, bind_ok]
        have hm1_0 : ¬ (a1.bv &&& ~~~smAll ≠ 0) := fun h => hmask1 (bne_iff_ne.2 (fun e => h (by rw [hsmAll_bv]; exact congrArg UScalar.bv e)))
        by_cases hmask2 : (a2 &&& ~~~63#u64 != 0#u64) = true
        · rw [ite_eq_left hmask2]; unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
          have hm2 : a2.bv &&& ~~~smAll ≠ 0 := fun e => by
            rw [hsmAll_bv] at e
            have h0 : a2 &&& ~~~63#u64 = 0#u64 := u64_eq_of_bv_eq e
            rw [h0] at hmask2; revert hmask2; decide
          have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
              ({(.error (.invalidArgument 2), σ)}, False) := by
            rw [hd_prefix, NonDetE.whenE, ite_eq_right hm1_0, ndE_pure_bindA]
            exact ndE_whenE_true hm2 _ _ _
          exact ⟨rfl, hAR, .invalidArgument 2, lift_vcpu_run_errA hd, Or.inl rfl⟩
        · rw [ite_eq_right hmask2]
          have hm2_0 : ¬ (a2.bv &&& ~~~smAll ≠ 0) := fun h => hmask2 (bne_iff_ne.2 (fun e => h (by rw [hsmAll_bv]; exact congrArg UScalar.bv e)))
          have hslot_ok : obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok (sbWordA ct) := by
            simp [obj.Tcb.slot, lift, sbWordA, layout.tcb.SLOT_BUFFER, layout.cte.SIZE]
          have hcap_ok : obj.Slot.cap st (sbWordA ct) s = ok (capAtA (L.mem s) (sbWordA ct)) := by
            rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq, ← capAtA_eq]
          rw [hslot_ok, bind_ok, hcap_ok, bind_ok]
          -- Relate `capAtA (L.mem s) (sbWordA ct)` to `xct.tcbIpcframe`
          obtain ⟨xct, hkct, hslots_ct⟩ := C.E.j.1.st.tcb ct ((C.E.j.1.thT ct).2 hcurT)
          have hsr2 := hslots_ct 2 (by unfold tcbSlotsA; decide)
          have hsb_eq : slotAddrA (specPtr ct) (BitVec.ofNat 64 2) = sbWordA ct :=
            bufSlot_eqA ct
          have htcb_buf_eq : tcbCnodeMap xct (tcbCnodeIndex 2) = some xct.tcbIpcframe := by
            unfold tcbCnodeMap tcbCnodeIndex; rfl
          rw [hsb_eq] at hsr2
          have hbuf_rel : CapRelA (capAtA (L.mem s) (sbWordA ct)) xct.tcbIpcframe := by
            simpa [SlotRelA, htcb_buf_eq] using hsr2
          have hsb_os : sbWordA ct ∈ OS :=
            C.hsub (sbWordA ct) ⟨ct, Or.inr ⟨(C.E.j.1.thT ct).2 hcurT, 2, by unfold tcbSlotsA; decide, hsb_eq.symm⟩⟩
          have hd_buf : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
              ((match frameRightsDev xct.tcbIpcframe, stateWindow xct.tcbIpcframe a0.bv with
                | some (R, dev), some w => do
                  NonDetE.whenE (dev ∨ R ≠ vmReadWrite) <| NonDetE.throwError .illegalOperation
                  match w with
                  | none => NonDetE.throwError (.invalidArgument 0)
                  | some frame => do
                    let v ← NonDetE.liftE <| getVcpu (specPtr vc)
                    let ctVcpu ← NonDetE.liftE <| archThreadGet ArchTcb.tcbVcpu (specPtr ct)
                    NonDetE.whenE (v.vcpuTcb = none ∨ v.vcpuTcb = some (specPtr ct) ∨ ctVcpu ≠ none) <|
                      NonDetE.throwError .illegalOperation
                    NonDetE.whenE (v.vcpuExt.runCaller ≠ none) <| NonDetE.throwError .deleteFirst
                    if a1.bv &&& (smVgic ||| smVgicLr) ≠ 0 then do
                      let vg ← NonDetE.liftE <| readVgicFrame frame
                      match vg with
                      | some vg => NonDetE.returnOk (.run (specPtr vc) (specPtr ct) frame a0.bv a1.bv a2.bv vg)
                      | none => NonDetE.throwError (.invalidArgument 1)
                    else NonDetE.returnOk (.run (specPtr vc) (specPtr ct) frame a0.bv a1.bv a2.bv (0, []))
                | _, _ => NonDetE.throwError .illegalOperation : SEMonad Unit Fl4VcpuInvocation)).run σ := by
            rw [hd_prefix, NonDetE.whenE, ite_eq_right hm1_0, ndE_pure_bindA,
                NonDetE.whenE, ite_eq_right hm2_0, ndE_pure_bindA]
            unfold NonDetE.liftE
            change ((getCap (specPtr ct, tcbCnodeIndex 2) >>= fun c => NonDet.pure (Except.ok c)) >>= _) σ = _
            rw [nd_bind_assocSc, nd_bind_oneSc (getCap_tcbIpcframe_runA hkct), nd_bind_oneSc (m := NonDet.pure _) rfl]; rfl
          have hIllBuf : (∀ p r sz d mp, xct.tcbIpcframe ≠ .archObjectCap (.frameCap p r sz d mp)) →
              (do let r ← error.illegal Unit; ok (r, s, a)) ⦃ res =>
                VcpuTopPostA (L := L) AR Z OS m true σ
                  ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
                    decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ) s res ⦄ := by
            intro hnf; unfold error.illegal; rw [bind_ok, WP.spec_ok]
            have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
                ({(.error .illegalOperation, σ)}, False) := by
              rw [hd_buf]
              cases hfc : xct.tcbIpcframe with
              | archObjectCap ac =>
                cases ac with
                | frameCap p r sz d mp => exact absurd hfc (hnf p r sz d mp)
                | _ => rfl
              | _ => rfl
            exact ⟨rfl, hAR, .illegalOperation, lift_vcpu_run_errA hd, Or.inl trivial⟩
          rcases hbuf_rel with ⟨hwf, habs⟩
          cases hcap_eq : capAtA (L.mem s) (sbWordA ct) with
          | Frame ptr sz rights is_dev mp s2 asid va =>
            dsimp only
            by_cases hs2 : s2 = true
            · subst hs2; exact absurd hcap_eq (hBufNotS2 ptr sz rights is_dev mp asid va)
            · have hs2f : s2 = false := Bool.eq_false_iff.2 hs2
              subst hs2f
              rw [hcap_eq] at habs
              have hbuf_spec : xct.tcbIpcframe = .archObjectCap (.frameCap (specPtr ptr) (vmRightsOfA rights) (frameSizeOfA sz) is_dev
                  (mapDataA mp asid va)) := by
                rw [← habs]; rfl
              by_cases hdev : is_dev = true
              · subst hdev; rw [if_pos rfl]; unfold error.illegal; rw [bind_ok, WP.spec_ok]
                have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
                    ({(.error .illegalOperation, σ)}, False) := by
                  rw [hd_buf, hbuf_spec]; unfold frameRightsDev stateWindow; dsimp only
                  split_ifs <;> exact ndE_whenE_true (Or.inl rfl) _ _ _
                exact ⟨rfl, hAR, .illegalOperation, lift_vcpu_run_errA hd, Or.inl trivial⟩
              · have hdevf : is_dev = false := Bool.eq_false_iff.2 hdev
                subst hdevf; rw [if_neg (by decide)]
                by_cases hrw : (rights != capability.VM_READ_WRITE) = true
                · rw [if_pos hrw]; unfold error.illegal; rw [bind_ok, WP.spec_ok]
                  have hr_ne : vmRightsOfA rights ≠ vmReadWrite := by
                    have hne : rights ≠ capability.VM_READ_WRITE := bne_iff_ne.1 hrw
                    rw [hcap_eq] at hwf; unfold CapWfA at hwf
                    unfold capability.VM_READ_WRITE at hne
                    intro e
                    have h0 : rights.val = 3 := by
                      rcases hwf with ⟨h1, h2, -⟩
                      have : rights.val = 1 ∨ rights.val = 2 ∨ rights.val = 3 := by omega
                      rcases this with h | h | h
                      · have haw := (Set.ext_iff.1 e .allowWrite).2 (by simp [vmReadWrite]); simp [vmRightsOfA, vmKernelOnly, h] at haw
                      · have haw := (Set.ext_iff.1 e .allowWrite).2 (by simp [vmReadWrite]); simp [vmRightsOfA, vmReadOnly, h] at haw
                      · exact h
                    exact hne (UScalar.eq_of_val_eq h0)
                  have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
                      ({(.error .illegalOperation, σ)}, False) := by
                    rw [hd_buf, hbuf_spec]; unfold frameRightsDev stateWindow; dsimp only
                    split_ifs <;> exact ndE_whenE_true (Or.inr hr_ne) _ _ _
                  exact ⟨rfl, hAR, .illegalOperation, lift_vcpu_run_errA hd, Or.inl trivial⟩
                · rw [if_neg hrw]
                  have hr_eq : rights = capability.VM_READ_WRITE := by
                    by_contra hne; exact hrw (bne_iff_ne.2 hne)
                  have hr_sp : vmRightsOfA rights = vmReadWrite := by
                    rw [hr_eq]; unfold vmRightsOfA capability.VM_READ_WRITE vmReadWrite; rfl
                  obtain ⟨hbits_ok, hbits_sp, hbits_lt⟩ := frameSize_bits_eqA sz
                  rw [hbits_ok, bind_ok, lift_ok, bind_ok]
                  have hmask63 : (⟨BitVec.ofNat 64 (frameBitsA sz)⟩ : U64) &&& 63#u64 =
                      ⟨BitVec.ofNat 64 (frameBitsA sz)⟩ := by
                    apply u64_eq_of_bv_eq; cases sz <;> decide
                  rw [hmask63, u64_shl_u64_ok (by
                    change (BitVec.ofNat 64 (frameBitsA sz)).toNat < 64
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hbits_lt), bind_ok, lift_ok, bind_ok]
                  set size1 : U64 := ⟨(1#u64 : U64).bv <<< (⟨BitVec.ofNat 64 (frameBitsA sz)⟩ : U64).val⟩
                  have hsize1_bv : size1.bv = (1 : Word) <<< pageBitsForSize (frameSizeOfA sz) := by
                    simp only [size1, ← hbits_sp]
                    have hv : (⟨BitVec.ofNat 64 (frameBitsA sz)⟩ : U64).val = frameBitsA sz := by
                      change (BitVec.ofNat 64 (frameBitsA sz)).toNat = frameBitsA sz
                      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                    rw [hv]; rfl
                  have hsize1_val : size1.val = 2 ^ frameBitsA sz := by
                    cases sz <;> decide
                  -- Window checks: `offset &&& 63 ≠ 0`, `offset ≥ size1`, `size1 - offset < SIZE`
                  have hInvArg0 : (a0.bv &&& 63 ≠ 0 ∨ a0.bv ≥ size1.bv ∨ size1.bv - a0.bv < smSize) →
                      (do let r ← error.invalid_arg Unit 0#u64; ok (r, s, a)) ⦃ res =>
                        VcpuTopPostA (L := L) AR Z OS m true σ
                          ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
                            decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ) s res ⦄ := by
                    intro hbad; unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
                    have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
                        ({(.error (.invalidArgument 0), σ)}, False) := by
                      rw [hd_buf, hbuf_spec]; unfold frameRightsDev stateWindow; dsimp only
                      rw [← hsize1_bv, if_pos hbad]; dsimp only
                      unfold NonDetE.whenE; rw [if_neg (by simp [hr_sp])]
                      change ((NonDet.pure (Except.ok ())) >>= _) σ = _
                      rw [nd_bind_oneSc (m := NonDet.pure (Except.ok ())) rfl]; rfl
                    exact ⟨rfl, hAR, .invalidArgument 0, lift_vcpu_run_errA hd, Or.inl rfl⟩
                  by_cases hoff63 : (a0 &&& 63#u64 != 0#u64) = true
                  · rw [if_pos hoff63]
                    exact hInvArg0 (Or.inl fun e => by have : a0 &&& 63#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at hoff63)
                  · rw [if_neg hoff63]
                    have hoff63_0 : a0.bv &&& 63 = 0 := by
                      have : a0 &&& 63#u64 = 0#u64 := by by_contra hne; exact hoff63 (bne_iff_ne.2 hne)
                      exact congrArg UScalar.bv this
                    by_cases hge_sz : a0 >= size1
                    · rw [if_pos hge_sz]
                      exact hInvArg0 (Or.inr (Or.inl hge_sz))
                    · rw [if_neg hge_sz]
                      have hlt_sz : a0.val < size1.val := by change ¬ a0.val ≥ size1.val at hge_sz; omega
                      rw [u64_sub_ok (by omega), bind_ok]
                      by_cases hlt_sm : (⟨BitVec.ofNat 64 (size1.val - a0.val)⟩ : U64) < fl4_abi.consts.vcpu_state_mask.SIZE
                      · rw [if_pos hlt_sm]
                        have hsub_bv : (⟨BitVec.ofNat 64 (size1.val - a0.val)⟩ : U64).bv = size1.bv - a0.bv := by
                          apply BitVec.eq_of_toNat_eq
                          change (BitVec.ofNat 64 (size1.val - a0.val)).toNat = (size1.bv - a0.bv).toNat
                          rw [BitVec.toNat_ofNat, BitVec.toNat_sub]
                          have hsb : size1.val < 2 ^ 64 := size1.bv.isLt
                          have hab : a0.val < 2 ^ 64 := a0.bv.isLt
                          change (size1.val - a0.val) % 2 ^ 64 = (2 ^ 64 - a0.val + size1.val) % 2 ^ 64
                          omega
                        have hsm_bv : fl4_abi.consts.vcpu_state_mask.SIZE.bv = smSize := by
                          unfold fl4_abi.consts.vcpu_state_mask.SIZE smSize; rfl
                        exact hInvArg0 (Or.inr (Or.inr (by rwa [← hsub_bv, ← hsm_bv])))
                      · rw [if_neg hlt_sm]
                        have hwin_ok : ¬ (a0.bv &&& 63 ≠ 0 ∨ a0.bv ≥ size1.bv ∨ size1.bv - a0.bv < smSize) := by
                          push_neg
                          refine ⟨hoff63_0, by intro h; change size1.val ≤ a0.val at h; omega, ?_⟩
                          have hsub_bv : (⟨BitVec.ofNat 64 (size1.val - a0.val)⟩ : U64).bv = size1.bv - a0.bv := by
                            apply BitVec.eq_of_toNat_eq
                            change (BitVec.ofNat 64 (size1.val - a0.val)).toNat = (size1.bv - a0.bv).toNat
                            rw [BitVec.toNat_ofNat, BitVec.toNat_sub]
                            have hsb : size1.val < 2 ^ 64 := size1.bv.isLt
                            have hab : a0.val < 2 ^ 64 := a0.bv.isLt
                            change (size1.val - a0.val) % 2 ^ 64 = (2 ^ 64 - a0.val + size1.val) % 2 ^ 64
                            omega
                          have hsm_bv : fl4_abi.consts.vcpu_state_mask.SIZE.bv = smSize := by
                            unfold fl4_abi.consts.vcpu_state_mask.SIZE smSize; rfl
                          rw [← hsub_bv, ← hsm_bv]; exact hlt_sm
                        -- Now check `v_tcb`, `vcpu.bound ct`, `vc.RUN_CALLER`
                        have htcb_off : vcpu.TCB = 0#u64 := by unfold vcpu.TCB; rfl
                        rw [htcb_off, lift_ok, bind_ok, wa_zeroA, L.read_eq, bind_ok]
                        set v_tcb := L.mem s vc
                        obtain ⟨v0, hkv0, hvt0, hrc0⟩ := C.hV.core.obj vc C.hvc
                        obtain ⟨xct', hkct', htv_ct, hrv_ct⟩ := C.hV.core.tcb ct hcurT
                        rw [hkct] at hkct'; cases hkct'
                        have hd_vcpu : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
                            ((do NonDetE.whenE (v0.vcpuTcb = none ∨ v0.vcpuTcb = some (specPtr ct) ∨ xct.tcbArch.tcbVcpu ≠ none) <|
                                   NonDetE.throwError .illegalOperation
                                 NonDetE.whenE (v0.vcpuExt.runCaller ≠ none) <| NonDetE.throwError .deleteFirst
                                 if a1.bv &&& (smVgic ||| smVgicLr) ≠ 0 then do
                                   let vg ← NonDetE.liftE <| readVgicFrame (specPtr ptr + a0.bv)
                                   match vg with
                                   | some vg => NonDetE.returnOk (.run (specPtr vc) (specPtr ct) (specPtr ptr + a0.bv) a0.bv a1.bv a2.bv vg)
                                   | none => NonDetE.throwError (.invalidArgument 1)
                                 else NonDetE.returnOk (.run (specPtr vc) (specPtr ct) (specPtr ptr + a0.bv) a0.bv a1.bv a2.bv (0, [])) : SEMonad Unit Fl4VcpuInvocation)).run σ := by
                          rw [hd_buf, hbuf_spec]; unfold frameRightsDev stateWindow; dsimp only
                          rw [← hsize1_bv, ite_eq_right hwin_ok]; dsimp only
                          rw [NonDetE.whenE, ite_eq_right (by simp [hr_sp]), ndE_pure_bindA]
                          unfold NonDetE.liftE
                          change ((getVcpu (specPtr vc) >>= fun v => NonDet.pure (Except.ok v)) >>= _) σ = _
                          rw [nd_bind_assocSc, nd_bind_oneSc (getVcpu_eqA hkv0), nd_bind_oneSc (m := NonDet.pure _) rfl]
                          change ((archThreadGet ArchTcb.tcbVcpu (specPtr ct) >>= fun tv => NonDet.pure (Except.ok tv)) >>= _) σ = _
                          rw [nd_bind_assocSc, nd_bind_oneSc (archThreadGet_eqA _ hkct), nd_bind_oneSc (m := NonDet.pure _) rfl]; rfl
                        by_cases hvt_eq0 : v_tcb = 0#u64
                        · rw [if_pos hvt_eq0]; unfold error.illegal; rw [bind_ok, WP.spec_ok]
                          have hnone : v0.vcpuTcb = none := by rw [hvt0]; change optRefA v_tcb = _; rw [hvt_eq0]; rfl
                          have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
                              ({(.error .illegalOperation, σ)}, False) := by
                            rw [hd_vcpu]; exact ndE_whenE_true (Or.inl hnone) _ _ _
                          exact ⟨rfl, hAR, .illegalOperation, lift_vcpu_run_errA hd, Or.inl trivial⟩
                        · rw [if_neg hvt_eq0]
                          by_cases hvt_ct : v_tcb = ct
                          · rw [if_pos hvt_ct]; unfold error.illegal; rw [bind_ok, WP.spec_ok]
                            have hsome : v0.vcpuTcb = some (specPtr ct) := by
                              rw [hvt0]; change optRefA v_tcb = _; rw [hvt_ct]; unfold optRefA; rw [ite_eq_right (by rw [← hvt_ct]; exact hvt_eq0)]
                            have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
                                ({(.error .illegalOperation, σ)}, False) := by
                              rw [hd_vcpu]; exact ndE_whenE_true (Or.inr (Or.inl hsome)) _ _ _
                            exact ⟨rfl, hAR, .illegalOperation, lift_vcpu_run_errA hd, Or.inl trivial⟩
                          · rw [if_neg hvt_ct]
                            have hbound_ok : vcpu.bound st s ct = ok (L.mem s (wa ct 3664#u64)) := by
                              unfold vcpu.bound; rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec, bind_ok, lift_ok, bind_ok, L.read_eq]
                            rw [hbound_ok, bind_ok]
                            by_cases hct_b : (L.mem s (wa ct 3664#u64) != 0#u64) = true
                            · rw [if_pos hct_b]; unfold error.illegal; rw [bind_ok, WP.spec_ok]
                              have hne0 : L.mem s (wa ct 3664#u64) ≠ 0#u64 := bne_iff_ne.1 hct_b
                              have hsome_ct : xct.tcbArch.tcbVcpu ≠ none := by
                                rw [htv_ct]; unfold optRefA; rw [if_neg hne0]; simp
                              have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
                                  ({(.error .illegalOperation, σ)}, False) := by
                                rw [hd_vcpu]; exact ndE_whenE_true (Or.inr (Or.inr hsome_ct)) _ _ _
                              exact ⟨rfl, hAR, .illegalOperation, lift_vcpu_run_errA hd, Or.inl trivial⟩
                            · rw [if_neg hct_b]
                              have hct_v0 : L.mem s (wa ct 3664#u64) = 0#u64 := by by_contra hne; exact hct_b (bne_iff_ne.2 hne)
                              have hrc_off : vcpu.RUN_CALLER = 24#u64 := by unfold vcpu.RUN_CALLER; rfl
                              rw [hrc_off, lift_ok, bind_ok, L.read_eq, bind_ok]
                              have hno_ill : ¬ (v0.vcpuTcb = none ∨ v0.vcpuTcb = some (specPtr ct) ∨ xct.tcbArch.tcbVcpu ≠ none) := by
                                push_neg
                                refine ⟨by rw [hvt0]; unfold optRefA; rw [if_neg hvt_eq0]; simp,
                                        by rw [hvt0]; unfold optRefA; rw [if_neg hvt_eq0]; intro e; exact hvt_ct (specPtr_inj (Option.some.inj e)),
                                        by rw [htv_ct, hct_v0]; rfl⟩
                              by_cases hrc_nz : (L.mem s (wa vc 24#u64) != 0#u64) = true
                              · rw [if_pos hrc_nz, WP.spec_ok]
                                have hne_rc : L.mem s (wa vc 24#u64) ≠ 0#u64 := bne_iff_ne.1 hrc_nz
                                have hrc_some : v0.vcpuExt.runCaller ≠ none := by
                                  rw [hrc0]; unfold optRefA; rw [if_neg hne_rc]; simp
                                have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
                                    ({(.error .deleteFirst, σ)}, False) := by
                                  rw [hd_vcpu]; unfold NonDetE.whenE; rw [if_neg hno_ill]
                                  change ((NonDet.pure (Except.ok ())) >>= _) σ = _
                                  rw [nd_bind_oneSc (m := NonDet.pure (Except.ok ())) rfl]
                                  exact ndE_whenE_true hrc_some _ _ _
                                exact ⟨rfl, hAR, .deleteFirst, lift_vcpu_run_errA hd, Or.inl trivial⟩
                              · rw [if_neg hrc_nz]
                                have hrc_eq0 : L.mem s (wa vc 24#u64) = 0#u64 := by by_contra hne; exact hrc_nz (bne_iff_ne.2 hne)
                                have hrc_none : v0.vcpuExt.runCaller = none := by rw [hrc0, hrc_eq0]; rfl
                                rw [lift_ok, bind_ok]
                                set frame := wa ptr a0
                                have hframe_spec : specPtr frame = specPtr ptr + a0.bv := by
                                  unfold frame specPtr
                                  rw [core.num.U64.wrapping_add_bv_eq, BitVec.add_assoc, BitVec.add_comm a0.bv pptrShiftA, ← BitVec.add_assoc]
                                obtain ⟨hptr_al, hptr_fit, hptr_ub⟩ := hF.frames (sbWordA ct) hsb_os ptr sz rights mp false asid va hcap_eq
                                have hWin : FrameWinA Ub frame := by
                                  have hrem : 1024 ≤ size1.val - a0.val := by
                                    have hsm : fl4_abi.consts.vcpu_state_mask.SIZE.val = 1024 := by
                                      unfold fl4_abi.consts.vcpu_state_mask.SIZE; rfl
                                    have hsub_val : (⟨BitVec.ofNat 64 (size1.val - a0.val)⟩ : U64).val = size1.val - a0.val := by
                                      have hsb : size1.val < 2 ^ 64 := size1.bv.isLt
                                      change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                                    change ¬ (⟨BitVec.ofNat 64 (size1.val - a0.val)⟩ : U64).val < fl4_abi.consts.vcpu_state_mask.SIZE.val at hlt_sm
                                    omega
                                  have hfit_sz : ptr.val + size1.val ≤ 2 ^ 64 := by rw [hsize1_val]; exact hptr_fit
                                  have hfr_val : frame.val = ptr.val + a0.val := by
                                    rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
                                  refine ⟨by omega, fun i hi => ?_⟩
                                  let o : U64 := ⟨BitVec.ofNat 64 (a0.val + 8 * i)⟩
                                  have ho_val : o.val = a0.val + 8 * i := by
                                    change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                                  have ho_lt : o.val < 2 ^ frameBitsA sz := by rw [ho_val, ← hsize1_val]; omega
                                  have ho8 : o.val % 8 = 0 := by
                                    have ha0_8 : a0.val % 64 = 0 := by
                                      have hbv : (a0.bv &&& 63).toNat = 0 := by rw [hoff63_0]; rfl
                                      rw [BitVec.toNat_and] at hbv
                                      have h63 : (63 : Word).toNat = 63 := rfl
                                      rw [h63] at hbv
                                      change a0.val &&& 63 = 0 at hbv
                                      have hmod : a0.val % 64 = a0.val &&& 63 := by
                                        have h6 := Nat.and_two_pow_sub_one_eq_mod a0.val 6
                                        simp only [Nat.reducePow, Nat.reduceSub] at h6; exact h6.symm
                                      omega
                                    rw [ho_val]; omega
                                  have heq_f : wa frame ⟨BitVec.ofNat 64 (8 * i)⟩ = wa ptr o := by
                                    apply UScalar.eq_of_val_eq
                                    have h8i : (⟨BitVec.ofNat 64 (8 * i)⟩ : U64).val = 8 * i := by
                                      change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                                    rw [wa_valP, wa_valP, wa_valP, ho_val, h8i,
                                        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                                  rw [heq_f]; exact hptr_ub o ho_lt ho8
                                -- Bind `num_lrs`, `vcpu_gic_version`, and state masks
                                rw [vcpu_num_lrs_eqA hP a, bind_ok]
                                obtain ⟨gv, hgv, hgv_eq⟩ := hP.gic a
                                rw [hgv, bind_ok]
                                have hsmV : fl4_abi.consts.vcpu_state_mask.VGIC = ok 8#u64 := by unfold fl4_abi.consts.vcpu_state_mask.VGIC; rfl
                                have hsmL : fl4_abi.consts.vcpu_state_mask.VGIC_LR = ok 32#u64 := by unfold fl4_abi.consts.vcpu_state_mask.VGIC_LR; rfl
                                rw [hsmV, bind_ok, hsmL, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok]
                                -- Shared post-vgic body!
                                obtain ⟨hvtT, -⟩ := C.hV.bind_v2t vc C.hvc v_tcb rfl hvt_eq0
                                have hCs128 : ∀ c ∈ Z.Cs, c.val < 128 := by
                                  obtain ⟨n, -, hn128, hcn⟩ := C.E.j.1.csN; intro c hc; have := (hcn c).1 hc; omega
                                have hcpu128 : (L.cpu s).val < 128 := hCs128 _ C.E.j.1.sch.cpuCs
                                have hX0 : VcpuXferStateA (L := L) AR Z OS Ub m a s σ :=
                                  ⟨⟨{ C.E.j.1 with ar := hAR }, C.E.j.2⟩, C.hTr, hCar, C.hV, hF, hR⟩
                                -- `setThreadState σ.curThread .restart σ` (for `VcpuTopPostA`)
                                have hvc_st : ∀ v ∈ Z.V, stA ct ≠ v ∧ stA ct ≠ wa v 24#u64 := fun v hv => by
                                  rw [stA_eq]
                                  exact ⟨by rw [← wa_zeroA v]; exact (C.hV.place.disj_tcb v hv ct hcurT 0#u64 3328#u64 (by decide) (by decide)).symm,
                                         (C.hV.place.disj_tcb v hv ct hcurT 24#u64 3328#u64 (by decide) (by decide)).symm⟩
                                obtain ⟨xct_r, hkct_r, -, hst_restart, -, -, -, -, -⟩ := C.E.restartA Pl Y hrun hcur hvs hvc_st
                                rw [hct_spec, hkct] at hkct_r; cases hkct_r
                                set σ_r := stUpdA σ (specPtr ct) xct .restart
                                -- Shared body lemma for both `in_mask &&& (VGIC ||| VGIC_LR) ≠ 0` and `= 0`
                                let hBody := vcpu_run_bodyA (args := args) (a0 := a0) (a1 := a1) C hP hAK hVR hS2R hF hU hLD hUbUser hksTcb hSlotTcb hOS_tcb
                                  hBufNotS2 hCurNoRun hCurNotIdle hCurSched hSlotSt hOS_st hKs_st hSc_st hSc_reg hVs_st hExt_st hNtfn
                                  hm2_0 hcurT hkct hsb_os hkv0 hvt0 hvt_eq0 hvt_ct hct_v0 hrc_eq0 hrc_off hWin hvtT hCs128 hcpu128 hX0
                                  (by rw [← hct_spec]; exact hst_restart)
                                -- Now split on `in_mask &&& (VGIC ||| VGIC_LR) != 0`
                                by_cases hvg_m : (a1 &&& (8#u64 ||| 32#u64) != 0#u64) = true
                                · have hvg_mb : a1.bv &&& (smVgic ||| smVgicLr) ≠ 0 := fun e => by
                                    have : a1 &&& (8#u64 ||| 32#u64) = 0#u64 := u64_eq_of_bv_eq e; simp [this] at hvg_m
                                  rw [if_pos hvg_m, hgv_eq]
                                  refine WP.spec_bind (read_vgic_frame_refinesA hF hWin) ?_
                                  intro o ho
                                  cases o with
                                  | none =>
                                    dsimp only; unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
                                    have hd : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
                                        ({(.error (.invalidArgument 1), σ)}, False) := by
                                      rw [hd_vcpu]; unfold NonDetE.whenE; rw [if_neg hno_ill]
                                      change ((NonDet.pure (Except.ok ())) >>= _) σ = _
                                      rw [nd_bind_oneSc (m := NonDet.pure (Except.ok ())) rfl, if_neg (by simp [hrc_none])]
                                      change ((NonDet.pure (Except.ok ())) >>= _) σ = _
                                      rw [nd_bind_oneSc (m := NonDet.pure (Except.ok ())) rfl, if_pos hvg_mb, ← hframe_spec]
                                      unfold NonDetE.liftE
                                      change ((readVgicFrame (specPtr frame) >>= fun r => NonDet.pure (Except.ok r)) >>= _) σ = _
                                      rw [nd_bind_assocSc, nd_bind_oneSc ho, nd_bind_oneSc (m := NonDet.pure _) rfl]; rfl
                                    exact ⟨rfl, hAR, .invalidArgument 1, lift_vcpu_run_errA hd, Or.inl rfl⟩
                                  | some v_vg =>
                                    obtain ⟨lrsList, hlen_l, hget_l, hread_ok⟩ := ho
                                    have hd_ok : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
                                        ({(.ok (.run (specPtr vc) (specPtr ct) (specPtr frame) a0.bv a1.bv a2.bv (v_vg.1.bv, lrsList)), σ)}, False) := by
                                      rw [hd_vcpu]; unfold NonDetE.whenE; rw [if_neg hno_ill]
                                      change ((NonDet.pure (Except.ok ())) >>= _) σ = _
                                      rw [nd_bind_oneSc (m := NonDet.pure (Except.ok ())) rfl, if_neg (by simp [hrc_none])]
                                      change ((NonDet.pure (Except.ok ())) >>= _) σ = _
                                      rw [nd_bind_oneSc (m := NonDet.pure (Except.ok ())) rfl, if_pos hvg_mb, ← hframe_spec]
                                      unfold NonDetE.liftE
                                      change ((readVgicFrame (specPtr frame) >>= fun r => NonDet.pure (Except.ok r)) >>= _) σ = _
                                      rw [nd_bind_assocSc, nd_bind_oneSc hread_ok, nd_bind_oneSc (m := NonDet.pure _) rfl]; rfl
                                    have hVgic : a1.bv &&& (smVgic ||| smVgicLr) ≠ 0 →
                                        v_vg.1.bv = v_vg.1.bv ∧ v_vg.1.bv >>> 32 = 0 ∧
                                        lrsList.length = fl4NumLrs ∧ ∀ j, j < fl4NumLrs → (v_vg.2.val[j]!).bv = lrsList[j]! := fun _ =>
                                      ⟨rfl, (by
                                        rw [readVgicFrame_eqA _ _ (al3_of_frameWinA hF hWin)] at hread_ok
                                        split_ifs at hread_ok with h_ok
                                        · have heq := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hread_ok).1)).1
                                          obtain ⟨hvg_eq, -⟩ := Prod.mk.inj (Option.some.inj heq)
                                          rw [← hvg_eq]
                                          have hlt : (sanitizeVgicHcr (loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) vrVgicHcr)) fl4GicV3).toNat < 2 ^ 32 := by
                                            unfold sanitizeVgicHcr
                                            cases fl4GicV3
                                            · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_and]
                                              exact lt_of_le_of_lt Nat.and_le_right (by decide)
                                            · simp only [↓reduceIte, BitVec.toNat_and]
                                              exact lt_of_le_of_lt Nat.and_le_right (by decide)
                                          change (sanitizeVgicHcr (loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) vrVgicHcr)) fl4GicV3 >>> 32 : BitVec 64) = 0#64
                                          apply BitVec.eq_of_toNat_eq
                                          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                                          exact Nat.div_eq_of_lt hlt
                                        · have heq := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hread_ok).1)).1
                                          cases heq),
                                        hlen_l, hget_l⟩
                                    dsimp only
                                    rw [eq_of_spec_fd (obj.Tcb.state.spec s v_tcb), bind_ok]
                                    have hst_n : (if L.mem s (stA v_tcb) != sched.TS_INACTIVE then smp.remote_tcb_stall st ar s a v_tcb else ok (s, a)) = ok (s, a) := by
                                      by_cases hi : (L.mem s (stA v_tcb) != sched.TS_INACTIVE) = true
                                      · rw [if_pos hi]; exact hStall v_tcb hvtT s a
                                      · rw [if_neg hi]
                                    rw [hst_n, bind_ok]
                                    refine WP.spec_bind (Pₘ := fun r => r = L.cpu s) (by rw [L.cur_cpu_eq]; exact (WP.spec_ok _).2 rfl) ?_
                                    rintro _ rfl
                                    refine WP.spec_bind (Pₘ := fun r => r = wa (L.cpu s) 1#u64) (by rw [lift_ok]; exact (WP.spec_ok _).2 rfl) ?_
                                    rintro _ rfl
                                    refine WP.spec_bind (Pₘ := fun r => r = wa vc vcpu.OWNER_CPU) ((WP.spec_ok _).2 rfl) ?_
                                    rintro _ rfl
                                    rw [L.read_eq, bind_ok]
                                    have hfl_st : ∀ (fi : U64),
                                        (do let a4 ← ar.vcpu_flush_state a vc fi; ok (a4, v_vg)) ⦃ p => AR p.1 Z.hw ∧ p.2 = v_vg ⦄ := fun fi =>
                                      WP.spec_bind (hAK.vcpu_flush_state a Z.hw vc fi hAR) fun a4 hAR4 => by rw [WP.spec_ok]; exact ⟨hAR4, rfl⟩
                                    have hfi_ok : (do
                                        let i21 ← lift (a1 &&& 8#u64)
                                        let (vgic1, flush_in) ← if i21 = 0#u64 then do
                                          let i22 ← lift (a1 &&& 32#u64)
                                          if i22 != 0#u64 then
                                            let (i23, _) := v_vg
                                            let i24 ← lift (i23 &&& 240#u64)
                                            let i25 ← if i24 != 0#u64 then ok (a1 ||| 8#u64) else ok a1
                                            ok (v_vg, i25)
                                          else ok (v_vg, a1)
                                        else ok (v_vg, a1)
                                        let a4 ← ar.vcpu_flush_state a vc flush_in
                                        ok (a4, vgic1)) ⦃ p => AR p.1 Z.hw ∧ p.2 = v_vg ⦄ := by
                                      rw [lift_ok, bind_ok]
                                      by_cases h8 : a1 &&& 8#u64 = 0#u64
                                      · rw [if_pos h8, lift_ok, bind_ok]
                                        by_cases h32 : (a1 &&& 32#u64 != 0#u64) = true
                                        · rw [if_pos h32]
                                          have hpair : ∀ (v : U64 × Std.Array U64 16#usize),
                                              (let (i23, _) := v
                                               do
                                                 let i24 ← lift (i23 &&& 240#u64)
                                                 let i25 ← if i24 != 0#u64 then ok (a1 ||| 8#u64) else ok a1
                                                 ok (v, i25)) ⦃ p => p.1 = v ⦄ := fun ⟨v1, v2⟩ => by
                                            dsimp only; rw [lift_ok, bind_ok]
                                            by_cases h240 : (v1 &&& 240#u64 != 0#u64) = true
                                            · rw [if_pos h240, bind_ok, WP.spec_ok]
                                            · rw [if_neg h240, bind_ok, WP.spec_ok]
                                          refine WP.spec_bind (hpair v_vg) ?_
                                          rintro ⟨vg1, fi⟩ hvg1; dsimp only at hvg1; rw [hvg1]; exact hfl_st fi
                                        · rw [if_neg h32, bind_ok]; exact hfl_st _
                                      · rw [if_neg h8, bind_ok]; exact hfl_st _
                                    have hbr : (if L.mem s (wa vc vcpu.OWNER_CPU) != 0#u64 then
                                        if L.mem s (wa vc vcpu.OWNER_CPU) != wa (L.cpu s) 1#u64 then do
                                          let a4 ← ar.vcpu_flush a vc
                                          let a5 ← ar.fpu_flush a4 v_tcb
                                          let a6 ← ar.fpu_release a5 v_tcb
                                          ok (a6, v_vg)
                                        else do
                                          let i21 ← lift (a1 &&& 8#u64)
                                          let (vgic1, flush_in) ← if i21 = 0#u64 then do
                                            let i22 ← lift (a1 &&& 32#u64)
                                            if i22 != 0#u64 then
                                              let (i23, _) := v_vg
                                              let i24 ← lift (i23 &&& 240#u64)
                                              let i25 ← if i24 != 0#u64 then ok (a1 ||| 8#u64) else ok a1
                                              ok (v_vg, i25)
                                            else ok (v_vg, a1)
                                          else ok (v_vg, a1)
                                          let a4 ← ar.vcpu_flush_state a vc flush_in
                                          ok (a4, vgic1)
                                      else do
                                        let i21 ← lift (a1 &&& 8#u64)
                                        let (vgic1, flush_in) ← if i21 = 0#u64 then do
                                          let i22 ← lift (a1 &&& 32#u64)
                                          if i22 != 0#u64 then
                                            let (i23, _) := v_vg
                                            let i24 ← lift (i23 &&& 240#u64)
                                            let i25 ← if i24 != 0#u64 then ok (a1 ||| 8#u64) else ok a1
                                            ok (v_vg, i25)
                                          else ok (v_vg, a1)
                                        else ok (v_vg, a1)
                                        let a4 ← ar.vcpu_flush_state a vc flush_in
                                        ok (a4, vgic1)) ⦃ p => AR p.1 Z.hw ∧ p.2 = v_vg ⦄ := by
                                      by_cases hp0 : (L.mem s (wa vc vcpu.OWNER_CPU) != 0#u64) = true
                                      · rw [if_pos hp0]
                                        by_cases hpme : (L.mem s (wa vc vcpu.OWNER_CPU) != wa (L.cpu s) 1#u64) = true
                                        · rw [if_pos hpme]
                                          refine WP.spec_bind (hAK.vcpu_flush a Z.hw vc hAR) fun a4 hAR4 =>
                                            WP.spec_bind (hAK.fpu_flush a4 Z.hw v_tcb hAR4) fun a5 hAR5 =>
                                              WP.spec_bind (hAK.fpu_release a5 Z.hw v_tcb hAR5) fun a6 hAR6 => by
                                                rw [WP.spec_ok]; exact ⟨hAR6, rfl⟩
                                        · rw [if_neg hpme]; exact hfi_ok
                                      · rw [if_neg hp0]; exact hfi_ok
                                    refine WP.spec_bind hbr ?_
                                    rintro ⟨a3, vg'⟩ ⟨hAR3, hvgeq⟩
                                    have hvg : vg' = v_vg := hvgeq
                                    rw [hvg]
                                    have hb := hBody v_vg (v_vg.1.bv, lrsList) hVgic hd_ok a3 hAR3
                                    have hrc24 : vcpu.RUN_CALLER = 24#u64 := by unfold vcpu.RUN_CALLER; rfl
                                    conv at hb => arg 1; rw [lift_ok, hrc24, lift_ok]
                                    exact hb
                                · have hvg_mb : ¬ (a1.bv &&& (smVgic ||| smVgicLr) ≠ 0) := fun h =>
                                    hvg_m (bne_iff_ne.2 (fun e => h (congrArg UScalar.bv e)))
                                  rw [if_neg hvg_m]
                                  have hd_ok : (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) true).run σ =
                                      ({(.ok (.run (specPtr vc) (specPtr ct) (specPtr frame) a0.bv a1.bv a2.bv (0, [])), σ)}, False) := by
                                    rw [hd_vcpu]; unfold NonDetE.whenE; rw [if_neg hno_ill]
                                    change ((NonDet.pure (Except.ok ())) >>= _) σ = _
                                    rw [nd_bind_oneSc (m := NonDet.pure (Except.ok ())) rfl, if_neg (by simp [hrc_none])]
                                    change ((NonDet.pure (Except.ok ())) >>= _) σ = _
                                    rw [nd_bind_oneSc (m := NonDet.pure (Except.ok ())) rfl, if_neg hvg_mb, ← hframe_spec]; rfl
                                  rw [eq_of_spec_fd (obj.Tcb.state.spec s v_tcb), bind_ok]
                                  have hst_n : (if L.mem s (stA v_tcb) != sched.TS_INACTIVE then smp.remote_tcb_stall st ar s a v_tcb else ok (s, a)) = ok (s, a) := by
                                    by_cases hi : (L.mem s (stA v_tcb) != sched.TS_INACTIVE) = true
                                    · rw [if_pos hi]; exact hStall v_tcb hvtT s a
                                    · rw [if_neg hi]
                                  rw [hst_n, bind_ok]
                                  refine WP.spec_bind (Pₘ := fun r => r = L.cpu s) (by rw [L.cur_cpu_eq]; exact (WP.spec_ok _).2 rfl) ?_
                                  rintro _ rfl
                                  refine WP.spec_bind (Pₘ := fun r => r = wa (L.cpu s) 1#u64) (by rw [lift_ok]; exact (WP.spec_ok _).2 rfl) ?_
                                  rintro _ rfl
                                  refine WP.spec_bind (Pₘ := fun r => r = wa vc vcpu.OWNER_CPU) ((WP.spec_ok _).2 rfl) ?_
                                  rintro _ rfl
                                  rw [L.read_eq, bind_ok]
                                  have hfi0 : (do
                                      let i21 ← lift (a1 &&& 8#u64)
                                      let flush_in ← if i21 = 0#u64 then do
                                        let i22 ← lift (a1 &&& 32#u64)
                                        if i22 != 0#u64 then
                                          let i23 ← lift (0#u64 &&& 240#u64)
                                          if i23 != 0#u64 then ok (a1 ||| 8#u64) else ok a1
                                        else ok a1
                                      else ok a1
                                      ar.vcpu_flush_state a vc flush_in) ⦃ a3 => AR a3 Z.hw ⦄ := by
                                    rw [lift_ok, bind_ok]
                                    by_cases h8 : a1 &&& 8#u64 = 0#u64
                                    · rw [if_pos h8, lift_ok, bind_ok]
                                      by_cases h32 : (a1 &&& 32#u64 != 0#u64) = true
                                      · rw [if_pos h32, lift_ok, bind_ok]
                                        simp only [show (0#u64 &&& 240#u64 != 0#u64) = false by decide, Bool.false_eq_true, ↓reduceIte, bind_ok]
                                        exact hAK.vcpu_flush_state a Z.hw vc a1 hAR
                                      · rw [if_neg h32, bind_ok]; exact hAK.vcpu_flush_state a Z.hw vc a1 hAR
                                    · rw [if_neg h8, bind_ok]; exact hAK.vcpu_flush_state a Z.hw vc a1 hAR
                                  have hbr0 : (if L.mem s (wa vc vcpu.OWNER_CPU) != 0#u64 then
                                      if L.mem s (wa vc vcpu.OWNER_CPU) != wa (L.cpu s) 1#u64 then do
                                        let a4 ← ar.vcpu_flush a vc
                                        let a5 ← ar.fpu_flush a4 v_tcb
                                        ar.fpu_release a5 v_tcb
                                      else do
                                        let i21 ← lift (a1 &&& 8#u64)
                                        let flush_in ← if i21 = 0#u64 then do
                                          let i22 ← lift (a1 &&& 32#u64)
                                          if i22 != 0#u64 then
                                            let i23 ← lift (0#u64 &&& 240#u64)
                                            if i23 != 0#u64 then ok (a1 ||| 8#u64) else ok a1
                                          else ok a1
                                        else ok a1
                                        ar.vcpu_flush_state a vc flush_in
                                    else do
                                      let i21 ← lift (a1 &&& 8#u64)
                                      let flush_in ← if i21 = 0#u64 then do
                                        let i22 ← lift (a1 &&& 32#u64)
                                        if i22 != 0#u64 then
                                          let i23 ← lift (0#u64 &&& 240#u64)
                                          if i23 != 0#u64 then ok (a1 ||| 8#u64) else ok a1
                                        else ok a1
                                      else ok a1
                                      ar.vcpu_flush_state a vc flush_in) ⦃ a3 => AR a3 Z.hw ⦄ := by
                                    by_cases hp0 : (L.mem s (wa vc vcpu.OWNER_CPU) != 0#u64) = true
                                    · rw [if_pos hp0]
                                      by_cases hpme : (L.mem s (wa vc vcpu.OWNER_CPU) != wa (L.cpu s) 1#u64) = true
                                      · rw [if_pos hpme]
                                        refine WP.spec_bind (hAK.vcpu_flush a Z.hw vc hAR) fun a4 hAR4 =>
                                          WP.spec_bind (hAK.fpu_flush a4 Z.hw v_tcb hAR4) fun a5 hAR5 =>
                                            hAK.fpu_release a5 Z.hw v_tcb hAR5
                                      · rw [if_neg hpme]; exact hfi0
                                    · rw [if_neg hp0]; exact hfi0
                                  refine WP.spec_bind hbr0 ?_
                                  intro a3 hAR3
                                  have hb := hBody (0#u64, Array.repeat 16#usize 0#u64) (0, []) (fun h => absurd h hvg_mb) hd_ok a3 hAR3
                                  have hrc24 : vcpu.RUN_CALLER = 24#u64 := by unfold vcpu.RUN_CALLER; rfl
                                  conv at hb => arg 1; rw [lift_ok, hrc24, lift_ok]
                                  exact hb
          | PageTable p m_pt asid va =>
            rw [hcap_eq] at habs; dsimp only
            cases m_pt <;> exact hIllBuf (fun _ _ _ _ _ e => by rw [e] at habs; cases habs)
          | _ =>
            rw [hcap_eq] at habs hwf; dsimp only
            first
            | exact False.elim hwf
            | exact hIllBuf (fun _ _ _ _ _ e => by rw [e] at habs; cases habs)

end decode_run


end
end Fl4ProofsA64.P3.Vcpu
