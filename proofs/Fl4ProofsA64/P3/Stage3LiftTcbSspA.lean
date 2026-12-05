/-
P3 (aarch64, A64-P3 Lift 3b labels): **TCB SetSchedParams with a null fault handler and an unchanged SC, at the record**.

`decode_set_sched_params` with the SC unchanged (`target.sc = sc`: flags `FAULT | MCP | PRIO`, no SC step) and a null
fault handler in extra slot 2, on a thread other than the caller: `restart_caller`, the deletion of TCB slot 3
(`restartDelA`), no insert (`new_cap.is_null`), `set_mcp`, `set_priority`.

* **`sspNull_invokeA`** / **`sspNull_invokeErrA`**: the spec's `fl4InvokeTcb (.threadControlSched ..)` from the
  `fl4CapDelete` outcome of slot 3, `set_mcpriority` and `set_priority`.
* **`JSyscallA.setSchedParamsNullA`**: the arm. The record after the deletion is the deletion loop's
  (`DelXA6.toStage3A`); `set_mcp` is `setMcp_stepA`, its post state's P1 facts are `JStage3A.p1StepA` (a `DMD` step,
  as P1's `tcs_tailQ`); `set_priority` is `JStage3A.prioAnyA` at the post-`set_mcp` state (the deletion may have
  cancelled the target's IPC), with `SActA` from the deletion's record (`delW_prA`); the final P1 facts are
  `JSyscallA.decodeFinA`.

Not covered (left outside `TcbScopeA.setSchedParamsNull`): a non-null (endpoint) fault handler (the `cdt::insert`
after the deletion needs the P1 facts at the post-insert state, an intermediate state); `sc ≠ target.sc` (the SC
`bind_tcb` / `unbind_tcb` steps, a separate line); the target being the caller; the `Err` returns before the
deletion.

Named premises: those of `JSyscallA.restartDelA`, [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hmb`,
`hmax`, `htu`; [S] `h1`. New module.
-/
import Fl4ProofsA64.P3.Stage3LiftTcbTimeoutA
import Fl4ProofsA64.P3.Stage3TcbPrioAnyA
import Fl4ProofsA64.P3.Stage3P1StepA
import Fl4ProofsA64.P3.TcbInvokeSchedControlA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

theorem sspNull_invokeA {σ1 σd σ3 : Fl4SpecA64.State Unit} {t auth : U64} (κs κsrc : CslotPtr) (mp pr : Priority)
    {y : Tcb}
    (hdel : (.ok (), σd) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex 3)).run σ1).1)
    (hy : σd.kheap (specPtr t) = some (.tcb y))
    (hSet : setPriority (Z := Unit) (specPtr t) pr (mcpStateA σd (specPtr t) y mp) = ({((), σ3)}, False)) :
    (.ok [], σ3) ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs (some (.nullCap, κsrc))
      (some (mp, specPtr auth)) (some (pr, specPtr auth)) none)).run σ1).1 := by
  have hset : setMcpriority (Z := Unit) (specPtr t) mp σd = ({((), mcpStateA σd (specPtr t) y mp)}, False) :=
    threadSet_eqSc _ hy
  simp only [fl4InvokeTcb]
  refine mem_bindE_okD (a := ()) (s' := σd) ?_ ?_
  · simp only [fl4InstallTcbCap]
    refine mem_bindE_okD (a := ()) (s' := σd) hdel ?_
    simp [Fl4Spec.NonDetE.unlessE, run_returnOkD]
  · simp only [Fl4Spec.NonDet.maybeM]
    rw [run_bind_okD (run_liftE_stD hset), run_bind_okD (run_liftE_stD hSet),
      run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl)]
    simp [run_returnOkD]

theorem sspNull_invokeErrA {σ1 σd : Fl4SpecA64.State Unit} {t auth : U64} (κs κsrc : CslotPtr) (mp pr : Priority)
    (hdel : (.error (), σd) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex 3)).run σ1).1) :
    (.error (), σd) ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs (some (.nullCap, κsrc))
      (some (mp, specPtr auth)) (some (pr, specPtr auth)) none)).run σ1).1 := by
  simp only [fl4InvokeTcb, fl4InstallTcbCap]
  exact mem_bindE_errD (mem_bindE_errD hdel)

section
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 8000000 in
/-- **TCB SetSchedParams with a null fault handler and an unchanged SC at a syscall entry** (module docstring). -/
theorem JSyscallA.setSchedParamsNullA [PlainStore st]
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hCnt : CounterStepA σ)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot lbl len buf t authSlot scSlot fhSlot mcp prio auth v : U64} {blk call don : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetSchedParams)
    (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 2#u64 = ok (.Ok authSlot))
    (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 2#u64 = ok (.Ok scSlot))
    (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 2#u64 = ok (.Ok fhSlot))
    (hmcp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok mcp)
    (hprio : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok prio)
    (harg : authSlot ∈ OS) (hac : capA st s authSlot = .Thread auth)
    (hle1 : ¬ L.mem s (mcpA auth) < mcp) (hle2 : ¬ L.mem s (mcpA auth) < prio)
    (hsc : tcb.sched_params_sc st s t scSlot = ok (.Ok v)) (hold : obj.Tcb.sc st t s = ok v)
    (hfh : capA st s fhSlot = .Null) (hne : t ≠ L.curW s)
    {κs : CslotPtr} (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot) (κsrc : CslotPtr) :
    ∃ r s3 a3, syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (r, s3, a3) ∧
    TcbDelOutA st AR Clock Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n m ar hPl.ipa s a σ
      (fun κs' => .threadControlSched (specPtr t) κs' (some (.nullCap, κsrc))
        (some (BitVec.ofNat 8 mcp.val, specPtr auth)) (some (BitVec.ofNat 8 prio.val, specPtr auth)) none)
      r s3 a3 := by
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hthT : Z.th t = some .tcb := (J.j.1.thT t).2 ht
  have haT : auth ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy harg).1.2.2.2.2.2 auth hac
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  -- the widths of the new MCP and priority
  have hw : ∀ q, ¬ L.mem s (mcpA auth) < q → q.val < 256 := fun q hle => by
    obtain ⟨x, -, hw⟩ := J.mcp auth haT
    have hv : q.val ≤ (L.mem s (mcpA auth)).val := Nat.le_of_not_lt hle
    rw [hw.1] at hv
    exact Nat.lt_of_le_of_lt hv x.tcbMcpriority.isLt
  have hck : ∀ q, ¬ L.mem s (mcpA auth) < q → tcb.check_prio st s q auth = ok (.Ok ()) := fun q hle => by
    simp only [tcb.check_prio, Fl4ProofsA64.P3.Sched.obj.Tcb.mcp.specA, bind_ok, gt_iff_lt, hle, ite_false]
  have hAuth : tcb.thread_arg st s authSlot 1#u64 = ok (.Ok auth) := by
    unfold tcb.thread_arg
    rw [capA_eq, bind_ok, hac]
  -- the target is no core's idle thread (the invoked slot names it)
  have hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t := by
    obtain ⟨cI, hgI, hcI⟩ := getCap_eqA J.j.1.st hAκ
    rw [capAtA_eq (st := st), hκ, hcap] at hcI
    have eI : cI = .threadCap (specPtr t) := (CapEqA.eq_abs hcI (fun _ _ _ h => by cases h)).symm
    have hcapS : specCapAtA σ κs = some (.threadCap (specPtr t)) := by
      rw [← eI]; exact (getCap_outA (c := cI) (σ' := σ) (by rw [hgI]; exact rfl)).2
    exact fun c hc e => (J.sidle.f6 κs).1 c hc (e ▸ hcapS)
  set sl : Fl4SpecA64.CslotPtr := (specPtr t, tcbCnodeIndex 3) with hsl
  have hAd : AbsSlotA Z.th sl := ⟨t, rfl, Or.inr ⟨hthT, 3, by decide, rfl⟩⟩
  have hslotIdx : slotIdx t layout.tcb.SLOT_FAULT_HANDLER = cslotAddrA sl := by
    have h3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
    rw [slotIdx_addrA, h3]
    unfold cslotAddrA
    show _ = slotAddrA (specPtr t) (Fl4SpecA64.ofBl (tcbCnodeIndex 3))
    rw [ofBl_tcbIdx 3 (by decide)]
  have hdest : obj.Tcb.slot t layout.tcb.SLOT_FAULT_HANDLER = ok (cslotAddrA sl) := by
    rw [← hslotIdx]; exact tcb_slot_val _ _
  obtain ⟨xr, heq, hset, D1, hdelWP⟩ := J.restartDelA s a σ m hPl hCnt hslot hcov hext P hCl hCs sl hAd
  obtain ⟨x', hx', -, hset', -⟩ := J.restartMachA hslot hcov hext
  have e1 : stUpdA σ σ.curThread xr .restart = stUpdA σ σ.curThread x' .restart := by
    have := Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hset.symm.trans hset'))
    exact (Prod.mk.inj this).2
  have hr : tcb.restart_caller st s = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, heq]
  obtain ⟨⟨r, sd, ad⟩, hdel0, σd, Gd, Dd, hres, hW⟩ := spec_existsA hdelWP
  have sysd := J.sysDelSlotA hA hPl hslot hcov hext hcap layout.tcb.SLOT_FAULT_HANDLER
    (by simp [layout.tcb.SLOT_FAULT_HANDLER]) hstall hr (r := r) (sd := sd) (ad := ad)
    (by rw [hslotIdx]; exact hdel0)
  have hFault : obj.Slot.cap st fhSlot s = ok .Null := by rw [capA_eq, hfh]
  have hdecBase : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      tcb.thread_control_sched st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot (.Null, fhSlot) mcp prio v
        14#u64 := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbSetSchedParams_controlA hstall he0 he1 he2 hmcp hprio hAuth (hck _ hle1) (hck _ hle2) hsc hold hFault rfl hr,
      if_pos rfl]
  have hfl : ((14#u64 &&& tcb.SCHED_UPDATE_FAULT) != 0#u64) = true := by rw [tcb.SCHED_UPDATE_FAULT]; decide
  rcases hres with ⟨hr1, hnull, hspec, -⟩ | ⟨hr1, hspec⟩
  swap
  · -- preempted deletion
    subst hr1
    obtain ⟨⟨⟨-, X, sv⟩, tm⟩, hpre⟩ := hW
    obtain ⟨Q, R, hw', Ac', Bf', stack', Jd⟩ := X.toStage3A sysd.1 sysd.2 sv
    have hdecP : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Err .Preempted, sd, ad) := by
      rw [hdecBase]
      simp only [tcb.thread_control_sched, lift, bind_ok, hfl, if_true, tcb.install_tcb_cap, hdest, hdel0,
        uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
    refine ⟨.Err .Preempted, sd, ad, hdecP, x', stUpdA σ σ.curThread x' .restart, σd, hx', rfl, hset', Gd, Q, R, hw',
      Ac', Bf', stack', Jd, Or.inr ⟨rfl, fun κs' => ?_, hpre.1, hpre.2.1, hpre.preExitA, tm.2.1⟩⟩
    rw [e1] at hspec
    exact sspNull_invokeErrA κs' κsrc _ _ hspec
  subst hr1
  obtain ⟨hWT, Binv, -⟩ := hW
  have Pr := (delW_prA hWT).1
  obtain ⟨⟨-, X, sv⟩, -⟩ := hWT
  obtain ⟨Q, R, hw', Ac', Bf', stack', Jd⟩ := X.toStage3A sysd.1 sysd.2 sv
  rw [e1] at hspec
  have hInst : tcb.install_tcb_cap st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot
      layout.tcb.SLOT_FAULT_HANDLER .Null fhSlot = ok (.Ok (), sd, ad) := by
    simp only [tcb.install_tcb_cap, hdest, hdel0, bind_ok, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch, cap_is_null_nullA, if_true]
  -- `set_mcp`
  obtain ⟨yd, hyd, -⟩ := Jd.mcp t ht
  have hwm := hw mcp hle1
  have hwp := hw prio hle2
  set sm := L.wr sd (mcpA t) mcp with hsm
  set σm := mcpStateA σd (specPtr t) yd (BitVec.ofNat 8 mcp.val) with hσm
  have hMcp : obj.Tcb.set_mcp st t sd mcp = ok sm := eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.set_mcp.wr sd t mcp)
  obtain ⟨blkM, KM⟩ := Jd.setMcp_stepA (st := st) ht hwm hyd
  have hta : TcbAddr t := Jd.sr.core.tcbs t ht
  have hbd : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sd := BXI.blk Jd.sys.ent.bxi
  have h0 : H 0#u64 = none := sysd.1.ly.h0
  have dM : DMD st H Z.Cs 0#u64 sd sm := by
    have ha := field_aligned (K := 3440#u64) hta (by simp) (by simp)
    exact DMD.ofNone hbd h0 sysd.2 sysd.1.vr ((writesIn_wr ha).mono fun b e => by
        subst e
        exact Or.inl (Or.inl ⟨t, htT, 3440#u64, by simp, by simp, by simp, ⟨by simp, by simp, by simp, by simp⟩,
          rfl⟩))
      ((LvF.wrT (LvC.of_blk hbd) htT (K0 := 3440#u64) (v := mcp) (by simp) (by simp) (j := 3440) (by simp)).junk
        (fun _ _ e => by obtain ⟨-, rfl⟩ := e; unfold LvO; omega) (fun _ _ e => False.elim e)
        (fun _ _ e => False.elim e) (fun _ _ e => False.elim e))
  have wM : WritesIn st sd sm (SchedStepNWA (st := st) N E Rp _ m σd sd) :=
    (tcbSetMCPriority_partA (PartFrA.refl N E Rp _ m sd σd) Jd.iplaced.e.tcb ht mcp
      (BitVec.ofNat 8 mcp.val) hyd).wr
  obtain ⟨syslM, symLM, userM, -, j7M⟩ := Jd.p1StepA hA hPl wM dM (fun k hk => by rw [h0] at hk; cases hk) blkM
  have Jm := KM syslM symLM userM (j7M σm m)
  -- the scheduler facts at the post-`set_mcp` state
  have hcd : σd.curThread = σ.curThread := Binv.2.1
  have htcS : specPtr t ≠ σ.curThread := fun e => hne (specPtr_inj (e.trans J.sr.sch.curThread))
  have htcD : σd.curThread ≠ specPtr t := fun e => htcS (e.symm.trans hcd)
  have khm : ∀ q, q ≠ specPtr t → σm.kheap q = σd.kheap q := fun q hq => by
    simp only [hσm, mcpStateA, updKSc_kheap, Function.update_of_ne hq]
  have hnsM : ∀ u, σm.schedulerAction ≠ .switchThread u := fun u => Binv.2.2.1 u
  have sactM : SActA σm :=
    ⟨fun u hu => Pr.2.1.f1 u hu, by
      obtain ⟨x, hx, hs⟩ := Pr.2.1.f2
      exact ⟨x, by rw [show σm.curThread = σd.curThread from rfl, khm _ htcD]; exact hx, hs⟩⟩
  have htcM : specPtr t ≠ σm.curThread := fun e => htcD e.symm
  -- `set_priority`
  obtain ⟨s3, σ3, hsp3, hSet3, DS3, blk3, J3⟩ := Jm.prioAnyA (st := st) (ar := ar) hCs h1 hmb hmax htu hnsM sactM ht hwp
    htcM hidles
  have hdecOk : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s3, ad) := by
    rw [hdecBase]
    exact tcbSetSchedParams_effectsA false hInst hMcp hsp3
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdecOk σ3 m
  obtain ⟨Q3, R3, J3'⟩ := J3 sysl symL userOK j7
  have B2 := BodyOKA.stepA (BodyOKA.stepA Binv (delStep_ofKeepA
    (BodyKeepA.ofTcbUpd (y' := { yd with tcbMcpriority := BitVec.ofNat 8 mcp.val }) hyd rfl)
    (CtOffA.keep rfl (Or.inl rfl)) (CtScKA.ofUpd rfl (fun _ _ c => absurd c.symm htcM)))) DS3
  refine ⟨.Ok (), s3, ad, hdecOk, x', stUpdA σ σ.curThread x' .restart, σ3, hx', rfl, hset', Gd, Q3, R3, hw', Ac', Bf',
    stack', J3', Or.inl ⟨rfl, fun κs' => ?_, B2.1, B2.2.1⟩⟩
  exact sspNull_invokeA κs' κsrc _ _ hspec hyd hSet3

end

end

end

end Fl4ProofsA64.P3
