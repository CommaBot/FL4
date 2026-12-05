/-
P3 (aarch64, A64-P3 Lift 3b labels): **TCB SetSchedParams with an endpoint fault handler and an unchanged SC, at the
record**.

`decode_set_sched_params` with the SC unchanged (flags `FAULT | MCP | PRIO`) and a valid endpoint fault handler in
extra slot 2, on a thread other than the caller: `restart_caller`, the deletion of TCB slot 3 (`restartDelA`), the
`still_valid` check and `cdt::insert` of the handler into slot 3, `set_mcp`, `set_priority`.

* **`JStage3A.sspTailA`**: `set_mcp` then `set_priority` of a non-current, non-idle thread from any record state (the
  tail of `JSyscallA.setSchedParamsNullA`, factored): `setMcp_stepA`, its post state's P1 facts by
  `JStage3A.p1StepA`, `JStage3A.prioAnyA`.
* **`sspEp_invokeA`** / **`sspEp_invokeErrA`**: the spec's `fl4InvokeTcb (.threadControlSched ..)` from the outcome of
  `fl4InstallTcbCap` of slot 3, `set_mcpriority` and `set_priority`.
* **`JSyscallA.setSchedParamsEpA`**: the arm. After the deletion, the insert (when `still_valid` holds) is
  `JStage3A.capInsertTcbSlotA` with the P1 facts at the post-insert state (an intermediate state) from
  `JStage3A.insertP1A`; otherwise the install is a no-op. The tail is `sspTailA`; the final P1 facts are
  `JSyscallA.decodeFinA`.

Not covered: `sc ≠ target.sc`; the target being the caller; the `Err` returns before the deletion.

Named premises: those of `JSyscallA.setSchedParamsNullA`. New module.
-/
import Fl4ProofsA64.P3.Stage3LiftTcbSspA
import Fl4ProofsA64.P3.Stage3InsP1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem tcbExtra2_memA {c : tcb.Ctx} {n : U64} {src : U64}
    (he : tcb.extra_with_length c 2#usize n = ok (.Ok src)) : src ∈ c.extra.val ∧ src ≠ 0#u64 := by
  unfold tcb.extra_with_length at he
  obtain ⟨o, ho, he⟩ := bind_eq_ok he
  cases o with
  | none =>
    exfalso
    simp only [error.truncated] at he
    cases okinj he
  | some x =>
    simp only at he
    have ex : x = src := by
      split at he
      · exact core.result.Result.Ok.inj (okinj he)
      · exfalso
        simp only [error.truncated] at he
        cases okinj he
    subst ex
    unfold tcb.extra at ho
    split at ho
    · cases okinj ho
    obtain ⟨y, hy, ho⟩ := bind_eq_ok ho
    obtain ⟨b, hb, ho⟩ := bind_eq_ok ho
    have hlen : c.extra.val.length = 3 := by simp
    have hm : y ∈ c.extra.val := by
      obtain ⟨v, hv, e⟩ := spec_existsA (Aeneas.Std.Array.index_usize_spec c.extra 2#usize (by simp [hlen]))
      have ev : v = y := okinj (hv.symm.trans hy)
      rw [← ev, e]
      exact List.getElem_mem _
    unfold obj.Slot.is_null at hb
    have hb' : b = decide (y = 0#u64) := (okinj hb).symm
    by_cases h0 : y = 0#u64
    · rw [hb', decide_eq_true h0, if_pos rfl] at ho
      cases okinj ho
    · rw [hb', decide_eq_false h0] at ho
      simp only [Bool.false_eq_true, ↓reduceIte] at ho
      have e := Option.some.inj (okinj ho)
      exact e ▸ ⟨hm, h0⟩


section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 8000000 in
/-- **`set_mcp`, then `set_priority`, of a non-current thread from any record state** (module docstring). -/
theorem JStage3A.sspTailA {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hns : ∀ u, σ.schedulerAction ≠ .switchThread u) (sact : SActA σ)
    {t mcp prio : U64} (ht : t ∈ Z.T) (hwm : mcp.val < 256) (hwp : prio.val < 256)
    (htc : specPtr t ≠ σ.curThread) (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t) :
    ∃ sm s3 σ3 yd, obj.Tcb.set_mcp st t s mcp = ok sm ∧ sched.set_priority st sm t prio = ok s3 ∧
      σ.kheap (specPtr t) = some (.tcb yd) ∧
      setPriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 prio.val)
        (mcpStateA σ (specPtr t) yd (BitVec.ofNat 8 mcp.val)) = ({((), σ3)}, False) ∧
      Sched.BodyKeepA σ (mcpStateA σ (specPtr t) yd (BitVec.ofNat 8 mcp.val)) ∧
      DelStepA (mcpStateA σ (specPtr t) yd (BitVec.ofNat 8 mcp.val)) σ3 ∧
      (SysL st H Z.Cs OS ia ie s3 → SymL st H Z.Cs s3 → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 →
        J7A st (J7R2A st ar hPl.ipa) Z H OS s3 σ3 m →
        ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m) := by
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  obtain ⟨yd, hyd, -⟩ := J.mcp t ht
  set sm := L.wr s (mcpA t) mcp with hsm
  set σm := mcpStateA σ (specPtr t) yd (BitVec.ofNat 8 mcp.val) with hσm
  have hMcp : obj.Tcb.set_mcp st t s mcp = ok sm := eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.set_mcp.wr s t mcp)
  obtain ⟨blkM, KM⟩ := J.setMcp_stepA (st := st) ht hwm hyd
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have hbd : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := BXI.blk J.sys.ent.bxi
  have h0 : H 0#u64 = none := J.sys.sysl.ly.h0
  have dM : DMD st H Z.Cs 0#u64 s sm := by
    have ha := field_aligned (K := 3440#u64) hta (by simp) (by simp)
    exact DMD.ofNone hbd h0 J.symL J.sys.sysl.vr ((writesIn_wr ha).mono fun b e => by
        subst e
        exact Or.inl (Or.inl ⟨t, htT, 3440#u64, by simp, by simp, by simp, ⟨by simp, by simp, by simp, by simp⟩,
          rfl⟩))
      ((LvF.wrT (LvC.of_blk hbd) htT (K0 := 3440#u64) (v := mcp) (by simp) (by simp) (j := 3440) (by simp)).junk
        (fun _ _ e => by obtain ⟨-, rfl⟩ := e; unfold LvO; omega) (fun _ _ e => False.elim e)
        (fun _ _ e => False.elim e) (fun _ _ e => False.elim e))
  have wM : WritesIn st s sm (SchedStepNWA (st := st) N E Rp _ m σ s) :=
    (tcbSetMCPriority_partA (PartFrA.refl N E Rp _ m s σ) J.iplaced.e.tcb ht mcp
      (BitVec.ofNat 8 mcp.val) hyd).wr
  obtain ⟨syslM, symLM, userM, -, j7M⟩ := J.p1StepA hA hPl wM dM (fun k hk => by rw [h0] at hk; cases hk) blkM
  have Jm := KM syslM symLM userM (j7M σm m)
  have khm : ∀ q, q ≠ specPtr t → σm.kheap q = σ.kheap q := fun q hq => by
    simp only [hσm, mcpStateA, updKSc_kheap, Function.update_of_ne hq]
  have hnsM : ∀ u, σm.schedulerAction ≠ .switchThread u := fun u => hns u
  have sactM : SActA σm :=
    ⟨fun u hu => sact.f1 u hu, by
      obtain ⟨x, hx, hs⟩ := sact.f2
      exact ⟨x, by rw [show σm.curThread = σ.curThread from rfl, khm _ (fun e => htc e.symm)]; exact hx, hs⟩⟩
  have htcM : specPtr t ≠ σm.curThread := htc
  obtain ⟨s3, σ3, hsp3, hSet3, DS3, blk3, J3⟩ := Jm.prioAnyA (st := st) (ar := ar) hCs h1 hmb hmax htu hnsM sactM ht hwp
    htcM hidles
  exact ⟨sm, s3, σ3, yd, hMcp, hsp3, hyd, hSet3, BodyKeepA.ofTcbUpd (y' := { yd with tcbMcpriority := BitVec.ofNat 8 mcp.val }) hyd rfl, DS3, J3⟩


theorem sactKeepA {σd σ2 : Fl4SpecA64.State Unit} (S0 : SActA σd) (hns : ∀ u, σd.schedulerAction ≠ .switchThread u)
    (hk : Sched.BodyKeepA σd σ2) (hc : ∃ x', σ2.kheap σ2.curThread = some (.tcb x')) : SActA σ2 := by
  refine ⟨fun u hu => absurd (hk.act ▸ hu) (hns u), ?_⟩
  obtain ⟨x, hx, hs⟩ := S0.f2
  obtain ⟨x', hx'⟩ := hc
  obtain ⟨x0, hx0, he⟩ := hk.tcb _ _ hx'
  rw [hk.cur] at hx0
  rw [hx] at hx0
  cases hx0
  exact ⟨x', hx', by rw [he]; exact hs⟩

/-- **The spec's `invoke_tcb` of SetSchedParams** (endpoint handler installed), from the install's outcome. -/
theorem sspEp_invokeA {σ1 σi σ3 : Fl4SpecA64.State Unit} {t auth : U64} (κs κsrc : CslotPtr) (nc : Cap)
    (mp pr : Priority) {y : Tcb}
    (hinst : (.ok (), σi) ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs 3 (some (nc, κsrc))).run σ1).1)
    (hy : σi.kheap (specPtr t) = some (.tcb y))
    (hSet : setPriority (Z := Unit) (specPtr t) pr (mcpStateA σi (specPtr t) y mp) = ({((), σ3)}, False)) :
    (.ok [], σ3) ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs (some (nc, κsrc))
      (some (mp, specPtr auth)) (some (pr, specPtr auth)) none)).run σ1).1 := by
  have hset : setMcpriority (Z := Unit) (specPtr t) mp σi = ({((), mcpStateA σi (specPtr t) y mp)}, False) :=
    threadSet_eqSc _ hy
  simp only [fl4InvokeTcb]
  refine mem_bindE_okD (a := ()) (s' := σi) hinst ?_
  simp only [Fl4Spec.NonDet.maybeM]
  rw [run_bind_okD (run_liftE_stD hset), run_bind_okD (run_liftE_stD hSet),
    run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl)]
  simp [run_returnOkD]

theorem sspEp_invokeErrA {σ1 σd : Fl4SpecA64.State Unit} {t auth : U64} (κs κsrc : CslotPtr) (nc : Cap)
    (mp pr : Priority)
    (hdel : (.error (), σd) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex 3)).run σ1).1) :
    (.error (), σd) ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs (some (nc, κsrc))
      (some (mp, specPtr auth)) (some (pr, specPtr auth)) none)).run σ1).1 := by
  simp only [fl4InvokeTcb, fl4InstallTcbCap]
  exact mem_bindE_errD (mem_bindE_errD hdel)

set_option maxHeartbeats 16000000 in
/-- **TCB SetSchedParams with an endpoint fault handler and an unchanged SC at a syscall entry** (module docstring). -/
theorem JSyscallA.setSchedParamsEpA [PlainStore st]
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
    (hnn : capA st s fhSlot ≠ .Null) (hValid : faults.valid_fault_handler (capA st s fhSlot) = ok true)
    (hne : t ≠ L.curW s)
    {κs κsrc : CslotPtr} (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = fhSlot) :
    ∃ r s3 a3, syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (r, s3, a3) ∧
    TcbDelOutA st AR Clock Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n m ar hPl.ipa s a σ
      (fun _ => .threadControlSched (specPtr t) κs (some (absCapA (capA st s fhSlot), κsrc))
        (some (BitVec.ofNat 8 mcp.val, specPtr auth)) (some (BitVec.ofNat 8 prio.val, specPtr auth)) none)
      r s3 a3 := by
  obtain ⟨p, b, sn, rv, g, gr, hnc⟩ : ∃ p b sn rv g gr, capA st s fhSlot = .Endpoint p b sn rv g gr := by
    generalize capA st s fhSlot = c at hnn hValid
    cases c with
    | Null => exact absurd rfl hnn
    | Endpoint p b sn rv g gr => exact ⟨p, b, sn, rv, g, gr, rfl⟩
    | _ => exact absurd (okinj hValid) Bool.false_ne_true
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hthT : Z.th t = some .tcb := (J.j.1.thT t).2 ht
  have haT : auth ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy harg).1.2.2.2.2.2 auth hac
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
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
  have hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t := by
    obtain ⟨cI, hgI, hcI⟩ := getCap_eqA J.j.1.st hAκ
    rw [capAtA_eq (st := st), hκ, hcap] at hcI
    have eI : cI = .threadCap (specPtr t) := (CapEqA.eq_abs hcI (fun _ _ _ h => by cases h)).symm
    have hcapS : specCapAtA σ κs = some (.threadCap (specPtr t)) := by
      rw [← eI]; exact (getCap_outA (c := cI) (σ' := σ) (by rw [hgI]; exact rfl)).2
    exact fun c hc e => (J.sidle.f6 κs).1 c hc (e ▸ hcapS)
  obtain ⟨hsrcM, hsrc0⟩ := tcbExtra2_memA he2
  have hsrcOS : fhSlot ∈ OS := hext _ hsrcM hsrc0
  obtain ⟨ss', ps, hss1, hss2, hss3, -⟩ := J.toJStage3A.cnSlot_of_covA (hSC _ hsrcM hsrc0)
  have ess : κsrc = ss' :=
    cslotAddrA_inj J.j.1.place hAsrc ⟨ps, hss1, Or.inl hss2⟩ (hκsrc.trans hss3.symm)
  subst ess
  obtain ⟨si', pi, hsi1, hsi2, hsi3, -⟩ := J.toJStage3A.cnSlot_of_covA hcov
  have esi : κs = si' :=
    cslotAddrA_inj J.j.1.place hAκ ⟨pi, hsi1, Or.inl hsi2⟩ (hκ.trans hsi3.symm)
  subst esi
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
  have hneS : fhSlot ≠ cslotAddrA sl := fun e => by
    have h := cslotAddrA_inj J.j.1.place hAsrc hAd (hκsrc.trans e)
    have e1 : specPtr ps = specPtr t := by rw [← hss1, h]
    rw [specPtr_inj e1, hthT] at hss2
    cases hss2
  have hneI : slot ≠ cslotAddrA sl := fun e => by
    have h := cslotAddrA_inj J.j.1.place hAκ hAd (hκ.trans e)
    have e1 : specPtr pi = specPtr t := by rw [← hsi1, h]
    rw [specPtr_inj e1, hthT] at hsi2
    cases hsi2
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
  have hCap : obj.Slot.cap st fhSlot s = ok (capA st s fhSlot) := capA_eq s fhSlot
  have hdecBase : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      tcb.thread_control_sched st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot
        (capA st s fhSlot, fhSlot) mcp prio v 14#u64 := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbSetSchedParams_controlA hstall he0 he1 he2 hmcp hprio hAuth (hck _ hle1) (hck _ hle2) hsc hold hCap hValid
        hr, if_pos rfl]
  have hfl : ((14#u64 &&& tcb.SCHED_UPDATE_FAULT) != 0#u64) = true := by rw [tcb.SCHED_UPDATE_FAULT]; decide
  rcases hres with ⟨hr1, hnull, hspec, hch⟩ | ⟨hr1, hspec⟩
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
    exact sspEp_invokeErrA κs _ _ _ _ hspec
  subst hr1
  obtain ⟨hWT, Binv, -⟩ := hW
  have Pr := (delW_prA hWT).1
  obtain ⟨⟨-, X, sv⟩, -⟩ := hWT
  obtain ⟨Q, R, hw', Ac', Bf', stack', Jd⟩ := X.toStage3A sysd.1 sysd.2 sv
  rw [e1] at hspec
  have hkeepS : capA st sd fhSlot = .Endpoint p b sn rv g gr ∨ capA st sd fhSlot = .Null ∨ HomeZA st sd fhSlot := by
    rcases hch fhSlot hsrcOS hneS with h | h | h
    · exact Or.inl (h.trans hnc)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hkeepI : capA st sd slot = .Thread t ∨ capA st sd slot = .Null ∨ HomeZA st sd slot := by
    rcases hch slot hslot hneI with h | h | h
    · exact Or.inl (h.trans hcap)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hSV := tcbStillValid_keptA (st := st) sd t slot fhSlot hsrc0 p b sn rv g gr hkeepS hkeepI
  have hnotnull : capability.Cap.is_null (.Endpoint p b sn rv g gr) = ok false := rfl
  have hnSpec : absCapA (.Endpoint p b sn rv g gr) ≠ .nullCap := by simp [absCapA]
  obtain ⟨cS, hgS, hcS⟩ := getCap_eqA Jd.j.1.st (show AbsSlotA Z.th κsrc from hAsrc)
  obtain ⟨cI, hgI, hcI⟩ := getCap_eqA Jd.j.1.st (show AbsSlotA Z.th κs from hAκ)
  rw [capAtA_eq (st := st), hκsrc] at hcS
  rw [capAtA_eq (st := st), hκ] at hcI
  have mS : (cS, σd) ∈ (getCap (Z := Unit) κsrc σd).1 := by rw [hgS]; exact Set.mem_singleton _
  have mI : (cI, σd) ∈ (getCap (Z := Unit) κs σd).1 := by rw [hgI]; exact Set.mem_singleton _
  have eS : capA st sd fhSlot = .Endpoint p b sn rv g gr → cS = absCapA (.Endpoint p b sn rv g gr) := fun h => by
    rw [h] at hcS
    exact (CapEqA.eq_abs hcS (fun _ _ _ h => by cases h)).symm
  have eI : capA st sd slot = .Thread t → cI = .threadCap (specPtr t) := fun h => by
    rw [h] at hcI
    exact (CapEqA.eq_abs hcI (fun _ _ _ h => by cases h)).symm
  have hsameT : fl4TcbSameObject (.threadCap (specPtr t)) (.threadCap (specPtr t)) := by
    simp [fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap, objRefOf]
  have hsameE : fl4TcbSameObject (absCapA (.Endpoint p b sn rv g gr)) (absCapA (.Endpoint p b sn rv g gr)) := by
    simp [absCapA, fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap, objRefOf]
  have hcurd : σd.curThread = σ.curThread := Binv.2.1
  have htcS : specPtr t ≠ σ.curThread := fun e => hne (specPtr_inj (e.trans J.sr.sch.curThread))
  -- the install: either it inserts (still valid) or it does nothing
  have key : ∃ (s2 : S) (σ2 : Fl4SpecA64.State Unit) (Gi : MdbGhostA),
      tcb.install_tcb_cap st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot layout.tcb.SLOT_FAULT_HANDLER
        (capA st s fhSlot) fhSlot = ok (.Ok (), s2, ad) ∧
      (.ok (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs 3
        (some (absCapA (capA st s fhSlot), κsrc))).run (stUpdA σ σ.curThread x' .restart)).1 ∧
      Sched.BodyKeepA σd σ2 ∧ DWkA σd σ2 ∧
      JStage3A st AR { { Z with G := Gd, Q := Q, R := R, hw := hw' } with G := Gi } H OS U Ac' Pp Tb Lv ia ie N E Rp
        Bf' stack' κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 ad σ2 m := by
    by_cases hv : capA st sd fhSlot = .Endpoint p b sn rv g gr ∧ capA st sd slot = .Thread t
    swap
    · rw [decide_eq_false hv] at hSV
      refine ⟨sd, σd, Gd, ?_, ?_, Sched.BodyKeepA.refl σd, PreO.refl (R := DWkA) σd, Jd⟩
      · rw [hnc]
        simp only [tcb.install_tcb_cap, hdest, hdel0, bind_ok, uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry.branch, hnotnull, hSV, Bool.false_eq_true, ite_false]
      · rw [hnc]
        by_cases hS : capA st sd fhSlot = .Endpoint p b sn rv g gr
        · have hI : capA st sd slot ≠ .Thread t := fun h => hv ⟨hS, h⟩
          have hnT : ¬ fl4TcbSameObject (.threadCap (specPtr t)) cI := by
            rcases hkeepI with h | h | ⟨zt, k, h⟩
            · exact absurd h hI
            all_goals
              rw [h] at hcI
              rw [← CapEqA.eq_abs hcI (fun _ _ _ h => by cases h)]
              simp [absCapA, fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap,
                objRefOf]
          exact tcbSlotSkip_invA hspec hnSpec mS (by rw [eS hS]; exact hsameE) mI hnT
        · have hnE : ¬ fl4TcbSameObject (absCapA (.Endpoint p b sn rv g gr)) cS := by
            rcases hkeepS with h | h | ⟨zt, k, h⟩
            · exact absurd h hS
            all_goals
              rw [h] at hcS
              rw [← CapEqA.eq_abs hcS (fun _ _ _ h => by cases h)]
              simp [absCapA, fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap,
                objRefOf]
          exact tcbSlotSkip_srcA hspec hnSpec mS hnE
    rw [decide_eq_true hv] at hSV
    obtain ⟨hS, hI⟩ := hv
    have hS' : capA st sd (cslotAddrA κsrc) = .Endpoint p b sn rv g gr := by rw [hκsrc]; exact hS
    have hP := Jd.j.1.place
    have hsrcSlot : IsSlotA Z.th (cslotAddrA κsrc) := hAsrc.isSlot J.j.1.place
    have hdOS : cslotAddrA sl ∈ OS := J.j5.2.1 _ (hAd.isSlot J.j.1.place)
    have hwf : CapWfA (.Endpoint p b sn rv g gr) := by
      have h := Jd.capWfA (y := cslotAddrA κsrc) hsrcSlot
      rwa [hS'] at h
    have hw'' : CapRt.EncWf (.Endpoint p b sn rv g gr) := by
      have h : CapRt.EncWf (capAtA (L.mem sd) (cslotAddrA κsrc)) := CapRt.decodeF_encWf _ _
      rwa [capAtA_eq (st := st), hS'] at h
    have hno : ¬ IrqNodeA (L.ksb sd) (fl4Ptr sl.1) := by
      change ¬ IrqNodeA (L.ksb sd) (fl4Ptr (specPtr t))
      rw [fl4Ptr_specPtr]
      intro h
      have := Jd.j.1.place.irqK hthT h
      cases this
    have hN : NullOrEp H (.Endpoint p b sn rv g gr) := by
      have h := nullOrEp_validFhA J.capTy hsrcOS hValid
      rwa [hnc] at h
    have hIns : ∀ s2, cdt.insert st sd (.Endpoint p b sn rv g gr) (cslotAddrA κsrc) (cslotAddrA sl) = ok s2 →
        tcb.install_tcb_cap st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot layout.tcb.SLOT_FAULT_HANDLER
          (capA st s fhSlot) fhSlot = ok (.Ok (), s2, ad) := fun s2 h2 => by
      rw [hκsrc] at h2
      rw [hnc]
      simp only [tcb.install_tcb_cap, hdest, hdel0, bind_ok, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch, hnotnull, hSV, h2, Bool.false_eq_true, ite_false, ite_true]
    have hi3 : layout.tcb.SLOT_FAULT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
    have hi23 : layout.tcb.SLOT_FAULT_HANDLER.val ≠ 2 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
    have hi53 : layout.tcb.SLOT_FAULT_HANDLER.val ≠ 5 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
    have hhp := Jd.sys.ent.heap
    have hyB : cslotAddrA sl ∉ BufS H.tcbs := by
      rw [← hslotIdx]; exact tcb_slot_notBufS hhp htT hi3 hi23
    have hyE : cslotAddrA sl ∉ EptS H.tcbs := by
      rw [← hslotIdx]; exact tcb_slot_notEptS hhp htT hi3 hi53
    have hcd : ∃ z ∈ OS, CovZ (capA st sd z) (cslotAddrA sl) :=
      ⟨slot, hslot, by rw [hI, ← hslotIdx]; exact CovZ.tcbSlot hhp htT hi3⟩
    have hdn : capA st sd (cslotAddrA sl) = .Null := hnull
    have hxOS : cslotAddrA κsrc ∈ OS := by rw [hκsrc]; exact hsrcOS
    have hxy : cslotAddrA κsrc ≠ cslotAddrA sl := fun e => hneS (hκsrc ▸ e)
    have hC : InsC (.Endpoint p b sn rv g gr) (capA st sd (cslotAddrA κsrc)) := by
      rw [hS']
      exact InsC.of_soa (Or.inl ⟨p, b, sn, rv, g, gr, rfl⟩) (by simp [objects.same_object_as, objects.same_region_as])
    have hEp : ApE (.Endpoint p b sn rv g gr) (capA st sd (cslotAddrA κsrc)) := fun p' b' h => by
      rw [hS'] at h; cases h
    have hdv : objects.derive_cap st sd (cslotAddrA κsrc) (capA st sd (cslotAddrA κsrc)) =
        ok (.Ok (.Endpoint p b sn rv g gr)) := by rw [hS']; rfl
    obtain ⟨s2a, hs2a, hF⟩ := spec_existsA (Jd.insertP1A hA hPl (x := cslotAddrA κsrc) (y := cslotAddrA sl)
      (nc := .Endpoint p b sn rv g gr) hxOS hdOS hxy (J.delCanA _ hdOS) hdn (Or.inl hyB) hyE hcd hw'' (by simp) hC hEp hdv
      (insGA Gd (cslotAddrA κsrc) (cslotAddrA sl) (insBA σd κsrc (absCapA (.Endpoint p b sn rv g gr))
        (absCapA (capA st sd (cslotAddrA κsrc))))))
    have hFs : ∀ s2, cdt.insert st sd (.Endpoint p b sn rv g gr) (cslotAddrA κsrc) (cslotAddrA sl) = ok s2 →
        s2 = s2a := fun s2 h2 => okinj (h2.symm.trans hs2a)
    obtain ⟨s2, σ2, hs2, hm, hbk, -, J2⟩ := JStage3A.capInsertTcbSlotA (J := Jd) κsrc sl (ps := ps) ⟨hss1, hss2⟩
      (t0 := t) hthT (i := 3) (by decide) (by decide) (by decide) hsl
      (by rw [hS']; simp) hdn (J.delCanA _ hdOS)
      (nc := .Endpoint p b sn rv g gr) (anc := absCapA (.Endpoint p b sn rv g gr)) (fun _ => hN) hwf
      (CapEqA.of_abs rfl) hw'' (by simp)
      (by rw [hS']; exact .refl _) (by rw [hS']; exact UA.refl _) (by rw [hS']; trivial) (by rw [hS'])
      (by rw [hS']) (by rw [hS']; exact Or.inl rfl)
      (fun r b' rs h hb => by
        rw [hS'] at h
        rcases h with h | h <;> rw [h] <;> first | rfl | (simp [absCapA] at h))
      (fun i h => by rw [hS'] at h; cases h) (fun i h => by cases h) (fun i h => by cases h)
      (fun q k j h => by rw [hS'] at h; cases h) (fun h => by rw [hS'] at h; cases h) (Or.inl hno)
      (fun h => by rwa [hS'] at h)
      ⟨fun _ _ h => by simp [absCapA] at h, fun _ h => by simp [absCapA] at h,
        fun _ _ _ h => by simp [absCapA] at h⟩
      (fun s2' h2 => by rw [hFs s2' h2]; exact hF.2.1)
      (fun s2' h2 => by rw [hFs s2' h2]; exact hF.1)
      (fun s2' σ2' h2 _ => by rw [hFs s2' h2]; exact hF.2.2.2.2 σ2' m)
    refine ⟨s2, σ2, _, hIns s2 hs2, ?_, hbk, (capInsert_skA _ _ _ σd ((), σ2) hm).toDWkA, J2⟩
    rw [hnc]
    exact tcbSlotInsert_specA hspec hnSpec mS (by rw [eS hS]; exact hsameE) mI (by rw [eI hI]; exact hsameT) hm
  obtain ⟨s2, σ2, Gi, hInst, hInstSpec, hbk, wk, J2⟩ := key
  have hnsd : ∀ u, σd.schedulerAction ≠ .switchThread u := fun u => Binv.2.2.1 u
  have sact2 : SActA σ2 := by
    refine sactKeepA Pr.2.1 hnsd hbk ?_
    obtain ⟨x, hx, -⟩ := J2.ep.tcb _ J2.sr.curT
    exact ⟨x, by rw [J2.sr.sch.curThread]; exact hx⟩
  have htc2 : specPtr t ≠ σ2.curThread := by rw [hbk.cur, hcurd]; exact htcS
  have hns2 : ∀ u, σ2.schedulerAction ≠ .switchThread u := fun u h => hnsd u (hbk.act ▸ h)
  obtain ⟨sm, s3, σ3, yd, hMcp, hsp3, hyd, hSet3, Bkm, DS3, J3⟩ := J2.sspTailA hA hPl hCs h1 hmb hmax htu hns2 sact2
    ht (hw mcp hle1) (hw prio hle2) htc2 hidles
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
  have B2 := BodyOKA.stepA (BodyOKA.stepA (BodyOKA.stepA Binv (delStep_ofKeepA hbk wk.off wk.ctSc))
    (delStep_ofKeepA Bkm (CtOffA.keep rfl (Or.inl rfl)) (CtScKA.ofUpd rfl (fun _ _ c => absurd c.symm htc2)))) DS3
  refine ⟨.Ok (), s3, ad, hdecOk, x', stUpdA σ σ.curThread x' .restart, σ3, hx', rfl, hset', Gi, Q3, R3, hw', Ac', Bf',
    stack', J3', Or.inl ⟨rfl, fun κs' => ?_, B2.1, B2.2.1⟩⟩
  exact sspEp_invokeA κs κsrc _ _ _ hInstSpec hyd hSet3
end

end

end Fl4ProofsA64.P3
