/-
P3 (aarch64, A64-P3 Stage 4, tcbsched): **TCB SetSchedParams with an endpoint or a null fault handler, at the record**: the
target may be the caller, and the SC may change (detach or bind). A null handler is the deletion alone (`key`'s `Null` case).

`decode_set_sched_params` with a valid endpoint fault handler in extra slot 2: `restart_caller`, the deletion of TCB slot 3
(`restartDelA`), the `still_valid` check and `cdt::insert` of the handler into slot 3, `set_mcp`, `set_priority`, then the SC
step selected by `sched_params_sc` (flags `FAULT | MCP | PRIO`, `| SC` when the SC changes).

* **`JStage3A.sspTailA`**: `set_mcp` then `set_priority` of a non-current, non-idle thread from any record state, ending in
  the record at the post-priority state (P1 facts over the `SusW` footprint, `Stage3TcbSchedMidA`).
* **`sspEp_invokeA`** / **`sspEp_invokeErrA`** / **`sspScStep_unbindA`**: the spec's `fl4InvokeTcb (.threadControlSched ..)`
  from the outcomes of `fl4InstallTcbCap` of slot 3, `set_mcpriority`, `set_priority` and the SC step.
* **`JSyscallA.setSchedParamsEpA`**: the arm. The caller as target keeps its state across the deletion (`LkA`) and takes
  `sspTailCurA` (its SC cannot change: it has one); another target takes `sspTailA`, then nothing (`scUpdC = none`),
  `JStage3A.sspUnbindA` (new SC null) or `JStage3A.sspBindA` (new SC `v`; the target has none, `v` no thread; the frame
  `LkA (scNameA m v)` carries both facts and the release check to the post-priority state). The final P1 facts are
  `JSyscallA.decodeFinA`.

Not covered: the `Err` returns before the deletion.

Named premises: those of `JSyscallA.setSchedParamsNullA`; [P] `hmin : fl4MinBudget = MIN_BUDGET` (the bind step's spec
bridge `fl4TcbBindSc_eq_l4v`; `OpaqueWA.hag` is its model). New module.
-/
import Fl4ProofsA64.P3.Stage3LiftTcbSspA
import Fl4ProofsA64.P3.Stage3InsP1A
import Fl4ProofsA64.P3.Stage3TcbSchedCurA
import Fl4ProofsA64.P3.Stage3TcbSchedMidA
import Fl4ProofsA64.P3.Stage3TcbSchedScA
import Fl4ProofsA64.P3.Stage3KEntryRestartA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem tcbExtraI_memA {c : tcb.Ctx} {n : U64} {src : U64} (i : Usize) (hi : i.val < 3)
    (he : tcb.extra_with_length c i n = ok (.Ok src)) : src ∈ c.extra.val ∧ src ≠ 0#u64 := by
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
      obtain ⟨v, hv, e⟩ := spec_existsA (Aeneas.Std.Array.index_usize_spec c.extra i (by first | (simp [hlen]; omega) | simp [hlen]))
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

theorem tcbExtra2_memA {c : tcb.Ctx} {n : U64} {src : U64}
    (he : tcb.extra_with_length c 2#usize n = ok (.Ok src)) : src ∈ c.extra.val ∧ src ≠ 0#u64 :=
  tcbExtraI_memA 2#usize (by decide) he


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
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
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
  -- the P1 facts after `set_priority`, so the record there
  have hnaM : ∀ y ∈ H.tcbs, L.actionW sm ≠ y := fun y hy e => by
    have hyT : y ∈ Z.T := by rw [← J.tcbs]; exact hy
    have h01 := tcb_ne01Sc (Jm.sr.core.tcbs y hyT)
    refine hnsM (specPtr y) ?_
    rw [Jm.sr.sch.act, e]
    unfold actOfA
    rw [if_neg h01.1, if_neg h01.2]
  have hcurM : t ≠ L.mem sm (L.nodeAt sm (L.cpu sm) layout.node.CUR_THREAD) := fun e => htcM (by
    rw [show L.mem sm (L.nodeAt sm (L.cpu sm) layout.node.CUR_THREAD) = L.curW sm from rfl] at e
    rw [e, ← Jm.sr.sch.curThread])
  have hdm := setPriority_dm0A (p := 0#u64) t prio (BXI.blk Jm.sys.ent.bxi) htT h0 Jm.sys.sysl.vr Jm.symL hwp hcurM hnaM
  rw [hsp3, WP.spec_ok] at hdm
  obtain ⟨blk3m, d3⟩ := hdm
  obtain ⟨sysl3, symL3, user3, -, j73⟩ := Jm.p1StepSusA hA hPl
    ((SspW.ofD (Vc := Z.V) d3.toDMD.w).mono fun _ h => Or.inl h) d3.toDMD (fun k hk => by rw [h0] at hk; cases hk) blk3m
  obtain ⟨Q3, R3, J3m⟩ := J3 sysl3 symL3 user3 (j73 σ3 m)
  exact ⟨sm, s3, σ3, yd, hMcp, hsp3, hyd, hSet3, BodyKeepA.ofTcbUpd (y' := { yd with tcbMcpriority := BitVec.ofNat 8 mcp.val }) hyd rfl, DS3, Q3, R3, J3m⟩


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

/-- The SC step of `invoke_tcb` of SetSchedParams (a detach or a bind, or nothing). -/
abbrev sspScStepA (t : ObjRef) : Option (Option ObjRef) → SMonad Unit Unit := fun sc =>
  Fl4Spec.NonDet.maybeM (fun scopt => match scopt with
    | none => do
        let scPtrOpt ← getTcbObjRef Fl4SpecA64.Tcb.tcbSchedContext t
        Fl4Spec.NonDet.maybeM schedContextUnbindTcb scPtrOpt
    | some scPtr => fl4TcbBindSc scPtr t) sc

/-- **The spec's `invoke_tcb` of SetSchedParams** (endpoint handler installed), from the install's outcome and the SC
step's (`sc = none`: no SC step). -/
theorem sspEp_invokeA {σ1 σi σ3 σ4 : Fl4SpecA64.State Unit} {t auth : U64} (κs κsrc : CslotPtr) (nc : Cap)
    (mp pr : Priority) {y : Tcb} {sc : Option (Option ObjRef)}
    (hinst : (.ok (), σi) ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs 3 (some (nc, κsrc))).run σ1).1)
    (hy : σi.kheap (specPtr t) = some (.tcb y))
    (hSet : setPriority (Z := Unit) (specPtr t) pr (mcpStateA σi (specPtr t) y mp) = ({((), σ3)}, False))
    (hsc : sspScStepA (specPtr t) sc σ3 = ({((), σ4)}, False)) :
    (.ok [], σ4) ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs (some (nc, κsrc))
      (some (mp, specPtr auth)) (some (pr, specPtr auth)) sc)).run σ1).1 := by
  have hset : setMcpriority (Z := Unit) (specPtr t) mp σi = ({((), mcpStateA σi (specPtr t) y mp)}, False) :=
    threadSet_eqSc _ hy
  simp only [fl4InvokeTcb]
  refine mem_bindE_okD (a := ()) (s' := σi) hinst ?_
  simp only [Fl4Spec.NonDet.maybeM]
  rw [run_bind_okD (run_liftE_stD hset), run_bind_okD (run_liftE_stD hSet)]
  simp only [sspScStepA, Fl4Spec.NonDet.maybeM] at hsc
  rcases sc with _ | _ | p <;> (try dsimp only at hsc ⊢) <;> rw [run_bind_okD (run_liftE_stD hsc)] <;>
    simp [run_returnOkD]

/-- The SC step of a detach: the target's SC link is `p` and `unbind` of it runs. -/
theorem sspScStep_unbindA {σ3 σ4 : Fl4SpecA64.State Unit} {t : U64} {p : ObjRef} {y : Tcb}
    (hy : σ3.kheap (specPtr t) = some (.tcb y)) (hp : y.tcbSchedContext = some p)
    (hU : schedContextUnbindTcb (Z := Unit) p σ3 = ({((), σ4)}, False)) :
    sspScStepA (specPtr t) (some none) σ3 = ({((), σ4)}, False) := by
  show (getTcbObjRef Fl4SpecA64.Tcb.tcbSchedContext (specPtr t) >>= fun o =>
    Fl4Spec.NonDet.maybeM schedContextUnbindTcb o) σ3 = _
  have h : getTcbObjRef (Z := Unit) Fl4SpecA64.Tcb.tcbSchedContext (specPtr t) σ3 = ({(y.tcbSchedContext, σ3)}, False) :=
    threadGet_eqSc _ hy
  rw [nd_bind_oneSc h, hp]
  exact hU

theorem sspEp_invokeErrA {σ1 σd : Fl4SpecA64.State Unit} {t auth : U64} (κs κsrc : CslotPtr) (nc : Cap)
    (mp pr : Priority) {sc : Option (Option ObjRef)}
    (hdel : (.error (), σd) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex 3)).run σ1).1) :
    (.error (), σd) ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs (some (nc, κsrc))
      (some (mp, specPtr auth)) (some (pr, specPtr auth)) sc)).run σ1).1 := by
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
    (hsc : tcb.sched_params_sc st s t scSlot = ok (.Ok v)) (hmin : fl4MinBudget = MIN_BUDGET)
    (hValid : faults.valid_fault_handler (capA st s fhSlot) = ok true)
    {κs κsrc : CslotPtr} (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = fhSlot) :
    ∃ r s3 a3, syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (r, s3, a3) ∧
    TcbDelOutA st AR Clock Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n m ar hPl.ipa s a σ
      (fun _ => .threadControlSched (specPtr t) κs (some (absCapA (capA st s fhSlot), κsrc))
        (some (BitVec.ofNat 8 mcp.val, specPtr auth)) (some (BitVec.ofNat 8 prio.val, specPtr auth))
        (scUpdC (L.mem s (scA t)) v))
      r s3 a3 := by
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
  have hold0 : obj.Tcb.sc st t s = ok (L.mem s (scA t)) := eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t)
  have hscOS : scSlot ∈ OS := hext _ (tcbExtraI_memA 1#usize (by decide) he1).1 (tcbExtraI_memA 1#usize (by decide) he1).2
  have hdecBase : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      tcb.thread_control_sched st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot
        (capA st s fhSlot, fhSlot) mcp prio v (if L.mem s (scA t) = v then 14#u64 else 15#u64) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbSetSchedParams_controlA hstall he0 he1 he2 hmcp hprio hAuth (hck _ hle1) (hck _ hle2) hsc hold0 hCap hValid hr]
  have hfl : (((if L.mem s (scA t) = v then 14#u64 else 15#u64) &&& tcb.SCHED_UPDATE_FAULT) != 0#u64) = true := by
    split <;> (rw [tcb.SCHED_UPDATE_FAULT]; decide)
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
  have hcurd : σd.curThread = σ.curThread := Binv.2.1
  -- the install: either it inserts (still valid) or it does nothing
  have key : ∃ (s2 : S) (σ2 : Fl4SpecA64.State Unit) (Gi : MdbGhostA),
      tcb.install_tcb_cap st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot layout.tcb.SLOT_FAULT_HANDLER
        (capA st s fhSlot) fhSlot = ok (.Ok (), s2, ad) ∧
      (.ok (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs 3
        (some (absCapA (capA st s fhSlot), κsrc))).run (stUpdA σ σ.curThread x' .restart)).1 ∧
      Sched.BodyKeepA σd σ2 ∧ DWkA σd σ2 ∧ (∀ p0, LkA σ.curThread p0 σd σ2) ∧
      JStage3A st AR { { Z with G := Gd, Q := Q, R := R, hw := hw' } with G := Gi } H OS U Ac' Pp Tb Lv ia ie N E Rp
        Bf' stack' κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 ad σ2 m := by
    by_cases hN : capA st s fhSlot = .Null
    · refine ⟨sd, σd, Gd, ?_, ?_, Sched.BodyKeepA.refl σd, PreO.refl (R := DWkA) σd,
        fun _ => PreO.refl (R := LkA σ.curThread _) σd, Jd⟩
      · rw [hN]
        simp only [tcb.install_tcb_cap, hdest, hdel0, bind_ok, uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry.branch, cap_is_null_nullA, if_true]
      · rw [hN]
        show (.ok (), σd) ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs 3 (some (.nullCap, κsrc))).run _).1
        simp only [fl4InstallTcbCap]
        refine mem_bindE_okD (a := ()) (s' := σd) hspec ?_
        simp [Fl4Spec.NonDetE.unlessE, run_returnOkD]
    obtain ⟨p, b, sn, rv, g, gr, hnc⟩ : ∃ p b sn rv g gr, capA st s fhSlot = .Endpoint p b sn rv g gr := by
      generalize capA st s fhSlot = c at hN hValid
      cases c with
      | Null => exact absurd rfl hN
      | Endpoint p b sn rv g gr => exact ⟨p, b, sn, rv, g, gr, rfl⟩
      | _ => exact absurd (okinj hValid) Bool.false_ne_true
    have hVf : VfhC (.Endpoint p b sn rv g gr) := by
      show faults.valid_fault_handler (.Endpoint p b sn rv g gr) = ok true
      rw [← hnc]; exact hValid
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
    by_cases hv : capA st sd fhSlot = .Endpoint p b sn rv g gr ∧ capA st sd slot = .Thread t
    swap
    · rw [decide_eq_false hv] at hSV
      refine ⟨sd, σd, Gd, ?_, ?_, Sched.BodyKeepA.refl σd, PreO.refl (R := DWkA) σd,
        fun _ => PreO.refl (R := LkA σ.curThread _) σd, Jd⟩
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
    obtain ⟨s2, σ2, hs2, hm, hbk, -, J2⟩ := JStage3A.capInsertTcbSlotA (hrd := RootDerivA.of_no (NoRootKindA.of_ne (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) (NoPtKindA.of_ne (fun _ _ _ _ h => by cases h))) (J := Jd) κsrc sl (ps := ps) ⟨hss1, hss2⟩
      (t0 := t) hthT (i := 3) (by decide) (by decide) (by decide) hsl
      (by rw [hS']; simp) hdn (J.delCanA _ hdOS)
      (nc := .Endpoint p b sn rv g gr) (anc := absCapA (.Endpoint p b sn rv g gr)) (fun _ => hN) (fun _ => hVf) hwf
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
    refine ⟨s2, σ2, _, hIns s2 hs2, ?_, hbk, (capInsert_skA _ _ _ σd ((), σ2) hm).toDWkA,
      fun _ => capInsert_lkA _ _ _ σd ((), σ2) hm, J2⟩
    rw [hnc]
    exact tcbSlotInsert_specA hspec hnSpec mS (by rw [eS hS]; exact hsameE) mI (by rw [eI hI]; exact hsameT) hm
  obtain ⟨s2, σ2, Gi, hInst, hInstSpec, hbk, wk, lkI, J2⟩ := key
  have hnsd : ∀ u, σd.schedulerAction ≠ .switchThread u := fun u => Binv.2.2.1 u
  have sact2 : SActA σ2 := by
    refine sactKeepA Pr.2.1 hnsd hbk ?_
    obtain ⟨x, hx, -⟩ := J2.ep.tcb _ J2.sr.curT
    exact ⟨x, by rw [J2.sr.sch.curThread]; exact hx⟩
  -- the caller's frame across the deletion of slot 3 (it holds Null or an endpoint; the caller is in no queue)
  have hfh := J.fhOK t ht
  rw [hslotIdx] at hfh
  have hk1 : (stUpdA σ σ.curThread x' .restart).kheap σ.curThread = some (.tcb { x' with tcbState := .restart }) := by
    simp [stUpdA, setObjA]
  have hkeepST : ∀ q, q ≠ σ.curThread → (stUpdA σ σ.curThread x' .restart).kheap q = σ.kheap q := fun q hq => by
    simp [stUpdA, setObjA, Function.update_of_ne hq]
  have epNe1 : ∀ r, EpQNeA r σ → EpQNeA r (stUpdA σ σ.curThread x' .restart) := fun r h z hz => by
    by_cases e : r = σ.curThread
    · subst e; simp [stUpdA, setObjA] at hz
    · have hz' : σ.kheap r = some (.endpoint z) := by simpa [stUpdA, setObjA, Function.update_of_ne e] using hz
      exact h z hz'
  obtain ⟨xs, hxs1, hxs2⟩ := J.j.1.st.tcb t hthT
  obtain ⟨ac, hac, hca⟩ := hxs2 3 (by decide)
  obtain ⟨-, hab⟩ := hca
  rw [capAtA_eq (st := st)] at hab
  have hcs : cslotAddrA sl = slotAddrA (specPtr t) 3#64 := by
    unfold cslotAddrA
    show slotAddrA (specPtr t) (Fl4SpecA64.ofBl (tcbCnodeIndex 3)) = _
    rw [ofBl_tcbIdx 3 (by decide)]
  rw [← hcs] at hab
  have hc3 : ac = .nullCap ∨ ∃ r b rs, ac = .endpointCap r b rs ∧
      EpQNeA r (stUpdA σ σ.curThread x' .restart) := by
    rcases hfh with hn | ⟨p, b0, b1, b2, b3, b4, hcp, hHp⟩
    · left; rw [hn] at hab
      have := CapEqA.eq_abs hab (fun _ _ _ h => by cases h)
      simpa [absCapA] using this.symm
    · right
      refine ⟨specPtr p, b0.bv, rightsOfA b1 b2 b3 b4, ?_, ?_⟩
      · rw [hcp] at hab; exact (CapEqA.eq_abs hab (fun _ _ _ h => by cases h)).symm
      · exact epNe1 _ (epQNe_ofRecA J.ep J.sact (J.ipcHeapCov.ep p hHp))
  have hg3 : getCap (Z := Unit) sl (stUpdA σ σ.curThread x' .restart) =
      ({(ac, stUpdA σ σ.curThread x' .restart)}, False) := by
    by_cases hcur : t = L.curW s
    · have htcC : specPtr t = σ.curThread := by rw [hcur]; exact J.sr.sch.curThread.symm
      have exs : x' = xs := KernelObject.tcb.inj (Option.some.inj (by rw [htcC, hx'] at hxs1; exact hxs1))
      exact getCap_tcb_eqA (σ := stUpdA σ σ.curThread x' .restart) (t := specPtr t)
        (x := { x' with tcbState := .restart }) (idx := tcbCnodeIndex 3) (c := ac) (by rw [htcC]; exact hk1)
        (by rw [exs] at *; exact hac)
    · exact getCap_tcb_eqA (σ := stUpdA σ σ.curThread x' .restart) (t := specPtr t) (x := xs)
        (idx := tcbCnodeIndex 3) (c := ac)
        ((hkeepST _ fun e => hcur (specPtr_inj (e.trans J.sr.sch.curThread))).trans hxs1) hac
  have lkAll : ∀ p0, LkA σ.curThread p0 (stUpdA σ σ.curThread x' .restart) σ2 := fun p0 =>
    PreO.trans (capDelete_noe_lkA (sl := sl) hg3 hc3 rfl hspec) (lkI p0)
  by_cases hcur : t = L.curW s
  · have htcC : specPtr t = σ.curThread := by rw [hcur]; exact J.sr.sch.curThread.symm
    obtain ⟨x0, hx0, hxsc, -⟩ := J.curInv.tcb
    rw [hx'] at hx0
    have ex0 : x' = x0 := KernelObject.tcb.inj (Option.some.inj hx0)
    have hxsc' : x'.tcbSchedContext = some σ.curSc := by rw [ex0]; exact hxsc
    have hch : L.mem s (scA t) = v := by
      obtain ⟨hv0, hvs⟩ := J.scParamsFactsA hCs h1 ht hscOS hsc
      obtain ⟨-, -, z, k, -, hh, -⟩ := hvs fun e => hv0 e hcur
      rcases hh with h | ⟨h0, -⟩
      · exact h
      · exfalso
        obtain ⟨u, hku, hu⟩ := J.sr.sch.tcb t ht
        rw [htcC, hx'] at hku
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hku).symm
        rw [hxsc', h0, optScA, if_pos rfl] at hu
        cases hu
    -- the caller at the post-insert state: restarting, with its active SC, outside the release queue
    obtain ⟨hAct, -⟩ := schedulable_actA (J.toJStage3A.curSchedulableA J.chargeEntryA J.running)
    obtain ⟨xa, sca, hxa, hsca, y0, k0, hy0, hact0⟩ := hAct
    rw [hx'] at hxa
    have exa : x' = xa := (KernelObject.tcb.inj (Option.some.inj hxa))
    have scE : sca = σ.curSc := by
      rw [← exa, hxsc'] at hsca; exact (Option.some.inj hsca).symm
    obtain ⟨y2, hy2, hy2sc, -⟩ := (lkAll σ.curSc).fwd σ.curThread _ hk1
    have hy2st : y2.tcbState = .restart := (lkAll σ.curSc).stc _ _ hk1 hy2
    have hrelq : σ.curThread ∉ σ2.releaseQueue := by rw [hbk.rel]; exact Binv.2.2.2.2.2.2.1
    have hT2 : TgtA (specPtr t) σ2 := by
      refine ⟨⟨y2, sca, by rw [htcC]; exact hy2, hy2sc.trans (by show x'.tcbSchedContext = some sca; rw [hxsc', scE]), y0, k0, ?_, hact0⟩,
        by rw [htcC]; exact hrelq⟩
      have hne : sca ≠ σ.curThread := fun e => by rw [e, hx'] at hy0; cases hy0
      rw [scE] at hne hy0
      have := (lkAll σ.curSc).sc (Or.inl rfl) y0 k0 (by rw [hkeepST σ.curSc hne]; exact hy0)
      rw [scE]; exact this
    have hrun2 : ∀ y, σ2.kheap (specPtr t) = some (.tcb y) → runnable y.tcbState = true := fun y hy => by
      rw [htcC, hy2] at hy
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
      rw [hy2st]; rfl
    have htc2 : specPtr t = σ2.curThread := by rw [hbk.cur, hcurd]; exact htcC
    obtain ⟨sm, s3, σ3, yd, hMcp, hsp3, hyd, hSet3, Bkm, hobj3, act3, time3, last3, cur3, csc3, cons3, rel3, J3⟩ :=
      J2.sspTailCurA hA hPl hCs h1 sact2 ht (hw mcp hle1) (hw prio hle2) htc2 hidles hrun2 hT2
    have hdecOk : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s3, ad) := by
      rw [hdecBase, if_pos hch]
      exact tcbSetSchedParams_effectsA false hInst hMcp hsp3
    obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
      (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
      (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
        DecArmS1aC, capFam])
      (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdecOk σ3 m
    obtain ⟨Q3, R3, J3'⟩ := J3 sysl symL userOK j7
    have B3 := BodyOKA.stepA (BodyOKA.stepA Binv (delStep_ofKeepA hbk wk.off wk.ctSc))
      (delStep_ofKeepA Bkm (CtOffA.keep rfl (Or.inl rfl))
        (CtScKA.ofUpd rfl (fun x1 e c => ⟨yd, hyd, Or.inl (by cases e; rfl)⟩)))
    have hB : Sched.BodyEndA σ σ3 m :=
      ⟨Sched.BodyOKA.ofChooseA B3.1 act3 time3 last3 csc3 cons3 rel3 hobj3, cur3.trans B3.2.1⟩
    refine ⟨.Ok (), s3, ad, hdecOk, x', stUpdA σ σ.curThread x' .restart, σ3, hx', rfl, hset', Gi, Q3, R3, hw', Ac', Bf',
      stack', J3', Or.inl ⟨rfl, fun κs' => ?_, hB.1, hB.2⟩⟩
    rw [show scUpdC (L.mem s (scA t)) v = none by unfold scUpdC; rw [if_pos hch]]
    exact sspEp_invokeA κs κsrc _ _ _ hInstSpec hyd hSet3 (sc := none) rfl
  · have htcS : specPtr t ≠ σ.curThread := fun e => hcur (specPtr_inj (e.trans J.sr.sch.curThread))
    have htc2 : specPtr t ≠ σ2.curThread := by rw [hbk.cur, hcurd]; exact htcS
    have hns2 : ∀ u, σ2.schedulerAction ≠ .switchThread u := fun u h => hnsd u (hbk.act ▸ h)
    obtain ⟨sm, s3, σ3, yd, hMcp, hsp3, hyd, hSet3, Bkm, DS3, Q3, R3, J3'⟩ := J2.sspTailA hA hPl hCs h1 hmb hmax htu
      hns2 sact2 ht (hw mcp hle1) (hw prio hle2) htc2 hidles
    have B2 := BodyOKA.stepA (BodyOKA.stepA (BodyOKA.stepA Binv (delStep_ofKeepA hbk wk.off wk.ctSc))
      (delStep_ofKeepA Bkm (CtOffA.keep rfl (Or.inl rfl)) (CtScKA.ofUpd rfl (fun _ _ c => absurd c.symm htc2)))) DS3
    by_cases hch : L.mem s (scA t) = v
    · have hdecOk : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
          ok (.Ok (), s3, ad) := by
        rw [hdecBase, if_pos hch]
        exact tcbSetSchedParams_effectsA false hInst hMcp hsp3
      refine ⟨.Ok (), s3, ad, hdecOk, x', stUpdA σ σ.curThread x' .restart, σ3, hx', rfl, hset', Gi, Q3, R3, hw', Ac',
        Bf', stack', J3', Or.inl ⟨rfl, fun κs' => ?_, B2.1, B2.2.1⟩⟩
      rw [show scUpdC (L.mem s (scA t)) v = none by unfold scUpdC; rw [if_pos hch]]
      exact sspEp_invokeA κs κsrc _ _ _ hInstSpec hyd hSet3 (sc := none) rfl
    -- the SC changes: a detach or a bind, after `set_priority`
    obtain ⟨-, hfull⟩ := J.scParamsFactsA hCs h1 ht hscOS hsc
    have hset : setMcpriority (Z := Unit) (specPtr t) (BitVec.ofNat 8 mcp.val) σ2 =
        ({((), mcpStateA σ2 (specPtr t) yd (BitVec.ofNat 8 mcp.val))}, False) := threadSet_eqSc _ hyd
    have lk3 : ∀ p0, LkA σ.curThread p0 (stUpdA σ σ.curThread x' .restart) σ3 := fun p0 => by
      have lkm : LkA σ.curThread p0 σ2 (mcpStateA σ2 (specPtr t) yd (BitVec.ofNat 8 mcp.val)) :=
        (threadSet_lkA (ct := σ.curThread) (p0 := p0) (fun tcb => { tcb with tcbMcpriority := BitVec.ofNat 8 mcp.val })
          (specPtr t) (fun _ => ⟨rfl, Or.inl rfl⟩) (fun _ _ => rfl)) σ2
          ((), mcpStateA σ2 (specPtr t) yd (BitVec.ofNat 8 mcp.val))
          (by unfold setMcpriority at hset; rw [hset]; exact Set.mem_singleton _)
      have lkp : LkA σ.curThread p0 (mcpStateA σ2 (specPtr t) yd (BitVec.ofNat 8 mcp.val)) σ3 :=
        (setPriority_lkA (ct := σ.curThread) (p0 := p0) (specPtr t) (BitVec.ofNat 8 prio.val))
          (mcpStateA σ2 (specPtr t) yd (BitVec.ofNat 8 mcp.val)) ((), σ3) (by rw [hSet3]; exact Set.mem_singleton _)
      exact PreO.trans (lkAll p0) (PreO.trans lkm lkp)
    -- the caller at the post-priority state: restarting, bound to its SC
    obtain ⟨x0, hx0, hxsc, -⟩ := J.curInv.tcb
    rw [hx'] at hx0
    have ex0 : x' = x0 := KernelObject.tcb.inj (Option.some.inj hx0)
    have hxsc' : x'.tcbSchedContext = some σ.curSc := by rw [ex0]; exact hxsc
    obtain ⟨y3, hy3, hy3sc, -⟩ := (lk3 σ.curSc).fwd σ.curThread _ hk1
    have hy3st : y3.tcbState = .restart := (lk3 σ.curSc).stc _ _ hk1 hy3
    have hcur3 : σ3.curThread = σ.curThread := (lk3 σ.curSc).cur
    have hcb3 : CurBA σ3 := ⟨y3, by rw [hcur3]; exact hy3, by rw [(lk3 σ.curSc).csc]; exact hy3sc.trans hxsc'⟩
    have hcr3 : ∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbState = .running ∨ x.tcbState = .restart :=
      fun x hx => by
        rw [hcur3, hy3] at hx
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hx).symm
        exact Or.inr hy3st
    have hns3 : ∀ u, σ3.schedulerAction ≠ .switchThread u := fun u e => by
      rcases DS3.act with h | h
      · exact hns2 u (h.symm.trans e)
      · rw [h] at e; cases e
    have sact3 : SActA σ3 :=
      ⟨fun u hu => absurd hu (hns3 u), ⟨y3, by rw [hcur3]; exact hy3, Or.inr (Or.inl hy3st)⟩⟩
    have htc3 : specPtr t ≠ σ3.curThread := by rw [hcur3]; exact htcS
    obtain ⟨u, hku, hu⟩ := J.sr.sch.tcb t ht
    obtain ⟨y, hy, hysc, hyst⟩ := (lk3 σ.curSc).fwd (specPtr t) u ((hkeepST _ htcS).trans hku)
    obtain ⟨u3, hk3, hu3⟩ := J3'.sr.sch.tcb t ht
    rw [hy] at hk3
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hk3)
    have hsc3 : obj.Tcb.sc st t s3 = ok (L.mem s3 (scA t)) := eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s3 t)
    by_cases hv0 : v = 0#u64
    · subst hv0
      have hold3 : L.mem s3 (scA t) ≠ 0#u64 := fun e => by
        rw [e, optScA, if_pos rfl, hysc, hu, optScA, if_neg hch] at hu3
        cases hu3
      obtain ⟨s4, σ4, hu4, hUs, ⟨y4, hy4, hy4sc⟩, hcur4, hImp⟩ :=
        J3'.sspUnbindA sact3 hns3 hCs h1 B2.1 ht hidles htc3 hold3 hcb3 hcr3
      have hdecOk : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
          ok (.Ok (), s4, ad) := by
        rw [hdecBase, if_neg hch]
        refine Eq.trans (tcbSetSchedParams_effectsA (sc := 0#u64) true hInst hMcp hsp3) ?_
        simp only [eq_self_iff_true, if_true, ↓reduceIte, ite_true, hsc3, bind_ok, if_neg hold3, hu4]
      obtain ⟨-, Ac'', sysl, symL, bxi, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
        (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
        (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
          DecArmS1aC, capFam])
        (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdecOk σ4 m
      obtain ⟨Q4, R4, J4, B4⟩ := hImp Ac'' bxi sysl symL userOK j7
      refine ⟨.Ok (), s4, ad, hdecOk, x', stUpdA σ σ.curThread x' .restart, σ4, hx', rfl, hset', Gi, Q4, R4, hw',
        Ac'', Bf', stack', J4, Or.inl ⟨rfl, fun κs' => ?_, B4, hcur4.trans hcur3⟩⟩
      rw [show scUpdC (L.mem s (scA t)) 0#u64 = some none by unfold scUpdC; rw [if_neg hch]; simp]
      exact sspEp_invokeA κs κsrc _ _ _ hInstSpec hyd hSet3 (sc := some none) (sspScStep_unbindA hy4 hy4sc hUs)
    · obtain ⟨hvC, hvni, z, k, hz, hzc, hzrel⟩ := hfull hv0
      obtain ⟨ho, hzn⟩ := hzc.resolve_left hch
      have hname : scNameA m v = specPtr v := by
        unfold scNameA at hvni ⊢
        by_cases c : specPtr v = m.idleScOf m.curCore
        · rw [if_pos c] at hvni; exact absurd rfl hvni.1
        · rw [if_neg c]
      have ht0 : L.mem s3 (scA t) = 0#u64 := by
        by_contra hne
        rw [hysc, hu, ho, optScA, if_pos rfl, optScA, if_neg hne] at hu3
        cases hu3
      have hzne : scNameA m v ≠ σ.curThread := fun e => by rw [e, hx'] at hz; cases hz
      have hcond : scNameA m v = σ.curSc ∨ ∀ p x, (stUpdA σ σ.curThread x' .restart).kheap p = some (.tcb x) →
          x.tcbSchedContext ≠ some (scNameA m v) := by
        right
        intro p x hp hxs
        by_cases hpc : p = σ.curThread
        · subst hpc
          rw [hk1] at hp
          obtain rfl := KernelObject.tcb.inj (Option.some.inj hp)
          obtain ⟨y', n, hy', hyt⟩ := J.sr.inv.back _ x' _ hx' hxs
          rw [hz] at hy'
          obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy')
          rw [hzn] at hyt; cases hyt
        · rw [hkeepST p hpc] at hp
          obtain ⟨y', n, hy', hyt⟩ := J.sr.inv.back _ x _ hp hxs
          rw [hz] at hy'
          obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy')
          rw [hzn] at hyt; cases hyt
      have hzk := (lk3 (scNameA m v)).sc hcond z k (by rw [hkeepST _ hzne]; exact hz)
      have hs0 : L.mem s3 (scTcbA v) = 0#u64 := by
        obtain ⟨z3, k3, hz3, hzr3⟩ := J3'.sr.scr.sc v hvC
        rw [hzk] at hz3
        obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz3)
        by_contra hne
        rw [hzr3.tcb, ← scTcbA_eqSc, optRefS_ne hne] at hzn
        cases hzn
      have hb3 : ∀ x y' k', σ3.kheap (specPtr t) = some (.tcb x) → σ3.kheap (scNameA m v) = some (.schedContext y' k') →
          ipcQueuedThreadState x.tcbState = true → scReleased σ3.curTime y' = true := by
        intro x y' k' hx hy' hq
        rw [hzk] at hy'
        obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy')
        rw [hy] at hx
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
        have hq' : ipcQueuedThreadState u.tcbState = true := by
          rcases hyst with e | e
          · rw [← e]; exact hq
          · rw [e] at hq; cases hq
        rw [(lk3 σ.curSc).time]
        exact hzrel u hku hq'
      obtain ⟨s4, σ4, hb4, hBs, hcur4, hImp⟩ :=
        J3'.sspBindA sact3 hns3 hCs h1 (hmb ad) B2.1 ht hvC hvni hidles htc3 ht0 hs0 hcb3 hcr3 hb3
      have hdecOk : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
          ok (.Ok (), s4, ad) := by
        rw [hdecBase, if_neg hch]
        refine Eq.trans (tcbSetSchedParams_effectsA true hInst hMcp hsp3) ?_
        simp only [eq_self_iff_true, if_true, ↓reduceIte, ite_true, if_neg hv0, hb4, bind_ok, uncurry_apply_pair]
        try rfl
      obtain ⟨-, Ac'', sysl, symL, bxi, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
        (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
        (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
          DecArmS1aC, capFam])
        (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdecOk σ4 m
      obtain ⟨Q4, R4, J4, B4⟩ := hImp Ac'' bxi sysl symL userOK j7
      refine ⟨.Ok (), s4, ad, hdecOk, x', stUpdA σ σ.curThread x' .restart, σ4, hx', rfl, hset', Gi, Q4, R4, hw',
        Ac'', Bf', stack', J4, Or.inl ⟨rfl, fun κs' => ?_, B4, hcur4.trans hcur3⟩⟩
      rw [show scUpdC (L.mem s (scA t)) v = some (some (specPtr v)) by unfold scUpdC; rw [if_neg hch, if_neg hv0]]
      refine sspEp_invokeA κs κsrc _ _ _ hInstSpec hyd hSet3 (sc := some (some (specPtr v))) ?_
      show fl4TcbBindSc (specPtr v) (specPtr t) σ3 = _
      rw [fl4TcbBindSc_eq_l4v hmin, ← hname]
      exact hBs
end

end

end Fl4ProofsA64.P3
