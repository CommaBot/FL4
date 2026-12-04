/-
P3 (aarch64, A64-P3 Lift 3b labels): **TCB SetIPCBuffer with address 0 on another thread, at the record**.

* **`TcbDelOutA`**: the outcome shape of the TCB labels that first delete a TCB slot (DelBodyA frozen clauses): the
  caller's restart, then `Ok` with the spec's invocation, `JStage3A` and `BodyEndA`, or `Preempted` with the spec's
  error, `JStage3A` and `BodyPreA`.
* **`ipcBufNone_ofNullA`**: an emptied buffer slot leaves no usable IPC buffer in the spec TCB.
* **`setIpcBuf_invokeA`**: the spec's `fl4InvokeTcb (.threadControlCaps ..)` with only the buffer part, from its
  `fl4CapDelete` outcome.
* **`JSyscallA.setIpcBufZeroA`**: `decode_invocation` on a Thread cap with the SetIPCBuffer label and buffer address 0
  at a syscall entry: `restartDelA`, the delete of slot 2, `set_ipc_buffer 0` (`setIpcBuf_stepA`), no insert, no
  `reschedule_required` (the target is not the current thread).

Named premises: those of `JSyscallA.restartDelA` (`DelPlatA`, `hCl`, `hCs`, `hCnt`, [W] `hFrSc` / `hFrThr`), [P]
`ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`; [S] `h1` (`numNodes = 1`, the remote stall). The decode reads
extra slot 0 and the address 0 (`he`, `harg`); the `Err` returns before the delete are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbDelStepA
import Fl4ProofsA64.P3.Stage3TcbBufStepA
import Fl4ProofsA64.P3.Stage3TcbTlsA
import Fl4ProofsA64.P3.Stage3LiftMachA
import Fl4ProofsA64.P3.TcbInvokeBufferA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

variable (st) in
/-- **The outcome of a TCB label that deletes a TCB slot** (module docstring), for the invocation `Inv κs`
(`κs` the invoked slot). -/
def TcbDelOutA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64)
    (n : Nat) (m : Fl4SpecA64.McState) (ar : machine.Arch A) (ipa : U64) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (Inv : CslotPtr → TcbInvocation) (r : core.result.Result Unit error.Exc) (s3 : S) (a3 : A) : Prop :=
  ∃ xc σ1 σ3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
    setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    ∃ (G' : MdbGhostA) (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
      (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
      JStage3A st AR { Z with G := G', Q := Q, R := R, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
        (J5A st) (J7A st (J7R2A st ar ipa)) s3 a3 σ3 m ∧
      ((r = .Ok () ∧ (∀ κs, (.ok [], σ3) ∈ ((fl4InvokeTcb (Inv κs)).run σ1).1) ∧ Sched.BodyEndA σ σ3 m) ∨
        (r = .Err .Preempted ∧ (∀ κs, (.error (), σ3) ∈ ((fl4InvokeTcb (Inv κs)).run σ1).1) ∧
          BodyPreA σ3 m ∧ σ3.curThread = σ.curThread))

/-- **An emptied buffer slot leaves no usable IPC buffer** (module docstring). -/
theorem ipcBufNone_ofNullA {th : TypedHeapA} {s : S} {σ : Fl4SpecA64.State Unit} (hR : StateRelA th (L.mem s) σ)
    {t : U64} (ht : th t = some .tcb) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hnull : capA st s (sbWordA t) = .Null) : ∀ b, ipcBufOfA b x = none := by
  intro b
  obtain ⟨x', hk', hs⟩ := hR.tcb t ht
  rw [hk] at hk'; cases hk'
  obtain ⟨ac, hac, hca⟩ := hs 2 (by decide)
  rw [tcbCnodeMap_twoA] at hac
  cases hac
  obtain ⟨-, hab⟩ := hca
  rw [capAtA_eq, bufSlot_eqA, hnull] at hab
  have e : x.tcbIpcframe = .nullCap := hab.symm
  unfold ipcBufOfA
  rw [e]

/-- **The spec's buffer-only `invoke_tcb`**, from the outcome of its `cap_delete`. -/
theorem setIpcBuf_invokeA {σ1 σd : Fl4SpecA64.State Unit} {t : U64} {y : Tcb} (κs : CslotPtr)
    (hdel : (.ok (), σd) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex 2)).run σ1).1)
    (hy : σd.kheap (specPtr t) = some (.tcb y)) (hne : σd.curThread ≠ specPtr t) :
    (.ok [], bufStateA σd (specPtr t) y) ∈
      ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none none none none
        (some (Fl4SpecA64.dataToVref (0#u64).bv, none)))).run σ1).1 := by
  have hset : threadSet (Z := Unit) (fun x : Tcb => { x with tcbIpcBuffer := Fl4SpecA64.dataToVref (0#u64).bv })
      (specPtr t) σd = ({((), bufStateA σd (specPtr t) y)}, False) := threadSet_eqSc _ hy
  have hrk : ∀ σ : Fl4SpecA64.State Unit, (.ok (), σ) ∈ ((NonDetE.returnOk (ε := Unit) ()).run σ).1 := fun σ => by
    rw [run_returnOkD]; simp
  have hs1 : ((), bufStateA σd (specPtr t) y) ∈ ((threadSet (Z := Unit)
      (fun x : Tcb => { x with tcbIpcBuffer := Fl4SpecA64.dataToVref (0#u64).bv }) (specPtr t)) σd).1 := by
    rw [hset]; simp
  have hs2 : ((), bufStateA σd (specPtr t) y) ∈ ((Fl4Spec.NonDet.pure () : Fl4Spec.NonDet (State Unit) Unit) (bufStateA σd (specPtr t) y)).1 := by
    have h : (Fl4Spec.NonDet.pure () : Fl4Spec.NonDet (State Unit) Unit) (bufStateA σd (specPtr t) y) =
        ({((), bufStateA σd (specPtr t) y)}, False) := rfl
    rw [h]; exact Set.mem_singleton _
  simp only [fl4InvokeTcb, fl4InstallTcbCap, fl4InstallTcbFrameCap]
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := bufStateA σd (specPtr t) y) ?_ (by rw [run_returnOkD]; simp)
  refine mem_bindE_okD (a := ()) (s' := σd) hdel ?_
  refine mem_bindE_okD (a := ()) (s' := bufStateA σd (specPtr t) y) (mem_liftED hs1) ?_
  refine mem_bindE_okD (a := ()) (s' := bufStateA σd (specPtr t) y) (mem_liftED hs2) ?_
  refine mem_bindE_okD (a := σd.curThread) (s' := bufStateA σd (specPtr t) y) (mem_liftED ?_) ?_
  · simp [Fl4Spec.NonDet.gets, bufStateA, updKSc]
  · refine mem_liftED ?_
    simp [Fl4Spec.NonDet.when, if_neg (Ne.symm hne)]
    all_goals first | exact Set.mem_singleton _ | exact rfl | simp [Fl4Spec.NonDet.pure]


/-- **The spec's buffer-only `invoke_tcb` when its `cap_delete` fails** (`Preempted`). -/
theorem setIpcBuf_invokeErrA {σ1 σd : Fl4SpecA64.State Unit} {t : U64} (κs : CslotPtr)
    (hdel : (.error (), σd) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex 2)).run σ1).1) :
    (.error (), σd) ∈
      ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none none none none
        (some (Fl4SpecA64.dataToVref (0#u64).bv, none)))).run σ1).1 := by
  have hrk : ∀ σ : Fl4SpecA64.State Unit, (.ok (), σ) ∈ ((NonDetE.returnOk (ε := Unit) ()).run σ).1 := fun σ => by
    rw [run_returnOkD]; simp
  simp only [fl4InvokeTcb, fl4InstallTcbCap, fl4InstallTcbFrameCap]
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  refine mem_bindE_okD (a := ()) (s' := σ1) (hrk σ1) ?_
  exact mem_bindE_errD (mem_bindE_errD hdel)

section
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- **TCB SetIPCBuffer with address 0 on another thread at a syscall entry** (module docstring). -/
theorem JSyscallA.setIpcBufZeroA [PlainStore st]
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hCnt : CounterStepA σ)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hFrSc : FinBodySpecA Fl4SpecA64.fl4FinaliseCap .schedContext σ.curThread m (DelPrA m n))
    (hFrThr : FinBodySpecA Fl4SpecA64.fl4FinaliseCap .thread σ.curThread m (DelPrA m n))
    {slot lbl len buf t src : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetIPCBuffer)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok src))
    (harg : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok 0#u64) (hne : t ≠ L.curW s) :
    ∃ r s3 a3, syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (r, s3, a3) ∧
    TcbDelOutA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n m ar hPl.ipa s a σ
      (fun κs => .threadControlCaps (specPtr t) κs none none none none
        (some (Fl4SpecA64.dataToVref (0#u64).bv, none))) r s3 a3 := by
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hthT : Z.th t = some .tcb := (J.j.1.thT t).2 ht
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set sl : Fl4SpecA64.CslotPtr := (specPtr t, tcbCnodeIndex 2) with hsl
  have hAd : AbsSlotA Z.th sl := ⟨t, rfl, Or.inr ⟨hthT, 2, by decide, rfl⟩⟩
  have sbw : cslotAddrA sl = sbWordA t := by
    unfold cslotAddrA
    show slotAddrA (specPtr t) (Fl4SpecA64.ofBl (tcbCnodeIndex 2)) = _
    rw [ofBl_tcbIdx 2 (by decide), bufSlot_eqA]
  have hdest : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (cslotAddrA sl) := by
    rw [sbw]; simp [obj.Tcb.slot, lift, sbWordA]
  have hslotIdx : slotIdx t layout.tcb.SLOT_BUFFER = cslotAddrA sl :=
    ok_inj_ff ((tcb_slot_val t _).symm.trans hdest)
  obtain ⟨xr, heq, hset, D1, hdelWP⟩ := J.restartDelA s a σ m hPl hCnt hslot hcov hext P hCl hCs hFrSc hFrThr sl hAd
  obtain ⟨x', hx', -, hset', -⟩ := J.restartMachA hslot hcov hext
  have e1 : stUpdA σ σ.curThread xr .restart = stUpdA σ σ.curThread x' .restart := by
    have := Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hset.symm.trans hset'))
    exact (Prod.mk.inj this).2
  have hr : tcb.restart_caller st s = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, heq]
  obtain ⟨⟨r, sd, ad⟩, hdel0, σd, Gd, Dd, hres, hW⟩ := spec_existsA hdelWP
  have sysd := J.sysDelSlotA hA hPl hslot hcov hext hcap layout.tcb.SLOT_BUFFER (by simp [layout.tcb.SLOT_BUFFER])
    hstall hr (r := r) (sd := sd) (ad := ad) (by rw [hslotIdx]; exact hdel0)
  have hcur0 : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have hdecFin := fun (rr : core.result.Result Unit error.Exc) (s3 : S) (a3 : A)
      (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (σ3 : Fl4SpecA64.State Unit) =>
    J.decodeFinA hA hM hPl hfm hslot hcov (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
      (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmDelQ])
      (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hd σ3 m
  have hdecBase : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      tcb.install_buffer st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot 0#u64 (capA st s src, 0#u64) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbSetIPCBuffer_selectedA (sel := (capA st s src, 0#u64)) hstall he harg
        (tcbDeriveBuffer_zeroA (capA_eq s src)) hr]
  rcases hres with ⟨hr1, hnull, hspec⟩ | ⟨hr1, hspec⟩
  · subst hr1
    obtain ⟨⟨⟨-, X, sv⟩, -⟩, Binv, Own⟩ := hW
    obtain ⟨Q, R, hw, Ac', Bf', stack', Jd⟩ := X.toStage3A sysd.1 sysd.2 sv
    have ht' : t ∈ ({ Z with G := Gd, Q := Q, R := R, hw := hw } : XSetsA).T := ht
    obtain ⟨yd, hyd, -⟩ := Jd.mcp t ht'
    have hnb := ipcBufNone_ofNullA Dd.rel hthT hyd (by rw [← sbw]; exact hnull)
    obtain ⟨blk', K⟩ := Jd.setIpcBuf_stepA (t := t) ht' hyd hnb
    have hcurd : L.curW sd = L.curW s :=
      specPtr_inj ((Jd.j.1.sch.curThread).symm.trans (Binv.2.1.trans hcur0))
    have hcurw : L.curW (L.wr sd (wa t 3512#u64) 0#u64) = L.curW sd := by
      have hq := Jd.sys.ent.bxi.1.choose_spec.choose_spec
      have hn : NodePlaced st H.tcbs sd (L.cpu sd) := hq.nodes _ hq.cur
      have hta : TcbAddr t := Jd.sr.core.tcbs t ht'
      have c0 : layout.node.CUR_THREAD.val < 4288 := by simp
      have al : Aligned (wa t 3512#u64) := field_aligned hta (K := 3512#u64) (by simp) (by simp)
      have hw' : WritesIn st sd (L.wr sd (wa t 3512#u64) 0#u64) (· = wa t 3512#u64) := writesIn_wr al
      have ecpu : L.cpu (L.wr sd (wa t 3512#u64) 0#u64) = L.cpu sd := L.cpu_wr _ _ _
      unfold LawfulStore.curW
      rw [ecpu, nodeAt_of_ksb hw'.1]
      refine hw'.mem_eq (nodeAt_aligned hn c0 (by simp)) fun e => ?_
      exact node_ne_field hn c0 htT hta (K := 3512#u64) (by simp) e
    have hBuf : obj.Tcb.set_ipc_buffer st t sd 0#u64 = ok (L.wr sd (wa t 3512#u64) 0#u64) :=
      eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.set_ipc_buffer.wr sd t 0#u64)
    have hneW : ¬ t = L.curW (L.wr sd (wa t 3512#u64) 0#u64) := by rw [hcurw, hcurd]; exact hne
    have hdecOk : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), L.wr sd (wa t 3512#u64) 0#u64, ad) := by
      rw [hdecBase, tcbInstallBuffer_clearA hdest hdel0 hBuf, if_neg hneW]; simp only [bind_ok]
    obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := hdecFin _ _ _ hdecOk (bufStateA σd (specPtr t) yd)
    have J2 := K sysl symL userOK j7
    have dsk : DSkA σd (bufStateA σd (specPtr t) yd) :=
      DSkA.upd (p := specPtr t) (o := .tcb yd) (o' := .tcb { yd with tcbIpcBuffer := 0 }) hyd
        (fun y k h => by cases h) (fun y k h => by cases h) (fun x'' h => ⟨yd, rfl, by rw [← KernelObject.tcb.inj h]⟩)
    have kstep : DelStepA σd (bufStateA σd (specPtr t) yd) := DelStepA.ofWk Jd.sinv.curSc dsk.toDWkA (Or.inl dsk)
    have B2 := BodyOKA.stepA Binv kstep
    have hne2 : σd.curThread ≠ specPtr t := fun e => hne (specPtr_inj (e.symm.trans (Binv.2.1.trans hcur0)))
    refine ⟨.Ok (), _, ad, hdecOk, x', stUpdA σ σ.curThread x' .restart, _, hx', rfl, hset', Gd, Q, R, hw, Ac', Bf',
      stack', J2, Or.inl ⟨rfl, fun κs => ?_, B2.1, B2.2.1⟩⟩
    rw [e1] at hspec
    exact setIpcBuf_invokeA κs hspec hyd hne2
  · subst hr1
    obtain ⟨⟨⟨-, X, sv⟩, -⟩, hpre⟩ := hW
    obtain ⟨Q, R, hw, Ac', Bf', stack', Jd⟩ := X.toStage3A sysd.1 sysd.2 sv
    have hdecP : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Err .Preempted, sd, ad) := by
      rw [hdecBase]
      simp only [tcb.install_buffer, hdest, hdel0, bind_ok, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
    refine ⟨.Err .Preempted, sd, ad, hdecP, x', stUpdA σ σ.curThread x' .restart, σd, hx', rfl, hset', Gd, Q, R, hw,
      Ac', Bf', stack', Jd, Or.inr ⟨rfl, fun κs => ?_, hpre.1, hpre.2⟩⟩
    rw [e1] at hspec
    exact setIpcBuf_invokeErrA κs hspec

end

end

end

end Fl4ProofsA64.P3
