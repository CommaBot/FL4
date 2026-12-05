/-
P3 (aarch64, A64-P3 Stage 3, line e2): **`maybe_return_sc` at the record** (E2 item 1).

`receive_ipc` of a blocking receiver whose bound notification holds the receiver's SC (`BndUnbA`) first runs
`notification.maybe_return_sched_context` (after the plain `take_reply`). The frozen contract of that step:

* FL4: `t.sc := 0`, `sc.tcb := 0`, and `reschedule_required` (`schedulerAction := chooseNewThread`; a pending
  `switchThread u` is enqueued first). Nothing else is written: no notification field, no ready / release queue.
* Spec: `maybeReturnSc n t σ = unbWaitA (preschedA σ) t sc xs ns xt` (`maybeReturnSc_unbSwA`).
* Post: the receiver is passive, `BndOKA .. true` holds again (not-equal clause and word clause), the endpoint, the reply
  objects and every other TCB / SC field are unchanged.

* **`RecvPreA.maybeReturnScA`**: from `RecvPreA` at `(s, σ)` and `BndUnbA`, the FL4 step `maybe_return_sched_context`
  reaches `s1`, the spec reaches `UW`, and `RecvPreA` holds at `(s1, UW)` (fresh queue ghosts `Q`, same `stack`), with the
  frame bundle `MFrA` and the written words (`IpcFpA`) for the selector transport.

[S] `BndUnbA`; `hslot` is any `OS` slot (it feeds `decPreA`'s `CanBlock`). [P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`,
`hmax`, `htu`. No new named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvBlockUnbA
import Fl4ProofsA64.P3.Stage3RecvPollA
import Fl4ProofsA64.P3.Stage3RecvPushA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
/-- **`maybe_return_sched_context` of a `BndUnbA` receiver, at the record** (module docstring). -/
theorem RecvPreA.maybeReturnScA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot : U64} (hslot : slot ∈ OS)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndUnbA N σ y) :
    ∃ (nn : U64) (xt : Tcb) (sc : ObjRef) (xs : SchedContext) (ns : Nat) (s1 : S) (Q : U64 → U64 → List U64),
      nn ∈ N ∧ L.mem s (tBoundA (L.curW s)) = nn ∧ σ.kheap σ.curThread = some (.tcb xt) ∧
      xt.tcbSchedContext = some sc ∧ σ.kheap sc = some (.schedContext xs ns) ∧
      xt.tcbBoundNotification = some (specPtr nn) ∧
      (∃ xn, σ.kheap (specPtr nn) = some (.notification xn) ∧ isActive xn = false) ∧
      notification.maybe_return_sched_context st s nn (L.curW s) = ok s1 ∧
      maybeReturnSc (Z := Unit) (specPtr nn) (specPtr (L.curW s)) σ =
        ({((), unbWaitA (preschedA σ) (specPtr (L.curW s)) sc xs ns { xt with tcbSchedContext := none })}, False) ∧
      MFrA (st := st) Z m s s1 σ (unbWaitA (preschedA σ) (specPtr (L.curW s)) sc xs ns { xt with tcbSchedContext := none }) ∧
      WritesIn st s s1 (IpcFpA st Z E Rp Bf m σ s) ∧ L.curW s1 = L.curW s ∧
      RecvPreA st AR { Z with Q := Q } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s1 a
        (unbWaitA (preschedA σ) (specPtr (L.curW s)) sc xs ns { xt with tcbSchedContext := none }) m := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  obtain ⟨nn, hnn, xn, sc, hbd, hkn, hna, hsn, hst0⟩ := hbn xt hkc
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  have hnvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM := J.nvm
  have hrunS : xt.tcbState = .running ∨ xt.tcbState = .restart := J.state hkt
  have hidle : specPtr t ≠ σ.idleThread := J.notIdle
  have hRun : SndRunA σ (specPtr t) xt := J.sndRun hkt
  have hcm : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  have hte : True := trivial
  obtain ⟨xs0, ns0, hks0⟩ : ∃ xs0 ns0, σ.kheap sc = some (.schedContext xs0 ns0) := by
    obtain ⟨z, j, hz, -⟩ := J.sr.inv.back (specPtr t) xt sc hkt hst0
    exact ⟨z, j, hz⟩
  have hNT : sc ≠ specPtr t := fun e => by rw [e, hkt] at hks0; cases hks0
  have hsi : sc ≠ idleScPtr := fun e => J.sr.inv.ntfnIdle (specPtr nn) xn hkn (by rw [hsn, e])
  have hr' : ActReadyA σ := J.sr.actReady
  have P := preschedA_keepA σ
  have hktp : (preschedA σ).kheap (specPtr t) = some (.tcb xt) := by rw [P.kh]; exact hkt
  have hksp : (preschedA σ).kheap sc = some (.schedContext xs0 ns0) := by rw [P.kh]; exact hks0
  set UW : State Unit := unbWaitA (preschedA σ) (specPtr t) sc xs0 ns0 xt with hUW
  have eU : maybeReturnSc (Z := Unit) (specPtr nn) (specPtr t) σ = ({((), UW)}, False) :=
    maybeReturnSc_unbSwA hkn hkt hsn hst0 hks0 hNT ct.symm hr' (J.pendingSc hkt hst0)
  have hkt1 : UW.kheap (specPtr t) = some (.tcb { xt with tcbSchedContext := none }) := unbWait_atTA hNT
  have hks1 : UW.kheap sc = some (.schedContext { xs0 with scTcb := none } ns0) := unbWait_atSA hNT
  have hRun1 : SndRunA UW (specPtr t) { xt with tcbSchedContext := none } := by
    refine ⟨hRun.1, ⟨fun d pr => P.notin _ hRun.2.1.1 (fun h => J.noSelf (by rw [← ct] at h; exact h)) d pr,
      fun h => hRun.2.1.2 (P.rls ▸ h)⟩, fun u hu => ?_, fun h => hRun.2.2.2 (h.trans P.idle)⟩
    have e : UW.schedulerAction = .chooseNewThread := rfl
    rw [e] at hu; cases hu
  have Qu := (P.qk.trans (unbWait_qkeepA hNT hktp hksp)).toSend
  have hz : nn ≠ 0#u64 ∧ L.mem s (tBoundA t) = nn := bound_wordA (J.ep.at_tcb htZ hkt) hbd
  -- the step at the walk and at the schedulers' relations
  have hmr := maybeReturnIpcA J.sr J.ipcPlace J.iplaced.e J.iplaced.n hcm J.ntfn J.ep hnn htZ hRun.2.1.2
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have h : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x, sg, sc⟩ := J.sys.ent.bxi
    exact ⟨q, b, x, sc, sg⟩
  have hext : ∀ z ∈ (Aeneas.Std.Array.repeat 3#usize 0#u64).val, z ≠ 0#u64 → z ∈ OS := fun z hz hne => by
    exact absurd (by simpa [Aeneas.Std.Array.repeat] using hz) hne
  have D := J.decPreA (extra := Aeneas.Std.Array.repeat 3#usize 0#u64) hslot hext
  have W0 : SW st H Z.Cs OS Z.V ia ie Ac s s := SW.start J.sys.sysl J.symL h
  have hrun0 : L.mem s (stA t) ≠ sched.TS_INACTIVE := by
    rcases J.runW with e | e | e <;> rw [e] <;>
      simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_INACTIVE]
  have walk : notification.maybe_return_sched_context st s nn t ⦃ s1 => RpPost st H Z.Cs OS Z.V ia ie Ac s s1 ⦄ := by
    refine WP.spec_mono (maybe_return_sched_context.dmd 0#u64 nn t h W0.1.sys.ly.h0 W0.1.sym W0.1.sys.vr D.cb.mem
      (LiveQ.tcb D.cb.mem (Or.inl hrun0)) ⟨D.cb.nq, D.cb.nr, D.cb.na⟩ D.cb.ni) ?_
    rintro s1 ⟨d, b⟩
    exact (W0.dmd0 I J.core0 J.ko d b).1.post
  obtain ⟨s1, ew, regs, σU, Q, hU, H1, HN1, HE1, F⟩ := spec_existsA (WP.spec_and walk hmr)
  have eσU : σU = UW := single_outA (hU.symm.trans eU)
  subst eσU
  have wI : WritesIn st s s1 (IpcFpA st Z E Rp Bf m σ s) := F.wr.mono fun b h => Or.inr h
  have wN : WritesIn st s s1 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    wI.mono fun _ h => h.elim (ewrite_stepNA_buf J.sr.core.tcbs) fun h => Or.inl (Or.inl (Or.inl h))
  have wI' : WritesIn st s s1 (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b) := wI.mono fun _ => Or.inl
  set M : ObjRef → Prop := fun o => o = specPtr t with hMdef
  have K : SIKA σ.idleThread M (fun _ => False) true σ UW :=
    (preschedA_sikaA hr').trans (unbWait_sikaA hNT hktp hksp hidle hsi P.noSw)
  have notM : ∀ c < n, ¬ M (m.idleThreadOf c) := by
    intro c hc' h
    obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc'
    rw [h, hkt] at hy
    cases hy
    rcases hrunS with e | e <;> rw [e] at hs <;> cases hs
  have sinv : SInvXA UW m n := by
    refine K.sinvSw J.sinv J.sidle J.body.sw J.noSelf (fun u hu h => J.swCur u hu h) notM
      (fun h => hRun.2.2.2 h.symm) ?_ (fun _ h => h.elim) (fun _ h => h.elim)
      (fun y hy => by rw [show y = specPtr t from hy]; exact hRun.2.1.2) (J.sidle.rdyA J.sinv)
      (K.mfA J.sinv fun q hq x hx => by
        rw [show q = specPtr t from hq, hkt] at hx; cases hx
        exact fun hf => by have h0 := FaultStA.notRun hf; rw [hRun.1] at h0; cases h0)
    intro y hy dm pr
    rw [show y = specPtr t from hy]
    exact hRun.2.1.1 dm pr
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s (Fl4ProofsA64.P1.stA u) ≠ sched.TS_RUNNING_VM := fun u _ hu => by
    rw [specPtr_inj (show specPtr u = specPtr t from hu)]; exact hnvm
  have ssz : SSzA σ UW := fun q y k h => by
    by_cases e : q = sc
    · rw [e] at h ⊢
      rw [hks1] at h; cases h
      exact ⟨xs0, hks0⟩
    · have e2 : q ≠ specPtr t := fun e' => by rw [e', hkt1] at h; cases h
      exact ⟨y, by rw [← show UW.kheap q = σ.kheap q from (unbWait_keepA hNT e2 e).trans (congrFun P.kh q)]; exact h⟩
  have HS : SpecSchedA σ UW := P.spec.trans (unbWait_specSchedA hNT hktp hksp)
  have Qk : QBlkA (specPtr '' E) (specPtr '' N) σ UW := QSendA.toBlk J.ipcSorted Qu
  have sv : SchedValidA UW := unbWait_schedValidA hNT hktp hksp (preschedA_schedValidA J.schedValid)
    (fun d pr => P.notin _ hRun.2.1.1 (fun h => J.noSelf (by rw [← ct] at h; exact h)) d pr)
    (fun h => hRun.2.1.2 (P.rls ▸ h))
  have keepS : ∀ q y k, σ.kheap q = some (.schedContext y k) → ∃ y', UW.kheap q = some (.schedContext y' k) ∧
      y'.scReplies = y.scReplies := fun q y k h => by
    by_cases e : q = sc
    · rw [e] at h ⊢
      rw [hks0] at h; cases h
      exact ⟨{ xs0 with scTcb := none }, hks1, rfl⟩
    · have e2 : q ≠ specPtr t := fun e' => by rw [e', hkt] at h; cases h
      exact ⟨y, by rw [show UW.kheap q = σ.kheap q from (unbWait_keepA hNT e2 e).trans (congrFun P.kh q)]; exact h, rfl⟩
  have reply := J.toJStage3A.reply_ipcGA wI
    (fun c _ y k h => by
      obtain ⟨y', h2, e⟩ := keepS _ y k h
      exact ⟨y', k, h2, e⟩)
    (fun r' _ y h => by
      rcases unbWait_casesA hNT h with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, h0⟩
      · cases c
      · cases c
      · exact ⟨y, by rw [P.kh] at h0; exact h0, rfl⟩)
  have hm : ∀ u ∈ Z.T, L.mem s1 (Notif.tBlockA u) = L.mem s (Notif.tBlockA u) := fun u hu =>
    F.wr.mem_eq (Endp.a_blk (J.iplaced.e.tcb u hu)).1
      (J.tcbWord_offMwrA hu (K := 3336#u64) (by simp) (by simp))
  have blkQ1 : BlkQueuedA Z.T E N (L.mem s1) UW := J.blkQ.keepA hm
    (fun u _ x' hx' => by
      rcases unbWait_casesA hNT hx' with ⟨e, c⟩ | ⟨-, c⟩ | ⟨-, -, h0⟩
      · cases c
        rw [e]
        exact Or.inr ⟨xt, hkt, rfl⟩
      · cases c
      · exact Or.inr ⟨x', by rw [P.kh] at h0; exact h0, rfl⟩)
    (fun p y h => by
      have h1 : p ≠ specPtr t := fun e => by rw [e, hkt] at h; cases h
      have h2 : p ≠ sc := fun e => by rw [e, hks0] at h; cases h
      rw [unbWait_keepA hNT h1 h2, congrFun P.kh p]; exact h)
    (fun p y h => by
      have h1 : p ≠ specPtr t := fun e => by rw [e, hkt] at h; cases h
      have h2 : p ≠ sc := fun e => by rw [e, hks0] at h; cases h
      rw [unbWait_keepA hNT h1 h2, congrFun P.kh p]; exact h)
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.toJStage3A.finRpA hA hPl rfl regs UW
  have J2 := J.toJStage3A.of_ipcStepUSA (Q := Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) wN
    HS ssz Qk (fun _ _ => by
      show UW.machineState.underlyingMemory _ = σ.machineState.underlyingMemory _
      exact congrFun (congrArg (fun z => z.underlyingMemory) P.mach) _) (fun _ _ => rfl) bxi sysl symL userOK j7 H1 HE1 HN1
    reply J.deadExt.reply K.ipcKeep (J.toJStage3A.tw_ipcA wI') sinv (K.sidle J.sidle notM (J.sidle.rdyA J.sinv))
    (J.toJStage3A.runVcpu_ipcA wI' K HE1 hMv) blkQ1 sv
  have hcurUW : UW.curThread = specPtr t := P.cur.trans ct
  have hcw : L.curW s1 = t := by
    have := curW_keptA J.toJStage3A J2 (show UW.curThread = σ.curThread from hcurUW.trans ct.symm)
    exact this
  have act' : UW.schedulerAction = .chooseNewThread := rfl
  have hbody : BodyOKA UW m := by
    refine J.body.step (σ' := UW) (fun u e => by rw [act'] at e; cases e) P.time
      (congrArg (fun z => z.lastMachineTime) P.mach) (show UW.curThread = σ.curThread from hcurUW.trans ct.symm)
      P.csc P.con (fun _ _ _ _ _ h => P.rls ▸ h) (fun y' k' hz => ?_)
      (fun h => absurd h (by rw [act']; intro c; cases c))
    rcases unbWait_casesA hNT hz with ⟨-, c⟩ | ⟨e, c⟩ | ⟨-, -, h00⟩
    · cases c
    · cases c
      exact ⟨xs0, by rw [e]; exact hks0, rfl, rfl, Or.inr rfl⟩
    · exact ⟨y', by rw [P.kh] at h00; exact h00, rfl, rfl, Or.inl rfl⟩
  have hst1 := (HE1.at_tcb htZ hkt1).st
  refine ⟨nn, xt, sc, xs0, ns0, s1, Q, hnn, hz.2, hkc, hst0, hks0, hbd, ⟨xn, hkn, hna⟩, ew, eU, F, wI, hcw, ?_⟩
  refine ⟨J2, hbody, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcw]
    rcases hrunS with e | e
    · left; refine UScalar.eq_of_val_eq ?_; simpa [e, tsCode, sched.TS_RUNNING] using hst1
    · right; refine UScalar.eq_of_val_eq ?_; simpa [e, tsCode, sched.TS_RESTART] using hst1
  · intro d pr
    show UW.curThread ∉ UW.readyQueues d pr
    rw [hcurUW]; exact hRun1.2.1.1 d pr
  · show UW.curThread ∉ UW.releaseQueue
    rw [hcurUW]; exact hRun1.2.1.2
  · intro x sc' hx hs
    change UW.kheap UW.curThread = some (.tcb x) at hx
    rw [hcurUW, hkt1] at hx
    cases hx
    exact absurd hs (by simp)
  · intro h
    change UW.schedulerAction = .switchThread UW.curThread at h
    rw [act'] at h; cases h

end

end

end Fl4ProofsA64.P3
