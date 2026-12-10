/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the bound-Signal witness, part 2: the gate**. `xwnb_witness`: the premises of
`xnsc_sendSignal_bound_rr` hold, the cancel and the rest run on both sides and end with a switch to the thread pending, and the
exits are `PasRefined`, related and different. The notification holds no context, so this arm shows no donation (`xwns_wake`
does). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitNtfnScBoundX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

theorem xwnb_psw (q : Priority) (b : Badge) :
    possibleSwitchTo (Z := DetExt) xwnb_d (xwnb_R q b) = ({((), xwnb_E q b)}, False) := by
  obtain ⟨-, act, rq, cd, -⟩ := xwnb_frame q
  have ir : inReleaseQueue xwnb_d (xwnb_R q b) = false := by
    have r : (xwnb_R q b).releaseQueue = [] := rq
    simp [inReleaseQueue, r]
  unfold possibleSwitchTo
  rw [nd_bind_one (xsc_getTcbObjRef (xwnb_kR q b) _), show (xwnb_z b).tcbSchedContext = some xwnb_sc from rfl,
    nd_gets_bind, ir]
  unfold NonDet.when
  rw [if_pos ⟨Option.some_ne_none _, Bool.false_ne_true⟩, nd_gets_bind, nd_bind_one (threadGet_eq _ (xwnb_kR q b)),
    nd_gets_bind, if_neg (fun k => k ((show (xwnb_z b).tcbDomain = xwp_loD from rfl).trans cd.symm)),
    if_neg (fun k => k act)]
  simp [setSchedulerAction, NonDet.modify, NonDet.bind, NonDet.get, NonDet.put, xwnb_E]

theorem xwnb_donate (q : Priority) (b : Badge) :
    maybeDonateSc (Z := DetExt) xwnb_d xwnb_n (xwnb_R q b) = ({((), xwnb_R q b)}, False) := by
  unfold maybeDonateSc
  rw [nd_bind_one (xsc_getTcbObjRef (xwnb_kR q b) _)]
  unfold NonDet.when
  rw [if_neg (show ¬ (xwnb_z b).tcbSchedContext = none from Option.some_ne_none _)]
  rfl

theorem xwnb_pre (q : Priority) (b : Badge) : XnscBound wAagSX ExL.lo xwnb_n xwnb_d b (xwnb_S q) := by
  refine { ntfn := ⟨xwnb_nt, rfl, rfl, rfl⟩, blocked := ⟨xwnb_x, rfl, rfl⟩,
           cancel := Or.inr (Or.inl ⟨xwnb_e, xwnb_x, _, rfl, Or.inr ⟨_, rfl⟩, rfl, List.mem_singleton_self _⟩),
           after := fun c hc => ?_ }
  rw [xwnb_cancelRun] at hc
  rw [show c = ((), xwnb_C q) from Set.mem_singleton_iff.mp hc]
  refine ⟨⟨_, xwnb_kC q⟩, (by rw [(xwnb_frame q).1]; decide), fun x hx => ?_⟩
  have ex : xwnb_x1 = x := KernelObject.tcb.inj (Option.some.inj ((xwnb_kC q).symm.trans hx))
  rw [← ex]
  show XnscWakeOk wAagSX ExL.lo xwnb_d xwnb_n (xwnb_R q b)
  have kn : (xwnb_R q b).kheap xwnb_n = some (.notification xwnb_nt) := by
    rw [xwnb_other q b (show xwnb_n ≠ xwnb_d by decide) (show xwnb_n ≠ xwnb_e by decide)]
    rfl
  have rs : ∀ sc, (xwnb_z b).tcbSchedContext = some sc → wAagSX.canRead sc := fun sc h => by
    rw [← Option.some.inj (show some xwnb_sc = some sc from h)]
    exact xwp_read (by decide)
  have act : (xwnb_R q b).schedulerAction = .resumeCurThread := (xwnb_frame q).2.1
  refine ⟨{ thread := ⟨_, xwnb_kR q b⟩, ntfn := ⟨_, kn⟩, give := fun x' _ _ k _ hn _ => ?_ }, fun a ha => ?_⟩
  · have e : xwnb_z b = x' := KernelObject.tcb.inj (Option.some.inj ((xwnb_kR q b).symm.trans k))
    rw [← e] at hn
    exact absurd hn (Option.some_ne_none _)
  rw [xwnb_donate] at ha
  rw [show a = ((), xwnb_R q b) from Set.mem_singleton_iff.mp ha]
  refine ⟨⟨⟨_, xwnb_kR q b, rs⟩, fun p h => (by rw [act] at h; cases h),
    fun p _ _ h _ _ => (by rw [act] at h; cases h)⟩, fun bb hb => ?_⟩
  rw [xwnb_sched] at hb
  unfold NonDet.when at hb
  rw [if_pos rfl, xwnb_psw] at hb
  rw [show bb = ((), xwnb_E q b) from Set.mem_singleton_iff.mp hb]
  exact ⟨_, xwnb_kR q b, rs⟩

theorem xwnb_run (q : Priority) (b : Badge) : ((), xwnb_E q b) ∈ (sendSignal (Z := DetExt) xwnb_n b (xwnb_S q)).1 := by
  have nop : ifSporadicCurScTestRefillUnblockCheck (Z := DetExt) (some xwnb_sc) (xwnb_E q b) = ({((), xwnb_E q b)}, False) := by
    have ks : (xwnb_E q b).kheap xwnb_sc = some (.schedContext xwnb_c 0) := by
      show (xwnb_R q b).kheap xwnb_sc = _
      rw [xwnb_other q b (show xwnb_sc ≠ xwnb_d by decide) (show xwnb_sc ≠ xwnb_e by decide)]
      rfl
    show ifCondRefillUnblockCheck (Z := DetExt) (some xwnb_sc) (some false) (some false) _ = _
    unfold ifCondRefillUnblockCheck
    simp only [NonDet.maybeM]
    rw [nd_bind_one (xsc_getScG ks), nd_gets_bind, nd_pure_bind']
    unfold NonDet.when
    rw [if_neg (fun k => Bool.false_ne_true k.1)]
    rfl
  have tail : xnscWakeTail xwnb_d xwnb_n (xwnb_R q b) = ({((), xwnb_E q b)}, False) := by
    unfold xnscWakeTail
    rw [nd_bind_one (xwnb_donate q b), nd_gets_bind, xwnb_sched]
    unfold NonDet.when
    rw [if_pos rfl, nd_bind_one (xwnb_psw q b),
      nd_bind_one (xsc_getTcbObjRef (x := xwnb_z b) (σ := xwnb_E q b) (t := xwnb_d) (xwnb_kR q b) _)]
    exact nop
  have sts : setThreadState (Z := DetExt) xwnb_d .running (xwnb_C q) =
      ({((), updK (xwnb_C q) xwnb_d (.tcb { xwnb_x1 with tcbState := .running }))}, False) := by
    rw [setThreadState_eq _ (xwnb_kC q)]
    unfold stsAct
    rw [if_neg (fun k => (show xwnb_d ≠ (xwnb_C q).curThread by rw [(xwnb_frame q).1]; decide) k.1)]
  have reg : asUser (Z := DetExt) xwnb_d (setRegister badge_register b)
      (updK (xwnb_C q) xwnb_d (.tcb { xwnb_x1 with tcbState := .running })) = ({((), xwnb_R q b)}, False) := by
    rw [asUser_setRegister_eq _ _ (x := { xwnb_x1 with tcbState := .running }) (by rw [updK_kheap, Function.update_self])]
    unfold xwnb_R xnscRun xnkTcb updK
    simp only [Function.update_idem]
  have e : sendSignal (Z := DetExt) xwnb_n b (xwnb_S q) = ({((), xwnb_E q b)}, False) := by
    have kn : (xwnb_S q).kheap xwnb_n = some (.notification xwnb_nt) := rfl
    have kd : (xwnb_S q).kheap xwnb_d = some (.tcb xwnb_x) := rfl
    unfold sendSignal
    show (getNotification xwnb_n >>= _) _ = _
    rw [nd_bind_one (getNotification_eq kn)]
    show (getThreadState xwnb_d >>= _) _ = _
    rw [nd_bind_one (getThreadState_eq kd), if_pos (show receiveBlocked xwnb_x.tcbState = true from rfl),
      nd_bind_one (xwnb_cancelRun q), nd_bind_one sts, nd_bind_one reg]
    exact tail
  rw [e]
  rfl

/-- **The bound-Signal gate.** -/
theorem xwnb_witness (b : Badge) : PolicyWfNI wAagSX ∧ xwe_Joint (xwnb_S 0) (xwnb_S 1) ∧ ∃ u v : State DetExt,
    ((), u) ∈ (sendSignal (Z := DetExt) xwnb_n b (xwnb_S 0)).1 ∧ ((), v) ∈ (sendSignal (Z := DetExt) xwnb_n b (xwnb_S 1)).1 ∧
    PasRefined wAagSX u ∧ PasRefined wAagSX v ∧ u ≠ v ∧ ReadsEquivX wAagSX u v ∧ AffectsEquivX wAagSX ExL.lo u v := by
  have ne : (0 : Priority) ≠ 1 := by decide
  let g : Option KernelObject → Priority := fun o => match o with | some (.tcb t) => t.tcbPriority | _ => 0
  have j : xwe_Joint (xwnb_S 0) (xwnb_S 1) :=
    xwe_joint (fun p hp => xwe_lookup 0 1 xwnb_extra p hp) (xwnb_pas 0) (xwnb_pas 1)
      (fun e => ne (congrArg (fun s : State DetExt => g (s.kheap xwp_t2)) e))
  obtain ⟨-, -, hI, hA, -⟩ := id j
  have h := xnsc_sendSignal_bound_rr wAagSX ExL.lo xwnb_n xwnb_d b (xwp_read (by decide)) (xwp_read (by decide))
    _ _ hI hA (xwnb_pre 0 b) (xwnb_pre 1 b) _ (xwnb_run 0 b) _ (xwnb_run 1 b)
  have diff : xwnb_E 0 b ≠ xwnb_E 1 b := fun e => by
    have k : ∀ q, (xwnb_E q b).kheap xwp_t2 = (xwnb_S q).kheap xwp_t2 := fun q =>
      xwnb_other q b (show xwp_t2 ≠ xwnb_d by decide) (show xwp_t2 ≠ xwnb_e by decide)
    have h2 := congrArg (fun s : State DetExt => g (s.kheap xwp_t2)) e
    change g ((xwnb_E 0 b).kheap xwp_t2) = g ((xwnb_E 1 b).kheap xwp_t2) at h2
    rw [k, k] at h2
    exact ne h2
  exact ⟨xwp_wfNI, j, _, _, xwnb_run 0 b, xwnb_run 1 b, PasRefined.of_same (xwnb_pasR 0 b) rfl rfl rfl rfl,
    PasRefined.of_same (xwnb_pasR 1 b) rfl rfl rfl rfl, diff, h.2⟩

end

end Fl4Proofs.P4
