/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the donating-notification witness, part 2: premises, runs and gates**. On the
worlds of `ConfWitNtfnScX`: a Signal that wakes `xwns_d` (`xwns_wake`) satisfies the premises of `xnsc_sendSignal_wake_rr`,
runs on both sides with the context donated, and exits `PasRefined`, related and different (the delivery of a pending badge is
in `ConfWitNtfnScDelX`). Not exercised: a sporadic context's refill check and a `postpone` in `schedContextResume`.
No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfNtfnScX2
import Fl4Proofs.P4.ConfWitNtfnScX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

theorem xwns_ctxOk : xww_ObjL wAagSX xwns_sc (.schedContext xwns_c 0) ∧
    xww_ObjL wAagSX xwns_sc (.schedContext xwns_c1 0) := by
  constructor <;> simp [xww_ObjL, xwns_c, xwns_c1, scTcbUpdate, defaultSchedContext, xwns_loD, xwns_loS]

/-- The two exits: the donated world with a switch to `xwns_d` pending. -/
def xwns_E (q : Priority) (nt : Notification) (x : Tcb) : State DetExt :=
  { xwns_T q nt x xwns_c1 with schedulerAction := .switchThread xwns_d }

theorem xwns_exit {nt x} (h : XwnsOk nt x xwns_c1) : PasRefined wAagSX (xwns_E 0 nt x) ∧ PasRefined wAagSX (xwns_E 1 nt x) ∧
    xwns_E 0 nt x ≠ xwns_E 1 nt x := by
  refine ⟨PasRefined.of_same (xwns_pas h) rfl rfl rfl rfl, PasRefined.of_same (xwns_pas h) rfl rfl rfl rfl, fun e => ?_⟩
  let g : Option KernelObject → Priority := fun o => match o with | some (.tcb t) => t.tcbPriority | _ => 0
  have ne : (0 : Priority) ≠ 1 := by decide
  exact ne (congrArg (fun s : State DetExt => g (s.kheap xwp_t2)) e)

theorem xwns_joint {nt x c} (h : XwnsOk nt x c) : xwe_Joint (xwns_T 0 nt x c) (xwns_T 1 nt x c) :=
  xwe_joint (fun p hp => xwe_lookup 0 1 (xwns_extra nt x c) p hp) (xwns_pas h) (xwns_pas h) (fun e => by
    let g : Option KernelObject → Priority := fun o => match o with | some (.tcb t) => t.tcbPriority | _ => 0
    have ne : (0 : Priority) ≠ 1 := by decide
    exact ne (congrArg (fun s : State DetExt => g (s.kheap xwp_t2)) e))

theorem xwns_psw (q : Priority) {nt x} (h : XwnsTcb x) (hs : x.tcbSchedContext = some xwns_sc) :
    possibleSwitchTo (Z := DetExt) xwns_d (xwns_T q nt x xwns_c1) = ({((), xwns_E q nt x)}, False) := by
  have ir : inReleaseQueue xwns_d (xwns_T q nt x xwns_c1) = false := rfl
  unfold possibleSwitchTo
  rw [nd_bind_one (xsc_getTcbObjRef (xwns_kd q nt x xwns_c1) _), hs, nd_gets_bind, ir]
  unfold NonDet.when
  rw [if_pos ⟨Option.some_ne_none _, Bool.false_ne_true⟩, nd_gets_bind, nd_bind_one (threadGet_eq _ (xwns_kd q nt x xwns_c1)),
    nd_gets_bind, if_neg (fun k => k (h.dom.trans rfl)), if_neg (fun k => k rfl)]
  simp [setSchedulerAction, NonDet.modify, NonDet.bind, NonDet.get, NonDet.put, xwns_E]

theorem xwns_don {q nt x} (h : XwnsOk nt x xwns_c) (hs : nt.ntfnSc = some xwns_sc)
    (h1 : XwnsOk nt (xwns_given x) xwns_c1) : XnscDon wAagSX ExL.lo xwns_d xwns_n (xwns_T q nt x xwns_c) := by
  refine { thread := ⟨x, xwns_kd _ _ _ _⟩, ntfn := ⟨nt, xwns_kn _ _ _ _⟩, give := fun x' nt' sc k1 k2 _ k3 => ?_ }
  have ex : x = x' := KernelObject.tcb.inj (Option.some.inj ((xwns_kd q nt x xwns_c).symm.trans k1))
  have en : nt = nt' := KernelObject.notification.inj (Option.some.inj ((xwns_kn q nt x xwns_c).symm.trans k2))
  have es : xwns_sc = sc := Option.some.inj (hs.symm.trans (en ▸ k3))
  rw [← es, ← ex]
  refine ⟨xwp_read (by decide), xwns_c, 0, xwns_ks _ _ _ _, fun _ => ?_⟩
  have e : xnscGive (xwns_T q nt x xwns_c) xwns_sc xwns_d xwns_c 0 x = xwns_T q nt (xwns_given x) xwns_c1 := by
    unfold xnscGive
    rw [xwns_updS, xwns_updD]
    rfl
  rw [e]
  refine ⟨?_, xwns_schedRead h1⟩
  unfold RelSorted
  exact List.Pairwise.nil

/-! ### The Signal that wakes -/

def xwns_ntW : Notification := { defaultNotification with ntfnObj := .waitingNtfn [xwns_d], ntfnSc := some xwns_sc }
def xwns_xW : Tcb := { defaultTcb xwp_loD with tcbState := .blockedOnNotification xwns_n }
def xwns_ntI : Notification := xnkDeq xwns_d xwns_ntW
def xwns_xR (b : Badge) : Tcb := xnkTcb xwns_xW b

theorem xwns_ntI_sc : xwns_ntI.ntfnSc = some xwns_sc := rfl

theorem xwns_xW_ok : XwnsOk xwns_ntW xwns_xW xwns_c :=
  ⟨⟨by simp [xww_ObjL, xwns_xW, defaultTcb, tcbStToAuth, xwp_domLo, xwns_loD, xwns_loN], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    fun s h => (Option.some.inj h).symm, xwns_ctxOk.1⟩

theorem xwns_xR_tcb (b : Badge) : XwnsTcb (xwns_given (xwns_xR b)) :=
  ⟨rfl, rfl, by simp [xww_ObjL, xwns_xR, xnkTcb, setReg, xwns_xW, defaultTcb, tcbStToAuth, xwp_domLo, xwns_loD, xwns_loS,
    tcbSchedContextUpdate], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem xwns_xR_ok (b : Badge) : XwnsOk xwns_ntI (xwns_xR b) xwns_c ∧ XwnsOk xwns_ntI (xwns_given (xwns_xR b)) xwns_c1 := by
  refine ⟨⟨⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, fun s h => (Option.some.inj h).symm, xwns_ctxOk.1⟩,
    ⟨(xwns_xR_tcb b).obj, fun s h => (Option.some.inj h).symm, xwns_ctxOk.2⟩⟩
  simp [xww_ObjL, xwns_xR, xnkTcb, setReg, xwns_xW, defaultTcb, tcbStToAuth, xwp_domLo, xwns_loD]

theorem xwns_step (q : Priority) (b : Badge) :
    xnkStep (xwns_T q xwns_ntW xwns_xW xwns_c) xwns_n xwns_d xwns_ntW xwns_xW b = xwns_T q xwns_ntI (xwns_xR b) xwns_c := by
  unfold xnkStep
  rw [xwns_updN, xwns_updD]
  rfl

theorem xwns_wakeOk (q : Priority) (b : Badge) :
    XnscWake wAagSX ExL.lo xwns_n xwns_d [] b (xwns_T q xwns_ntW xwns_xW xwns_c) := by
  refine { ntfn := ⟨_, xwns_kn _ _ _ _, rfl⟩, waiter := ⟨_, xwns_kd _ _ _ _⟩, cur := (by show xwns_d ≠ xwp_t1; decide),
           tail := fun x xd k1 k2 => ?_ }
  have en : xwns_ntW = x := KernelObject.notification.inj (Option.some.inj ((xwns_kn q _ _ _).symm.trans k1))
  have ex : xwns_xW = xd := KernelObject.tcb.inj (Option.some.inj ((xwns_kd q _ _ _).symm.trans k2))
  rw [← en, ← ex, xwns_step]
  refine ⟨xwns_don (xwns_xR_ok b).1 xwns_ntI_sc (xwns_xR_ok b).2, fun a ha => ?_⟩
  rw [xwns_donate (xwns_xR_tcb b) rfl xwns_ntI_sc] at ha
  rw [show a = ((), xwns_T q xwns_ntI (xwns_given (xwns_xR b)) xwns_c1) from Set.mem_singleton_iff.mp ha]
  have rs : ∀ sc, (xwns_given (xwns_xR b)).tcbSchedContext = some sc → wAagSX.canRead sc := fun sc h => by
    rw [← Option.some.inj (show some xwns_sc = some sc from h)]
    exact xwp_read (by decide)
  have act : (xwns_T q xwns_ntI (xwns_given (xwns_xR b)) xwns_c1).schedulerAction = .resumeCurThread := rfl
  refine ⟨⟨⟨_, xwns_kd _ _ _ _, rs⟩, fun p h => (by rw [act] at h; cases h),
    fun p _ _ h _ _ => (by rw [act] at h; cases h)⟩, fun bb hb => ?_⟩
  rw [xwns_sched (xwns_xR_tcb b) rfl] at hb
  unfold NonDet.when at hb
  rw [if_pos rfl, xwns_psw q (xwns_xR_tcb b) rfl] at hb
  rw [show bb = ((), xwns_E q xwns_ntI (xwns_given (xwns_xR b))) from Set.mem_singleton_iff.mp hb]
  exact ⟨_, rfl, rs⟩

theorem xwns_nop (q : Priority) (b : Badge) :
    ifSporadicCurScTestRefillUnblockCheck (Z := DetExt) (some xwns_sc) (xwns_E q xwns_ntI (xwns_given (xwns_xR b))) =
      ({((), xwns_E q xwns_ntI (xwns_given (xwns_xR b)))}, False) := by
  show ifCondRefillUnblockCheck (Z := DetExt) (some xwns_sc) (some false) (some false) _ = _
  unfold ifCondRefillUnblockCheck
  simp only [NonDet.maybeM]
  rw [nd_bind_one (xsc_getScG (x := xwns_c1) (n := 0) rfl), nd_gets_bind, nd_pure_bind']
  unfold NonDet.when
  rw [if_neg (fun k => Bool.false_ne_true k.1)]
  rfl

theorem xwns_wakeRun (q : Priority) (b : Badge) : ((), xwns_E q xwns_ntI (xwns_given (xwns_xR b))) ∈
    (sendSignal (Z := DetExt) xwns_n b (xwns_T q xwns_ntW xwns_xW xwns_c)).1 := by
  have k1 := xwns_kn q xwns_ntW xwns_xW xwns_c
  have k2 := xwns_kd q xwns_ntW xwns_xW xwns_c
  have tail : xnscWakeTail xwns_d xwns_n (xwns_T q xwns_ntI (xwns_xR b) xwns_c) =
      ({((), xwns_E q xwns_ntI (xwns_given (xwns_xR b)))}, False) := by
    unfold xnscWakeTail
    rw [nd_bind_one (xwns_donate (xwns_xR_tcb b) rfl xwns_ntI_sc), nd_gets_bind, xwns_sched (xwns_xR_tcb b) rfl]
    unfold NonDet.when
    rw [if_pos rfl, nd_bind_one (xwns_psw q (xwns_xR_tcb b) rfl),
      nd_bind_one (xsc_getTcbObjRef (x := xwns_given (xwns_xR b)) (σ := xwns_E q xwns_ntI (xwns_given (xwns_xR b)))
        (t := xwns_d) rfl _)]
    exact xwns_nop q b
  have run : setThreadState (Z := DetExt) xwns_d .running (xwns_T q xwns_ntI xwns_xW xwns_c) =
      ({((), xwns_T q xwns_ntI { xwns_xW with tcbState := .running } xwns_c)}, False) := by
    rw [setThreadState_eq _ (xwns_kd q _ _ _)]
    unfold stsAct
    rw [if_neg (fun c => (show xwns_d ≠ xwp_t1 by decide) c.1), xwns_updD]
  have reg : asUser (Z := DetExt) xwns_d (setRegister badge_register b)
      (xwns_T q xwns_ntI { xwns_xW with tcbState := .running } xwns_c) = ({((), xwns_T q xwns_ntI (xwns_xR b) xwns_c)}, False) := by
    rw [asUser_setRegister_eq _ _ (xwns_kd q _ _ _), xwns_updD]
    rfl
  have deq : tcbNtfnDequeue (Z := DetExt) xwns_d xwns_n (xwns_T q xwns_ntW xwns_xW xwns_c) =
      ({((), xwns_T q xwns_ntI xwns_xW xwns_c)}, False) := by
    rw [tcbNtfnDequeue_eq k1 (by show xwns_d ∈ [xwns_d]; exact List.mem_singleton_self _), xwns_updN]
    rfl
  have e : sendSignal (Z := DetExt) xwns_n b (xwns_T q xwns_ntW xwns_xW xwns_c) =
      ({((), xwns_E q xwns_ntI (xwns_given (xwns_xR b)))}, False) := by
    unfold sendSignal
    show (getNotification xwns_n >>= _) _ = _
    rw [nd_bind_one (getNotification_eq k1)]
    show updateWaitingNtfn (Z := DetExt) xwns_n [xwns_d] b _ = _
    unfold updateWaitingNtfn
    rw [nd_bind_one (xsc_assert (List.cons_ne_nil xwns_d []) _)]
    simp only [nd_pure_bind', show the [xwns_d].head? = xwns_d from rfl]
    show (tcbNtfnDequeue xwns_d xwns_n >>= _) _ = _
    rw [nd_bind_one deq]
    show (setThreadState xwns_d .running >>= _) _ = _
    rw [nd_bind_one run]
    show (asUser xwns_d (setRegister badge_register b) >>= _) _ = _
    rw [nd_bind_one reg]
    exact tail
  rw [e]
  rfl

/-- **The waking Signal donates**: premises, both runs, related and different `PasRefined` exits. -/
theorem xwns_wake (b : Badge) : PolicyWfNI wAagSX ∧
    xwe_Joint (xwns_T 0 xwns_ntW xwns_xW xwns_c) (xwns_T 1 xwns_ntW xwns_xW xwns_c) ∧ ∃ u v : State DetExt,
    ((), u) ∈ (sendSignal (Z := DetExt) xwns_n b (xwns_T 0 xwns_ntW xwns_xW xwns_c)).1 ∧
    ((), v) ∈ (sendSignal (Z := DetExt) xwns_n b (xwns_T 1 xwns_ntW xwns_xW xwns_c)).1 ∧
    PasRefined wAagSX u ∧ PasRefined wAagSX v ∧ u ≠ v ∧ ReadsEquivX wAagSX u v ∧ AffectsEquivX wAagSX ExL.lo u v := by
  obtain ⟨-, -, hI, hA, -⟩ := xwns_joint (nt := xwns_ntW) (x := xwns_xW) (c := xwns_c) xwns_xW_ok
  obtain ⟨p0, p1, ne⟩ := xwns_exit (xwns_xR_ok b).2
  have h := xnsc_sendSignal_wake_rr wAagSX ExL.lo xwns_n xwns_d [] b (xwp_read (by decide)) (xwp_read (by decide))
    _ _ hI hA (xwns_wakeOk 0 b) (xwns_wakeOk 1 b) _ (xwns_wakeRun 0 b) _ (xwns_wakeRun 1 b)
  exact ⟨xwp_wfNI, xwns_joint xwns_xW_ok, _, _, xwns_wakeRun 0 b, xwns_wakeRun 1 b, p0, p1, ne, h.2⟩

end

end Fl4Proofs.P4
