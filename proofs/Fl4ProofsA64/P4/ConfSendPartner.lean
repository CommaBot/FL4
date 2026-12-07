/-
P4 (DESIGN.md §9), confidentiality **C3b, `sendIpc` to a waiting receiver**, the register-transfer slice (`P4/ConfTransfer`):

* `sendIpc_plain_reads_respects`: a Send (not a Call, no donation) to a receiver with no Reply object and no scheduling context;
* `sendIpc_call_reads_respects`: a Call with Grant or GrantReply, no donation, to a receiver with a Reply object and no
  scheduling context.

`d`, the receiver at the head of the queue, is a parameter: the case split that removes it belongs to the stitched top. The
transfer needs the sender readable (`canRead p`). **Not** covered: a receiver with a scheduling context, donation, a sender with
a fault, IPC buffers, extra caps. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfTransfer
import Fl4ProofsA64.P4.ConfReplyPush
import Fl4ProofsA64.P3.EpCancelIpcA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-! ### Setting the state of a thread that is not schedulable afterwards -/

theorem stsAct_unsched {σ : State Unit} {t : ObjRef} {x : Tcb} {ts : ThreadState}
    (h : runnable ts = false ∨ x.tcbSchedContext = none) :
    stsAct (updK σ t (.tcb { x with tcbState := ts })) t = blockStep σ t x ts := by
  have hs : ¬ schedulable t (updK σ t (.tcb { x with tcbState := ts })) = true := by
    rcases h with h | h
    · simp [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4SpecA64.tcbOf, updK, h]
    · simp [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4SpecA64.tcbOf, updK, h]
  unfold stsAct blockStep
  by_cases c : t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread
  · rw [if_pos c]; exact if_pos ⟨c.1, c.2, hs⟩
  · rw [if_neg c]; exact if_neg fun d => c ⟨d.1, d.2.1⟩

theorem setThreadState_unsched_eq {σ : State Unit} {t : ObjRef} {x : Tcb} {ts : ThreadState}
    (hk : σ.kheap t = some (.tcb x)) (h : runnable ts = false ∨ x.tcbSchedContext = none) :
    setThreadState (Z := Unit) t ts σ = ({((), blockStep σ t x ts)}, False) := by
  rw [setThreadState_eq ts hk, stsAct_unsched h]

/-! ### The transfer keeps everything but registers -/

theorem copyRegs_keep (vals : Register → Word) : ∀ (rs : List Register) (x : Tcb),
    (copyRegsTcbA x vals rs).tcbState = x.tcbState ∧ (copyRegsTcbA x vals rs).tcbSchedContext = x.tcbSchedContext
  | [], _ => ⟨rfl, rfl⟩
  | r :: rs, x => copyRegs_keep vals rs (setReg x r (vals r))

theorem xferTcb_keep (xs xr : Tcb) (badge : Badge) :
    (xferTcb xs xr badge).tcbState = xr.tcbState ∧ (xferTcb xs xr badge).tcbSchedContext = xr.tcbSchedContext :=
  copyRegs_keep _ _ xr

/-! ### Common prefix: dequeue the receiver, transfer -/

/-- `e` has a receive queue headed by `d`; `p` can transfer its registers to `d`; `d` waits on `e` with Reply object `r` and
has no scheduling context. -/
structure RecvHead (p e d : ObjRef) (grant : Bool) (r : Option ObjRef) (σ : State Unit) : Prop where
  ep : ∃ q, σ.kheap e = some (.endpoint (.recvEP (d :: q)))
  xfer : TransferRegsPre p d grant σ
  dest : ∀ x, σ.kheap d = some (.tcb x) → (∃ pl, x.tcbState = .blockedOnReceive e r pl) ∧ x.tcbSchedContext = none

def deqStep (σ : State Unit) (e d : ObjRef) : State Unit := updK σ e (.endpoint (epDeq (epAt σ e) d))

def xferStep (σ : State Unit) (p e d : ObjRef) (badge : Badge) : State Unit :=
  updK (deqStep σ e d) d (xferObj p d badge (deqStep σ e d))

/-- What holds after dequeue and transfer. -/
structure AfterXfer (p e d : ObjRef) (r : Option ObjRef) (σ σ' : State Unit) : Prop where
  dest : ∃ x, σ'.kheap d = some (.tcb x) ∧ (∃ pl, x.tcbState = .blockedOnReceive e r pl) ∧ x.tcbSchedContext = none
  rest : ∀ y, y ≠ d → y ≠ e → σ'.kheap y = σ.kheap y

theorem prefix_facts {p e d : ObjRef} {grant : Bool} {r : Option ObjRef} {σ : State Unit} (h : RecvHead p e d grant r σ)
    (badge : Badge) :
    tcbEpDequeue (Z := Unit) d e σ = ({((), deqStep σ e d)}, False) ∧
    TransferRegsPre p d grant (deqStep σ e d) ∧
    (∃ x, (deqStep σ e d).kheap d = some (.tcb x) ∧ ∃ pl, x.tcbState = .blockedOnReceive e r pl) ∧
    doIpcTransfer (Z := Unit) p (some e) badge grant d (deqStep σ e d) = ({((), xferStep σ p e d badge)}, False) ∧
    AfterXfer p e d r σ (xferStep σ p e d badge) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hne, xs, xr, hks, hkr, hf, hnb, hc⟩ := h.xfer
  have pe : p ≠ e := fun c => by rw [c, hq] at hks; simp at hks
  have de : d ≠ e := fun c => by rw [c, hq] at hkr; simp at hkr
  have eq : epAt σ e = .recvEP (d :: q) := by simp only [epAt, hq]
  have k : ∀ y, y ≠ e → (deqStep σ e d).kheap y = σ.kheap y := fun y hy => by
    unfold deqStep; rw [updK_kheap, Function.update_of_ne hy]
  have tx : TransferRegsPre p d grant (deqStep σ e d) :=
    ⟨hne, xs, xr, (k p pe).trans hks, (k d de).trans hkr, hf, hnb, hc⟩
  have xo : xferObj p d badge (deqStep σ e d) = .tcb (xferTcb xs xr badge) := by
    unfold xferObj
    simp only [Fl4ProofsA64.P4.tcbOf, (k p pe).trans hks, (k d de).trans hkr, Option.getD_some]
  have hx : doIpcTransfer (Z := Unit) p (some e) badge grant d (deqStep σ e d) = ({((), xferStep σ p e d badge)}, False) := by
    obtain ⟨xs', xr', h1, h2, h3⟩ := doIpcTransfer_regs_eq (some e) badge grant tx
    rw [(k p pe).trans hks] at h1
    rw [(k d de).trans hkr] at h2
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h1 h2
    subst h1 h2
    rw [h3]; unfold xferStep; rw [xo]
  refine ⟨?_, tx, ⟨xr, (k d de).trans hkr, (h.dest xr hkr).1⟩, hx, ⟨?_, fun y yd ye => ?_⟩⟩
  · unfold deqStep; rw [eq]; exact tcbEpDequeue_eq hq (by simp [Endpoint.epQueue])
  · refine ⟨xferTcb xs xr badge, by unfold xferStep; rw [updK_kheap, Function.update_self, xo], ?_, ?_⟩
    · rw [(xferTcb_keep xs xr badge).1]; exact (h.dest xr hkr).1
    · rw [(xferTcb_keep xs xr badge).2]; exact (h.dest xr hkr).2
  · unfold xferStep; rw [updK_kheap, Function.update_of_ne yd, k y ye]

theorem prefix_equiv {aag : PASA L} {l : L} {p e d : ObjRef} {grant : Bool} {r : Option ObjRef} {s t : State Unit}
    (hp : aag.canRead p) (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : RecvHead p e d grant r s)
    (ht : RecvHead p e d grant r t) (badge : Badge) :
    ReadsEquiv aag (xferStep s p e d badge) (xferStep t p e d badge) ∧
      AffectsEquiv aag l (xferStep s p e d badge) (xferStep t p e d badge) := by
  obtain ⟨q, hq⟩ := hs.ep
  obtain ⟨q', hq'⟩ := ht.ep
  have es : epAt s e = .recvEP (d :: q) := by simp only [epAt, hq]
  have et : epAt t e = .recvEP (d :: q') := by simp only [epAt, hq']
  have w : ReadsEquiv aag (deqStep s e d) (deqStep t e d) ∧ AffectsEquiv aag l (deqStep s e d) (deqStep t e d) :=
    write2_equiv hI hA e (NonArch.endpoint _) (NonArch.endpoint _) fun h => by
      have c := kheap_eq_of_obs hI hA h
      rw [hq, hq'] at c
      simp only [Option.some.injEq, KernelObject.endpoint.injEq] at c
      rw [es, et, c]
  have fs := prefix_facts hs badge
  have ft := prefix_facts ht badge
  have m1 : ((), xferStep s p e d badge) ∈ (doIpcTransfer (Z := Unit) p (some e) badge grant d (deqStep s e d)).1 := by
    rw [fs.2.2.2.1]; rfl
  have m2 : ((), xferStep t p e d badge) ∈ (doIpcTransfer (Z := Unit) p (some e) badge grant d (deqStep t e d)).1 := by
    rw [ft.2.2.2.1]; rfl
  exact (doIpcTransfer_regs_reads_respects aag l p d (some e) badge grant hp _ _ w.1 w.2 fs.2.1 ft.2.1 _ m1 _ m2).2

/-- The final `set_thread_state d Running` of a receiver with no scheduling context. -/
def runStep (σ : State Unit) (d : ObjRef) : State Unit := blockStep σ d (tcbAt σ d) .running

theorem runStep_equiv {aag : PASA L} {l : L} {s t : State Unit} {d : ObjRef} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hs : ∃ x, s.kheap d = some (.tcb x)) (ht : ∃ x, t.kheap d = some (.tcb x)) :
    ReadsEquiv aag (runStep s d) (runStep t d) ∧ AffectsEquiv aag l (runStep s d) (runStep t d) := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  have e1 : tcbAt s d = x := by simp only [tcbAt, hx]
  have e2 : tcbAt t d = y := by simp only [tcbAt, hy]
  unfold runStep
  rw [e1, e2]
  exact blockStep_equiv hI hA .running hx hy

/-! ### Plain Send -/

def plainStep (σ : State Unit) (p e d : ObjRef) (badge : Badge) : State Unit := runStep (xferStep σ p e d badge) d

theorem sendIpc_plain_out {p e d : ObjRef} {cg : Bool} {σ : State Unit} (h : RecvHead p e d cg none σ)
    (block : Bool) (badge : Badge) (cgr : Bool) :
    sendIpc (Z := Unit) block false badge cg cgr false p e σ = ({((), plainStep σ p e d badge)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hdq, ⟨hne, xs, xr0, hks, hkr, hf, -, -⟩, ⟨x1, hx1, pl, hst⟩, hx, ha⟩ := prefix_facts h badge
  obtain ⟨x2, hx2, -, hsc⟩ := ha.dest
  have pd : p ≠ d := h.xfer.1
  have pe : p ≠ e := fun c => by
    obtain ⟨-, xs', -, hks', -⟩ := h.xfer
    rw [c, hq] at hks'; simp at hks'
  have hp2 : ∃ y, (xferStep σ p e d badge).kheap p = some (.tcb y) ∧ y.tcbFault = none := by
    obtain ⟨-, ys, -, hys, -, hfs, -⟩ := h.xfer
    exact ⟨ys, (ha.rest p pd pe).trans hys, hfs⟩
  obtain ⟨y, hy, hfy⟩ := hp2
  have hrun := setThreadState_unsched_eq (ts := .running) hx2 (Or.inr hsc)
  have et : tcbAt (xferStep σ p e d badge) d = x2 := by simp only [tcbAt, hx2]
  have kd : (runStep (xferStep σ p e d badge) d).kheap d = some (.tcb { x2 with tcbState := .running }) := by
    unfold runStep; rw [et, blockStep_kheap, Function.update_self]
  have sc1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (xferStep σ p e d badge) =
      ({(none, xferStep σ p e d badge)}, False) := by rw [← hsc]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := Unit) Tcb.tcbFault p (xferStep σ p e d badge) = ({(none, xferStep σ p e d badge)}, False) := by
    rw [← hfy]; exact threadGet_eq _ hy
  have sc2 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (runStep (xferStep σ p e d badge) d) =
      ({(none, runStep (xferStep σ p e d badge) d)}, False) := by
    rw [← hsc]; exact threadGet_eq (x := { x2 with tcbState := .running }) _ kd
  have run : setThreadState (Z := Unit) d .running (xferStep σ p e d badge) =
      ({((), runStep (xferStep σ p e d badge) d)}, False) := by
    unfold runStep; rw [et]; exact hrun
  have sw : possibleSwitchTo (Z := Unit) d (runStep (xferStep σ p e d badge) d) =
      ({((), runStep (xferStep σ p e d badge) d)}, False) := by
    unfold possibleSwitchTo
    rw [nd_bind_one sc2, nd_gets_bind]
    unfold NonDet.when
    rw [if_neg (fun c => c.1 rfl)]
    rfl
  unfold sendIpc plainStep
  rw [nd_bind_one (getEndpoint_eq hq)]
  dsimp only
  rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq hx1), hst]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one hx]
  refine (nd_pure_bind' () _ _).trans ?_
  rw [nd_bind_one sc1, nd_bind_one ft]
  simp only [Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, if_false, false_and, NonDet.when]
  refine (nd_pure_bind' () _ _).trans ?_
  rw [nd_bind_one run, nd_bind_one sc2]
  refine (nd_pure_bind' () _ _).trans ?_
  exact sw

/-- **A plain Send to a waiting receiver (registers only, receiver without scheduling context) respects reads.** -/
theorem sendIpc_plain_reads_respects (aag : PASA L) (l : L) (p e d : ObjRef) (hp : aag.canRead p) (block : Bool)
    (badge : Badge) (cg cgr : Bool) :
    ReadsRespects aag l (RecvHead p e d cg none) (sendIpc block false badge cg cgr false p e : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => plainStep σ p e d badge)
    (fun σ h => congrArg Prod.fst (sendIpc_plain_out h block badge cgr)) (fun s t hI hA hs ht => ?_)
  have w := prefix_equiv hp hI hA hs ht badge
  obtain ⟨x, hx, -⟩ := (prefix_facts hs badge).2.2.2.2.dest
  obtain ⟨y, hy, -⟩ := (prefix_facts ht badge).2.2.2.2.dest
  exact runStep_equiv w.1 w.2 ⟨x, hx⟩ ⟨y, hy⟩

/-! ### Call, no donation -/

/-- `RecvHead` with a Reply object `r` that links `d`. -/
structure CallHead (p e d r : ObjRef) (grant : Bool) (σ : State Unit) : Prop extends RecvHead p e d grant (some r) σ where
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = some d

/-- `reply_unlink_tcb d r`. -/
def unlinkStep (σ : State Unit) (d r : ObjRef) : State Unit :=
  blockStep (updK σ r (.reply { replyAt σ r with replyTcb := none })) d (tcbAt σ d) .inactive

def callStep (σ : State Unit) (p e d r : ObjRef) (badge : Badge) : State Unit :=
  runStep (replyPushStep (unlinkStep (xferStep σ p e d badge) d r) p r) d

/-- The facts the Call branch needs about its intermediate states. -/
theorem call_facts {p e d r : ObjRef} {cg : Bool} {σ : State Unit} (h : CallHead p e d r cg σ) (badge : Badge) :
    replyUnlinkTcb (Z := Unit) d r (xferStep σ p e d badge) =
      ({((), unlinkStep (xferStep σ p e d badge) d r)}, False) ∧
    NoDonatePre p d r false (unlinkStep (xferStep σ p e d badge) d r) ∧
    (∃ x, (replyPushStep (unlinkStep (xferStep σ p e d badge) d r) p r).kheap d = some (.tcb x) ∧
      x.tcbSchedContext = none) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨pd, ys, -, hys, -⟩ := h.xfer
  obtain ⟨y, hy, hback⟩ := h.reply
  have ha := (prefix_facts h.toRecvHead badge).2.2.2.2
  obtain ⟨x2, hx2, ⟨pl, hst⟩, hsc⟩ := ha.dest
  have pe : p ≠ e := fun c => by rw [c, hq] at hys; simp at hys
  have rd : r ≠ d := fun c => by
    obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
    rw [c, hkr] at hy; simp at hy
  have re : r ≠ e := fun c => by rw [c, hq] at hy; simp at hy
  have rp : r ≠ p := fun c => by rw [c, hys] at hy; simp at hy
  have hr2 : (xferStep σ p e d badge).kheap r = some (.reply y) := (ha.rest r rd re).trans hy
  have hp2 : (xferStep σ p e d badge).kheap p = some (.tcb ys) := (ha.rest p pd pe).trans hys
  have er : replyAt (xferStep σ p e d badge) r = y := by simp only [replyAt, hr2]
  have et : tcbAt (xferStep σ p e d badge) d = x2 := by simp only [tcbAt, hx2]
  have k3 : (unlinkStep (xferStep σ p e d badge) d r).kheap =
      Function.update (Function.update (xferStep σ p e d badge).kheap r (some (.reply { y with replyTcb := none }))) d
        (some (.tcb { x2 with tcbState := .inactive })) := by
    unfold unlinkStep; rw [blockStep_kheap, er, et, updK_kheap]
  have d3 : (unlinkStep (xferStep σ p e d badge) d r).kheap d = some (.tcb { x2 with tcbState := .inactive }) := by
    rw [k3, Function.update_self]
  have r3 : (unlinkStep (xferStep σ p e d badge) d r).kheap r = some (.reply { y with replyTcb := none }) := by
    rw [k3, Function.update_of_ne rd, Function.update_self]
  have p3 : (unlinkStep (xferStep σ p e d badge) d r).kheap p = some (.tcb ys) := by
    rw [k3, Function.update_of_ne pd, Function.update_of_ne rp.symm, hp2]
  refine ⟨?_, ⟨⟨ys, p3⟩, ⟨_, d3⟩, ⟨_, r3⟩, fun c => Bool.noConfusion c.2.2⟩, ?_⟩
  · rw [replyUnlinkTcb_eq hr2 hback hx2 hst, stsAct_unsched (ts := .inactive) (Or.inl rfl)]
    unfold unlinkStep
    rw [er, et]
  · refine ⟨{ x2 with tcbState := .inactive }, ?_, hsc⟩
    unfold replyPushStep
    rw [blockStep_kheap, Function.update_of_ne pd.symm, updK_kheap, Function.update_of_ne rd.symm, d3]

theorem sendIpc_call_out {p e d r : ObjRef} {cg cgr : Bool} {σ : State Unit} (h : CallHead p e d r cg σ)
    (hg : cg = true ∨ cgr = true) (block : Bool) (badge : Badge) :
    sendIpc (Z := Unit) block true badge cg cgr false p e σ = ({((), callStep σ p e d r badge)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hdq, ⟨pd, xs, -, hks, -⟩, ⟨x1, hx1, pl, hst⟩, hx, ha⟩ := prefix_facts h.toRecvHead badge
  obtain ⟨x2, hx2, -, hsc⟩ := ha.dest
  obtain ⟨hul, hnd, x4, hx4, hsc4⟩ := call_facts h badge
  have pe : p ≠ e := fun c => by
    obtain ⟨-, ys, -, hys, -⟩ := h.xfer
    rw [c, hq] at hys; simp at hys
  obtain ⟨-, ys, -, hys, -, hfs, -⟩ := h.xfer
  have sc1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (unlinkStep (xferStep σ p e d badge) d r) =
      ({(none, unlinkStep (xferStep σ p e d badge) d r)}, False) := by
    have k : (unlinkStep (xferStep σ p e d badge) d r).kheap d =
        some (.tcb { tcbAt (xferStep σ p e d badge) d with tcbState := .inactive }) := by
      unfold unlinkStep; rw [blockStep_kheap, Function.update_self]
    have c : (tcbAt (xferStep σ p e d badge) d).tcbSchedContext = none := by simp only [tcbAt, hx2, hsc]
    rw [← c]; exact threadGet_eq (x := { tcbAt (xferStep σ p e d badge) d with tcbState := .inactive }) _ k
  obtain ⟨yp, hyp⟩ := hnd.hasCaller
  have fp : threadGet (Z := Unit) Tcb.tcbFault p (unlinkStep (xferStep σ p e d badge) d r) =
      ({(none, unlinkStep (xferStep σ p e d badge) d r)}, False) := by
    have rp : r ≠ p := fun c => by
      obtain ⟨y, hy, -⟩ := h.reply
      rw [c, hys] at hy; simp at hy
    have k : (unlinkStep (xferStep σ p e d badge) d r).kheap p = some (.tcb ys) := by
      unfold unlinkStep
      rw [blockStep_kheap, Function.update_of_ne pd, updK_kheap, Function.update_of_ne rp.symm]
      exact (ha.rest p pd pe).trans hys
    rw [← hfs]; exact threadGet_eq _ k
  have push := replyPush_noDonate_out hnd
  have e4 : tcbAt (replyPushStep (unlinkStep (xferStep σ p e d badge) d r) p r) d = x4 := by simp only [tcbAt, hx4]
  have run : setThreadState (Z := Unit) d .running (replyPushStep (unlinkStep (xferStep σ p e d badge) d r) p r) =
      ({((), callStep σ p e d r badge)}, False) := by
    unfold callStep runStep; rw [e4]; exact setThreadState_unsched_eq hx4 (Or.inr hsc4)
  have kd : (callStep σ p e d r badge).kheap d = some (.tcb { x4 with tcbState := .running }) := by
    unfold callStep runStep; rw [e4, blockStep_kheap, Function.update_self]
  have sc2 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (callStep σ p e d r badge) =
      ({(none, callStep σ p e d r badge)}, False) := by
    rw [← hsc4]; exact threadGet_eq (x := { x4 with tcbState := .running }) _ kd
  have sw : possibleSwitchTo (Z := Unit) d (callStep σ p e d r badge) = ({((), callStep σ p e d r badge)}, False) := by
    unfold possibleSwitchTo
    rw [nd_bind_one sc2, nd_gets_bind]
    unfold NonDet.when
    rw [if_neg (fun c => c.1 rfl)]
    rfl
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  dsimp only
  rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq hx1), hst]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one hx]
  refine (nd_bind_one (show NonDet.maybeM (fun r' => replyUnlinkTcb (Z := Unit) d r') (some r)
    (xferStep σ p e d badge) = ({((), unlinkStep (xferStep σ p e d badge) d r)}, False) from hul) _).trans ?_
  rw [nd_bind_one sc1, nd_bind_one fp]
  rw [if_pos (Or.inl trivial), if_pos ⟨hg, Option.some_ne_none r⟩]
  rw [nd_bind_one (show replyPush (Z := Unit) p d (the (some r)) false (unlinkStep (xferStep σ p e d badge) d r) =
    ({((), replyPushStep (unlinkStep (xferStep σ p e d badge) d r) p r)}, False) from push)]
  rw [nd_bind_one run, nd_bind_one sc2]
  refine (nd_pure_bind' () _ _).trans ?_
  exact sw

/-- After the transfer, the receiver `d` and its Reply object `r` are still a TCB and a Reply object. -/
theorem call_side {p e d r : ObjRef} {cg : Bool} {σ : State Unit} (h : CallHead p e d r cg σ) (badge : Badge) :
    ∃ x y, (xferStep σ p e d badge).kheap d = some (.tcb x) ∧ (xferStep σ p e d badge).kheap r = some (.reply y) ∧ r ≠ d := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨y, hy, -⟩ := h.reply
  have ha := (prefix_facts h.toRecvHead badge).2.2.2.2
  obtain ⟨x, hx, -⟩ := ha.dest
  have rd : r ≠ d := fun c => by
    obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
    rw [c, hkr] at hy; simp at hy
  have re : r ≠ e := fun c => by rw [c, hq] at hy; simp at hy
  exact ⟨x, y, hx, (ha.rest r rd re).trans hy, rd⟩

/-- Unlinking the receiver's Reply object (the receiver goes inactive) keeps the equivalences after the transfer. -/
theorem call_unlink_equiv {aag : PASA L} {l : L} {p e d r : ObjRef} {cg : Bool} {s t : State Unit} (badge : Badge)
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hp : aag.canRead p) (hs : CallHead p e d r cg s)
    (ht : CallHead p e d r cg t) :
    ReadsEquiv aag (unlinkStep (xferStep s p e d badge) d r) (unlinkStep (xferStep t p e d badge) d r) ∧
      AffectsEquiv aag l (unlinkStep (xferStep s p e d badge) d r) (unlinkStep (xferStep t p e d badge) d r) := by
  have w := prefix_equiv hp hI hA hs.toRecvHead ht.toRecvHead badge
  obtain ⟨x, y, hx, hy, rd⟩ := call_side hs badge
  obtain ⟨x', y', hx', hy', -⟩ := call_side ht badge
  have wr := write2_equiv w.1 w.2 r (NonArch.reply { y with replyTcb := none })
    (NonArch.reply { y' with replyTcb := none }) fun h => by
      have c := kheap_eq_of_obs w.1 w.2 h
      rw [hy, hy'] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  have e1 : replyAt (xferStep s p e d badge) r = y := by simp only [replyAt, hy]
  have e2 : replyAt (xferStep t p e d badge) r = y' := by simp only [replyAt, hy']
  have e3 : tcbAt (xferStep s p e d badge) d = x := by simp only [tcbAt, hx]
  have e4 : tcbAt (xferStep t p e d badge) d = x' := by simp only [tcbAt, hx']
  unfold unlinkStep
  rw [e1, e2, e3, e4]
  exact blockStep_equiv wr.1 wr.2 .inactive (by rw [updK_kheap, Function.update_of_ne rd.symm, hx])
    (by rw [updK_kheap, Function.update_of_ne rd.symm, hx'])

/-- **A Call with Grant or GrantReply to a waiting receiver (registers only, no donation) respects reads.** -/
theorem sendIpc_call_reads_respects (aag : PASA L) (l : L) (p e d r : ObjRef) (hp : aag.canRead p) (block : Bool)
    (badge : Badge) (cg cgr : Bool) (hg : cg = true ∨ cgr = true) :
    ReadsRespects aag l (CallHead p e d r cg) (sendIpc block true badge cg cgr false p e : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => callStep σ p e d r badge)
    (fun σ h => congrArg Prod.fst (sendIpc_call_out h hg block badge)) (fun s t hI hA hs ht => ?_)
  have fs := call_facts hs badge
  have ft := call_facts ht badge
  have u := call_unlink_equiv badge hI hA hp hs ht
  have m1 : ((), replyPushStep (unlinkStep (xferStep s p e d badge) d r) p r) ∈
      (replyPush (Z := Unit) p d r false (unlinkStep (xferStep s p e d badge) d r)).1 := by
    rw [replyPush_noDonate_out fs.2.1]; rfl
  have m2 : ((), replyPushStep (unlinkStep (xferStep t p e d badge) d r) p r) ∈
      (replyPush (Z := Unit) p d r false (unlinkStep (xferStep t p e d badge) d r)).1 := by
    rw [replyPush_noDonate_out ft.2.1]; rfl
  have push := (replyPush_noDonate_reads_respects aag l p d r false _ _ u.1 u.2 fs.2.1 ft.2.1 _ m1 _ m2).2
  obtain ⟨x, hx, -⟩ := fs.2.2
  obtain ⟨y, hy, -⟩ := ft.2.2
  exact runStep_equiv push.1 push.2 ⟨x, hx⟩ ⟨y, hy⟩

end

end Fl4ProofsA64.P4
