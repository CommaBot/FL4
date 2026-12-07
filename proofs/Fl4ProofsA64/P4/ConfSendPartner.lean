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

end

end Fl4ProofsA64.P4
