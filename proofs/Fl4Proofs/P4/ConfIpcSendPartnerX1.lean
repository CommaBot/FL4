/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: a plain `sendIpc` to a waiting receiver** (port of the A64
`ConfSendPartner`, first half): the receiver `d` at the head of `e`'s queue is dequeued, receives the sender's registers and is
set Running; `xsp_sendIpc_plain_rr`. Registers-only transfer (`xix_RegsPre`), receiver without Reply object and scheduling
context, no donation; `d` is a parameter (the stitched top splits on it). The sender must be readable. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcXferX
import Fl4Proofs.P4.ConfIpcBlockX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xsp_copyRegs_keep (vals : Register → Word) : ∀ (rs : List Register) (x : Tcb),
    (copyRegsTcb x vals rs).tcbState = x.tcbState ∧ (copyRegsTcb x vals rs).tcbSchedContext = x.tcbSchedContext
  | [], _ => ⟨rfl, rfl⟩
  | r :: rs, x => xsp_copyRegs_keep vals rs (setReg x r (vals r))

theorem xsp_xferTcb_keep (xr xs : Tcb) (badge : Badge) :
    (xferTcb xr xs badge).tcbState = xr.tcbState ∧ (xferTcb xr xs badge).tcbSchedContext = xr.tcbSchedContext :=
  xsp_copyRegs_keep _ _ xr

/-- `e` has a receive queue headed by `d`; `p` can transfer its registers to `d`; `d` waits on `e` with Reply object `r` and has
no scheduling context. -/
structure XspRecvHead (p e d : ObjRef) (grant : Bool) (r : Option ObjRef) (σ : State DetExt) : Prop where
  ep : ∃ q, σ.kheap e = some (.endpoint (.recvEP (d :: q)))
  xfer : xix_RegsPre p d grant σ
  dest : ∀ x, σ.kheap d = some (.tcb x) → (∃ pl, x.tcbState = .blockedOnReceive e r pl) ∧ x.tcbSchedContext = none

def xspDeq (σ : State DetExt) (e d : ObjRef) : State DetExt := updK σ e (.endpoint (epDeq (xbl_epAt σ e) d))

def xspXfer (σ : State DetExt) (p e d : ObjRef) (badge : Badge) : State DetExt :=
  updK (xspDeq σ e d) d (.tcb (xferTcb (xix_tcbD (xspDeq σ e d) d) (xix_tcbD (xspDeq σ e d) p) badge))

/-- What holds after dequeue and transfer. -/
structure XspAfter (e d : ObjRef) (r : Option ObjRef) (σ σ' : State DetExt) : Prop where
  dest : ∃ x, σ'.kheap d = some (.tcb x) ∧ (∃ pl, x.tcbState = .blockedOnReceive e r pl) ∧ x.tcbSchedContext = none
  rest : ∀ y, y ≠ d → y ≠ e → σ'.kheap y = σ.kheap y

theorem xsp_prefix_facts {p e d : ObjRef} {grant : Bool} {r : Option ObjRef} {σ : State DetExt} (h : XspRecvHead p e d grant r σ)
    (badge : Badge) :
    tcbEpDequeue (Z := DetExt) d e σ = ({((), xspDeq σ e d)}, False) ∧
    xix_RegsPre p d grant (xspDeq σ e d) ∧
    doIpcTransfer (Z := DetExt) p (some e) badge grant d (xspDeq σ e d) = ({((), xspXfer σ p e d badge)}, False) ∧
    XspAfter e d r σ (xspXfer σ p e d badge) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hne, xs, xr, hks, hkr, hf, hnb, hc⟩ := h.xfer
  have pe : p ≠ e := fun c => by rw [c, hq] at hks; simp at hks
  have de : d ≠ e := fun c => by rw [c, hq] at hkr; simp at hkr
  have k : ∀ y, y ≠ e → (xspDeq σ e d).kheap y = σ.kheap y := fun y hy => by
    unfold xspDeq; rw [updK_kheap, Function.update_of_ne hy]
  have tx : xix_RegsPre p d grant (xspDeq σ e d) :=
    ⟨hne, xs, xr, (k p pe).trans hks, (k d de).trans hkr, hf, hnb, hc⟩
  have hx : doIpcTransfer (Z := DetExt) p (some e) badge grant d (xspDeq σ e d) = ({((), xspXfer σ p e d badge)}, False) := by
    obtain ⟨xs', xr', h1, h2, h3⟩ := xix_regs_eq (some e) badge grant tx
    rw [(k p pe).trans hks] at h1
    rw [(k d de).trans hkr] at h2
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h1 h2
    subst h1 h2
    rw [h3]; unfold xspXfer
    rw [xix_tcbD_eq ((k p pe).trans hks), xix_tcbD_eq ((k d de).trans hkr)]
  have xo : (xspXfer σ p e d badge).kheap d = some (.tcb (xferTcb xr xs badge)) := by
    unfold xspXfer
    rw [updK_kheap, Function.update_self, xix_tcbD_eq ((k p pe).trans hks), xix_tcbD_eq ((k d de).trans hkr)]
  have hdq : tcbEpDequeue (Z := DetExt) d e σ = ({((), xspDeq σ e d)}, False) := by
    have := tcbEpDequeue_eq (σ := σ) (t := d) hq (by simp [Endpoint.epQueue])
    unfold xspDeq xbl_epAt
    rw [hq]; exact this
  have hdest := h.dest xr hkr
  refine ⟨hdq, tx, hx, ⟨xferTcb xr xs badge, xo, ?_, ?_⟩, fun y yd ye => ?_⟩
  · rw [(xsp_xferTcb_keep xr xs badge).1]; exact hdest.1
  · rw [(xsp_xferTcb_keep xr xs badge).2]; exact hdest.2
  · unfold xspXfer; rw [updK_kheap, Function.update_of_ne yd, k y ye]

/-! ### Setting the state of a thread without a scheduling context -/

theorem xsp_sts_unsched_eq {σ : State DetExt} {t : ObjRef} {x : Tcb} {ts : ThreadState} (hk : σ.kheap t = some (.tcb x))
    (h : x.tcbSchedContext = none) : setThreadState (Z := DetExt) t ts σ = ({((), xbl_blockStep σ t x ts)}, False) := by
  rw [setThreadState_eq ts hk]
  have hs : ¬ schedulable t (updK σ t (.tcb { x with tcbState := ts })) = true := by
    simp [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4Spec.tcbOf, updK, h]
  have e : stsAct (updK σ t (.tcb { x with tcbState := ts })) t = xbl_blockStep σ t x ts := by
    unfold stsAct xbl_blockStep
    by_cases c : t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread
    · rw [if_pos c]; exact if_pos ⟨c.1, c.2, hs⟩
    · rw [if_neg c]; exact if_neg fun d => c ⟨d.1, d.2.1⟩
  rw [e]

/-! ### The prefix respects the equivalence -/

theorem xsp_prefix_equiv {aag : PASX L} {l : L} {p e d : ObjRef} {grant : Bool} {r : Option ObjRef} {s t : State DetExt}
    (hp : aag.canRead p) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : XspRecvHead p e d grant r s)
    (ht : XspRecvHead p e d grant r t) (badge : Badge) :
    ReadsEquivX aag (xspXfer s p e d badge) (xspXfer t p e d badge) ∧
      AffectsEquivX aag l (xspXfer s p e d badge) (xspXfer t p e d badge) := by
  obtain ⟨q, hq⟩ := hs.ep
  obtain ⟨q', hq'⟩ := ht.ep
  have es : xbl_epAt s e = .recvEP (d :: q) := by unfold xbl_epAt; rw [hq]
  have et : xbl_epAt t e = .recvEP (d :: q') := by unfold xbl_epAt; rw [hq']
  have w : ReadsEquivX aag (xspDeq s e d) (xspDeq t e d) ∧ AffectsEquivX aag l (xspDeq s e d) (xspDeq t e d) :=
    xbl_write2 hI hA e trivial trivial fun h => by
      have c := xix_kheap_eq hI hA h
      rw [hq, hq'] at c
      simp only [Option.some.injEq, KernelObject.endpoint.injEq] at c
      rw [es, et, c]
  have fs := xsp_prefix_facts hs badge
  have ft := xsp_prefix_facts ht badge
  have m1 : ((), xspXfer s p e d badge) ∈ (doIpcTransfer (Z := DetExt) p (some e) badge grant d (xspDeq s e d)).1 := by
    rw [fs.2.2.1]; rfl
  have m2 : ((), xspXfer t p e d badge) ∈ (doIpcTransfer (Z := DetExt) p (some e) badge grant d (xspDeq t e d)).1 := by
    rw [ft.2.2.1]; rfl
  exact (xix_rr_regs aag l p d (some e) badge grant hp _ _ w.1 w.2 fs.2.1 ft.2.1 _ m1 _ m2).2

/-- The final `set_thread_state d Running` of a receiver with no scheduling context. -/
def xspRun (σ : State DetExt) (d : ObjRef) : State DetExt := xbl_blockStep σ d (xix_tcbD σ d) .running

theorem xsp_run_equiv {aag : PASX L} {l : L} {s t : State DetExt} {d : ObjRef} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hs : ∃ x, s.kheap d = some (.tcb x)) (ht : ∃ x, t.kheap d = some (.tcb x)) :
    ReadsEquivX aag (xspRun s d) (xspRun t d) ∧ AffectsEquivX aag l (xspRun s d) (xspRun t d) := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  unfold xspRun
  rw [xix_tcbD_eq hx, xix_tcbD_eq hy]
  exact xbl_blockStep_equiv hI hA .running hx hy

/-! ### Plain Send -/

/-- `possible_switch_to` of a thread without a scheduling context does nothing. -/
theorem xsp_switch_noSc {σ : State DetExt} {d : ObjRef} {x : Tcb} (hk : σ.kheap d = some (.tcb x))
    (h : x.tcbSchedContext = none) : possibleSwitchTo (Z := DetExt) d σ = ({((), σ)}, False) := by
  have sc : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d σ = ({(none, σ)}, False) := by
    rw [← h]; exact threadGet_eq _ hk
  unfold possibleSwitchTo
  rw [nd_bind_one sc, nd_gets_bind]
  unfold NonDet.when
  rw [if_neg (fun c => c.1 rfl)]
  rfl

def xspPlain (σ : State DetExt) (p e d : ObjRef) (badge : Badge) : State DetExt := xspRun (xspXfer σ p e d badge) d

theorem xsp_sendIpc_plain_out {p e d : ObjRef} {cg : Bool} {σ : State DetExt} (h : XspRecvHead p e d cg none σ)
    (block : Bool) (badge : Badge) (cgr : Bool) :
    sendIpc (Z := DetExt) block false badge cg cgr false p e σ = ({((), xspPlain σ p e d badge)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hdq, ⟨pd, ys, xr, hys, hkr, hfs, -, -⟩, hx, ha⟩ := xsp_prefix_facts h badge
  obtain ⟨x2, hx2, -, hsc⟩ := ha.dest
  obtain ⟨pl, hst⟩ := (h.dest xr (by
    have de : d ≠ e := fun c => by
      obtain ⟨-, -, x, -, hk, -⟩ := h.xfer
      rw [c, hq] at hk; simp at hk
    unfold xspDeq at hkr; rwa [updK_kheap, Function.update_of_ne de] at hkr)).1
  have pe : p ≠ e := fun c => by
    obtain ⟨-, z, -, hz, -⟩ := h.xfer
    rw [c, hq] at hz; simp at hz
  obtain ⟨-, y, -, hy0, -, hf0, -⟩ := h.xfer
  have hy : (xspXfer σ p e d badge).kheap p = some (.tcb y) := (ha.rest p pd pe).trans hy0
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspXfer σ p e d badge) =
      ({(none, xspXfer σ p e d badge)}, False) := by rw [← hsc]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := DetExt) Tcb.tcbFault p (xspXfer σ p e d badge) = ({(none, xspXfer σ p e d badge)}, False) := by
    rw [← hf0]; exact threadGet_eq _ hy
  have run : setThreadState (Z := DetExt) d .running (xspXfer σ p e d badge) =
      ({((), xspRun (xspXfer σ p e d badge) d)}, False) := by
    unfold xspRun; rw [xix_tcbD_eq hx2]; exact xsp_sts_unsched_eq hx2 hsc
  have kd : (xspRun (xspXfer σ p e d badge) d).kheap d = some (.tcb { x2 with tcbState := .running }) := by
    unfold xspRun; rw [xix_tcbD_eq hx2, xbl_blockStep_kheap, Function.update_self]
  have sc2 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspRun (xspXfer σ p e d badge) d) =
      ({(none, xspRun (xspXfer σ p e d badge) d)}, False) := by
    rw [← hsc]; exact threadGet_eq (x := { x2 with tcbState := .running }) _ kd
  have rb : (xspDeq σ e d).kheap d = some (.tcb xr) := hkr
  unfold sendIpc xspPlain
  rw [nd_bind_one (getEndpoint_eq hq)]
  dsimp only
  rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq rb), hst]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one hx]
  refine (nd_pure_bind' () _ _).trans ?_
  rw [nd_bind_one sc1, nd_bind_one ft]
  simp only [Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, if_false, false_and, NonDet.when]
  refine (nd_pure_bind' () _ _).trans ?_
  rw [nd_bind_one run, nd_bind_one sc2]
  refine (nd_pure_bind' () _ _).trans ?_
  exact xsp_switch_noSc kd hsc

/-- **A plain Send to a waiting receiver (registers only, receiver without scheduling context) respects reads.** -/
theorem xsp_sendIpc_plain_rr (aag : PASX L) (l : L) (p e d : ObjRef) (hp : aag.canRead p) (block : Bool)
    (badge : Badge) (cg cgr : Bool) :
    ReadsRespectsX aag l (XspRecvHead p e d cg none) (sendIpc block false badge cg cgr false p e : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xspPlain σ p e d badge)
    (fun σ h => congrArg Prod.fst (xsp_sendIpc_plain_out h block badge cgr)) (fun s t hI hA hs ht => ?_)
  have w := xsp_prefix_equiv hp hI hA hs ht badge
  obtain ⟨x, hx, -⟩ := (xsp_prefix_facts hs badge).2.2.2.dest
  obtain ⟨y, hy, -⟩ := (xsp_prefix_facts ht badge).2.2.2.dest
  exact xsp_run_equiv w.1 w.2 ⟨x, hx⟩ ⟨y, hy⟩

end

end Fl4Proofs.P4
