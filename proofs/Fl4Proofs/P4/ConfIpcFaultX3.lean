/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I7: `handle_fault` with a handler already waiting** (port of the A64
`ConfHandleFaultWait`, l4v `handle_fault_reads_respects`): the fault is written, the waiting receiver `d` is dequeued and receives
the fault message, the faulting thread is pushed on `d`'s Reply object `r`, and `d` runs (`xfw_handleFault_rr`).
**[S]** (scope): neither thread has a scheduling context, `d` has no IPC buffer, `d` passed a Reply object and the handler cap has
Grant or GrantReply. The faulting thread is readable; `d`, `r` and the handler endpoint are parameters of the precondition.
No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcFaultX2
import Fl4Proofs.P4.ConfIpcFaultX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

structure XfwHead (t e d r : ObjRef) (b : Badge) (R : CapRights) (f : Fault) (σ : State DetExt) : Prop where
  thread : ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbFaultHandler = .endpointCap e b R ∧ x.tcbSchedContext = none
  ep : ∃ q, σ.kheap e = some (.endpoint (.recvEP (d :: q)))
  dest : ∃ x pl, σ.kheap d = some (.tcb x) ∧ x.tcbState = .blockedOnReceive e (some r) pl ∧ x.tcbSchedContext = none ∧
    ipcBufOf true x = none
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = some d
  td : t ≠ d
  grant : decide (Rights.allowGrant ∈ R) = true ∨ decide (Rights.allowGrantReply ∈ R) = true

/-- The fault written in the faulting thread. -/
def xfwF (σ : State DetExt) (t : ObjRef) (f : Fault) : State DetExt :=
  updK σ t (.tcb { xix_tcbD σ t with tcbFault := some f })

/-- Fault written, receiver dequeued, fault message transferred. -/
def xfwX (σ : State DetExt) (t e d : ObjRef) (f : Fault) (b : Badge) : State DetExt :=
  xfxStep (xspDeq (xfwF σ t f) e d) t d f b

def xfwStep (σ : State DetExt) (t e d r : ObjRef) (f : Fault) (b : Badge) : State DetExt :=
  xspRun (xspPush (xspUnlink (xfwX σ t e d f b) d r) t r) d

/-- The facts at the states of the run. -/
theorem xfw_facts {t e d r : ObjRef} {b : Badge} {R : CapRights} {f : Fault} {σ : State DetExt} (h : XfwHead t e d r b R f σ) :
    ∃ x xd pl y, σ.kheap t = some (.tcb x) ∧ x.tcbFaultHandler = .endpointCap e b R ∧ x.tcbSchedContext = none ∧
      xd.tcbState = .blockedOnReceive e (some r) pl ∧ xd.tcbSchedContext = none ∧ ipcBufOf true xd = none ∧ y.replyTcb = some d ∧
      (xfwF σ t f).kheap t = some (.tcb { x with tcbFault := some f }) ∧
      (xspDeq (xfwF σ t f) e d).kheap t = some (.tcb { x with tcbFault := some f }) ∧
      (xspDeq (xfwF σ t f) e d).kheap d = some (.tcb xd) ∧
      (xfwX σ t e d f b).kheap t = some (.tcb { x with tcbFault := some f }) ∧
      (xfwX σ t e d f b).kheap d = some (.tcb (xfxTcb xd { x with tcbFault := some f } f b)) ∧
      (xfwX σ t e d f b).kheap r = some (.reply y) ∧ t ≠ e ∧ d ≠ e ∧ r ≠ t ∧ r ≠ d ∧ r ≠ e := by
  obtain ⟨x, hx, hh, hsc⟩ := h.thread
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨xd, pl, hxd, hst, hdsc, hnb⟩ := h.dest
  obtain ⟨y, hy, hback⟩ := h.reply
  have te : t ≠ e := fun c => by rw [c, hq] at hx; cases hx
  have de : d ≠ e := fun c => by rw [c, hq] at hxd; cases hxd
  have rt : r ≠ t := fun c => by rw [c, hx] at hy; cases hy
  have rd : r ≠ d := fun c => by rw [c, hxd] at hy; cases hy
  have re : r ≠ e := fun c => by rw [c, hq] at hy; cases hy
  have f1 : (xfwF σ t f).kheap t = some (.tcb { x with tcbFault := some f }) := by
    unfold xfwF; rw [updK_kheap, Function.update_self, xix_tcbD_eq hx]
  have fo : ∀ z, z ≠ t → z ≠ e → (xspDeq (xfwF σ t f) e d).kheap z = σ.kheap z := fun z zt ze => by
    unfold xspDeq xfwF; rw [updK_kheap, Function.update_of_ne ze, updK_kheap, Function.update_of_ne zt]
  have t2 : (xspDeq (xfwF σ t f) e d).kheap t = some (.tcb { x with tcbFault := some f }) := by
    unfold xspDeq; rw [updK_kheap, Function.update_of_ne te]; exact f1
  have d2 : (xspDeq (xfwF σ t f) e d).kheap d = some (.tcb xd) := (fo d h.td.symm de).trans hxd
  have x3 : ∀ z, z ≠ d → (xfwX σ t e d f b).kheap z = (xspDeq (xfwF σ t f) e d).kheap z := fun z zd => by
    unfold xfwX xfxStep; rw [updK_kheap, Function.update_of_ne zd]
  refine ⟨x, xd, pl, y, hx, hh, hsc, hst, hdsc, hnb, hback, f1, t2, d2, (x3 t h.td).trans t2, ?_,
    (x3 r rd).trans ((fo r rt re).trans hy), te, de, rt, rd, re⟩
  unfold xfwX xfxStep
  rw [updK_kheap, Function.update_self, xix_tcbD_eq d2, xix_tcbD_eq t2]

/-- Unlinking and the push: the states and their TCBs. -/
theorem xfw_mid {t d r : ObjRef} {u : State DetExt} {xt xd : Tcb} {y : Reply} {pl : ReceiverPayload} {e : ObjRef}
    (hkt : u.kheap t = some (.tcb xt)) (hkd : u.kheap d = some (.tcb xd)) (hkr : u.kheap r = some (.reply y))
    (hst : xd.tcbState = .blockedOnReceive e (some r) pl) (hback : y.replyTcb = some d) (td : t ≠ d) (rt : r ≠ t) (rd : r ≠ d) :
    replyUnlinkTcb (Z := DetExt) d r u = ({((), xspUnlink u d r)}, False) ∧
    (xspUnlink u d r).kheap t = some (.tcb xt) ∧
    (xspUnlink u d r).kheap d = some (.tcb { xd with tcbState := .inactive }) ∧
    xsp_NoDonate t d r false (xspUnlink u d r) ∧
    (xspPush (xspUnlink u d r) t r).kheap d = some (.tcb { xd with tcbState := .inactive }) := by
  have un : xspUnlink u d r = xbl_blockStep (updK u r (.reply { y with replyTcb := none })) d xd .inactive := xry_unlink_eq hkr hkd
  have k : (xspUnlink u d r).kheap = Function.update (Function.update u.kheap r (some (.reply { y with replyTcb := none }))) d
      (some (.tcb { xd with tcbState := .inactive })) := by rw [un, xbl_blockStep_kheap, updK_kheap]
  have t4 : (xspUnlink u d r).kheap t = some (.tcb xt) := by
    rw [k, Function.update_of_ne td, Function.update_of_ne rt.symm]; exact hkt
  have d4 : (xspUnlink u d r).kheap d = some (.tcb { xd with tcbState := .inactive }) := by rw [k, Function.update_self]
  have r4 : (xspUnlink u d r).kheap r = some (.reply { y with replyTcb := none }) := by
    rw [k, Function.update_of_ne rd, Function.update_self]
  refine ⟨?_, t4, d4, ⟨⟨_, t4⟩, ⟨_, d4⟩, ⟨_, r4⟩, fun c => Bool.noConfusion c.2.2⟩, ?_⟩
  · rw [un]; exact xsc_replyUnlinkTcb hkr hback hkd (Or.inr ⟨_, _, hst⟩)
  · unfold xspPush
    rw [xbl_blockStep_kheap, Function.update_of_ne td.symm, updK_kheap, Function.update_of_ne rd.symm]
    exact d4

theorem xfw_out {t e d r : ObjRef} {b : Badge} {R : CapRights} {f : Fault} {σ : State DetExt} (h : XfwHead t e d r b R f σ) :
    handleFault (Z := DetExt) t f σ = ({((), xfwStep σ t e d r f b)}, False) := by
  obtain ⟨x, xd, pl, y, hx, hh, hsc, hst, hdsc, hnb, hback, f1, t2, d2, t3, d3, r3, te, de, rt, rd, re⟩ := xfw_facts h
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hul, t4, d4, nd, d5⟩ := xfw_mid (e := e) (pl := pl) t3 d3 r3 hst hback h.td rt rd
  have qf : (xfwF σ t f).kheap e = some (.endpoint (.recvEP (d :: q))) := by
    unfold xfwF; rw [updK_kheap, Function.update_of_ne te.symm]; exact hq
  have hdq : tcbEpDequeue (Z := DetExt) d e (xfwF σ t f) = ({((), xspDeq (xfwF σ t f) e d)}, False) := by
    have a := tcbEpDequeue_eq (σ := xfwF σ t f) (t := d) qf (by simp [Endpoint.epQueue])
    unfold xspDeq xbl_epAt
    rw [qf]; exact a
  have xfer : doIpcTransfer (Z := DetExt) t (some e) b (decide (Rights.allowGrant ∈ R)) d (xspDeq (xfwF σ t f) e d) =
      ({((), xfwX σ t e d f b)}, False) := by
    have lb : lookupIpcBuffer (Z := DetExt) true d (xspDeq (xfwF σ t f) e d) = ({(none, xspDeq (xfwF σ t f) e d)}, False) := by
      rw [lookupIpcBuffer_eq d2, hnb]
    have ft : threadGet (Z := DetExt) Tcb.tcbFault t (xspDeq (xfwF σ t f) e d) = ({(some f, xspDeq (xfwF σ t f) e d)}, False) :=
      threadGet_eq (x := { x with tcbFault := some f }) _ t2
    unfold doIpcTransfer
    rw [nd_bind_one lb, nd_bind_one ft]
    dsimp only
    rw [xfx_transfer_eq (xs := { x with tcbFault := some f }) (xr := xd) t2 d2 (f := f) rfl (fun _ _ => hsc)]
    unfold xfwX xfxStep
    rw [xix_tcbD_eq d2, xix_tcbD_eq t2]
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspUnlink (xfwX σ t e d f b) d r) =
      ({(none, xspUnlink (xfwX σ t e d f b) d r)}, False) := by
    have a : ({ xfxTcb xd { x with tcbFault := some f } f b with tcbState := .inactive } : Tcb).tcbSchedContext = none := hdsc
    rw [← a]; exact threadGet_eq (x := { xfxTcb xd { x with tcbFault := some f } f b with tcbState := .inactive }) _ d4
  have ftu : threadGet (Z := DetExt) Tcb.tcbFault t (xspUnlink (xfwX σ t e d f b) d r) =
      ({(some f, xspUnlink (xfwX σ t e d f b) d r)}, False) := threadGet_eq (x := { x with tcbFault := some f }) _ t4
  have run : setThreadState (Z := DetExt) d .running (xspPush (xspUnlink (xfwX σ t e d f b) d r) t r) =
      ({((), xfwStep σ t e d r f b)}, False) := by
    unfold xfwStep xspRun
    rw [xix_tcbD_eq d5]
    exact xsp_sts_unsched_eq (x := { xfxTcb xd { x with tcbFault := some f } f b with tcbState := .inactive }) d5 hdsc
  have kd : (xfwStep σ t e d r f b).kheap d =
      some (.tcb { xfxTcb xd { x with tcbFault := some f } f b with tcbState := .running }) := by
    unfold xfwStep xspRun
    rw [xix_tcbD_eq d5, xbl_blockStep_kheap, Function.update_self]
  have sc2 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xfwStep σ t e d r f b) = ({(none, xfwStep σ t e d r f b)}, False) := by
    have a : ({ xfxTcb xd { x with tcbFault := some f } f b with tcbState := .running } : Tcb).tcbSchedContext = none := hdsc
    rw [← a]; exact threadGet_eq (x := { xfxTcb xd { x with tcbFault := some f } f b with tcbState := .running }) _ kd
  have send : sendIpc (Z := DetExt) true false b (decide (Rights.allowGrant ∈ R)) (decide (Rights.allowGrantReply ∈ R)) false t e
      (xfwF σ t f) = ({((), xfwStep σ t e d r f b)}, False) := by
    unfold sendIpc
    rw [nd_bind_one (getEndpoint_eq qf)]
    dsimp only
    rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq d2), hst]
    dsimp only
    simp only [nd_pure_bind']
    rw [nd_bind_one xfer]
    refine (nd_bind_one (show NonDet.maybeM (fun r' => replyUnlinkTcb (Z := DetExt) d r') (some r)
      (xfwX σ t e d f b) = ({((), xspUnlink (xfwX σ t e d f b) d r)}, False) from hul) _).trans ?_
    rw [nd_bind_one sc1, nd_bind_one ftu]
    rw [if_pos (Or.inr (Option.some_ne_none f)), if_pos ⟨h.grant, Option.some_ne_none r⟩]
    rw [nd_bind_one (show replyPush (Z := DetExt) t d (the (some r)) false (xspUnlink (xfwX σ t e d f b) d r) =
      ({((), xspPush (xspUnlink (xfwX σ t e d f b) d r) t r)}, False) from xsp_replyPush_out nd)]
    rw [nd_bind_one run, nd_bind_one sc2]
    refine (nd_pure_bind' () _ _).trans ?_
    exact xsp_switch_noSc kd hdsc
  have sfi : sendFaultIpc (Z := DetExt) t (.endpointCap e b R) f false σ = ({(true, xfwStep σ t e d r f b)}, False) := by
    have ts : threadSet (Z := DetExt) (fun tcb => { tcb with tcbFault := some f }) t σ = ({((), xfwF σ t f)}, False) := by
      unfold xfwF; rw [xix_tcbD_eq hx]; exact threadSet_eq _ hx
    show (threadSet (fun tcb => { tcb with tcbFault := some f }) t >>= fun _ =>
      sendIpc true false b (decide (Rights.allowGrant ∈ R)) (decide (Rights.allowGrantReply ∈ R)) false t e >>= fun _ =>
      (pure true : SMonad DetExt Bool)) σ = _
    rw [nd_bind_one ts, nd_bind_one send]
    rfl
  unfold handleFault
  rw [nd_pure_bind']
  unfold getTcbFaultHandlerPtr
  rw [nd_bind_one (xfh_getHandler hx), nd_bind_one (threadGet_eq _ hx), hh, hsc]
  rw [show decide ((none : Option ObjRef) ≠ none) = false by simp, nd_bind_one sfi]
  unfold NonDet.unless
  rw [if_pos rfl]
  refine (nd_pure_bind' () _ _).trans ?_
  rfl

/-- **A fault delivered to a waiting handler respects reads.** -/
theorem xfw_handleFault_rr (aag : PASX L) (l : L) (t e d r : ObjRef) (b : Badge) (R : CapRights) (f : Fault)
    (hp : aag.canRead t) (he : aag.canRead e) :
    ReadsRespectsX aag l (XfwHead t e d r b R f) (handleFault t f : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xfwStep σ t e d r f b) (fun σ h => congrArg Prod.fst (xfw_out h))
    (fun s s' hI hA hs hs' => ?_)
  obtain ⟨x, xd, pl, y, hx, -, hsc, hst, hdsc, -, hback, -, t2, d2, t3, d3, r3, te, -, rt, rd, -⟩ := xfw_facts hs
  obtain ⟨x', xd', pl', y', hx', -, hsc', hst', -, -, hback', -, t2', d2', t3', d3', r3', -, -, -, -, -⟩ := xfw_facts hs'
  obtain rfl : x = x' := xix_tcb_eq hI hA (Or.inl hp) hx hx'
  have w1 : ReadsEquivX aag (xfwF s t f) (xfwF s' t f) ∧ AffectsEquivX aag l (xfwF s t f) (xfwF s' t f) := by
    unfold xfwF
    rw [xix_tcbD_eq hx, xix_tcbD_eq hx']
    exact xbl_write2 hI hA t (a := .tcb { x with tcbFault := some f }) (b := .tcb { x with tcbFault := some f })
      trivial trivial fun _ => rfl
  obtain ⟨q, hq⟩ := hs.ep
  obtain ⟨q', hq'⟩ := hs'.ep
  have w2 : ReadsEquivX aag (xspDeq (xfwF s t f) e d) (xspDeq (xfwF s' t f) e d) ∧
      AffectsEquivX aag l (xspDeq (xfwF s t f) e d) (xspDeq (xfwF s' t f) e d) := by
    have k : ∀ (σ : State DetExt) z, σ.kheap e = some (.endpoint z) → xbl_epAt (xfwF σ t f) e = z := fun σ z h => by
      have a : (xfwF σ t f).kheap e = some (.endpoint z) := by
        unfold xfwF; rw [updK_kheap, Function.update_of_ne te.symm]; exact h
      unfold xbl_epAt; rw [a]
    unfold xspDeq
    rw [k s _ hq, k s' _ hq']
    refine xbl_write2 w1.1 w1.2 e (a := .endpoint (epDeq (.recvEP (d :: q)) d)) (b := .endpoint (epDeq (.recvEP (d :: q')) d))
      trivial trivial fun _ => ?_
    have c := xix_kheap_eq hI hA (Or.inl he : aag.canRead e ∨ aag.canAffect l e)
    rw [hq, hq'] at c
    simp only [Option.some.injEq, KernelObject.endpoint.injEq, Endpoint.recvEP.injEq, List.cons.injEq, true_and] at c
    rw [c]
  have w3 := xfx_step_equiv w2.1 w2.2 hp (f := f) b (rcv := d) ⟨_, _, t2, d2, rfl, fun _ _ => hsc⟩
    ⟨_, _, t2', d2', rfl, fun _ _ => hsc⟩
  change ReadsEquivX aag (xfwX s t e d f b) (xfwX s' t e d f b) ∧ AffectsEquivX aag l (xfwX s t e d f b) (xfwX s' t e d f b) at w3
  have wr := xbl_write2 w3.1 w3.2 r (a := .reply { y with replyTcb := none }) (b := .reply { y' with replyTcb := none })
    trivial trivial fun h => by
      have c := xix_kheap_eq w3.1 w3.2 h
      rw [r3, r3'] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  have w4 : ReadsEquivX aag (xspUnlink (xfwX s t e d f b) d r) (xspUnlink (xfwX s' t e d f b) d r) ∧
      AffectsEquivX aag l (xspUnlink (xfwX s t e d f b) d r) (xspUnlink (xfwX s' t e d f b) d r) := by
    rw [xry_unlink_eq r3 d3, xry_unlink_eq r3' d3']
    exact xbl_blockStep_equiv wr.1 wr.2 .inactive (by rw [updK_kheap, Function.update_of_ne rd.symm]; exact d3)
      (by rw [updK_kheap, Function.update_of_ne rd.symm]; exact d3')
  obtain ⟨-, -, -, nd, d5⟩ := xfw_mid (e := e) (pl := pl) t3 d3 r3 hst hback hs.td rt rd
  obtain ⟨-, -, -, nd', d5'⟩ := xfw_mid (e := e) (pl := pl') t3' d3' r3' hst' hback' hs.td rt rd
  have m1 : ((), xspPush (xspUnlink (xfwX s t e d f b) d r) t r) ∈
      (replyPush (Z := DetExt) t d r false (xspUnlink (xfwX s t e d f b) d r)).1 := by rw [xsp_replyPush_out nd]; rfl
  have m2 : ((), xspPush (xspUnlink (xfwX s' t e d f b) d r) t r) ∈
      (replyPush (Z := DetExt) t d r false (xspUnlink (xfwX s' t e d f b) d r)).1 := by rw [xsp_replyPush_out nd']; rfl
  have w5 := (xsp_replyPush_rr aag l t d r false _ _ w4.1 w4.2 nd nd' _ m1 _ m2).2
  unfold xfwStep
  exact xsp_run_equiv w5.1 w5.2 ⟨_, d5⟩ ⟨_, d5'⟩

end

end Fl4Proofs.P4
