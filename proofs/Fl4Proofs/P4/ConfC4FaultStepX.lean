/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, F2: `handle_fault` with scheduling-context donation, the run**: from `Xc4Head` the
fault is written, the waiting handler `d` is dequeued, receives the fault message, is unlinked from its Reply object `r`, and
`reply_push` donates the faulting thread's context `sc` to `d` (`xsdAfter`, the donating tail of `ConfIpcSendDonateX2`):
`xc4ft_out`. Pure additions; no [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfC4FaultHeadX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- What `handle_fault` does with a donating handler: its results are those of the donating tail on the donating state. -/
theorem xc4ft_out {aag : PASX L} {t e d r sc : ObjRef} {b : Badge} {R : CapRights} {f : Fault} {σ : State DetExt}
    (h : Xc4Head aag t e d r b R f sc σ) :
    ∃ x xd pl y c n, Xc4F0 σ t e d r b R f sc x xd pl y ∧
      d ≠ (xspUnlink (xfwX σ t e d f b) d r).curThread ∧
      Xc4Facts aag t d r sc (xspUnlink (xfwX σ t e d f b) d r) c n { x with tcbFault := some f }
        { xfxTcb xd { x with tcbFault := some f } f b with tcbState := .inactive } { y with replyTcb := none } ∧
      ∀ z ∈ (handleFault (Z := DetExt) t f σ).1, ∃ a ∈ (xsdAfter sc d (xcdPre (xspUnlink (xfwX σ t e d f b) d r) t r sc c n
        { x with tcbFault := some f } { y with replyTcb := none })).1, z = ((), a.2) := by
  obtain ⟨x, xd, pl, y, c, n, F, hdc, K⟩ := xc4ft_facts h
  refine ⟨x, xd, pl, y, c, n, F, hdc, K, ?_⟩
  obtain ⟨hx, hh, hsc, hst, hdsc, hnb, hback, f1, t2, d2, t3, d3, r3, te, de, rt, rd, re⟩ := F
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
    rw [xfx_transfer_eq (xs := { x with tcbFault := some f }) (xr := xd) t2 d2 (f := f) rfl (fun tb hf => absurd hf (h.nt tb))]
    unfold xfwX xfxStep
    rw [xix_tcbD_eq d2, xix_tcbD_eq t2]
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspUnlink (xfwX σ t e d f b) d r) =
      ({(none, xspUnlink (xfwX σ t e d f b) d r)}, False) := by
    have a : ({ xfxTcb xd { x with tcbFault := some f } f b with tcbState := .inactive } : Tcb).tcbSchedContext = none := hdsc
    rw [← a]; exact threadGet_eq (x := { xfxTcb xd { x with tcbFault := some f } f b with tcbState := .inactive }) _ d4
  have ftu : threadGet (Z := DetExt) Tcb.tcbFault t (xspUnlink (xfwX σ t e d f b) d r) =
      ({(some f, xspUnlink (xfwX σ t e d f b) d r)}, False) := threadGet_eq (x := { x with tcbFault := some f }) _ t4
  have send : sendIpc (Z := DetExt) true false b (decide (Rights.allowGrant ∈ R)) (decide (Rights.allowGrantReply ∈ R)) true t e
      (xfwF σ t f) = xsdAfter sc d (xcdPre (xspUnlink (xfwX σ t e d f b) d r) t r sc c n { x with tcbFault := some f }
        { y with replyTcb := none }) := by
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
    exact xcd_bind_congr _ (xc4ft_pre_facts K).1
  have ts : threadSet (Z := DetExt) (fun tcb => { tcb with tcbFault := some f }) t σ = ({((), xfwF σ t f)}, False) := by
    unfold xfwF; rw [xix_tcbD_eq hx]; exact threadSet_eq _ hx
  have sfi : sendFaultIpc (Z := DetExt) t (.endpointCap e b R) f true σ =
      (xsdAfter sc d >>= fun _ => (pure true : SMonad DetExt Bool)) (xcdPre (xspUnlink (xfwX σ t e d f b) d r) t r sc c n
        { x with tcbFault := some f } { y with replyTcb := none }) := by
    show (threadSet (fun tcb => { tcb with tcbFault := some f }) t >>= fun _ =>
      sendIpc true false b (decide (Rights.allowGrant ∈ R)) (decide (Rights.allowGrantReply ∈ R)) true t e >>= fun _ =>
      (pure true : SMonad DetExt Bool)) σ = _
    rw [nd_bind_one ts]
    exact xcd_bind_congr _ send
  intro z hz
  unfold handleFault at hz
  rw [nd_pure_bind'] at hz
  unfold getTcbFaultHandlerPtr at hz
  rw [nd_bind_one (xfh_getHandler hx), nd_bind_one (threadGet_eq _ hx), hh, hsc] at hz
  rw [show decide ((some sc : Option ObjRef) ≠ none) = true by simp] at hz
  obtain ⟨w, hw, hz2⟩ := bind_mem hz
  rw [sfi] at hw
  obtain ⟨a, ha, hw2⟩ := bind_mem hw
  have hw' : w = (true, a.2) := pure_mem hw2
  subst hw'
  refine ⟨a, ha, ?_⟩
  unfold NonDet.unless at hz2
  dsimp only at hz2
  rw [if_pos rfl] at hz2
  obtain ⟨w2, hw3, hz3⟩ := bind_mem hz2
  have e1 : w2 = ((), a.2) := pure_mem hw3
  subst e1
  exact pure_mem hz3

end

end Fl4Proofs.P4
