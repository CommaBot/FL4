/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2 polish: the donated scheduling context is readable** (the l4v argument
`aag_can_read` along `schedBind`).

The four donation arms (`xsd_sendIpc_donate_rr`, `xcd_sendIpc_calldon_rr`, `xrd_receiveIpc_sc_rr`,
`xrd_receiveIpc_calldon_rr`) took `aag.canRead sc` as a scope premise `[S]`. It follows from `PasRefined` of the start
state: the thread that holds `sc` is readable, and `schedBind` carries readability to `sc`. The versions here drop it and
take `PasRefined aag` in the precondition instead. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcSendDonateX4
import Fl4Proofs.P4.ConfIpcRecvDonateX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The scheduling context of a readable thread is readable. -/
theorem xps_canRead_sc {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) {t sc : ObjRef} {x : Tcb}
    (hx : σ.kheap t = some (.tcb x)) (hsc : x.tcbSchedContext = some sc) (ht : aag.canRead t) : aag.canRead sc :=
  SubjectReads.schedBind ht (hp.objs sc .schedBind t (.tcbSc t sc ⟨x, by unfold tcbOf; rw [hx], hsc⟩))

/-- Plain Send with scheduling-context donation, without `canRead sc`. -/
theorem xps_sendIpc_donate_rr (aag : PASX L) (l : L) (p e d sc : ObjRef) (hp : aag.canRead p) (hd : aag.canRead d)
    (block : Bool) (badge : Badge) (cg cgr : Bool) :
    ReadsRespectsX aag l (fun σ => PasRefined aag σ ∧ XsdHead aag p e d cg sc σ)
      (sendIpc block false badge cg cgr true p e : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨-, xs, -, hk, -⟩ := hs.2.xfer
  have hscr := xps_canRead_sc hs.1 hk (hs.2.owns xs hk) hp
  exact xsd_sendIpc_donate_rr aag l p e d sc hp hd hscr block badge cg cgr s t hI hA hs.2 ht.2 x hx y hy

/-- Call with scheduling-context donation, without `canRead sc`. -/
theorem xps_sendIpc_calldon_rr (aag : PASX L) (l : L) (p e d r sc : ObjRef) (hp : aag.canRead p) (hd : aag.canRead d)
    (block : Bool) (badge : Badge) (cg cgr : Bool) (hg : cg = true ∨ cgr = true) :
    ReadsRespectsX aag l (fun σ => PasRefined aag σ ∧ XcdHead aag p e d r cg sc σ)
      (sendIpc block true badge cg cgr true p e : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨-, xs, -, hk, -⟩ := hs.2.xfer
  have hscr := xps_canRead_sc hs.1 hk (hs.2.owns xs hk) hp
  exact xcd_sendIpc_calldon_rr aag l p e d r sc hp hd hscr block badge cg cgr hg s t hI hA hs.2 ht.2 x hx y hy

/-- Receive from a waiting sender that donates its scheduling context, without `canRead sc`. -/
theorem xps_receiveIpc_sc_rr (aag : PASX L) (l : L) (p e d sc : ObjRef) (pl : SenderPayload) (hd : aag.canRead d)
    (badge : Badge) (R : CapRights) (block : Bool) :
    ReadsRespectsX aag l (fun σ => PasRefined aag σ ∧ XrdScHead aag p e d pl sc σ)
      (receiveIpc p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨-, xs, -, hk, -⟩ := hs.2.xfer
  have hscr := xps_canRead_sc hs.1 hk (hs.2.sender xs hk).2 hd
  exact xrd_receiveIpc_sc_rr aag l p e d sc pl hd hscr badge R block s t hI hA hs.2 ht.2 x hx y hy

/-- Receive from a waiting caller that donates its scheduling context, without `canRead sc`. -/
theorem xps_receiveIpc_calldon_rr (aag : PASX L) (l : L) (p e d r sc : ObjRef) (pl : SenderPayload) (hd : aag.canRead d)
    (badge : Badge) (R m : CapRights) (block : Bool) :
    ReadsRespectsX aag l (fun σ => PasRefined aag σ ∧ XrdCallHead aag p e d r pl sc σ)
      (receiveIpc p (.endpointCap e badge R) block (.replyCap r m) : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨-, xs, -, hk, -⟩ := hs.2.xfer
  have hscr := xps_canRead_sc hs.1 hk (hs.2.sender xs hk).2 hd
  exact xrd_receiveIpc_calldon_rr aag l p e d r sc pl hd hscr badge R m block s t hI hA hs.2 ht.2 x hx y hy

end

end Fl4Proofs.P4
