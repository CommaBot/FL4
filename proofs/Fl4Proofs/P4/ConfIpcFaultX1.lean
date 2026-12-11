/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I7: `handle_fault` without a waiting handler** (port of the A64
`ConfHandleFault`, l4v `handle_fault_reads_respects`): a null handler cap leaves the thread inactive (`xfh_null_rr`); an endpoint
handler with no receiver writes the fault and queues the thread (`xfh_ep_rr`). **[S]** (scope): a receiver already waiting on the
handler endpoint (the fault transfer) is not covered, nor is a handler cap that is neither null nor an endpoint. The faulting
thread of `xfh_ep_rr` is the subject's. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcSendTopX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xfh_getHandler {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    getCap (Z := DetExt) (t, tcbCnodeIndex 3) σ = ({(x.tcbFaultHandler, σ)}, False) := by
  unfold getCap
  dsimp only
  rw [nd_bind_one (getObject_eq hk)]
  dsimp only
  rw [nd_pure_bind']
  have : tcbCnodeMap x (tcbCnodeIndex 3) = some x.tcbFaultHandler := by
    unfold tcbCnodeMap
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
  rw [this]; rfl

/-- The thread has a TCB whose fault handler is the null cap. -/
def XfhNull (t : ObjRef) (σ : State DetExt) : Prop := ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbFaultHandler = .nullCap

theorem xfh_null_eq {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (hn : x.tcbFaultHandler = .nullCap)
    (f : Fault) : handleFault (Z := DetExt) t f σ = ({((), xbl_blockStep σ t x .inactive)}, False) := by
  unfold handleFault
  rw [nd_pure_bind']
  unfold getTcbFaultHandlerPtr
  rw [nd_bind_one (xfh_getHandler hk), nd_bind_one (threadGet_eq _ hk), hn]
  have h0 : sendFaultIpc (Z := DetExt) t .nullCap f (decide (x.tcbSchedContext ≠ none)) = pure false := rfl
  rw [h0, nd_pure_bind']
  unfold NonDet.unless handleNoFault
  rw [if_neg (by decide)]
  rw [nd_bind_one (xbl_setThreadState_block_eq hk (ts := .inactive) rfl)]
  rfl

theorem xfh_null_rr (aag : PASX L) (l : L) (t : ObjRef) (f : Fault) :
    ReadsRespectsX aag l (XfhNull t) (handleFault t f : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xbl_blockStep σ t (xix_tcbD σ t) .inactive) (fun σ h => ?_) (fun s s' hI hA hs hs' => ?_)
  · obtain ⟨x, hk, hn⟩ := h
    rw [xfh_null_eq hk hn f, xix_tcbD_eq hk]
  · obtain ⟨x, hk, -⟩ := hs
    obtain ⟨y, hk', -⟩ := hs'
    rw [xix_tcbD_eq hk, xix_tcbD_eq hk']
    exact xbl_blockStep_equiv hI hA .inactive hk hk'

/-- The fault handler is an endpoint cap on `e`, and `sendIpc` finds no receiver once the fault `f` is written. -/
def XfhEp (aag : PASX L) (t e : ObjRef) (f : Fault) (σ : State DetExt) : Prop :=
  ∃ x b r, σ.kheap t = some (.tcb x) ∧ x.tcbFaultHandler = .endpointCap e b r ∧
    XstNoPartnerPre aag t e true (updK σ t (.tcb { x with tcbFault := some f }))

theorem xfh_ep_mem {σ : State DetExt} {t e : ObjRef} {x : Tcb} {b : Badge} {r : CapRights} (hk : σ.kheap t = some (.tcb x))
    (hep : x.tcbFaultHandler = .endpointCap e b r) (f : Fault) {z : Unit × State DetExt}
    (hz : z ∈ (handleFault (Z := DetExt) t f σ).1) :
    ∃ y ∈ (sendIpc (Z := DetExt) true false b (decide (Rights.allowGrant ∈ r)) (decide (Rights.allowGrantReply ∈ r))
      (decide (x.tcbSchedContext ≠ none)) t e (updK σ t (.tcb { x with tcbFault := some f }))).1, z.2 = y.2 := by
  unfold handleFault at hz
  rw [nd_pure_bind'] at hz
  unfold getTcbFaultHandlerPtr at hz
  rw [nd_bind_one (xfh_getHandler hk), nd_bind_one (threadGet_eq _ hk), hep] at hz
  obtain ⟨y1, hy1, hz1⟩ := bind_mem hz
  obtain ⟨y2, hy2, hy3⟩ := bind_mem (show y1 ∈ ((threadSet (fun tcb => { tcb with tcbFault := some f }) t >>= fun _ =>
      (sendIpc true false b (decide (Rights.allowGrant ∈ r)) (decide (Rights.allowGrantReply ∈ r))
        (decide (x.tcbSchedContext ≠ none)) t e >>= fun _ => (pure true : SMonad DetExt Bool))) σ).1 from hy1)
  rw [threadSet_eq _ hk] at hy2
  have e2 : y2 = ((), updK σ t (.tcb { x with tcbFault := some f })) := Set.mem_singleton_iff.mp hy2
  rw [e2] at hy3
  obtain ⟨y4, hy4, hy5⟩ := bind_mem hy3
  have e1 : y1 = (true, y4.2) := pure_mem hy5
  refine ⟨y4, hy4, ?_⟩
  rw [e1] at hz1
  obtain ⟨w, hw, hz2⟩ := bind_mem hz1
  have hw' : w ∈ (NonDet.pure () y4.2).1 := by simpa [NonDet.unless] using hw
  have ew : w = ((), y4.2) := pure_mem hw'
  rw [ew] at hz2
  exact congrArg Prod.snd (pure_mem hz2)

theorem xfh_ep_rr (aag : PASX L) (l : L) {t e : ObjRef} (hown : aag.objAbs t = aag.subject) (f : Fault) :
    ReadsRespectsX aag l (XfhEp aag t e f) (handleFault t f : SMonad DetExt Unit) := by
  intro s s' hI hA hs hs' z hz z' hz'
  obtain ⟨x, b, r, hk, hep, hn⟩ := hs
  obtain ⟨x', b', r', hk', hep', hn'⟩ := hs'
  obtain rfl : x = x' := xix_tcb_eq hI hA (Or.inl (xix_canRead_of_owned hown)) hk hk'
  rw [hep] at hep'
  obtain ⟨-, rfl, rfl⟩ := Cap.endpointCap.inj hep'
  obtain ⟨y, hy, ey⟩ := xfh_ep_mem hk hep f hz
  obtain ⟨y', hy', ey'⟩ := xfh_ep_mem hk' hep f hz'
  have w := xbl_write2 hI hA t (a := .tcb { x with tcbFault := some f }) (b := .tcb { x with tcbFault := some f })
    trivial trivial fun _ => rfl
  have H := xst_noPartner_rr aag l true false b (decide (Rights.allowGrant ∈ r)) (decide (Rights.allowGrantReply ∈ r))
    (decide (x.tcbSchedContext ≠ none)) t e _ _ w.1 w.2 hn hn' y hy y' hy'
  rw [ey, ey']
  exact ⟨rfl, H.2⟩

end

end Fl4Proofs.P4
