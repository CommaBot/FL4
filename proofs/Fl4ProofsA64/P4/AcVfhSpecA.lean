/-
P4 (DESIGN.md §9), S0-delta, AArch64: **`VfhSpecA`, the spec-only fault / timeout handler validity invariant**, and the
authority it gives.

`fl4SendFaultIpc` / `fl4HandleTimeout` (and l4v's `send_fault_ipc`) use a TCB's fault or timeout handler cap without
testing its rights: the test is made when the cap is installed (`checkHandlerEp`: `validFaultHandler`, an endpoint cap
with `AllowSend ∧ (AllowGrant ∨ AllowGrantReply)`, or null). For the integrity proof of a kernel-sent fault (S3: the
current thread's fault, β2 of the timeout fault of a replied-to thread with a receiver waiting at the handler endpoint) the
sender needs `syncSend` over the handler endpoint, which the handler cap confers exactly when it has `AllowSend`.

* `VfhSpecA σ`: every TCB's fault and timeout handler is `validFaultHandler`. **[W]**: not yet derived from the entry
  record. The A64 P3 record has no such field (the A64 P1 files carry only the typed-kind fact `vfh_tk`; x86 has `VfhAll` /
  `JEntryAt.vfh`). The tag goes away when the P3 line `VfhA` lands and `JStage3EntryA ⇒ VfhSpecA` is bridged.
* `VfhSpecA.timeout_sendEdge` / `.fault_sendEdge`: under `PasRefined`, a TCB whose handler cap is an endpoint cap has the
  edge `(objAbs t, syncSend, objAbs ep)` in the policy (`StateObjsToPolicy.caps` on the TCB's own slot).

No other premises. New module.
-/
import Fl4ProofsA64.P4.AcDefs

namespace Fl4ProofsA64.P4

open Fl4SpecA64
open Classical

noncomputable section

variable {L Z : Type}

/-- **[W]** Every TCB's fault and timeout handler is valid (null, or an endpoint cap with send and grant / grant-reply
rights): l4v `valid_tcb`'s `valid_fault_handler`. -/
def VfhSpecA (σ : State Z) : Prop :=
  ∀ t x, σ.kheap t = some (.tcb x) → validFaultHandler x.tcbFaultHandler ∧ validFaultHandler x.tcbTimeoutHandler

/-- A valid handler that is an endpoint cap has the send right. -/
theorem validFaultHandler_send {c : Cap} {ep : ObjRef} {b : Badge} {r : CapRights}
    (hv : validFaultHandler c) (hc : c = .endpointCap ep b r) : AllowSend ∈ r := by
  subst hc
  rcases hv with ⟨-, h, -⟩ | h
  · exact h
  · cases h

/-- The edge a handler endpoint cap held in a TCB slot gives its TCB: `syncSend` over the endpoint, from the send right. -/
theorem sendEdge_of_cap {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {sl : CslotPtr} {ep : ObjRef}
    {b : Badge} {r : CapRights} (hc : capsOfState σ sl = some (.endpointCap ep b r)) (hs : AllowSend ∈ r) :
    (aag.objAbs sl.1, .syncSend, aag.objAbs ep) ∈ aag.policy :=
  hp.objs sl.1 .syncSend ep
    (StateObjsToPolicy.caps sl (.endpointCap ep b r) ep .syncSend hc (by simp [objRefsAc, objRefs])
      (by simp [capAuthConferred, capRightsToAuth, AllowSend] at hs ⊢; simp [hs]))

theorem tcbCnodeMap_timeout (x : Tcb) : tcbCnodeMap x (tcbCnodeIndex 4) = some x.tcbTimeoutHandler := by
  have h1 : ¬ tcbCnodeIndex 4 = tcbCnodeIndex tcbHighVSpaceSlot := by unfold tcbHighVSpaceSlot; decide
  have h2 : ¬ tcbCnodeIndex 4 = tcbCnodeIndex tcbStage2Slot := by unfold tcbStage2Slot; decide
  simp [tcbCnodeMap, Function.update_apply, h1, h2]

theorem tcbCnodeMap_fault (x : Tcb) : tcbCnodeMap x (tcbCnodeIndex 3) = some x.tcbFaultHandler := by
  have h1 : ¬ tcbCnodeIndex 3 = tcbCnodeIndex tcbHighVSpaceSlot := by unfold tcbHighVSpaceSlot; decide
  have h2 : ¬ tcbCnodeIndex 3 = tcbCnodeIndex tcbStage2Slot := by unfold tcbStage2Slot; decide
  have h3 : ¬ tcbCnodeIndex 3 = tcbCnodeIndex 4 := by decide
  simp [tcbCnodeMap, Function.update_apply, h1, h2, h3]

/-- The timeout handler of a TCB, read through its slot (`getTcbTimeoutHandlerPtr`). -/
theorem capsOfState_timeout {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    capsOfState σ (getTcbTimeoutHandlerPtr t) = some x.tcbTimeoutHandler := by
  simp only [capsOfState, getTcbTimeoutHandlerPtr, hk, capOf]
  exact tcbCnodeMap_timeout x

/-- The fault handler of a TCB, read through its slot (`getTcbFaultHandlerPtr`). -/
theorem capsOfState_fault {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    capsOfState σ (getTcbFaultHandlerPtr t) = some x.tcbFaultHandler := by
  simp only [capsOfState, getTcbFaultHandlerPtr, hk, capOf]
  exact tcbCnodeMap_fault x

/-- **A timeout handler endpoint is sendable by its TCB's label** (S3 β2). -/
theorem VfhSpecA.timeout_sendEdge {aag : PASA L} {σ : State Z} (hv : VfhSpecA σ) (hp : PasRefined aag σ) {t : ObjRef}
    {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {ep : ObjRef} {b : Badge} {r : CapRights}
    (he : x.tcbTimeoutHandler = .endpointCap ep b r) :
    (aag.objAbs t, .syncSend, aag.objAbs ep) ∈ aag.policy :=
  sendEdge_of_cap hp (sl := getTcbTimeoutHandlerPtr t) (by rw [capsOfState_timeout hk, he])
    (validFaultHandler_send (hv t x hk).2 he)

/-- **A fault handler endpoint is sendable by its TCB's label** (S3, `handleFault`). -/
theorem VfhSpecA.fault_sendEdge {aag : PASA L} {σ : State Z} (hv : VfhSpecA σ) (hp : PasRefined aag σ) {t : ObjRef}
    {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {ep : ObjRef} {b : Badge} {r : CapRights}
    (he : x.tcbFaultHandler = .endpointCap ep b r) :
    (aag.objAbs t, .syncSend, aag.objAbs ep) ∈ aag.policy :=
  sendEdge_of_cap hp (sl := getTcbFaultHandlerPtr t) (by rw [capsOfState_fault hk, he])
    (validFaultHandler_send (hv t x hk).1 he)

end

end Fl4ProofsA64.P4
