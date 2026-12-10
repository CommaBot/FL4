/-
P4 (DESIGN.md §9), confidentiality **C5, `handleFault`** (l4v `handle_fault_reads_respects`), the non-arch part, on `State Z`.

`handleFault t f`: the thread's fault handler cap (slot `(t, tcbCnodeIndex 3)`, the thread's own TCB), its scheduling context, then `sendFaultIpc` (a null cap: nothing is sent and `handleNoFault` sets the thread inactive; an endpoint cap:
`threadSet (tcbFault := some f)` then `sendIpc true false …`).
* `handleFault_null_rr` (`FhNull`: the handler is the null cap): one outcome, `blockStep σ t x .inactive` (`setThreadState_block_eq`), related by `blockStep_equiv`.
* `handleFault_ep_rr` (`FhEp`: the handler is an endpoint cap on `e` and `sendIpc` finds **no receiver** in the state after the fault is written: `NoPartnerPre`): `sendIpc` is `noPartner_rr`, run from the states with the fault written.

**Out of scope, [S]**: a receiver already waiting on `e` (the fault transfer, `ConfFaultTransfer`, is `State Unit`: C5 Slice A3), and a handler cap that is neither null nor an endpoint (`sendFaultIpc` fails there: `TopInv` carries the single-state invariant that it is one of the two);
`handleHypervisorFault` reads the ESR (`doMachineOp getESR`, not in `EquivMachine`): `[S/C6]`. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSendTop
import Fl4ProofsA64.P4.ConfSysFront
import Fl4ProofsA64.P4.AcVfhBridgeA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {Z : Type} [StateExt Z] [ExtView Z]

/-- The thread has a TCB whose fault handler is the null cap. -/
def FhNull (t : ObjRef) (σ : State Z) : Prop := ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbFaultHandler = .nullCap

/-- The thread has a TCB whose fault handler is an endpoint cap on `e`, and `sendIpc` finds no receiver once the fault `f` is written. -/
def FhEp (aag : PASA L) (t e : ObjRef) (f : Fault) (σ : State Z) : Prop :=
  ∃ x b r, σ.kheap t = some (.tcb x) ∧ x.tcbFaultHandler = .endpointCap e b r ∧
    NoPartnerPre aag t e true (updK σ t (.tcb { x with tcbFault := some f }))

theorem handleFault_null_eq {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (hn : x.tcbFaultHandler = .nullCap)
    (f : Fault) : handleFault (Z := Z) t f σ = ({((), blockStep σ t x .inactive)}, False) := by
  have hc : tcbCnodeMap x (tcbCnodeIndex 3) = some Cap.nullCap := by rw [tcbCnodeMap_fh, hn]
  unfold handleFault
  rw [nd_pure_bind']
  unfold getTcbFaultHandlerPtr
  rw [nd_bind_one (getCap_tcb_eqAD hk hc), nd_bind_one (threadGet_eqAD _ hk)]
  have h0 : sendFaultIpc (Z := Z) t .nullCap f (decide (x.tcbSchedContext ≠ none)) = pure false := rfl
  rw [h0, nd_pure_bind']
  unfold NonDet.unless handleNoFault
  rw [if_neg (by decide)]
  rw [nd_bind_one (setThreadState_block_eq hk (by decide))]
  rfl

theorem handleFault_null_rr (aag : PASA L) (l : L) (t : ObjRef) (f : Fault) :
    ReadsRespects aag l (FhNull t) (handleFault (Z := Z) t f) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => blockStep σ t (tcbAt σ t) .inactive) (fun σ h => ?_) (fun s s' hI hA hs hs' => ?_)
  · obtain ⟨x, hk, hn⟩ := h
    rw [handleFault_null_eq hk hn f]
    simp [tcbAt, hk]
  · obtain ⟨x, hk, -⟩ := hs
    obtain ⟨y, hk', -⟩ := hs'
    simp only [tcbAt, hk, hk']
    exact blockStep_equiv hI hA .inactive hk hk'

theorem handleFault_ep_mem {σ : State Z} {t e : ObjRef} {x : Tcb} {b : Badge} {r : CapRights} (hk : σ.kheap t = some (.tcb x))
    (hep : x.tcbFaultHandler = .endpointCap e b r) (f : Fault) {z : Unit × State Z} (hz : z ∈ (handleFault (Z := Z) t f σ).1) :
    ∃ y ∈ (sendIpc (Z := Z) true false b (decide (Rights.allowGrant ∈ r)) (decide (Rights.allowGrantReply ∈ r))
      (decide (x.tcbSchedContext ≠ none)) t e (updK σ t (.tcb { x with tcbFault := some f }))).1, z.2 = y.2 := by
  have hc : tcbCnodeMap x (tcbCnodeIndex 3) = some (Cap.endpointCap e b r) := by rw [tcbCnodeMap_fh, hep]
  unfold handleFault at hz
  rw [nd_pure_bind'] at hz
  unfold getTcbFaultHandlerPtr at hz
  rw [nd_bind_one (getCap_tcb_eqAD hk hc), nd_bind_one (threadGet_eqAD _ hk)] at hz
  obtain ⟨y1, hy1, hz1⟩ := bind_mem hz
  obtain ⟨y2, hy2, hy3⟩ := bind_mem (show y1 ∈ ((threadSet (fun tcb => { tcb with tcbFault := some f }) t >>= fun _ =>
      (sendIpc true false b (decide (Rights.allowGrant ∈ r)) (decide (Rights.allowGrantReply ∈ r)) (decide (x.tcbSchedContext ≠ none)) t e >>=
        fun _ => (return true : SMonad Z Bool))) σ).1 from hy1)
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

theorem handleFault_ep_rr (aag : PASA L) (l : L) {t e : ObjRef} (hown : aag.objAbs t = aag.subject) (f : Fault) :
    ReadsRespects aag l (FhEp aag t e f) (handleFault (Z := Z) t f) := by
  intro s s' hI hA hs hs' z hz z' hz'
  obtain ⟨x, b, r, hk, hep, hn⟩ := hs
  obtain ⟨x', b', r', hk', hep', hn'⟩ := hs'
  have ex : x' = x := by
    have := tcb_eq_owned aag l hI hA hown
    rw [hk, hk'] at this
    exact (KernelObject.tcb.inj (Option.some.inj this)).symm
  subst ex
  rw [hep] at hep'
  obtain ⟨-, rfl, rfl⟩ := Cap.endpointCap.inj hep'
  obtain ⟨y, hy, ey⟩ := handleFault_ep_mem hk hep f hz
  obtain ⟨y', hy', ey'⟩ := handleFault_ep_mem hk' hep f hz'
  have H := noPartner_rr aag l true false b (decide (Rights.allowGrant ∈ r)) (decide (Rights.allowGrantReply ∈ r))
    (decide (x'.tcbSchedContext ≠ none)) t e _ _ (hI.write_same t (NonArch.tcb _)) (hA.write_same t (NonArch.tcb _)) hn hn' y hy y' hy'
  rw [ey, ey']
  exact ⟨rfl, H.2⟩

end

end Fl4ProofsA64.P4
