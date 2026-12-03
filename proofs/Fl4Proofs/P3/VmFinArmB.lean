/-
P3 (line mmuAD, Wave 3 finish-fact families, step (c)): the `B` bundle (SpecInvFaultTcbsN; `FaultTcbsS` with `NQB`)
across the arms of the extended dispatcher `fl4PerformInvocationVF` (spec only): the TCB and CNode arms over
`capDeleteVF` / `capRevokeVF`, the untyped arm with its VCPU initialisation, the VM signal (`sendSignalVF`: the
`runningVM` target has no fault under `B`, so the report's `Running` keeps it), the frame batch over `capDeleteVF`,
the VCPU, EPT and SetEPTRoot arms. `b_fl4PerformInvocationVF` has the native `b_fl4PerformInvocation`'s statement
(SpecInvFaultTcbsH8) at the extended dispatcher. No named premise.
-/
import Fl4Proofs.P3.VmFinVF2
import Fl4Proofs.P3.SpecInvFaultTcbsH8
import Fl4Proofs.P3.SpecInvFbK
open Classical

namespace Fl4Proofs.P3.SInv
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.VmFin

noncomputable section

set_option maxHeartbeats 4000000

variable {L E K : List ObjRef} {C : ObjRef → Prop}

macro_rules | `(tactic| b_leaf) => `(tactic| with_reducible exact b_capDeleteVF _)
macro_rules | `(tactic| b_leaf) => `(tactic| with_reducible exact b_capRevokeVF _)
macro_rules | `(tactic| b_leaf) => `(tactic| with_reducible exact b_setArchV _ _)
macro_rules | `(tactic| b_leaf) => `(tactic| with_reducible exact b_vcpuDetachF _)
macro_rules | `(tactic| b_leaf) => `(tactic| ((with_reducible refine b_vmReportF _ _ ?_); simp; done))
macro_rules | `(tactic| b_leaf) => `(tactic| with_reducible exact ik_guestUnmapV (fun p a => b_setArchV p a) _ _ _ _ _)
macro_rules | `(tactic| b_leaf) => `(tactic| with_reducible exact ik_ioPortRevokeV (fun v g => b_vcpuUpdateV v g) _)

theorem b_installTcbCapVF (t : ObjRef) (sl : CslotPtr) (n : Nat) (o : Option (Cap × CslotPtr)) :
    BKE L E K C (installTcbCapVF (Z := Unit) t sl n o) := by
  unfold installTcbCapVF; b_autoE
macro_rules | `(tactic| b_leaf) => `(tactic| with_reducible exact b_installTcbCapVF _ _ _ _)

theorem b_installTcbFrameCapVF (t : ObjRef) (sl : CslotPtr) (b : Option (VSpaceRef × Option (Cap × CslotPtr))) :
    BKE L E K C (installTcbFrameCapVF (Z := Unit) t sl b) := by
  unfold installTcbFrameCapVF; b_autoE
macro_rules | `(tactic| b_leaf) => `(tactic| with_reducible exact b_installTcbFrameCapVF _ _ _)

theorem b_invokeTcbVF (i : TcbInvocation) : BKE L E K C (invokeTcbVF (Z := Unit) i) := by
  cases i <;> unfold invokeTcbVF <;> b_autoE

theorem b_invokeCnodeVF (i : CnodeInvocation) : BKE L E K C (invokeCnodeVF (Z := Unit) i) := by
  cases i <;> first | exact b_capRevokeVF _ | exact b_capDeleteVF _ | exact b_invokeCnode _

theorem b_sendSignalVF (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (bd : Badge) :
    BK L E K C (sendSignalVF (Z := Unit) onCore remoteCur n bd) := by
  unfold sendSignalVF vmSignalCompletes getTcbVcpu vmFullReply; b_autoE
  all_goals first | exact b_sendSignal _ _ | simp_all

theorem b_fl4InvokeUntypedV (ui : UntypedInvocation) : BKE L E K C (fl4InvokeUntypedV (Z := Unit) ui) := by
  unfold fl4InvokeUntypedV setVcpu
  refine ike_bind (b_of_gfE fun _ _ => by fg_auto) fun _ => ?_
  b_autoE

theorem b_performVcpuInvocationF (i : VcpuInvocation) : BK L E K C (performVcpuInvocationF (Z := Unit) i) := by
  cases i <;> unfold performVcpuInvocationF <;> (try unfold associateVcpuTcbF) <;> (try unfold ioPortSetOwner) <;>
    b_autoE

theorem b_performEptInvocation (i : EptInvocation) : BK L E K C (performEptInvocation (Z := Unit) i) := by
  cases i <;> unfold performEptInvocation <;> (try unfold storeGuestEntry) <;> b_autoE

theorem b_invokeSetEptRootF (i : SetEptRootInvocation) : BKE L E K C (invokeSetEptRootF (Z := Unit) i) := by
  unfold invokeSetEptRootF; b_autoE

theorem b_performFrameBatchVF (b : Fl4FrameBatchInvocation) : BK L E K C (performFrameBatchVF (Z := Unit) b) := by
  unfold performFrameBatchVF
  refine ik_performFrameBatchWith (fun w => ?_) (by unfold flushAll; b_autoE)
  exact ik_fbEntryWith b w (fun _ => b_fbEntry b w) (b_of_gfE fun _ _ => by fg_auto)
    (fun _ => b_of_gf fun _ _ => by fg_auto)
    (fun _ _ _ _ _ _ _ => ik_fbDeferDelete _ _ _ _ _ _ _ _ (fun va => b_unmapPageUnflushed _ _ va _) (by b_autoE))
    (fun sl => b_capDeleteVF sl)

/-- **The extended dispatcher keeps `B`** (the native `b_fl4PerformInvocation`'s statement). -/
theorem b_fl4PerformInvocationVF (ct : ObjRef) (onCore remoteCur : ObjRef → Bool) (bl call don : Bool)
    (inv : Fl4InvocationV) :
    HKE (fun σ => B [ct] [ct] [ct] (· = ct) σ ∧ NoRpl [ct] σ) (B [ct] [ct] [ct] (· = ct))
      (fl4PerformInvocationVF (Z := Unit) onCore remoteCur bl call don inv) := by
  cases inv with
  | base b =>
    cases b
    case invokeUntyped i =>
      exact hk_pre (hk_of_ik (ike_bind (b_fl4InvokeUntypedV i) fun _ => ike_returnOk _)) fun _ h => h.1
    case invokeNotification n bd =>
      exact hk_pre (hk_of_ik (ike_bind (ike_liftE (b_sendSignalVF onCore remoteCur n bd)) fun _ => ike_returnOk _))
        fun _ h => h.1
    case invokeTCB i => exact hk_pre (hk_of_ik (b_invokeTcbVF i)) fun _ h => h.1
    case invokeCNode i => exact hk_pre (hk_of_ik (ike_bind (b_invokeCnodeVF i) fun _ => ike_returnOk _)) fun _ h => h.1
    case invokeArchObject i =>
      cases i with
      | frameBatch b => exact hk_pre (hk_of_ik (ike_liftE (b_performFrameBatchVF b))) fun _ h => h.1
      | _ => exact b_fl4PerformInvocation ct _ _ _ _
    all_goals exact b_fl4PerformInvocation ct _ _ _ _
  | vcpu i => exact hk_pre (hk_of_ik (ike_liftE (b_performVcpuInvocationF i))) fun _ h => h.1
  | ept i => exact hk_pre (hk_of_ik (ike_liftE (ik_bind (b_performEptInvocation i) fun _ => ik_pure _))) fun _ h => h.1
  | setEptRoot i =>
    exact hk_pre (hk_of_ik (ike_bind (b_invokeSetEptRootF i) fun _ => ike_returnOk _)) fun _ h => h.1

end

end Fl4Proofs.P3.SInv
