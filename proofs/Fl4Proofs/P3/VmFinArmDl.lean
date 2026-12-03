/-
P3 (line mmuAD, Wave 3 finish-fact families, step (c)): the domain list (`dlV`, SpecInvDomF) across the arms of the
extended dispatcher `fl4PerformInvocationVF` (spec only): `capDeleteVF` / `capRevokeVF` by the generalised loops
(P3/VmFinGenDl) at `finaliseCapVF` (P3/VmFinFamDl), the VM hooks, and the native arms. `dle_fl4PerformVF` has the native
`dle_fl4Perform`'s statement (every perform but the Domain invocation's). No named premise.
-/
import Fl4Proofs.P3.VmFinGenDl
import Fl4Proofs.P3.VmFinFamDl
import Fl4Proofs.P3.SpecInvDomE
import Fl4Proofs.P3.SpecInvFbK
import Fl4Proofs.P3.DelVF
open Classical

namespace Fl4Proofs.P3.SInvDom
open Fl4Spec Fl4Proofs.P3

noncomputable section

set_option maxHeartbeats 8000000

theorem dl_capDeleteVF (sl : CslotPtr) : DLE (capDeleteVF (Z := Unit) sl) := by
  rw [← capDeleteG_vf]; exact dl_capDeleteG dl_finaliseCapVF sl
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_capDeleteVF _)

theorem dl_capRevokeVF (sl : CslotPtr) : DLE (capRevokeVF (Z := Unit) sl) := by
  rw [← capRevokeG_vf]; exact dle_capRevokeG dl_capDeleteVF sl
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_capRevokeVF _)

macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_vcpuDetachF _)
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_vmReportF _ _)
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_guestUnmapV _ _ _ _ _)
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_ioPortRevokeV _)
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_vcpuUpdateV _ _)
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_getVcpuV _)

theorem dl_installTcbCapVF (t : ObjRef) (sl : CslotPtr) (n : Nat) (o : Option (Cap × CslotPtr)) :
    DLE (installTcbCapVF (Z := Unit) t sl n o) := by
  unfold installTcbCapVF; dl_auto
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_installTcbCapVF _ _ _ _)

theorem dl_installTcbFrameCapVF (t : ObjRef) (sl : CslotPtr) (b : Option (VSpaceRef × Option (Cap × CslotPtr))) :
    DLE (installTcbFrameCapVF (Z := Unit) t sl b) := by
  unfold installTcbFrameCapVF; dl_auto
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_installTcbFrameCapVF _ _ _)

theorem dl_invokeTcbVF (i : TcbInvocation) : DLE (invokeTcbVF (Z := Unit) i) := by
  cases i <;> unfold invokeTcbVF <;> dl_auto
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_invokeTcbVF _)

theorem dl_sendSignalVF (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (bd : Badge) :
    DL (sendSignalVF (Z := Unit) onCore remoteCur n bd) := by
  unfold sendSignalVF vmSignalCompletes getTcbVcpu vmFullReply; dl_auto
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_sendSignalVF _ _ _ _)

theorem dl_fl4InvokeUntypedV (ui : UntypedInvocation) : DLE (fl4InvokeUntypedV (Z := Unit) ui) := by
  unfold fl4InvokeUntypedV setVcpu; dl_auto
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_fl4InvokeUntypedV _)

theorem dl_performVcpuInvocationF (i : VcpuInvocation) : DL (performVcpuInvocationF (Z := Unit) i) := by
  cases i <;> unfold performVcpuInvocationF <;> (try unfold associateVcpuTcbF) <;> (try unfold ioPortSetOwner) <;>
    dl_auto
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_performVcpuInvocationF _)

theorem dl_performEptInvocation (i : EptInvocation) : DL (performEptInvocation (Z := Unit) i) := by
  cases i <;> unfold performEptInvocation <;> (try unfold storeGuestEntry) <;> dl_auto
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_performEptInvocation _)

theorem dl_invokeSetEptRootF (i : SetEptRootInvocation) : DLE (invokeSetEptRootF (Z := Unit) i) := by
  unfold invokeSetEptRootF; dl_auto
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_invokeSetEptRootF _)

theorem dl_performFrameBatchVF (b : Fl4FrameBatchInvocation) : DL (performFrameBatchVF (Z := Unit) b) := by
  intro σ x hx
  have hik : ∀ {α : Type} {m : NonDet (State Unit) α}, DL m → SInv.IK (fun s => dlV s = dlV σ) m :=
    fun h s hs y hy => (h s y hy).trans hs
  exact SInv.ik_performFrameBatchWith (P := fun s => dlV s = dlV σ) (del := capDeleteVF) (b := b)
    (fun w => SInv.ik_fbEntryWith b w (fun _ => hik (dl_fbEntry b w)) (hik (dl_lookupTargetSlot' _ _ _))
      (fun sl => hik (dl_getCap sl))
      (fun _ _ _ _ _ _ _ => SInv.ik_fbDeferDelete _ _ _ _ _ _ _ _ (fun _ => hik (dl_unmapPageUnflushed _ _ _ _))
        (hik (dl_setCap _ _)))
      (fun sl => hik (dl_capDeleteVF sl)))
    (hik (dl_flushAll _ _)) σ rfl x hx
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_performFrameBatchVF _)

/-- **The extended dispatcher keeps the domain list** but at the Domain invocation. -/
theorem dle_fl4PerformVF (onCore remoteCur : ObjRef → Bool) (blk call don : Bool) (inv : Fl4InvocationV)
    (h : ∀ d, inv ≠ .base (.invokeDomain d)) :
    DLE (fl4PerformInvocationVF (Z := Unit) onCore remoteCur blk call don inv) := by
  cases inv with
  | base b =>
    cases b
    case invokeUntyped i => simp only [fl4PerformInvocationVF]; dl_auto
    case invokeNotification n bd => simp only [fl4PerformInvocationVF, withoutPreemption]; dl_auto
    case invokeTCB i => exact dl_invokeTcbVF i
    case invokeCNode i =>
      simp only [fl4PerformInvocationVF]
      cases i <;> simp only [invokeCnodeVF] <;> dl_auto
    case invokeArchObject i =>
      cases i with
      | frameBatch b => simp only [fl4PerformInvocationVF]; dl_auto
      | _ => exact dle_fl4Perform _ _ _ _ fun _ e => by cases e
    case invokeDomain d => exact absurd rfl (h d)
    all_goals exact dle_fl4Perform _ _ _ _ fun _ e => by cases e
  | vcpu i => simp only [fl4PerformInvocationVF]; dl_auto
  | ept i => simp only [fl4PerformInvocationVF]; dl_auto
  | setEptRoot i => simp only [fl4PerformInvocationVF]; dl_auto

end

end Fl4Proofs.P3.SInvDom
