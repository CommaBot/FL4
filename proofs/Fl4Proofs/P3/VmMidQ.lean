/-
P3 (line mmuAD, Stage 3, `VMidF` producer, plan part (i), first leaves; spec only): **the virtualization leaves of the
first-phase invocation keep `CQ`** (XTopJointMidRunQ: `ct` current and runnable without a fault, in no ready queue, no
switch to it pending).

`qV` and `ctV ct` are kept by the VCPU reads and writes, the guest-table walks and stores, `guestUnmap`,
`ioPortRevoke`, every EPT invocation, and every VCPU invocation but SetTCB (whose detach reports to the old thread:
not here).

No named premise. New file.
-/
import Fl4Proofs.P3.XTopJointMidRunQ
import Fl4Proofs.P3.VmDelFinSpec
open Classical

namespace Fl4Proofs.P3.MidRun
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.Vs

noncomputable section

/-! ## Reads -/

theorem qv_getVcpu (v : ObjRef) : QV (getVcpu (Z := Unit) v) := fk_of_keepSt (keepSt_getVcpu v)

theorem qv_getEpt (p : ObjRef) : QV (getEpt (Z := Unit) p) := fk_of_keepSt (keepSt_getEpt p)

theorem kf_getVcpu {ct : ObjRef} (v : ObjRef) : KF ct (getVcpu (Z := Unit) v) := fk_of_keepSt (keepSt_getVcpu v)

theorem kf_getEpt {ct : ObjRef} (p : ObjRef) : KF ct (getEpt (Z := Unit) p) := fk_of_keepSt (keepSt_getEpt p)

/-! ## Arch object writes -/

theorem kf_setArchObj {ct : ObjRef} (p : ObjRef) (a : ArchKernelObj) :
    KF ct (setObject (Z := Unit) p (.archObj a)) :=
  kf_setObject_nt p _ fun _ h => nomatch h

theorem qv_vcpuUpdate (v : ObjRef) (g : VcpuState → VcpuState) : QV (vcpuUpdate (Z := Unit) v g) :=
  fk_vcpuUpdate (fun _ _ => qv_setObject _ _) v g

theorem kf_vcpuUpdate {ct : ObjRef} (v : ObjRef) (g : VcpuState → VcpuState) :
    KF ct (vcpuUpdate (Z := Unit) v g) :=
  fk_vcpuUpdate (fun p a => kf_setArchObj p a) v g

theorem fk_storeGuestEntry {β : Type} {f : State Unit → β}
    (hs : ∀ p (a : ArchKernelObj), FK f (setObject (Z := Unit) p (.archObj a)))
    (p : ObjRef) (i : BitVec 9) (e : Word) : FK f (storeGuestEntry (Z := Unit) p i e) := by
  unfold storeGuestEntry
  exact dk_bind (fk_of_keepSt (keepSt_getEpt p)) fun _ => hs _ _

theorem qv_storeGuestEntry (p : ObjRef) (i : BitVec 9) (e : Word) : QV (storeGuestEntry (Z := Unit) p i e) :=
  fk_storeGuestEntry (fun _ _ => qv_setObject _ _) p i e

theorem kf_storeGuestEntry {ct : ObjRef} (p : ObjRef) (i : BitVec 9) (e : Word) :
    KF ct (storeGuestEntry (Z := Unit) p i e) :=
  fk_storeGuestEntry (fun p a => kf_setArchObj p a) p i e

theorem qv_guestUnmap (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    QV (guestUnmap (Z := Unit) asid gpa ptr level table) :=
  fk_guestUnmap (fun _ _ => qv_setObject _ _) asid gpa ptr level table

theorem kf_guestUnmap {ct : ObjRef} (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    KF ct (guestUnmap (Z := Unit) asid gpa ptr level table) :=
  fk_guestUnmap (fun p a => kf_setArchObj p a) asid gpa ptr level table

theorem qv_ioPortRevoke (c : ArchCap) : QV (ioPortRevoke (Z := Unit) c) :=
  fk_ioPortRevoke (fun _ _ => qv_setObject _ _) c

theorem kf_ioPortRevoke {ct : ObjRef} (c : ArchCap) : KF ct (ioPortRevoke (Z := Unit) c) :=
  fk_ioPortRevoke (fun p a => kf_setArchObj p a) c

/-! ## The EPT and VCPU invocations -/

/-- An EPT invocation keeps what arch object writes, `set_cap` and the ASID pool store keep. -/
theorem fk_performEptInvocation {β : Type} {f : State Unit → β}
    (hs : ∀ p (a : ArchKernelObj), FK f (setObject (Z := Unit) p (.archObj a)))
    (hc : ∀ c sl, FK f (setCap (Z := Unit) c sl)) (hg : ∀ sl, FK f (getCap (Z := Unit) sl))
    (hp : ∀ p a b, FK f (storeAsidPoolEntry (Z := Unit) p a b))
    (i : EptInvocation) : FK f (performEptInvocation (Z := Unit) i) := by
  cases i with
  | tableMap ptr level slot tbl i asid gpa =>
    unfold performEptInvocation
    exact dk_bind (fk_storeGuestEntry hs _ _ _) fun _ => hc _ _
  | tableUnmap ptr level mapped slot =>
    unfold performEptInvocation
    cases mapped with
    | none => exact dk_pure _
    | some m =>
      obtain ⟨asid, gpa⟩ := m
      exact dk_bind (fk_guestUnmap hs _ _ _ _ _) fun _ =>
        dk_bind (fk_of_keepSt (keepSt_getEpt _)) fun _ => dk_bind (hs _ _) fun _ => hc _ _
  | frameMap newCap slot tbl i entry =>
    unfold performEptInvocation
    exact dk_bind (hc _ _) fun _ => fk_storeGuestEntry hs _ _ _
  | frameUnmap cap slot =>
    unfold performEptInvocation
    cases cap
    case pageCap dev p R _ sz m =>
      cases m with
      | none => exact dk_pure _
      | some m =>
        obtain ⟨asid, gpa⟩ := m
        exact dk_bind (dk_when _ (fk_guestUnmap hs _ _ _ _ _)) fun _ => hc _ _
    all_goals exact fun _ _ h => h.elim
  | poolAssign asid pool slot =>
    unfold performEptInvocation
    refine dk_bind (hg _) fun c => ?_
    split
    · exact dk_bind (hc _ _) fun _ => hp _ _ _
    · exact fun _ _ h => h.elim

theorem qv_performEptInvocation (i : EptInvocation) : QV (performEptInvocation (Z := Unit) i) :=
  fk_performEptInvocation (fun _ _ => qv_setObject _ _) (fun _ _ => qv_setCap _ _) (fun _ => qv_getCap _)
    (fun _ _ _ => qv_storeAsidPoolEntry _ _ _) i

theorem kf_performEptInvocation {ct : ObjRef} (i : EptInvocation) :
    KF ct (performEptInvocation (Z := Unit) i) :=
  fk_performEptInvocation (fun p a => kf_setArchObj p a) (fun _ _ => by kf_auto) (fun _ => by kf_auto)
    (fun _ _ _ => kf_storeAsidPoolEntry _ _ _) i

/-- The VCPU invocation is not SetTCB. -/
def VcpuNotSetTcb : VcpuInvocation → Prop
  | .setTcb _ _ => False
  | _ => True

/-- A VCPU invocation but SetTCB keeps what arch object writes and `set_cap` keep. -/
theorem fk_performVcpuInvocationF {β : Type} {f : State Unit → β}
    (hs : ∀ p (a : ArchKernelObj), FK f (setObject (Z := Unit) p (.archObj a)))
    (hc : ∀ c sl, FK f (setCap (Z := Unit) c sl))
    (i : VcpuInvocation) (hi : VcpuNotSetTcb i) : FK f (performVcpuInvocationF (Z := Unit) i) := by
  have hu : ∀ v g, FK f (vcpuUpdate (Z := Unit) v g) := fk_vcpuUpdate hs
  have hv : ∀ v, FK f (getVcpu (Z := Unit) v) := fun v => fk_of_keepSt (keepSt_getVcpu v)
  cases i with
  | setTcb v t => exact absurd hi id
  | writeRegisters v vals => unfold performVcpuInvocationF; exact dk_bind (hu _ _) fun _ => dk_pure _
  | flushTlb v => unfold performVcpuInvocationF; exact dk_pure _
  | readVmcs v g => unfold performVcpuInvocationF; exact dk_bind (hv _) fun _ => dk_pure _
  | writeVmcs v g val => unfold performVcpuInvocationF; exact dk_bind (hu _ _) fun _ => dk_pure _
  | readVmcb v off n => unfold performVcpuInvocationF; exact dk_bind (hv _) fun _ => dk_pure _
  | writeVmcb v off val => unfold performVcpuInvocationF; exact dk_bind (hu _ _) fun _ => dk_pure _
  | readMsr v m => unfold performVcpuInvocationF; exact dk_bind (hv _) fun _ => dk_pure _
  | readVmxMisc => unfold performVcpuInvocationF; exact dk_pure _
  | writeMsr v m val => unfold performVcpuInvocationF; exact dk_bind (hu _ _) fun _ => dk_pure _
  | enableIoPort v lo hi c slot =>
    unfold performVcpuInvocationF ioPortSetOwner
    refine dk_bind (fk_ioPortRevoke hs _) fun _ => dk_bind ?_ fun _ => dk_bind (hu _ _) fun _ => dk_pure _
    split
    · exact hc _ _
    · exact dk_pure _
  | disableIoPort v lo hi => unfold performVcpuInvocationF; exact dk_bind (hu _ _) fun _ => dk_pure _

theorem qv_performVcpuInvocationF (i : VcpuInvocation) (hi : VcpuNotSetTcb i) :
    QV (performVcpuInvocationF (Z := Unit) i) :=
  fk_performVcpuInvocationF (fun _ _ => qv_setObject _ _) (fun _ _ => qv_setCap _ _) i hi

theorem kf_performVcpuInvocationF {ct : ObjRef} (i : VcpuInvocation) (hi : VcpuNotSetTcb i) :
    KF ct (performVcpuInvocationF (Z := Unit) i) :=
  fk_performVcpuInvocationF (fun p a => kf_setArchObj p a) (fun _ _ => by kf_auto) i hi

/-- **Every EPT invocation keeps `CQ`.** -/
theorem pq_performEptInvocation {ct : ObjRef} (i : EptInvocation) :
    PQ ct (performEptInvocation (Z := Unit) i) :=
  pq_of (kf_performEptInvocation i) (qk_of_qv (qv_performEptInvocation i))

/-- **Every VCPU invocation but SetTCB keeps `CQ`.** -/
theorem pq_performVcpuInvocationF {ct : ObjRef} (i : VcpuInvocation) (hi : VcpuNotSetTcb i) :
    PQ ct (performVcpuInvocationF (Z := Unit) i) :=
  pq_of (kf_performVcpuInvocationF i hi) (qk_of_qv (qv_performVcpuInvocationF i hi))

end

end Fl4Proofs.P3.MidRun
