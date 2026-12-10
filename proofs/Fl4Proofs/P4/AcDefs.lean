/-
P4 (DESIGN.md §9), S0, x86_64: **the policy abstraction and `integrity` of the extended specification**, instantiating
`Fl4AcBase` (the architecture-independent `PAS`, `Auth` and state-independent clauses) at `Fl4Spec` (x86_64). The twin of
`Fl4ProofsA64/P4/AcDefs`. l4v has **no** X64 access-control proof (`proof/access-control` has ARM, ARM_HYP, AARCH64,
RISCV64 only), so the x86 clauses are FL4 design clauses modelled on the AARCH64 ones; the MCS clauses are as on AArch64
(handoff/a64p8-p4-gate0.md). Clauses are tagged:
* "l4v:" = a transcription of the architecture-independent l4v definition (name given);
* "FL4 MCS design clause" = new, as in `Fl4ProofsA64/P4/AcDefs`;
* "FL4 x86 design clause" = an x86 edge or clause with no l4v counterpart (VCPU binding kept on the VCPU object, EPT,
  I/O ports, the TDX control cap, the per-VCPU I/O denial bitmap).

What is **not** here (S1-S5): EPT walk edges (VT-x phase); `domain_sep_inv`, `silc_inv`; the CDT clause
drops l4v's `cdca_reply` and `cdt_list` as on AArch64. x86 has no GIC, no `armCurrentVcpu`; the VCPU of a thread is the
inverse of `VcpuState.tcb` (`tcbVcpuOf`), so there is no `tcbVcpu` field to guard.

No premises. No [J]/[P]/[W].
-/
import Fl4Spec
import Fl4AcBase
import Fl4Proofs.P4.AcVsDefs

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

/-- The policy abstraction at `Fl4Spec`'s object, IRQ, ASID and domain types. -/
abbrev PASX (L : Type) := PAS L ObjRef Irq Asid Domain

/-- The I/O port labels (ports have no object, so no `objAbs`). A class so that `Integrity` / `PasRefined` keep the A64
argument lists and ported proofs need no edit at call sites. -/
class HasIoAbs (L : Type) where
  ioAbs : IoPort → L

/-! ### Helpers over the state -/

section
variable {Z : Type}

/-- l4v `caps_of_state`: the cap in a CNode or TCB slot. -/
def capsOfState (σ : State Z) (p : CslotPtr) : Option Cap :=
  match σ.kheap p.1 with
  | some ko => capOf ko p.2
  | none => none

/-- l4v `get_tcb` as a function. -/
def tcbOf (σ : State Z) (p : ObjRef) : Option Tcb :=
  match σ.kheap p with
  | some (.tcb t) => some t
  | _ => none

theorem kheap_of_tcbOf {σ : State Z} {p : ObjRef} {t : Tcb} (h : tcbOf σ p = some t) : σ.kheap p = some (.tcb t) := by
  unfold tcbOf at h
  split at h <;> simp_all

/-- l4v `tcb_states_of_state`. -/
def tcbStates (σ : State Z) (p : ObjRef) : Option ThreadState := (tcbOf σ p).map Tcb.tcbState

/-- The VCPU object at `x`, if any (`vcpu_of`; the `VcpuState` of `Fl4Spec.Ext.VirtObj`). -/
def vcpuAt (σ : State Z) (x : ObjRef) : Option VcpuState :=
  match σ.kheap x with
  | some (.archObj (.vcpu v)) => some v
  | _ => none

end

/-! ### Authority conferred by a capability (l4v `cap_auth_conferred`) -/

/-- l4v `cap_rights_to_auth`. -/
def capRightsToAuth (r : CapRights) (sync : Bool) : Set Auth :=
  {a | a = .reset ∨ (a = .receive ∧ Rights.allowRead ∈ r) ∨
    (a = .syncSend ∧ Rights.allowWrite ∈ r ∧ sync = true) ∨
    (a = .notify ∧ Rights.allowWrite ∈ r ∧ sync = false) ∨ Rights.allowGrant ∈ r ∨
    (a = .timerBound ∧ Rights.allowRead ∈ r ∧ sync = false) ∨ (a = .ntfnBind ∧ sync = false) ∨
    (a = .call ∧ Rights.allowGrantReply ∈ r ∧ Rights.allowWrite ∈ r)}

/-- **FL4 MCS design clause**: a reply cap names a Reply *object* (not a thread, no master flag), so it confers
`reply`, and everything with the grant right. l4v: `reply_cap_rights_to_auth`. -/
def replyCapRightsToAuth (r : CapRights) : Set Auth := {a | a = .reply ∨ Rights.allowGrant ∈ r}

/-- l4v `arch_cap_auth_conferred` (the AARCH64 shape, **FL4 x86 design clause** for X64): a page cap's rights give
read / write over the memory it maps; every other arch cap (page tables, PML4, ASID pool / control, VCPU, EPT, I/O port
and I/O port control, TDX control) confers `control`. -/
def archCapAuthConferred : ArchCap → Set Auth
  | .pageCap _ _ r _ _ _ => vspaceCapRightsToAuth r
  | _ => {.control}

/-- l4v `cap_auth_conferred`. The scheduling-context caps confer `control` (**FL4 MCS design clause**: l4v has no
such caps). -/
def capAuthConferred : Cap → Set Auth
  | .nullCap => ∅
  | .untypedCap .. => {.control}
  | .endpointCap _ _ r => capRightsToAuth r true
  | .notificationCap _ _ r => capRightsToAuth (r \ {.allowGrant, .allowGrantReply}) false
  | .replyCap _ r => replyCapRightsToAuth r
  | .cnodeCap .. => {.control}
  | .threadCap _ => {.control}
  | .domainCap => {.control}
  | .schedContextCap .. => {.control}
  | .schedControlCap => {.control}
  | .irqControlCap => {.control}
  | .irqHandlerCap _ => {.control}
  | .zombie .. => {.control}
  | .archObjectCap a => archCapAuthConferred a

/-- l4v `aobj_ref'` (X64 shape): the objects an arch cap names; a page cap names its memory range. -/
def archObjRefsAc : ArchCap → Set ObjRef
  | .pageCap _ p _ _ sz _ => ptrRange p (pageBitsForSize sz)
  | a => {r | aobjRef a = some r}

/-- l4v `obj_refs_ac`: `DomainCap` names every object (l4v's hack, kept). -/
def objRefsAc : Cap → Set ObjRef
  | .domainCap => Set.univ
  | .archObjectCap a => archObjRefsAc a
  | c => objRefs c

/-- l4v `untyped_range`. -/
def untypedRange : Cap → Set ObjRef
  | .untypedCap _ p bits _ => ptrRange p bits
  | _ => ∅

/-- l4v `cap_irqs_controlled`. -/
def capIrqsControlled : Cap → Set Irq
  | .irqControlCap => Set.univ
  | .irqHandlerCap i => {i}
  | _ => ∅

/-- l4v `acap_asid'` shape for X64: the ASIDs an arch cap can affect. **FL4 x86 design clause**: an EPT cap's mapped
ASID is affected like a page table's; a PML4 cap carries only the ASID. -/
def acapAsid : ArchCap → Set Asid
  | .pageCap _ _ _ _ _ md => {a | ∃ v, md = some (a, v)}
  | .pageTableCap _ md => {a | ∃ v, md = some (a, v)}
  | .pageDirectoryCap _ md => {a | ∃ v, md = some (a, v)}
  | .pdPointerTableCap _ md => {a | ∃ v, md = some (a, v)}
  | .pml4Cap _ md => {a | md = some a}
  | .eptCap _ _ md => {a | ∃ v, md = some (a, v)}
  | .asidPoolCap _ base => {x | asidHighBitsOf x = asidHighBitsOf base ∧ x ≠ 0}
  | .asidControlCap => Set.univ
  | _ => ∅

/-- l4v `tcb_st_to_auth`. -/
def tcbStToAuth : ThreadState → Set (ObjRef × Auth)
  | .blockedOnNotification n => {x | x = (n, .receive)}
  | .blockedOnSend ep pl => {x | x = (ep, .syncSend) ∨
      (pl.senderCanGrant = true ∧ (x = (ep, .grant) ∨ x = (ep, .call))) ∨
      (pl.senderCanGrantReply = true ∧ x = (ep, .call))}
  | .blockedOnReceive ep _ pl => {x | x = (ep, .receive) ∨ (pl.receiverCanGrant = true ∧ x = (ep, .grant))}
  | _ => ∅

/-! ### The policy of a state (l4v `state_objs_to_policy`, `state_asids_to_policy`, `state_irqs_to_policy`) -/

section
variable {L Z : Type}

/-- l4v `state_bits_to_policy` / `state_objs_to_policy`: the (object, authority, object) edges the state's caps,
thread states, bound notifications and CDT confer. Constructors tagged as in the module docstring. -/
inductive StateObjsToPolicy (σ : State Z) : ObjRef → Auth → ObjRef → Prop where
  /-- l4v `sbta_caps`. -/
  | caps (ptr : CslotPtr) (cap : Cap) (oref : ObjRef) (a : Auth) :
      capsOfState σ ptr = some cap → oref ∈ objRefsAc cap → a ∈ capAuthConferred cap →
      StateObjsToPolicy σ ptr.1 a oref
  /-- l4v `sbta_untyped`. -/
  | untyped (ptr : CslotPtr) (cap : Cap) (oref : ObjRef) :
      capsOfState σ ptr = some cap → oref ∈ untypedRange cap → StateObjsToPolicy σ ptr.1 .control oref
  /-- l4v `sbta_ts`. -/
  | threadSt (oref oref' : ObjRef) (st : ThreadState) (a : Auth) :
      tcbStates σ oref = some st → (oref', a) ∈ tcbStToAuth st → StateObjsToPolicy σ oref a oref'
  /-- l4v `sbta_bounds`. -/
  | bound (oref oref' : ObjRef) (a : Auth) :
      (∃ t, tcbOf σ oref = some t ∧ t.tcbBoundNotification = some oref') → (a = .receive ∨ a = .reset ∨ a = .timerBound) →
      StateObjsToPolicy σ oref a oref'
  /-- l4v `sbta_cdt` (the `is_transferable` exception is dropped: no transferable reply caps in MCS). -/
  | cdt (slot slot' : CslotPtr) : σ.cdt slot' = some slot → StateObjsToPolicy σ slot.1 .control slot'.1
  /-- l4v `sbta_cdt_transferable`. -/
  | cdtDel (slot slot' : CslotPtr) : σ.cdt slot' = some slot → StateObjsToPolicy σ slot.1 .deleteDerived slot'.1
  /-- l4v `sbta_href` shape, **FL4 x86 design clause**: a TCB bound to a VCPU controls it. On x86 the binding is kept
on the VCPU only (`VcpuState.tcb`); `hrefTcb` is its thread-side edge (`tcbVcpuOf`). -/
  | hrefTcb (t v : ObjRef) : (∃ st, vcpuAt σ v = some st ∧ st.tcb = some t) → StateObjsToPolicy σ t .control v
  /-- **FL4 x86 design clause**: the VCPU side of the binding. -/
  | hrefVcpu (v t : ObjRef) : (∃ st, vcpuAt σ v = some st ∧ st.tcb = some t) → StateObjsToPolicy σ v .control t
  /-- **FL4 MCS design clause**: a scheduling context bound to a thread may be bound to it by its owner
  (`schedBind`, not `control`: donation crosses labels, `control` would force equal labels). -/
  | scTcb (sc t : ObjRef) : (∃ s n, σ.kheap sc = some (.schedContext s n) ∧ s.scTcb = some t) →
      StateObjsToPolicy σ sc .schedBind t
  /-- **FL4 MCS design clause**: the same for a thread's own scheduling context. -/
  | tcbSc (t sc : ObjRef) : (∃ x, tcbOf σ t = some x ∧ x.tcbSchedContext = some sc) →
      StateObjsToPolicy σ sc .schedBind t
  /-- **FL4 MCS design clause**: a notification bound to a scheduling context may donate to it. -/
  | ntfnSc (n sc : ObjRef) : (∃ x, σ.kheap n = some (.notification x) ∧ x.ntfnSc = some sc) →
      StateObjsToPolicy σ n .sigDonate sc
  /-- **FL4 MCS design clause**: a holder of a reply cap may reply to the thread the Reply object links
  (l4v: a non-MCS reply cap names the thread directly; the MCS cap names a Reply object). -/
  | replyCapTcb (ptr : CslotPtr) (r t : ObjRef) (a : Auth) :
      (∃ r', capsOfState σ ptr = some (.replyCap r r') ∧ a ∈ replyCapRightsToAuth r' ∧
        ∃ rep, σ.kheap r = some (.reply rep) ∧ rep.replyTcb = some t) →
      StateObjsToPolicy σ ptr.1 a t
  /-- **FL4 MCS design clause** (S0 delta 2, G5 / row 5): a scheduling context may re-link the Reply objects of its
  own reply stack (`reply_unlink_sc` pops and truncates them). -/
  | scReply (sc r : ObjRef) : (∃ s n, σ.kheap sc = some (.schedContext s n) ∧ r ∈ s.scReplies) →
      StateObjsToPolicy σ sc .schedBind r
  /-- **FL4 MCS design clause** (S0 delta 4): a Reply object may be addressed `reply` by its own label towards the thread
  it links (the callee's Reply object linking its caller). With `scReply` and the return closure it gives a callee that owns
  the Reply the `schedBind` authority over the caller's context chain (`replyRemove`'s writes). -/
  | replyTcb (r t : ObjRef) : (∃ x, σ.kheap r = some (.reply x) ∧ x.replyTcb = some t) →
      StateObjsToPolicy σ r .reply t
  /-- **FL4 MCS design clause** (S0 delta 5): a scheduling context a thread yielded to may be bound to the yielder by its
  owner (`schedBind`, like `scTcb`): `completeYieldTo` writes the yielder's registers and the context's yield link. -/
  | scYieldFrom (sc t : ObjRef) : (∃ s n, σ.kheap sc = some (.schedContext s n) ∧ s.scYieldFrom = some t) →
      StateObjsToPolicy σ sc .schedBind t
  /-- l4v `sbta_vref`: the edges of a VSpace object reached from the ASID table. -/
  | vref (p p' : ObjRef) (a : Auth) : (p', a) ∈ stateVrefs σ p → StateObjsToPolicy σ p a p'

/-- l4v `state_asids_to_policy_arch` (`state_asids_to_policy_aux`, X64 shape): the ASIDs a cap may affect, and the ASID-pool-maps-ASID edges. -/
inductive StateAsidsToPolicy (aag : PASX L) (σ : State Z) : L → Auth → L → Prop where
  | asid (ptr : CslotPtr) (a : ArchCap) (asid : Asid) :
      capsOfState σ ptr = some (.archObjectCap a) → asid ∈ acapAsid a →
      StateAsidsToPolicy aag σ (aag.objAbs ptr.1) .control (aag.asidAbs asid)
  | pool (asid : Asid) (poolptr : ObjRef) :
      σ.archState.x64AsidTable (asidHighBitsOf asid) = some poolptr → asid ≠ 0 →
      StateAsidsToPolicy aag σ (aag.objAbs poolptr) .asidPoolMapsAsid (aag.asidAbs asid)
  /-- l4v `sata_asid_lookup`: the ASID's label has `control` over the PML4 its (native) pool entry names. -/
  | lookup (asid : Asid) (poolptr root : ObjRef) :
      σ.archState.x64AsidTable (asidHighBitsOf asid) = some poolptr →
      (∃ f, σ.kheap poolptr = some (.archObj (.asidPool f)) ∧ nativeAsidRoot (f (asidLowBitsOf asid)) = some root) →
      StateAsidsToPolicy aag σ (aag.asidAbs asid) .control (aag.objAbs root)

theorem StateObjsToPolicy.vref_of_keep {σ σ' : State Z} (h : VsKeepA σ σ') {p p' : ObjRef} {a : Auth}
    (hx : (p', a) ∈ stateVrefs σ' p) : StateObjsToPolicy σ p a p' :=
  .vref p p' a (stateVrefs_subset_of_keep h p hx)

theorem StateAsidsToPolicy.lookup_of_keep {aag : PASX L} {σ σ' : State Z} (h : VsKeepA σ σ') {asid : Asid}
    {pp root : ObjRef} (h1 : σ'.archState.x64AsidTable (asidHighBitsOf asid) = some pp)
    (h2 : ∃ f, σ'.kheap pp = some (.archObj (.asidPool f)) ∧ nativeAsidRoot (f (asidLowBitsOf asid)) = some root) :
    StateAsidsToPolicy aag σ (aag.asidAbs asid) .control (aag.objAbs root) :=
  .lookup asid pp root (by rw [← h.table]; exact h1)
    (by obtain ⟨f, hk, he⟩ := h2; exact ⟨f, (h.obj pp (by simp [IsVsObj])).1 hk, he⟩)

/-- l4v `state_irqs_to_policy`. -/
inductive StateIrqsToPolicy (aag : PASX L) (σ : State Z) : L → Auth → L → Prop where
  | controlled (ptr : CslotPtr) (cap : Cap) (irq : Irq) :
      capsOfState σ ptr = some cap → irq ∈ capIrqsControlled cap →
      StateIrqsToPolicy aag σ (aag.objAbs ptr.1) .control (aag.irqAbs irq)

/-- **FL4 x86 design clause** (no l4v counterpart): the holder of an I/O port cap controls the labels of the ports in
its range (`ioAbs`, the port-to-label map of the policy: ports have no object, so no `objAbs`). -/
inductive StateIoToPolicy [HasIoAbs L] (aag : PASX L) (σ : State Z) : L → Auth → L → Prop where
  | port (ptr : CslotPtr) (first last : IoPort) (owner : Option ObjRef) (p : IoPort) :
      capsOfState σ ptr = some (.archObjectCap (.ioPortCap first last owner)) → first ≤ p → p ≤ last →
      StateIoToPolicy aag σ (aag.objAbs ptr.1) .control (HasIoAbs.ioAbs p)
  /-- The holder of the I/O port control cap controls every port label (aligned 1:1 with `IRQControl`/`ASIDControl`). -/
  | ctl (ptr : CslotPtr) (p : IoPort) :
      capsOfState σ ptr = some (.archObjectCap .ioPortControlCap) →
      StateIoToPolicy aag σ (aag.objAbs ptr.1) .control (HasIoAbs.ioAbs p)

/-- l4v `pas_refined`, with the x86 I/O port map `ioAbs`. -/
structure PasRefined [HasIoAbs L] (aag : PASX L) (σ : State Z) : Prop where
  wf : aag.PolicyWf
  /-- l4v `irq_map_wellformed` -/
  irqMap : ∀ i, aag.objAbs (σ.interruptIrqNode i) = aag.irqAbs i
  /-- l4v `tcb_domain_map_wellformed` -/
  domMap : ∀ p t, σ.kheap p = some (.tcb t) → aag.objAbs p ∈ aag.domainAbs t.tcbDomain
  /-- l4v `state_objs_in_policy` -/
  objs : ∀ x a y, StateObjsToPolicy σ x a y → (aag.objAbs x, a, aag.objAbs y) ∈ aag.policy
  asids : ∀ l a l', StateAsidsToPolicy aag σ l a l' → (l, a, l') ∈ aag.policy
  irqs : ∀ l a l', StateIrqsToPolicy aag σ l a l' → (l, a, l') ∈ aag.policy
  /-- **FL4 MCS** (S0 delta 2, G2): the holder of a reply cap has the Reply object's label. -/
  replyCapLabel : ∀ sl r rr, capsOfState σ sl = some (.replyCap r rr) → aag.objAbs sl.1 = aag.objAbs r
  /-- **FL4 MCS** (S0 delta 2, G2): a thread receiving with a Reply object reserved has its label. -/
  recvReplyLabel : ∀ t x ep r pl, σ.kheap t = some (.tcb x) → x.tcbState = .blockedOnReceive ep (some r) pl →
    aag.objAbs t = aag.objAbs r
  /-- **FL4 MCS** (S0 delta 3, G15): a Grant reply cap is held only at a label of `replyGrantLabels`. -/
  replyGrantLabel : ∀ sl r rr, capsOfState σ sl = some (.replyCap r rr) → Rights.allowGrant ∈ rr →
    aag.objAbs sl.1 ∈ aag.replyGrantLabels
  /-- **FL4 x86 design clause**: the I/O port edges are in the policy. -/
  io : ∀ l a l', StateIoToPolicy aag σ l a l' → (l, a, l') ∈ aag.policy

end

end Fl4Proofs.P4
