/-
P4 (DESIGN.md §9), S0, x86_64: **`integrity`** (l4v `Access.thy:418-935`; no X64 `ArchAccess` exists in l4v) over `Fl4Spec`'s
state, with `integrity_refl` and `integrity_trans`. Tags as in `P4/AcDefs`; the architecture-independent clauses and the
MCS clauses are the twins of `Fl4ProofsA64/P4/AcIntegrity`. The object relation is the reflexive-transitive closure of
`IntegrityAtomic`; the hand-proved transitivity steps are the CDT clause, the ASID clause and the memory clause.

x86 differences, all **FL4 x86 design clauses**: the ASID pool holds PML4 pointers (`BitVec 9 → Option ObjRef`); the VCPU
is a `VcpuState` (`tcb`, `fields`, `exit`, `ioDenied`) bound from the VCPU side only, so `IntegrityHyp` constrains a VCPU
outside the subjects to keep `fields` and `ioDenied`; the FPU owner is `x64CurrentFpuOwner` and the effective FPU state of
a thread is its saved `userFpuState`; the allocated-I/O-port bitmap (`x64AllocatedIoPorts`) changes only under `control`
over the port's label (`ioAbs`).
-/
import Fl4Proofs.P4.AcDefs

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-! ### Thread-state predicates (l4v `Access.thy:326-386`) -/

/-- l4v `receive_blocked_on`. -/
def receiveBlockedOn (ref : ObjRef) : ThreadState → Prop
  | .blockedOnReceive ref' _ _ => ref = ref'
  | .blockedOnNotification ref' => ref = ref'
  | _ => False

/-- l4v `send_blocked_on`. -/
def sendBlockedOn (ref : ObjRef) : ThreadState → Prop
  | .blockedOnSend ref' _ => ref = ref'
  | _ => False

/-- l4v `blocked_on`. -/
def blockedOn (ref : ObjRef) : ThreadState → Prop
  | .blockedOnReceive ref' _ _ => ref = ref'
  | .blockedOnSend ref' _ => ref = ref'
  | .blockedOnNotification ref' => ref = ref'
  | _ => False

/-- l4v `ep_recv_blocked`. -/
def epRecvBlocked (ep : ObjRef) : ThreadState → Prop
  | .blockedOnReceive w _ _ => w = ep
  | _ => False

/-- l4v `call_blocked`. -/
def callBlocked (ep : ObjRef) (st : ThreadState) : Prop :=
  ∃ pl, st = .blockedOnSend ep pl ∧ pl.senderIsCall = true

/-- l4v `allowed_call_blocked`. -/
def allowedCallBlocked (ep : ObjRef) (st : ThreadState) : Prop :=
  ∃ pl, st = .blockedOnSend ep pl ∧ pl.senderIsCall = true ∧
    (pl.senderCanGrant = true ∨ pl.senderCanGrantReply = true)

/-- MCS `awaiting_reply`: blocked on a Reply object (l4v: `BlockedOnReply`, no argument). -/
def awaitingReply : ThreadState → Prop
  | .blockedOnReply _ => True
  | _ => False

/-- l4v `can_receive_ipc` at the states the IPC-buffer clause needs: a receiver blocked on an endpoint. -/
def canReceiveIpc : ThreadState → Prop
  | .blockedOnReceive .. => True
  | _ => False

/-- l4v `direct_send`. -/
def directSend (aag : PASX L) (subjects : Set L) (ep : ObjRef) (t : Tcb) : Prop :=
  receiveBlockedOn ep t.tcbState ∧ (aag.hasAuthTo subjects .syncSend ep ∨ aag.hasAuthTo subjects .notify ep)

/-- l4v `direct_call`. -/
def directCall (aag : PASX L) (subjects : Set L) (ep : ObjRef) (st : ThreadState) : Prop :=
  epRecvBlocked ep st ∧ aag.hasAuthTo subjects .call ep

/-- l4v `indirect_send`. -/
def indirectSend (aag : PASX L) (subjects : Set L) (ntfn recvEp : ObjRef) (t : Tcb) : Prop :=
  epRecvBlocked recvEp t.tcbState ∧ aag.hasAuthTo subjects .notify ntfn ∧ t.tcbBoundNotification = some ntfn

/-- l4v `direct_reply` (MCS: the thread waits on a Reply object). -/
def directReply (aag : PASX L) (subjects : Set L) (owner : L) (t : Tcb) : Prop :=
  (awaitingReply t.tcbState ∨ ∃ ep, allowedCallBlocked ep t.tcbState ∧ aag.hasAuthTo subjects .receive ep) ∧
    aag.hasAuthToLabel subjects .reply owner

/-- l4v `arch_tcb_set_registers`. -/
def setRegs (a : ArchTcb) (regs : UserRegs) : ArchTcb :=
  { a with tcbContext := { a.tcbContext with userRegs := regs } }

/-- l4v `arch_IP_update`: `NextIP := FaultIP`. -/
def ipUpdate (a : ArchTcb) : ArchTcb :=
  setRegs a (Function.update a.tcbContext.userRegs nextInstructionRegister
    (a.tcbContext.userRegs faultRegister))

/-- l4v `asid_pool_integrity`: an entry is only cleared, by a subject with `control` over its VSpace. -/
def AsidPoolIntegrity (aag : PASX L) (subjects : Set L) (pool pool' : BitVec 9 → Option ObjRef) : Prop :=
  ∀ i, pool' i ≠ pool i → pool' i = none ∧
    ∃ e, pool i = some e ∧ aag.hasAuthTo subjects .control e

/-! ### The atomic object steps (l4v `integrity_obj_atomic`) -/

/-- l4v `integrity_obj_atomic` for the object at label `l`, with the MCS adaptation of §0 of this module's docstring.
`activate` is l4v's `pasMayActivate`. -/
inductive IntegrityAtomic (aag : PASX L) (activate : Prop) (subjects : Set L) (l : L) :
    Option KernelObject → Option KernelObject → Prop where
  /-- l4v `troa_lrefl`: `l` can modify any object it owns. -/
  | lrefl (ko ko') : l ∈ subjects → IntegrityAtomic aag activate subjects l ko ko'
  /-- l4v `troa_ntfn`. -/
  | ntfn (n n' : Notification) (a : Auth) (s : L) : a ∈ ({.receive, .notify, .reset} : Set Auth) →
      s ∈ subjects → (s, a, l) ∈ aag.policy →
      IntegrityAtomic aag activate subjects l (some (.notification n)) (some (.notification n'))
  /-- l4v `troa_ep`. -/
  | ep (e e' : Endpoint) (a : Auth) (s : L) : a ∈ ({.receive, .syncSend, .reset} : Set Auth) →
      s ∈ subjects → (s, a, l) ∈ aag.policy →
      IntegrityAtomic aag activate subjects l (some (.endpoint e)) (some (.endpoint e'))
  /-- l4v `troa_ep_unblock`. -/
  | epUnblock (e e' : Endpoint) (tcb : L) (ntfn : ObjRef) :
      (tcb, .receive, aag.objAbs ntfn) ∈ aag.policy → (tcb, .receive, l) ∈ aag.policy →
      aag.hasAuthTo subjects .notify ntfn →
      IntegrityAtomic aag activate subjects l (some (.endpoint e)) (some (.endpoint e'))
  /-- l4v `troa_tcb_send` (also covers `troa_tcb_call`: `call` implies `syncSend` in `PolicyWf`; MCS has no caller
  slot to fill). -/
  | tcbSend (t : Tcb) (regs : UserRegs) (ep : ObjRef) :
      (directSend aag subjects ep t ∨ ∃ n, indirectSend aag subjects n ep t) →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbState := .running }))
  /-- **FL4 MCS design clause**: a `Call` to a blocked receiver donates the caller's scheduling context to it
  (`tcbSchedContext := some sc`, `sc` owned by the calling subject). l4v has no scheduling contexts. -/
  | tcbCallDonate (t : Tcb) (regs : UserRegs) (ep sc : ObjRef) :
      directCall aag subjects ep t.tcbState → aag.objAbs sc ∈ subjects →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbState := .running,
                              tcbSchedContext := some sc }))
  /-- l4v `troa_tcb_reply` (MCS: also returns the donated scheduling context, `tcbSchedContext := sc'`). -/
  | tcbReply (t : Tcb) (regs : UserRegs) (st : ThreadState) (sc' : Option ObjRef) :
      (st = .running ∨ (t.tcbFault ≠ none ∧ (st = .restart ∨ st = .inactive))) →
      directReply aag subjects l t →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbState := st, tcbFault := none,
                              tcbSchedContext := sc' }))
  /-- l4v `troa_tcb_receive` (MCS: a `Call`er blocks on the Reply object, and its scheduling context is donated
  away). -/
  | tcbReceive (t : Tcb) (ep : ObjRef) (st : ThreadState) (sc' : Option ObjRef) :
      (st = .running ∨ (st = .inactive ∧ callBlocked ep t.tcbState) ∨
        (awaitingReply st ∧ allowedCallBlocked ep t.tcbState)) →
      sendBlockedOn ep t.tcbState → aag.hasAuthTo subjects .receive ep →
      (sc' = t.tcbSchedContext ∨ (sc' = none ∧ callBlocked ep t.tcbState)) →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbState := st, tcbSchedContext := sc' }))
  /-- l4v `troa_tcb_restart`. -/
  | tcbRestart (t : Tcb) (ep : ObjRef) : blockedOn ep t.tcbState → aag.hasAuthTo subjects .reset ep →
      IntegrityAtomic aag activate subjects l (some (.tcb t)) (some (.tcb { t with tcbState := .restart }))
  /-- l4v `troa_tcb_unbind`. -/
  | tcbUnbind (t : Tcb) (n : ObjRef) : t.tcbBoundNotification = some n → aag.hasAuthTo subjects .reset n →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbBoundNotification := none }))
  /-- l4v `troa_tcb_activate`. -/
  | tcbActivate (t : Tcb) : t.tcbState = .restart → activate →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := ipUpdate t.tcbArch, tcbState := .running }))
  /-- l4v `troa_tcb_fpu`, **FL4 x86 design clause**: any FPU-side change (the ownership flag; constrained by
  `integrity_fpu`); the registers are kept. -/
  | tcbFpu (t : Tcb) (a' : ArchTcb) :
      a'.tcbContext.userRegs = t.tcbArch.tcbContext.userRegs →
      IntegrityAtomic aag activate subjects l (some (.tcb t)) (some (.tcb { t with tcbArch := a' }))
  /-- **FL4 MCS design clause**: refill accounting (budget charge, refill list, consumed time) of a scheduling
  context is scheduler-owned: allowed under `pasMayEditReadyQueues`, the flag `call_kernel_integrity` assumes. -/
  | scCharge (sc : SchedContext) (n : Nat) (refills : List Refill) (consumed : Ticks) (m : Nat) :
      aag.mayEditReadyQueues →
      IntegrityAtomic aag activate subjects l (some (.schedContext sc n))
        (some (.schedContext { sc with scRefills := refills, scConsumed := consumed, scRefillMax := m } n))
  /-- **FL4 MCS design clause**: a reply returns the scheduling context to its caller (`scTcb`, `scReplies`,
  `scYieldFrom`): needs `reply` authority to the context's label. -/
  | scReturn (sc : SchedContext) (n : Nat) (t : Option ObjRef) (rs : List ObjRef) (y : Option ObjRef) :
      aag.hasAuthToLabel subjects .reply l →
      IntegrityAtomic aag activate subjects l (some (.schedContext sc n))
        (some (.schedContext { sc with scTcb := t, scReplies := rs, scYieldFrom := y } n))
  /-- **FL4 MCS design clause**: a `Call` links the caller to a Reply object of a receiver of the endpoint the
  caller may `call`: `replyTcb` / `replySc` are set to a thread / context of the calling subject. -/
  | replyLink (r : Reply) (t sc : ObjRef) (ep s : L) :
      s ∈ subjects → (s, .call, ep) ∈ aag.policy → (l, .receive, ep) ∈ aag.policy →
      aag.objAbs t ∈ subjects →
      IntegrityAtomic aag activate subjects l (some (.reply r))
        (some (.reply { replyTcb := some t, replySc := some sc }))
  /-- **FL4 MCS design clause**: the thread a Reply object links may unlink it (suspension, deletion of the
  caller). -/
  | replyDrop (r : Reply) (t : ObjRef) : r.replyTcb = some t → aag.objAbs t ∈ subjects →
      IntegrityAtomic aag activate subjects l (some (.reply r))
        (some (.reply { replyTcb := none, replySc := none }))
  /-- l4v `arch_troa_asidpool_clear`. -/
  | asidPool (p p' : BitVec 9 → Option ObjRef) : AsidPoolIntegrity aag subjects p p' →
      IntegrityAtomic aag activate subjects l (some (.archObj (.asidPool p))) (some (.archObj (.asidPool p')))
  /-- l4v `arch_troa_vcpu`, **FL4 x86 design clause**: any VCPU change (constrained by `integrity_hyp`). -/
  | vcpu (v v' : VcpuState) :
      IntegrityAtomic aag activate subjects l (some (.archObj (.vcpu v))) (some (.archObj (.vcpu v')))

/-! ### The other state clauses -/

section
variable {Z : Type}

/-- l4v `auth_ipc_buffers` (X64 shape): the IPC buffer a thread's frame cap authorises writing to. -/
def authIpcBuffers (σ : State Z) (p : ObjRef) : Set ObjRef :=
  match tcbOf σ p with
  | some t =>
    match t.tcbIpcframe with
    | .archObjectCap (.pageCap false p' R _ sz _) =>
        if Rights.allowWrite ∈ R then
          ptrRange (p' + (t.tcbIpcBuffer &&& mask (pageBitsForSize sz))) msgAlignBits
        else ∅
    | _ => ∅
  | none => ∅

/-- l4v `cdt_change_allowed`'s ancestry: `Desc m p q` iff `q` is `p` or a descendant (`m` maps a child to its
parent). -/
abbrev CdtDesc {S : Type} (m : S → Option S) (p q : S) : Prop :=
  Relation.ReflTransGen (fun a b => m b = some a) p q

/-- l4v `cdt_change_allowed`: some ancestor-or-self of `q` is owned (the `cdca_reply` case has no MCS counterpart). -/
def CdtAllowed {S : Type} (own : S → Prop) (m : S → Option S) (q : S) : Prop :=
  ∃ pp, CdtDesc m pp q ∧ own pp

/-- l4v `integrity_cdt`. -/
def IntegrityCdt {S V : Type} (own : S → Prop) (m : S → Option S) (q : S) (v v' : V) : Prop :=
  v = v' ∨ CdtAllowed own m q

/-- The CDT-parent / originality pair of a slot (what `integrity_cdt_state` compares). -/
def cdtView (σ : State Z) (q : CslotPtr) : Option CslotPtr × Bool := (σ.cdt q, σ.isOriginalCap q)

/-- l4v `integrity_asids_2` (X64 shape). -/
def IntegrityAsids (aag : PASX L) (subjects : Set L) (x : ObjRef) (asid : Asid) (σ σ' : State Z) : Prop :=
  (σ.archState.x64AsidTable (asidHighBitsOf asid) ≠ σ'.archState.x64AsidTable (asidHighBitsOf asid) →
    (∀ y, σ'.archState.x64AsidTable (asidHighBitsOf asid) = some y → aag.objAbs y ∈ subjects) ∧
    (∀ asid', asid' ≠ 0 → asidHighBitsOf asid' = asidHighBitsOf asid → aag.asidAbs asid' ∈ subjects)) ∧
  (aag.objAbs x ∉ subjects →
    ∀ pool, σ.kheap x = some (.archObj (.asidPool pool)) →
      (∃ pool', σ'.kheap x = some (.archObj (.asidPool pool'))) ∧
      ∀ pool', σ'.kheap x = some (.archObj (.asidPool pool')) →
        pool ≠ pool' → ∃ a, σ.archState.x64AsidTable (asidHighBitsOf a) = some x)

/-- l4v `integrity_hyp_2`, **FL4 x86 design clause**: a VCPU outside the subjects keeps its machine fields and its I/O
denial bitmap (its binding and exit record may change: binding is `ARMVCPU`-style `VCPUSetTCB`-like, the exit record is
written by the VM exit of the bound thread). -/
def IntegrityHyp (aag : PASX L) (subjects : Set L) (x : ObjRef) (σ σ' : State Z) : Prop :=
  aag.objAbs x ∉ subjects → ∀ v, vcpuAt σ x = some v →
    ∃ v', vcpuAt σ' x = some v' ∧ v'.fields = v.fields ∧ v'.ioDenied = v.ioDenied

/-- l4v `integrity_fpu_2`, **FL4 x86 design clause**: the effective FPU state of a thread outside the subjects (its saved
`userFpuState`: the spec has no separate hardware FPU image) is kept. -/
def IntegrityFpu (aag : PASX L) (subjects : Set L) (x : ObjRef) (σ σ' : State Z) : Prop :=
  aag.objAbs x ∉ subjects →
    (tcbOf σ x).map (fun t => t.tcbArch.tcbContext.userFpuState) =
      (tcbOf σ' x).map (fun t => t.tcbArch.tcbContext.userFpuState)

/-- **FL4 x86 design clause**: the allocated-I/O-port bitmap changes at a port only under `control` over the label
`ioAbs p`. -/
def IntegrityIo (aag : PASX L) (ioAbs : IoPort → L) (subjects : Set L) (σ σ' : State Z) (p : IoPort) : Prop :=
  σ.archState.x64AllocatedIoPorts p = σ'.archState.x64AllocatedIoPorts p ∨ aag.hasAuthToLabel subjects .control (ioAbs p)

/-- l4v `integrity_subjects` (`Access.thy:898`), without the obsolete `X` (globals) parameter: the state-wide
integrity relation for the kernel run on behalf of `subjects`. `rq` / `relq` are ready / release queues (MCS). -/
structure IntegritySubjects (aag : PASX L) (ioAbs : IoPort → L) (subjects : Set L) (activate : Prop) (σ σ' : State Z) : Prop where
  obj : ∀ x, IntegrityObj (IntegrityAtomic aag activate subjects (aag.objAbs x)) (σ.kheap x) (σ'.kheap x)
  cdt : ∀ q, IntegrityCdt (fun p : CslotPtr => aag.objAbs p.1 ∈ subjects) σ.cdt q (cdtView σ q) (cdtView σ' q)
  irq : ∀ i, IntegrityIrq aag subjects i (σ.interruptIrqNode i, σ.interruptStates i)
                (σ'.interruptIrqNode i, σ'.interruptStates i)
  rq : ∀ d p, IntegrityRq aag subjects (aag.domainAbs d) (σ.readyQueues d p) (σ'.readyQueues d p)
  relq : IntegrityRelQ aag subjects aag.objAbs σ.releaseQueue σ'.releaseQueue
  mem : ∀ x, IntegrityMem aag subjects aag.objAbs canReceiveIpc (· = ThreadState.running) (tcbStates σ)
                (tcbStates σ') (authIpcBuffers σ) x (σ.machineState.underlyingMemory x)
                (σ'.machineState.underlyingMemory x)
  dev : ∀ x, IntegrityDevice aag subjects aag.objAbs x (σ.machineState.deviceState x) (σ'.machineState.deviceState x)
  asids : ∀ x a, IntegrityAsids aag subjects x a σ σ'
  hyp : ∀ x, IntegrityHyp aag subjects x σ σ'
  fpu : ∀ x, IntegrityFpu aag subjects x σ σ'
  io : ∀ p, IntegrityIo aag ioAbs subjects σ σ' p

/-- l4v `integrity aag X st s` = `integrity_subjects {pasSubject aag} aag (pasMayActivate aag) X st s`. -/
abbrev Integrity (aag : PASX L) (ioAbs : IoPort → L) (σ σ' : State Z) : Prop :=
  IntegritySubjects aag ioAbs {aag.subject} aag.mayActivate σ σ'

end

end

end Fl4Proofs.P4
