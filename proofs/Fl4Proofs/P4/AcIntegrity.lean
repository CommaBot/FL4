/-
P4 (DESIGN.md §9), S0, x86_64: **`integrity`** (l4v `Access.thy:418-935`; no X64 `ArchAccess` exists in l4v) over `Fl4Spec`'s
state, with `integrity_refl` and `integrity_trans`. Tags as in `P4/AcDefs`; the architecture-independent clauses and the
MCS clauses are the twins of `Fl4ProofsA64/P4/AcIntegrity`. The object relation is the reflexive-transitive closure of
`IntegrityAtomic`; the hand-proved transitivity steps are the CDT clause, the ASID clause and the memory clause.

x86 differences, all **FL4 x86 design clauses**: the ASID pool holds PML4 pointers (`BitVec 9 → Option ObjRef`); the VCPU
is a `VcpuState` (`tcb`, `fields`, `exit`, `ioDenied`) bound from the VCPU side only, so `IntegrityHyp` requires a VCPU
outside the subjects to be unchanged; the FPU owner is `x64CurrentFpuOwner` and the effective FPU state of
a thread is `fpuOfState` (the hardware image for the owner, the saved `userFpuState` otherwise); the allocated-I/O-port bitmap (`x64AllocatedIoPorts`) changes only under `control`
over the port's label (`ioAbs`).
-/
import Fl4Proofs.P4.AcDefs
import Fl4Spec.Ext.VirtState

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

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

/-- **FL4 MCS** (S0 delta 2, G10/G11): a thread blocked on a send or a reply, the states whose IPC buffer the `replyBuf`
clause of `IntegrityMem` opens to a subject with `.reply` authority to its label. -/
def blockedBR : ThreadState → Prop
  | .blockedOnSend .. => True
  | .blockedOnReply .. => True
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

/-- (S0 delta 7, P2) A thread's context link after a reply or timeout step: unchanged, dropped, or a context that has
`schedBind` over the thread's label `l`. -/
def ScBack (aag : PASX L) (l : L) (old new : Option ObjRef) : Prop :=
  new = old ∨ new = none ∨ ∃ sc, new = some sc ∧ (aag.objAbs sc, Auth.schedBind, l) ∈ aag.policy

/-- (S0 delta 7, P2) The payload `fl4SendFaultIpc` blocks with: not a call, and its grant bits are policy edges. -/
def FaultPl (aag : PASX L) (l : L) (ep : ObjRef) (pl : SenderPayload) : Prop :=
  pl.senderIsCall = false ∧ (pl.senderCanGrant = true → (l, Auth.grant, aag.objAbs ep) ∈ aag.policy) ∧
    (pl.senderCanGrant = true ∨ pl.senderCanGrantReply = true → (l, Auth.call, aag.objAbs ep) ∈ aag.policy)

/-- l4v `direct_reply` (MCS: the thread waits on a Reply object). -/
def directReply (aag : PASX L) (subjects : Set L) (owner : L) (t : Tcb) : Prop :=
  (awaitingReply t.tcbState ∨ ∃ ep, allowedCallBlocked ep t.tcbState ∧ aag.hasAuthTo subjects .receive ep) ∧
    aag.hasAuthToLabel subjects .reply owner

/-- l4v `arch_tcb_set_registers`. -/
def setRegs (a : ArchTcb) (regs : UserRegs) : ArchTcb :=
  { a with tcbContext := { a.tcbContext with userRegs := regs } }

/-- `new` agrees with `old` outside the registers `W` (S0 delta 7, P1-1). -/
def RegsKeep (W : List Register) (old new : UserRegs) : Prop := ∀ r, r ∉ W → new r = old r

/-- The registers `completeYieldTo`'s reply writes: badge, message info and the first message register. -/
def yieldRegs : List Register := badge_register :: msg_info_register :: msg_registers.take 1

/-- The registers the report of a guest's run writes (`vmReportF`: message registers, message info, badge, `FaultIP`). -/
def vcpuCompleteRegs : List Register := badge_register :: msg_info_register :: faultRegister :: msg_registers

/-- l4v `arch_IP_update`: `NextIP := FaultIP`. -/
def ipUpdate (a : ArchTcb) : ArchTcb :=
  setRegs a (Function.update a.tcbContext.userRegs nextInstructionRegister
    (a.tcbContext.userRegs faultRegister))

/-- **Authority to stop a thread** (l4v `troa_tcb_restart`'s guard, MCS-extended): a thread blocked on an endpoint or
notification `ep` may be stopped by a subject with `reset` authority to it; a thread waiting for a reply (`blockedOnReply`:
cancelling it is `replyRemoveTcb`) by a subject that may reply to its label `l`. Neither state is `running`. -/
def StopAuth (aag : PASX L) (subjects : Set L) (l : L) (ep : ObjRef) (t : Tcb) : Prop :=
  (blockedOn ep t.tcbState ∧ aag.hasAuthTo subjects .reset ep) ∨
    (awaitingReply t.tcbState ∧ aag.hasAuthToLabel subjects .reply l)

theorem StopAuth.not_running {aag : PASX L} {subjects : Set L} {l : L} {ep : ObjRef} {t : Tcb}
    (h : StopAuth aag subjects l ep t) : t.tcbState ≠ .running := by
  intro hr
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [blockedOn, awaitingReply, hr] at h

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
  /-- **FL4 MCS design clause**: a send to a blocked receiver donates the sender's scheduling context to it
  (`tcbSchedContext := some sc`, `sc` owned by the sending subject). Three spec paths: a `Call` (`replyPush`'s
  `schedContextDonate`, guard `directCall`), a plain `Send` with donation (`fl4SendIpc`'s `canDonate`, guard `directSend`)
  and a fault IPC (`sendFaultIpc`, `canDonate` from the thread's SC). Every path donates only to a **passive** receiver
  (`scCallee = none` / `scOpt = none`), so an active bystander's scheduling context is never overwritten
  (`t.tcbSchedContext = none`). l4v has no scheduling contexts. -/
  | tcbCallDonate (t : Tcb) (regs : UserRegs) (ep sc : ObjRef) :
      (directSend aag subjects ep t ∨ directCall aag subjects ep t.tcbState) → t.tcbSchedContext = none →
      (∃ s ∈ subjects, (aag.objAbs sc, .schedBind, s) ∈ aag.policy) →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbState := .running,
                              tcbSchedContext := some sc }))
  /-- l4v `troa_tcb_reply` (MCS: also returns the donated scheduling context, `tcbSchedContext := sc'`). -/
  | tcbReply (t : Tcb) (regs : UserRegs) (st : ThreadState) (sc' : Option ObjRef) :
      (st = .running ∨ st = .inactive ∨ (t.tcbFault ≠ none ∧ st = .restart)) →
      directReply aag subjects l t → ScBack aag l t.tcbSchedContext sc' →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbState := st, tcbFault := none,
                              tcbSchedContext := sc' }))
  /-- l4v `troa_tcb_receive` (MCS: a `Call`er blocks on the Reply object, and its scheduling context is donated
  away). -/
  | tcbReceive (t : Tcb) (ep : ObjRef) (st : ThreadState) (sc' : Option ObjRef) :
      (st = .running ∨ (st = .inactive ∧ (callBlocked ep t.tcbState ∨ t.tcbFault ≠ none)) ∨
        (awaitingReply st ∧ (allowedCallBlocked ep t.tcbState ∨ t.tcbFault ≠ none))) →
      sendBlockedOn ep t.tcbState → aag.hasAuthTo subjects .receive ep →
      (sc' = t.tcbSchedContext ∨ (sc' = none ∧ (callBlocked ep t.tcbState ∨ t.tcbFault ≠ none))) →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbState := st, tcbSchedContext := sc' }))
  /-- l4v `troa_tcb_restart` (guard `StopAuth`: MCS adds the thread waiting for a reply). -/
  | tcbRestart (t : Tcb) (ep : ObjRef) : StopAuth aag subjects l ep t →
      IntegrityAtomic aag activate subjects l (some (.tcb t)) (some (.tcb { t with tcbState := .restart }))
  /-- **FL4 MCS design clause** (S2f, `restartThreadIfNoFault`): a thread with a pending fault that is cancelled is left
  `inactive` instead of `restart` (same guard as `tcbRestart`). -/
  | tcbInactiveFault (t : Tcb) (ep : ObjRef) : StopAuth aag subjects l ep t → t.tcbFault ≠ none →
      IntegrityAtomic aag activate subjects l (some (.tcb t)) (some (.tcb { t with tcbState := .inactive }))
  /-- **FL4 MCS design clause** (S2c `tcNewSc` / `fl4TcbBindSc`, S2f `schedContextUnbindTcb` / `schedContextDonate` /
  `maybeReturnSc`, S3 reply donation): the thread side of binding, unbinding or swapping its scheduling context: a
  subject with `schedBind` authority to the thread's label (the owner of the context: `StateObjsToPolicy.scTcb` /
  `tcbSc`, closed by `PolicyWf`), or (delta-4b, caller-side donate) a subject holding `schedBind` from the new context `sc`
  to itself while `sc` has `schedBind` to the thread's label (same double-`schedBind` shape as `replySetSc`). -/
  | tcbSc (t : Tcb) (sc' : Option ObjRef) : (aag.hasAuthToLabel subjects .schedBind l ∨
        (∃ sc, sc' = some sc ∧ (∃ s ∈ subjects, (aag.objAbs sc, Auth.schedBind, s) ∈ aag.policy) ∧
          (aag.objAbs sc, Auth.schedBind, l) ∈ aag.policy)) →
      IntegrityAtomic aag activate subjects l (some (.tcb t)) (some (.tcb { t with tcbSchedContext := sc' }))
  /-- **FL4 MCS design clause** (S3, β1): the kernel-sent **timeout fault** of a thread whose reply the subject delivers
  (`fl4DoReplyTransfer` → `fl4HandleTimeout` → `fl4SendFaultIpc`, handler endpoint idle or with a send queue): the thread
  `t`, waiting for the reply, gets the fault and blocks sending on its own handler endpoint `ep`. Delegated authority:
  the subject may reply to `t`'s label, and `t`'s label has `reset` over the endpoint (every endpoint cap confers
  `reset`: the handler cap in `t`'s slot gives the edge). A receiver waiting at the handler endpoint (β2) needs `syncSend`
  (`VfhSpecA`) and is not covered. -/
  | tcbTimeoutBlock (t : Tcb) (f : Fault) (ep : ObjRef) (pl : SenderPayload) (regs : UserRegs) (sc' : Option ObjRef) :
      awaitingReply t.tcbState → aag.hasAuthToLabel subjects .reply l → (l, .reset, aag.objAbs ep) ∈ aag.policy →
      ScBack aag l t.tcbSchedContext sc' → FaultPl aag l ep pl →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbFault := some f,
                              tcbState := .blockedOnSend ep pl, tcbSchedContext := sc' }))
  /-- **FL4 MCS** (S0 delta 2, G13, β2): the timeout fault of a replied-to thread delivered to a waiting handler: the
  thread ends waiting for the handler's reply, or `inactive`. -/
  | tcbTimeoutReply (t : Tcb) (f : Fault) (ep : ObjRef) (regs : UserRegs) (sc' : Option ObjRef) (st : ThreadState) :
      awaitingReply t.tcbState → aag.hasAuthToLabel subjects .reply l →
      ((l, .syncSend, aag.objAbs ep) ∈ aag.policy ∨ (l, .call, aag.objAbs ep) ∈ aag.policy) →
      (awaitingReply st ∨ st = .inactive) → ScBack aag l t.tcbSchedContext sc' →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbFault := some f, tcbState := st,
                              tcbSchedContext := sc' }))
  /-- **FL4 MCS** (S0 delta 2, G13): the waiting handler receives the delegated fault message. `tl` is the faulting
  thread's label: the subject may reply to it, and it may send on the handler endpoint. -/
  | tcbSendVia (t : Tcb) (regs : UserRegs) (ep : ObjRef) (tl : L) : aag.hasAuthToLabel subjects .reply tl →
      ((tl, .syncSend, aag.objAbs ep) ∈ aag.policy ∨ (tl, .call, aag.objAbs ep) ∈ aag.policy) →
      epRecvBlocked ep t.tcbState →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbState := .running }))
  /-- **FL4 MCS** (S0 delta 2, G8; delta 4c): a reply takes the context back from a third thread it had moved on to: a context label with
  `schedBind` to a subject and to the thread's label (the double-`schedBind` shape of `replySetSc`). -/
  | tcbScReclaim (t : Tcb) (sl : L) :
      (∃ s ∈ subjects, (sl, .schedBind, s) ∈ aag.policy) → (sl, .schedBind, l) ∈ aag.policy →
      IntegrityAtomic aag activate subjects l (some (.tcb t)) (some (.tcb { t with tcbSchedContext := none }))
  /-- **FL4 MCS** (S0 delta 2, S2f row 4, `completeYieldTo`): the yielder receives the consumed time in its message
  registers and its yield link is dropped. -/
  | tcbCompleteYieldTo (t : Tcb) (regs : UserRegs) (sl : L) : t.tcbYieldTo ≠ none →
      (∃ s ∈ subjects, (sl, .schedBind, s) ∈ aag.policy) → (sl, .schedBind, l) ∈ aag.policy →
      RegsKeep yieldRegs t.tcbArch.tcbContext.userRegs regs →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbYieldTo := none }))
  /-- **FL4 MCS** (S0 delta 6, S1b ①): the same completion under `mayActivate` (`activate`), where the yielder's context is
  not the subject's: the yielder's yield link is still required (`tcbYieldTo ≠ none`). -/
  | tcbCompleteYieldToAct (t : Tcb) (regs : UserRegs) : activate → t.tcbYieldTo ≠ none →
      RegsKeep yieldRegs t.tcbArch.tcbContext.userRegs regs →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbYieldTo := none }))
  /-- **FL4 MCS** (S0 delta 6, S1b ①): under `mayActivate` a context's `scYieldFrom` link, when set, is cleared (nothing else
  changes; `scConsumed`/`scRefills` are `scCharge`'s). -/
  | scYieldClear (sc : SchedContext) (n : Nat) : activate → sc.scYieldFrom ≠ none →
      IntegrityAtomic aag activate subjects l (some (.schedContext sc n))
        (some (.schedContext { sc with scYieldFrom := none } n))
  /-- **FL4 MCS** (S0 delta 2, G3): donation, return and reply-stack changes of a context whose label has `schedBind`
  over a subject. -/
  | scSubjectBound (sc : SchedContext) (n : Nat) (t' y' : Option ObjRef) (rs : List ObjRef) (s : L) :
      s ∈ subjects → (l, .schedBind, s) ∈ aag.policy → (y' = sc.scYieldFrom ∨ y' = none) →
      IntegrityAtomic aag activate subjects l (some (.schedContext sc n))
        (some (.schedContext { sc with scTcb := t', scReplies := rs, scYieldFrom := y' } n))
  /-- **FL4 MCS** (S0 delta 2, S2f row 2): unbinding a notification the subject may `reset`, context side. -/
  | scUnbindNtfn (sc : SchedContext) (n : Nat) (nt : ObjRef) (s : L) : sc.scNtfn = some nt → s ∈ subjects →
      (s, .reset, aag.objAbs nt) ∈ aag.policy →
      IntegrityAtomic aag activate subjects l (some (.schedContext sc n))
        (some (.schedContext { sc with scNtfn := none } n))
  /-- **FL4 MCS** (S0 delta 2, S2f row 3): unbinding a context of the subject, notification side. -/
  | ntfnUnbindSc (x : Notification) (sc : ObjRef) : x.ntfnSc = some sc → aag.objAbs sc ∈ subjects →
      IntegrityAtomic aag activate subjects l (some (.notification x)) (some (.notification { x with ntfnSc := none }))
  /-- **FL4 MCS** (S0 delta 2, S2f row 1): cancelling the receivers of an endpoint the subject may `reset` drops
  their reserved Reply objects' thread link. -/
  | replyCancelRecv (r : Reply) (t ep : ObjRef) (s : L) : r.replyTcb = some t →
      (aag.objAbs t, .receive, aag.objAbs ep) ∈ aag.policy → s ∈ subjects → (s, .reset, aag.objAbs ep) ∈ aag.policy →
      IntegrityAtomic aag activate subjects l (some (.reply r)) (some (.reply { r with replyTcb := none }))
  /-- **FL4 MCS** (S0 delta 2, S2f row 5 / G7): popping a reply stack re-heads the next Reply object. -/
  | replySetSc (r : Reply) (sc : ObjRef) (sc' : Option ObjRef) (s : L) : s ∈ subjects →
      (aag.objAbs sc, .schedBind, s) ∈ aag.policy → (aag.objAbs sc, .schedBind, l) ∈ aag.policy →
      (sc' = some sc ∨ sc' = none) →
      IntegrityAtomic aag activate subjects l (some (.reply r)) (some (.reply { r with replySc := sc' }))
  /-- **FL4 MCS** (S0 delta 2, G13): the waiting handler's reserved Reply object, unlinked and linked to the faulting
  thread on its behalf. -/
  | replyUnlinkRecvVia (r : Reply) (t ep : ObjRef) (tl : L) : aag.hasAuthToLabel subjects .reply tl →
      ((tl, .syncSend, aag.objAbs ep) ∈ aag.policy ∨ (tl, .call, aag.objAbs ep) ∈ aag.policy) →
      r.replyTcb = some t → (aag.objAbs t, .receive, aag.objAbs ep) ∈ aag.policy →
      IntegrityAtomic aag activate subjects l (some (.reply r)) (some (.reply { r with replyTcb := none }))
  | replyLinkVia (r : Reply) (t ep : ObjRef) : aag.hasAuthToLabel subjects .reply (aag.objAbs t) →
      (aag.objAbs t, .call, aag.objAbs ep) ∈ aag.policy → (l, .receive, aag.objAbs ep) ∈ aag.policy →
      r.replyTcb = none →
      IntegrityAtomic aag activate subjects l (some (.reply r)) (some (.reply { r with replyTcb := some t }))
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
      aag.hasAuthToLabel subjects .reply l → (y = sc.scYieldFrom ∨ y = none) →
      IntegrityAtomic aag activate subjects l (some (.schedContext sc n))
        (some (.schedContext { sc with scTcb := t, scReplies := rs, scYieldFrom := y } n))
  /-- **FL4 MCS design clause** (S2c `scBind`, S2f `schedContextUnbindTcb` / `…Ntfn` / `…YieldFrom`): the thread, yield and
  notification links of a scheduling context, by a subject with `schedBind` authority to its label. -/
  | scLink (sc : SchedContext) (n : Nat) (t' y' nt' : Option ObjRef) : aag.hasAuthToLabel subjects .schedBind l →
      IntegrityAtomic aag activate subjects l (some (.schedContext sc n))
        (some (.schedContext { sc with scTcb := t', scYieldFrom := y', scNtfn := nt' } n))
  /-- **FL4 MCS design clause** (S3, Architect ruling O3, guard locked): `replyPush` on the callee side binds the context
  to a thread of the subject and pushes a Reply object of the subject on its stack; it changes only `scTcb` and
  `scReplies`. Authority: the subject may reply to a label `tl` the context's label `l` has `schedBind` over. -/
  | scPushReply (sc : SchedContext) (n : Nat) (t r : ObjRef) (tl : L) :
      aag.hasAuthToLabel subjects .reply tl → (l, .schedBind, tl) ∈ aag.policy → aag.objAbs r ∈ subjects →
      aag.objAbs t ∈ subjects →
      IntegrityAtomic aag activate subjects l (some (.schedContext sc n))
        (some (.schedContext { sc with scTcb := some t, scReplies := r :: sc.scReplies } n))
  /-- **FL4 MCS design clause** (S3, β1): the handler endpoint of a timeout fault is changed on behalf of the thread
  `tl` the subject may reply to, whose label has `reset` over it. -/
  | epVia (e e' : Endpoint) (tl : L) : aag.hasAuthToLabel subjects .reply tl → (tl, .reset, l) ∈ aag.policy →
      IntegrityAtomic aag activate subjects l (some (.endpoint e)) (some (.endpoint e'))
  /-- **FL4 MCS design clause**: a `Call` links the caller to a Reply object of a receiver of the endpoint the
  caller may `call`: `replyTcb` / `replySc` are set to a thread / context of the calling subject. -/
  | replyLink (r : Reply) (t : ObjRef) (sc' : Option ObjRef) (ep s : L) :
      s ∈ subjects → (s, .call, ep) ∈ aag.policy → (l, .receive, ep) ∈ aag.policy →
      aag.objAbs t ∈ subjects →
      (sc' = r.replySc ∨ ∃ sc, sc' = some sc ∧ ∃ s' ∈ subjects, (aag.objAbs sc, .schedBind, s') ∈ aag.policy) →
      IntegrityAtomic aag activate subjects l (some (.reply r))
        (some (.reply { replyTcb := some t, replySc := sc' }))
  /-- **FL4 MCS design clause** (S3): the receiver's reservation of a Reply object is dropped by a sender (`fl4SendIpc`'s
  `replyUnlinkTcb dest`) or a waker (`cancelIpc` after `sendSignal`): the subject may send / notify on an endpoint
  `e` the Reply's label `l` receives on. -/
  | replyUnlinkRecv (r : Reply) (e s : L) : s ∈ subjects →
      ((s, .syncSend, e) ∈ aag.policy ∨ (s, .notify, e) ∈ aag.policy) → (l, .receive, e) ∈ aag.policy →
      IntegrityAtomic aag activate subjects l (some (.reply r)) (some (.reply { r with replyTcb := none }))
  /-- **FL4 MCS design clause** (S2f `replyUnlinkSc` / `schedContextUnbindReply`, S3 `bindScReply`'s previous head):
  the head link of a **subject** scheduling context is dropped. -/
  | replyScUnlink (r : Reply) (sc : ObjRef) : r.replySc = some sc →
      (∃ s ∈ subjects, (aag.objAbs sc, .schedBind, s) ∈ aag.policy) →
      IntegrityAtomic aag activate subjects l (some (.reply r)) (some (.reply { r with replySc := none }))
  /-- **FL4 MCS design clause**: the thread a Reply object links may unlink it (suspension, deletion of the
  caller), and so may a subject that may reply to the thread's label (`replyRemove` after a reply). -/
  | replyDrop (r : Reply) (t : ObjRef) : r.replyTcb = some t →
      (aag.objAbs t ∈ subjects ∨ aag.hasAuthToLabel subjects .reply (aag.objAbs t)) →
      IntegrityAtomic aag activate subjects l (some (.reply r))
        (some (.reply { replyTcb := none, replySc := none }))
  /-- **FL4 MCS design clause** (S0 delta 6, S2f G-I): the same drop with the `replySc` link **kept** (a Reply object's thread
  link is dropped while its context stack is untouched). -/
  | replyDropKeep (r : Reply) (t : ObjRef) : r.replyTcb = some t →
      (aag.objAbs t ∈ subjects ∨ aag.hasAuthToLabel subjects .reply (aag.objAbs t)) →
      IntegrityAtomic aag activate subjects l (some (.reply r)) (some (.reply { r with replyTcb := none }))
  /-- l4v `arch_troa_asidpool_clear`. -/
  | asidPool (p p' : BitVec 9 → Option ObjRef) : AsidPoolIntegrity aag subjects p p' →
      IntegrityAtomic aag activate subjects l (some (.archObj (.asidPool p))) (some (.archObj (.asidPool p')))
  /-- **FL4 MCS** (delta 6, twin of A64): a signal to its **bound** notification wakes an endpoint receiver. -/
  | tcbBoundWake (t : Tcb) (regs : UserRegs) (ep ntfn : ObjRef) (sc' : Option ObjRef) (f' : Option Fault) (s : L) :
      epRecvBlocked ep t.tcbState → t.tcbBoundNotification = some ntfn → s ∈ subjects →
      (s, .notify, aag.objAbs ntfn) ∈ aag.policy → (l, .receive, aag.objAbs ntfn) ∈ aag.policy →
      (sc' = t.tcbSchedContext ∨ (t.tcbSchedContext = none ∧ ∃ sc, sc' = some sc ∧
        (aag.objAbs ntfn, .sigDonate, aag.objAbs sc) ∈ aag.policy)) → (f' = t.tcbFault ∨ f' = none) →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbState := .running, tcbFault := f',
                              tcbSchedContext := sc' }))
  /-- **FL4 MCS** (S1, twin of A64): a signal wakes a thread blocked on the notification. -/
  | tcbNtfnWake (t : Tcb) (regs : UserRegs) (ntfn : ObjRef) (sc' : Option ObjRef) (f' : Option Fault) (s : L) :
      s ∈ subjects → (s, .notify, aag.objAbs ntfn) ∈ aag.policy → (l, .receive, aag.objAbs ntfn) ∈ aag.policy →
      t.tcbState = .blockedOnNotification ntfn →
      (sc' = t.tcbSchedContext ∨ (t.tcbSchedContext = none ∧ ∃ sc, sc' = some sc ∧
        (aag.objAbs ntfn, .sigDonate, aag.objAbs sc) ∈ aag.policy)) → (f' = t.tcbFault ∨ f' = none) →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbState := .running, tcbFault := f',
                              tcbSchedContext := sc' }))
  /-- **FL4 MCS** (S1, twin of A64): the context a signalled notification donates is bound to the woken thread. -/
  | scNtfnDonate (sc : SchedContext) (n : Nat) (t' : Option ObjRef) (ntfn : ObjRef) (s : L) :
      s ∈ subjects → (s, .notify, aag.objAbs ntfn) ∈ aag.policy → (aag.objAbs ntfn, .sigDonate, l) ∈ aag.policy →
      sc.scTcb = none → (∃ w, t' = some w ∧ (aag.objAbs w, .receive, aag.objAbs ntfn) ∈ aag.policy) →
      IntegrityAtomic aag activate subjects l (some (.schedContext sc n))
        (some (.schedContext { sc with scTcb := t' } n))
  /-- **FL4** (S1, twin of A64): activation in two steps, the registers first ... -/
  | tcbActivateRegs (t : Tcb) : t.tcbState = .restart → activate →
      IntegrityAtomic aag activate subjects l (some (.tcb t)) (some (.tcb { t with tcbArch := ipUpdate t.tcbArch }))
  /-- ... then `restart → running`. -/
  | tcbActivateRun (t : Tcb) : t.tcbState = .restart → activate →
      IntegrityAtomic aag activate subjects l (some (.tcb t)) (some (.tcb { t with tcbState := .running }))
  /-- **FL4 x86** (delta 6): the end of a guest's run at activation (`vmCheckF` / `vmReportF`). -/
  | tcbVcpuComplete (t : Tcb) (regs : UserRegs) : t.tcbState = .runningVM → activate →
      RegsKeep vcpuCompleteRegs t.tcbArch.tcbContext.userRegs regs →
      IntegrityAtomic aag activate subjects l (some (.tcb t))
        (some (.tcb { t with tcbArch := setRegs t.tcbArch regs, tcbState := .running }))
  /-- **FL4 x86** (delta 6, twin of A64): activation consumes the bound notification of the guest's thread. -/
  | ntfnActivateConsume (x : Notification) (b : Badge) (tid : ObjRef) : x.ntfnBoundTcb = some tid →
      (aag.objAbs tid, .receive, l) ∈ aag.policy → x.ntfnObj = .activeNtfn b → activate →
      IntegrityAtomic aag activate subjects l (some (.notification x))
        (some (.notification (ntfnObjUpdate (fun _ => .idleNtfn) x)))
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

/-- l4v `integrity_hyp_2`, **FL4 x86 design clause**: a VCPU outside the subjects is unchanged, or (the twin of A64
delta 6's `vcpuRunClear`) at activation a VCPU with a pending exit is marked reported; its binding `tcb` and everything
else stay. The report is `vmCheckF` on the thread the exit schedules. That a whole kernel entry reaches it is by reading
only: a stalled VM exit leaves the guest pending, and a later entry schedules it. -/
def IntegrityHyp (aag : PASX L) (subjects : Set L) (activate : Prop) (x : ObjRef) (σ σ' : State Z) : Prop :=
  aag.objAbs x ∉ subjects → ∀ v, vcpuAt σ x = some v →
    vcpuAt σ' x = some v ∨ (activate ∧ v.exit.pending = true ∧ vcpuAt σ' x = some v.reported)

/-- The frame of a thread's IPC buffer when it is a read-write non-device page: where a guest's report is written. -/
def vmRunBuffers (σ : State Z) (p : ObjRef) : Set ObjRef :=
  match tcbOf σ p with
  | some t =>
    match t.tcbIpcframe with
    | .archObjectCap (.pageCap false p' R _ sz _) => if vmReadWrite ⊆ R then ptrRange p' (pageBitsForSize sz) else ∅
    | _ => ∅
  | none => ∅

/-- l4v `fpu_of_state`: the effective FPU state of a thread. The FPU owner's lives in the hardware
(`readFpuStateVal`), any other thread's is its saved `userFpuState`. -/
def fpuOfState (σ : State Z) (t : ObjRef) : Option FpuState :=
  (tcbOf σ t).map fun x =>
    if σ.archState.x64CurrentFpuOwner = some t then readFpuStateVal σ.machineState.machineStateRest
    else x.tcbArch.tcbContext.userFpuState

/-- `fpuOfState` is unchanged when the saved image, the owner and the hardware image are. -/
theorem fpuOfState_congr {σ σ' : State Z} {t : ObjRef}
    (h : (tcbOf σ t).map (fun x => x.tcbArch.tcbContext.userFpuState) =
      (tcbOf σ' t).map (fun x => x.tcbArch.tcbContext.userFpuState))
    (ho : σ'.archState.x64CurrentFpuOwner = σ.archState.x64CurrentFpuOwner)
    (hm : readFpuStateVal σ'.machineState.machineStateRest = readFpuStateVal σ.machineState.machineStateRest) :
    fpuOfState σ t = fpuOfState σ' t := by
  unfold fpuOfState
  rw [ho, hm]
  cases h1 : tcbOf σ t <;> cases h2 : tcbOf σ' t <;> simp [h1, h2] at h ⊢
  split <;> simp [h]

/-- l4v `integrity_fpu_2`: the effective FPU state of a thread outside the subjects is kept. -/
def IntegrityFpu (aag : PASX L) (subjects : Set L) (x : ObjRef) (σ σ' : State Z) : Prop :=
  aag.objAbs x ∉ subjects → fpuOfState σ x = fpuOfState σ' x

/-- **FL4 x86 design clause**: the allocated-I/O-port bitmap changes at a port only under `control` over the label
`ioAbs p`. -/
def IntegrityIo (aag : PASX L) (subjects : Set L) (σ σ' : State Z) (p : IoPort) : Prop :=
  σ.archState.x64AllocatedIoPorts p = σ'.archState.x64AllocatedIoPorts p ∨ aag.hasAuthToLabel subjects .control (HasIoAbs.ioAbs p)

/-- l4v `integrity_subjects` (`Access.thy:898`), without the obsolete `X` (globals) parameter: the state-wide
integrity relation for the kernel run on behalf of `subjects`. `rq` / `relq` are ready / release queues (MCS). -/
structure IntegritySubjects (aag : PASX L) (subjects : Set L) (activate : Prop) (σ σ' : State Z) : Prop where
  obj : ∀ x, IntegrityObj (IntegrityAtomic aag activate subjects (aag.objAbs x)) (σ.kheap x) (σ'.kheap x)
  cdt : ∀ q, IntegrityCdt (fun p : CslotPtr => aag.objAbs p.1 ∈ subjects) σ.cdt q (cdtView σ q) (cdtView σ' q)
  irq : ∀ i, IntegrityIrq aag subjects i (σ.interruptIrqNode i, σ.interruptStates i)
                (σ'.interruptIrqNode i, σ'.interruptStates i)
  rq : ∀ d p, IntegrityRq aag subjects (aag.domainAbs d) (σ.readyQueues d p) (σ'.readyQueues d p)
  relq : IntegrityRelQ aag subjects aag.objAbs σ.releaseQueue σ'.releaseQueue
  mem : ∀ x, IntegrityMem aag subjects aag.objAbs canReceiveIpc (· = ThreadState.running) blockedBR
                (· = ThreadState.runningVM) activate (tcbStates σ)
                (tcbStates σ') (authIpcBuffers σ) (vmRunBuffers σ) x (σ.machineState.underlyingMemory x)
                (σ'.machineState.underlyingMemory x)
  dev : ∀ x, IntegrityDevice aag subjects aag.objAbs x (σ.machineState.deviceState x) (σ'.machineState.deviceState x)
  asids : ∀ x a, IntegrityAsids aag subjects x a σ σ'
  hyp : ∀ x, IntegrityHyp aag subjects activate x σ σ'
  fpu : ∀ x, IntegrityFpu aag subjects x σ σ'
  io : ∀ p, IntegrityIo aag subjects σ σ' p

/-- l4v `integrity aag X st s` = `integrity_subjects {pasSubject aag} aag (pasMayActivate aag) X st s`. -/
abbrev Integrity (aag : PASX L) (σ σ' : State Z) : Prop :=
  IntegritySubjects aag {aag.subject} aag.mayActivate σ σ'

end

end

end Fl4Proofs.P4
