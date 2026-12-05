/-
P3 (aarch64, A64-P3 Stage 3, T3 dispatch): **the IPC dispatch group** (`Stage3DispBaseA`): Notification send on the arms
waking no thread (`JSyscallA.signalQuietA`), waking a waiting thread (`JSyscallA.signalWaitingA`) and waking a
receive-blocked bound thread, with or without a reply object (`JSyscallA.signalBoundRecvA`), CNode CancelBadgedSends
(`JSyscallA.cancelBadgedA`).

Endpoint send / call (the `*DispA` wrappers of `P3/Stage3IpcBodyA`): non-blocking with no receiver, blocking with no
receiver, to a waiting receiver (plain or call without grant; donating call; non-donating call); Reply (detached, live,
to a faulted caller).

Notification send to a bound thread running a VCPU (`JSyscallA.signalRunningVmA`).
Pending lift: the `Err` returns.
A new arm is a constructor of `IpcScopeA` and a case of `IpcScopeA.sound`.

Named premises: [P] `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hc`, `hCs`, `hmb`, `hmax`, `htu`; [S] `h1`
(`numNodes = 1`, CancelBadgedSends and the waking Notification sends).
New module.
-/
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3SignalVmA
import Fl4ProofsA64.P3.Stage3SigBoundRecA
import Fl4ProofsA64.P3.Stage3CancelBadgedA
import Fl4ProofsA64.P3.Stage3IpcBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The IPC arms in scope** (module docstring), indexed as the other groups. -/
inductive IpcScopeA (Z : XSetsA) (OS N E Rp : Set U64) (ar : machine.Arch A) (s : S) (σ : State Unit) (m : McState) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (State Unit → Prop) → Prop
  | signalQuiet
      {p badge slot lbl len buf : U64} {recv blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {x : Notification}
      (hc : m.curCore < fl4A64Platform.numNodes)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Notification p badge true recv)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hp : p ∈ N) (hk : σ.kheap (specPtr p) = some (.notification x)) (hq : QuietSigA σ x) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot blk call don fp buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          sendSignal (Z := Unit) (specPtr p) badge.bv σ1 = ({((), σ')}, False))
  | signalWaiting
      {p badge slot lbl len buf : U64} {recv blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {x : Notification} {q : List ObjRef}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Notification p badge true recv)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hp : p ∈ N) (hk : σ.kheap (specPtr p) = some (.notification x)) (hw : x.ntfnObj = .waitingNtfn q) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot blk call don fp buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (sendSignal (Z := Unit) (specPtr p) badge.bv σ1).1)
  | signalBoundRecv
      {p badge slot lbl len buf : U64} {recv blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {x : Notification} {t e' : ObjRef} {xt : Tcb} {ro : Option ObjRef} {d : ReceiverPayload}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Notification p badge true recv)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hp : p ∈ N) (hk : σ.kheap (specPtr p) = some (.notification x)) (hidle : x.ntfnObj = .idleNtfn)
      (hb : x.ntfnBoundTcb = some t) (hkt : σ.kheap t = some (.tcb xt))
      (hs : xt.tcbState = .blockedOnReceive e' ro d) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot blk call don fp buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (sendSignal (Z := Unit) (specPtr p) badge.bv σ1).1)
  | signalRunningVm
      {p badge slot lbl len buf : U64} {recv blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {x : Notification} {t : ObjRef} {xt : Tcb}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Notification p badge true recv)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hp : p ∈ N) (hk : σ.kheap (specPtr p) = some (.notification x)) (hidle : x.ntfnObj = .idleNtfn)
      (hb : x.ntfnBoundTcb = some t) (hkt : σ.kheap t = some (.tcb xt))
      (hs : xt.tcbState = .ext .runningVM) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot blk call don fp buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (sendSignal (Z := Unit) (specPtr p) badge.bv σ1).1)
  | cancelBadged
      {slot lbl len buf index depth dest p b c0 cr cgs cg : U64} {blk call don : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .CNode c0 cr cgs cg)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.CNodeCancelBadgedSends) (hl2 : ¬ len < 2#u64)
      (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
      (hd : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
      (hres : cspace.lookup_target_slot st s (.CNode c0 cr cgs cg) index depth = ok (.Ok dest))
      (hdc : capA st s dest = .Endpoint p b true true true true) (hdOS : dest ∈ OS) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok (), σ') ∈ ((invokeCnode (Z := Unit)
            (.cancelBadgedSendsCall (.endpointCap (specPtr p) b.bv Fl4SpecA64.allRights))).run σ1).1)
  | sendNoblock
      {p badge slot lbl len buf : U64} {recv grant grantReply call don fp : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {x : Endpoint}
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
      (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hp : p ∈ E) (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot false call don fp buf extra
        (fun σ' => setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ')}, False) ∧
          sendIpc (Z := Unit) false call badge.bv grant grantReply don σ.curThread (specPtr p) σ' =
            ({((), σ')}, False))
  | sendBlock
      {p badge slot lbl len buf : U64} {recv grant grantReply call don fp : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {x : Endpoint}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
      (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hp : p ∈ E) (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot true call don fp buf extra
        (fun σ' => ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (sendIpc (Z := Unit) true call badge.bv grant grantReply don σ.curThread (specPtr p) σ1).1)
  | sendRecv
      {p badge slot lbl len buf : U64} {recv grant grantReply blk call don fp : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {d : U64} {q : List ObjRef}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
      (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hp : p ∈ E) (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
      (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
        ipcBufOfA false x = none ∨
        unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
      (hbr0 : (call = false ∧ don = false) ∨ (call = true ∧ grant = false ∧ grantReply = false)) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot blk call don fp buf extra
        (fun σ' => ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (sendIpc (Z := Unit) blk call badge.bv grant grantReply don σ.curThread (specPtr p) σ1).1)
  | sendDonate
      {p badge slot lbl len buf : U64} {recv grant grantReply blk fp : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {d : U64} {q : List ObjRef}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
      (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hp : p ∈ E) (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
      (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
        ipcBufOfA false x = none ∨
        unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
      (hg : grant = true ∨ grantReply = true)
      (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
        y.tcbSchedContext = none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd)
      (hV : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) = 0#u64) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot blk true true fp buf extra
        (fun σ' => ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (sendIpc (Z := Unit) blk true badge.bv grant grantReply true σ.curThread (specPtr p) σ1).1)
  | sendNoDon
      {p badge slot lbl len buf : U64} {recv grant grantReply blk fp : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {d : U64} {q : List ObjRef}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
      (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hp : p ∈ E) (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
      (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
        ipcBufOfA false x = none ∨
        unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
      (hg : grant = true ∨ grantReply = true)
      (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
        y.tcbSchedContext ≠ none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot blk true true fp buf extra
        (fun σ' => ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (sendIpc (Z := Unit) blk true badge.bv grant grantReply true σ.curThread (specPtr p) σ1).1)
  | replyDetached
      {r slot lbl len buf : U64} {grant blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} {x : Reply}
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hr : r ∈ Rp) (hk : σ.kheap (specPtr r) = some (.reply x)) (hdet : x.replyTcb = none) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot blk call don fp buf extra
        (fun σ' => setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ')}, False) ∧
          doReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ' = ({((), σ')}, False))
  | replyLive
      {r slot lbl len buf d : U64} {grant blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} {xr : Reply}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hr : r ∈ Rp) (hk : σ.kheap (specPtr r) = some (.reply xr)) (hcl : xr.replyTcb = some (specPtr d))
      (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
        ipcBufOfA false x = none ∨
        unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
      (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
        y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot blk call don fp buf extra
        (fun σ' => ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (fl4DoReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ1).1)
  | replyFault
      {r slot lbl len buf d : U64} {grant blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} {xr : Reply}
      {f : Fl4SpecA64.Fault}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hr : r ∈ Rp) (hk : σ.kheap (specPtr r) = some (.reply xr)) (hcl : xr.replyTcb = some (specPtr d))
      (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
        y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = some f)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
      (hok : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
        FaultReplyOKA (L := L) s d
          (unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miLength) f) :
      IpcScopeA Z OS N E Rp ar s σ m lbl len slot blk call don fp buf extra
        (fun σ' => ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (fl4DoReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ1).1)

variable {st}

/-- **The IPC group is sound** (module docstring). -/
theorem IpcScopeA.sound {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : IpcScopeA st Z OS N E Rp ar s σ m lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | sendNoblock hslot hcov hcap hext hp hk hc =>
    exact J.sendNoblockDispA hslot hcov hcap hext hp hk hc
  | sendBlock hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hc =>
    exact J.sendBlockDispA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hc
  | sendRecv hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hbr0 =>
    exact J.sendRecvDispA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hbr0
  | sendDonate hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hg hrcv hV =>
    exact J.sendDonateDispA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hg hrcv hV
  | sendNoDon hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hg hrcv =>
    exact J.sendNoDonDispA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hg hrcv
  | replyDetached hslot hcov hcap hext hr hk hdet =>
    exact J.replyDetachedDispA hslot hcov hcap hext hr hk hdet
  | replyLive hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hsnd hrcv hmax htu hconv =>
    exact J.replyLiveDispA hA hM hPl hfm hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hsnd hrcv hmax htu hconv
  | replyFault hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hrcv hmax htu hconv hok =>
    exact J.replyFaultDispA hA hM hPl hfm hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hrcv hmax htu hconv hok
  | signalQuiet hc hmb hmax htu hslot hcov hcap hext hSC hp hk hq =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, ⟨B, hcur⟩, Q, Rl, J2⟩ :=
      J.signalQuietA hA hM hPl hfm hc hmb hmax htu hslot hcov hcap hext hSC hp hk hq
    exact ⟨_, _, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, curW_keptA J.toJStage3A J2 hcur, A64RelS3.ofJ J2 B, (by intro e; cases e)⟩
  | signalWaiting hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hw =>
    have hn : fl4A64Platform.numNodes ≤ n :=
      h1.symm ▸ Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) J.sinv.mc.curCore_lt)
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, ⟨hI, hD, hid, hQ⟩, Q, Rl, J2⟩ :=
      J.signalWaitingA hA hM hPl hfm hCs h1 hn hmb hmax htu hslot hcov hcap hext hSC hp hk hw
    subst e1
    have B := Sched.BodyEndA.ofSignalA J hkc hspec hI hD hid hQ J2.sr.inv J2.sinv.zc
    exact ⟨_, _, _, σ2, hdec, ⟨xc, _, hkc, rfl, hsp, hspec⟩, curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1, (by intro e; cases e)⟩
  | signalBoundRecv hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hidle hb hkt hs =>
    have hn : fl4A64Platform.numNodes ≤ n :=
      h1.symm ▸ Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) J.sinv.mc.curCore_lt)
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, ⟨hI, hD, hid, hQ⟩, Q, Rl, J2⟩ :=
      J.signalBoundRecvA hA hM hPl hfm hCs h1 hn hmb hmax htu hslot hcov hcap hext hSC hp hk hidle hb hkt hs
    subst e1
    have B := Sched.BodyEndA.ofSignalA J hkc hspec hI hD hid hQ J2.sr.inv J2.sinv.zc
    exact ⟨_, _, _, σ2, hdec, ⟨xc, _, hkc, rfl, hsp, hspec⟩, curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1, (by intro e; cases e)⟩
  | signalRunningVm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hidle hb hkt hs =>
    have hc : m.curCore < fl4A64Platform.numNodes := by
      rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, ⟨B, hcur⟩, Q, Rl, J2⟩ :=
      J.signalRunningVmA hA hM hPl hfm hc hmb hmax htu hCs h1 hslot hcov hcap hext hSC hp hk hidle hb hkt hs
    exact ⟨_, _, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, by rw [hspec]; exact Set.mem_singleton _⟩,
      curW_keptA J.toJStage3A J2 hcur, A64RelS3.ofJ J2 B, (by intro e; cases e)⟩
  | cancelBadged hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl hl2 hi hd hres hdc hdOS =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, ⟨B, hcur⟩, Q, Rl, J2⟩ :=
      J.cancelBadgedA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl hl2 hi hd hres hdc hdOS
    exact ⟨_, _, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, curW_keptA J.toJStage3A J2 hcur, A64RelS3.ofJ J2 B, (by intro e; cases e)⟩

end

end

end Fl4ProofsA64.P3
