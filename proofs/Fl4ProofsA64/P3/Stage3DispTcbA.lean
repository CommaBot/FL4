/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **the TCB dispatch group** (`Stage3DispBaseA`): UnbindNotification on a bound
thread (`JSyscallA.unbindNtfnA`), SetMCPriority (`JSyscallA.setMcpA`), SetPriority of an inactive thread (`JSyscallA.setPrioInactiveA`), SetPriority writing only the priority word (`JSyscallA.setPrioPlainA`), of an endpoint-blocked thread (`JSyscallA.setPrioEpA`), of a notification-blocked thread (`JSyscallA.setPrioNtfnA`), of a runnable queued or current thread (`JSyscallA.setPrioQueuedA`), BindNotification (`JSyscallA.bindNtfnA`),
SetTLSBase on another thread (`JSyscallA.setTlsA`), SetTimer (`JSyscallA.setTimerA`), SetPACKeys (`JSyscallA.setPacKeysA`), Resume of a runnable
thread (`JSyscallA.resumeRunnableA`), Resume of a stopped thread (`JSyscallA.resumeStoppedA`), WriteFPU (`JSyscallA.writeFpuA`), ReadFPU (`JSyscallA.readFpuA`), SetFlags (`JSyscallA.setFlagsA`), Suspend with a live VCPU run (`JSyscallA.tcbSuspendA`,
ending in `BodyEndA`: the cancel and the suspension are one `DelStepA` step, `Stage3DelFinThrA`), SetSchedParams with a
null fault handler and any SC change (`JSyscallA.setSchedParamsEpA`), SetSchedParams with an endpoint fault handler
with any SC change (`JSyscallA.setSchedParamsEpA`), SetHighVSpace with a null or a live window cap
(`JSyscallA.setHighVSpaceA`; the perform is `invoke_set_high_vspace`, not `invoke_tcb`), SetSpace with a null or
endpoint fault handler and native or Stage-2 roots (`JSyscallA.setSpaceA`).

A new arm is a constructor of `TcbScopeA` and a case of `TcbScopeA.sound`.

Named premises: [P] `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [P] `hmb`, `hmax`, `htu`; [P] SetPACKeys' `hprobe`,
`hsupported`, `hepoch`, `hk` (`TcbArchKeepsA`), `hbuf`; WriteFPU's [P] `hflush`, `hsan`, `hrel`,
`hk`, [S] `howner` (known gap: the FPU owner hand-over is not lifted); ReadFPU's [P] `hflush`, `hk`, [S] `howner`,
[S] `hbuf` (known scope limit: the destination frame holds no tracked IPC-buffer word; the index `Bf` of `TcbScopeA`
is the record's buffer set); SetFlags' [J] `hfl` (the flags word; missing
record fact), [P] `hX`, `hrel`, `hk`, [S] `howner`; [S] `h1` (`numNodes = 1`, the remote
stall).
New module.
-/
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3TcbUnbindA
import Fl4ProofsA64.P3.Stage3TcbMcpA
import Fl4ProofsA64.P3.Stage3TcbPrioA
import Fl4ProofsA64.P3.Stage3TcbPrioPlainA
import Fl4ProofsA64.P3.Stage3TcbPrioEpArmA
import Fl4ProofsA64.P3.Stage3TcbPrioNtfnA
import Fl4ProofsA64.P3.Stage3TcbPrioQArmA
import Fl4ProofsA64.P3.Stage3TcbBindA
import Fl4ProofsA64.P3.Stage3TcbTlsA
import Fl4ProofsA64.P3.Stage3TcbTlsSelfA
import Fl4ProofsA64.P3.Stage3TcbTimerA
import Fl4ProofsA64.P3.Stage3TcbPacA
import Fl4ProofsA64.P3.Stage3TcbResumeNoopA
import Fl4ProofsA64.P3.Stage3TcbResumeRqA
import Fl4ProofsA64.P3.Stage3TcbFpuA
import Fl4ProofsA64.P3.Stage3TcbFpuRdA
import Fl4ProofsA64.P3.Stage3TcbFlagsA
import Fl4ProofsA64.P3.Stage3TcbReadRegsA
import Fl4ProofsA64.P3.Stage3TcbReadCallA
import Fl4ProofsA64.P3.Stage3TcbReadRegsSuspA
import Fl4ProofsA64.P3.Stage3TcbReadCallSuspA
import Fl4ProofsA64.P3.Stage3TcbSuspendArmA
import Fl4ProofsA64.P3.Stage3TcbRegWriteArmA
import Fl4ProofsA64.P3.Stage3TcbRegCopyArmA
import Fl4ProofsA64.P3.Stage3TcbRegResumeA
import Fl4ProofsA64.P3.Stage3TcbRegCopyRsA
import Fl4ProofsA64.P3.Stage3TcbRegCopySelfA
import Fl4ProofsA64.P3.Stage3TcbRegCopySuspA
import Fl4ProofsA64.P3.Stage3LiftTcbBufA
import Fl4ProofsA64.P3.Stage3LiftTcbBufNzA
import Fl4ProofsA64.P3.Stage3LiftTcbTimeoutA
import Fl4ProofsA64.P3.Stage3LiftTcbTimeoutNnA
import Fl4ProofsA64.P3.Stage3LiftTcbSspA
import Fl4ProofsA64.P3.Stage3LiftTcbSspEpA
import Fl4ProofsA64.P3.Stage3LiftTcbHighA
import Fl4ProofsA64.P3.Stage3LiftTcbSpaceA
import Fl4ProofsA64.P3.Stage3LiftTcbCfgA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The TCB arms in scope** (module docstring), indexed as the other groups. -/
inductive TcbScopeA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (ar : machine.Arch A) (s : S) (a : A)
    (σ : State Unit) (Bf : Set (U64 × Fl4SpecA64.Word)) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (State Unit → Prop) → Prop
  | unbindNtfn
      {slot lbl len buf t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBUnbindNotification) (hb : L.mem s (boundA t) ≠ 0#u64) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.notificationControl (specPtr t) none)).run σ1).1)
  | setMcp
      {slot lbl len buf t p auth argSlot : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetMCPriority)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
      (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
      (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none
            (some (BitVec.ofNat 8 p.val, specPtr auth)) none none)).run σ1).1)
  | setPrioInactive
      {slot lbl len buf t p auth argSlot : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {y : Tcb}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetPriority)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
      (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
      (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p)
      (hy : σ.kheap (specPtr t) = some (.tcb y)) (hin : y.tcbState = .inactive) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none none
            (some (BitVec.ofNat 8 p.val, specPtr auth)) none)).run σ1).1)
  | setPrioPlain
      {slot lbl len buf t p auth argSlot : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {y : Tcb}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetPriority)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
      (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
      (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p)
      (hy : σ.kheap (specPtr t) = some (.tcb y)) (htc : specPtr t ≠ σ.curThread)
      (hpl : y.tcbState = .inactive ∨ (∃ r, y.tcbState = .blockedOnReply r) ∨
        (runnable y.tcbState = true ∧ ∀ d q, specPtr t ∉ σ.readyQueues d q)) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none none
            (some (BitVec.ofNat 8 p.val, specPtr auth)) none)).run σ1).1)
  | setPrioEp
      {slot lbl len buf t p auth argSlot : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {y : Tcb}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetPriority)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
      (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
      (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      {p0 : ObjRef} (hy : σ.kheap (specPtr t) = some (.tcb y)) (htc : specPtr t ≠ σ.curThread)
      (hb : epBlocked y.tcbState = some p0) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none none
            (some (BitVec.ofNat 8 p.val, specPtr auth)) none)).run σ1).1)
  | setPrioNtfn
      {slot lbl len buf t p auth argSlot : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {y : Tcb}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetPriority)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
      (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
      (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      {p0 : ObjRef} (hy : σ.kheap (specPtr t) = some (.tcb y)) (htc : specPtr t ≠ σ.curThread)
      (hb : y.tcbState = .blockedOnNotification p0) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none none
            (some (BitVec.ofNat 8 p.val, specPtr auth)) none)).run σ1).1)
  | setPrioQueued
      {slot lbl len buf t p auth argSlot : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {y : Tcb}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetPriority)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
      (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
      (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p)
      (hy : σ.kheap (specPtr t) = some (.tcb y)) (hrun : runnable y.tcbState = true)
      (hqc : (∃ d q, specPtr t ∈ σ.readyQueues d q) ∨ specPtr t = σ.curThread) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none none
            (some (BitVec.ofNat 8 p.val, specPtr auth)) none)).run σ1).1)
  | bindNtfn
      {slot lbl len buf t p badge ns : U64} {blk call don send : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBBindNotification)
      (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some ns))
      (hns : ns ∈ OS) (hncap : capA st s ns = .Notification p badge send true)
      (hfree : L.mem s (boundA t) = 0#u64) (hq : obj.Ntfn.head st p s = ok 0#u64)
      (hnfree : obj.Ntfn.bound_tcb st p s = ok 0#u64) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.notificationControl (specPtr t) (some (specPtr p)))).run σ1).1)
  | setTls
      {slot lbl len buf t v : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetTLSBase) (hlen : ¬ len < 1#u64)
      (hv : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok v) (hne : t ≠ L.curW s) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.setTLSBase (specPtr t) v.bv)).run σ1).1)
  | setTimer
      {slot lbl len buf t d bd : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetTimer) (hlen : ¬ len < 2#u64)
      (hd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok d)
      (hbd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok bd) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((invokeFl4Tcb (.setTimer (specPtr t) d.bv bd.bv)).run σ1).1)
  | setTlsSelf
      {slot lbl len buf t v : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetTLSBase) (hlen : ¬ len < 1#u64)
      (hv : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok v) (hself : t = L.curW s) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.setTLSBase (specPtr t) v.bv)).run σ1).1)
  | setPacKeys
      {slot lbl len buf t flags epoch : U64} {a' : A} {blk call don : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetPACKeys) (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 : U64)
      (hlen : ¬ len < 11#u64)
      (hflags : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
      (hmask : flags &&& ~~~fl4_abi.consts.pac_flag.MASK = 0#u64)
      (hprobe : flags ≠ 0#u64 → ar.has_pauth a = ok fl4A64Platform.hasPauth)
      (hsupported : flags ≠ 0#u64 → fl4A64Platform.hasPauth = true)
      (hepoch : ar.next_pac_epoch a = ok (epoch, a')) (hk : TcbArchKeepsA ar AR)
      (hbuf : ∀ i : U64, i.val < 11 → ¬ i < msg.N_MSG_REGISTERS → buf ≠ 0#u64 →
        let b := bufWA buf (core.num.U64.wrapping_add i 1#u64)
        Aligned b ∧ b ≠ stA (L.curW s) ∧ b ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)
      (g0 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok k0)
      (g1 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 2#u64 = ok k1)
      (g2 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 3#u64 = ok k2)
      (g3 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 4#u64 = ok k3)
      (g4 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 5#u64 = ok k4)
      (g5 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 6#u64 = ok k5)
      (g6 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 7#u64 = ok k6)
      (g7 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 8#u64 = ok k7)
      (g8 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 9#u64 = ok k8)
      (g9 : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 10#u64 = ok k9) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc, σ.kheap σ.curThread = some (.tcb xc) ∧ σ' = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ')}, False) ∧
          ∀ f ks, (invokeFl4Tcb (.setPacKeys (specPtr t) f ks)).run σ' = ({(.ok [], σ')}, False))
  | resumeRunnable
      {slot lbl len buf t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} {y : Tcb}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hlbl : lbl = fl4_abi.label.TCBResume) (hy : σ.kheap (specPtr t) = some (.tcb y))
      (hrun : y.tcbState = .running ∨ y.tcbState = .restart) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc, σ.kheap σ.curThread = some (.tcb xc) ∧ σ' = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ')}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.resume (specPtr t))).run σ').1)

  | resumeStopped
      {slot lbl len buf t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} {y : Tcb}
      {sl : CslotPtr}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄) (hmbF : ∀ a, Fl4MinBudgetAgreeA ar a)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBResume) (hsl : specCapAtA σ sl = some (.threadCap (specPtr t)))
      (hy : σ.kheap (specPtr t) = some (.tcb y)) (hstop : ¬ runnable y.tcbState = true ∧ ¬ idle y.tcbState) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.resume (specPtr t))).run σ1).1)

  | writeFpu
      {slot lbl len buf t fs offset ptr rights asid va : U64} {size : capability.FrameSize} {mapped stage2 : Bool}
      {aF aS a' : A} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBWriteFPU)
      (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some fs)) (hlen : len ≥ 1#u64)
      (hoff : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok offset)
      (hfcap : capA st s fs = .Frame ptr size rights false mapped stage2 asid va)
      (hread : rights ≠ capability.VM_KERNEL_ONLY) (halign : offset.val % 64 = 0)
      (hroom : offset.val + 520 ≤ fpuFrameBytesPubA size)
      (hflush : ar.fpu_flush a t = ok aF) (hsan : ar.fpu_sanitise aF t = ok aS) (hrel : ar.fpu_reload aS t = ok a')
      (hk : TcbArchKeepsA ar AR)
      (howner : σ.archState.armCurrentFpuOwner ≠ some (specPtr t)) (hfs : fs ∈ OS) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((invokeFl4Tcb (.fpuTransfer (specPtr t) false
            (specPtr (core.num.U64.wrapping_add ptr offset)))).run σ1).1)

  | setFlags
      {slot lbl len buf t clear set : U64} {a' : A} {blk call don : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1) (hX : StoreExt st)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetFlags) (hlen : ¬ len < 2#u64)
      (hclear : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok clear)
      (hset : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok set)
      (hfl : ∀ y, σ.kheap (specPtr t) = some (.tcb y) → wordToTcbFlags (L.mem s (tTflA t)).bv = y.tcbFlags)
      (hrel : (if (fl4TcbFlagsWord (L.mem s (tTflA t)).bv clear.bv set.bv &&& 1 ≠ 0) then ar.fpu_release a t
        else ok a) = ok a')
      (hk : TcbArchKeepsA ar AR)
      (howner : fl4TcbFlagsWord (L.mem s (tTflA t)).bv clear.bv set.bv &&& 1 ≠ 0 →
        σ.archState.armCurrentFpuOwner ≠ some (specPtr t)) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ3 => ∃ xc σ1 σ2 d, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok d, σ2) ∈ ((invokeFl4Tcb (.setFlags (specPtr t) clear.bv set.bv)).run σ1).1 ∧
          σ2.curThread = σ.curThread ∧
          ((), σ3) ∈ ((do
            Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, d))
            Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1)

  | readFpu
      {slot lbl len buf t fs offset ptr rights asid va bits : U64} {size : capability.FrameSize}
      {mapped stage2 : Bool} {aF : A} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBReadFPU)
      (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some fs)) (hlen : len ≥ 1#u64)
      (hoff : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok offset)
      (hfcap : capA st s fs = .Frame ptr size rights false mapped stage2 asid va)
      (hwrite : rights = capability.VM_READ_WRITE) (halign : offset.val % 64 = 0)
      (hbits : capability.FrameSize.bits size = ok bits) (hroom : offset.val + 520 ≤ fpuFrameBytesPubA size)
      (hbuf : ∀ b, BufW Bf b → ¬ (ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val))
      (hflush : ar.fpu_flush a t = ok aF) (hk : TcbArchKeepsA ar AR)
      (howner : σ.archState.armCurrentFpuOwner ≠ some (specPtr t)) (hfs : fs ∈ OS) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((invokeFl4Tcb (.fpuTransfer (specPtr t) true
            (specPtr (core.num.U64.wrapping_add ptr offset)))).run σ1).1)

  | suspend
      {slot lbl len buf t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSuspend) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.suspend (specPtr t))).run σ1).1)
  | setIpcBufZero
      {slot lbl len buf t src : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {Clock : A → Fl4SpecA64.MachineState → Prop} {rr : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
      (hCnt : CounterStepA σ) (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetIPCBuffer)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok src))
      (harg : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok 0#u64) (hne : t ≠ L.curW s)
      (hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (hrr : rr = .Ok ()) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none none none none
            (some (Fl4SpecA64.dataToVref (0#u64).bv, none)))).run σ1).1)
  /-- SetIPCBuffer with a non-zero 1024-aligned address and a non-device Frame source, the caller included
  (`JSyscallA.setIpcBufNzA`); `hag` is the entry agreement of the 128 words of the new buffer ([S], ruling (b')). -/
  | setIpcBuf
      {slot lbl len buf t src baddr ptr rights asid va bits : U64} {size : capability.FrameSize} {mp ep : Bool}
      {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {Clock : A → Fl4SpecA64.MachineState → Prop} {rr : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
      {κs κsrc : CslotPtr}
      (hCnt : CounterStepA σ) (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetIPCBuffer)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok src))
      (harg : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok baddr) (hbn : baddr ≠ 0#u64)
      (hbal : baddr.val % 1024 = 0)
      (hsrcF : capA st s src = .Frame ptr size rights false mp ep asid va) (hbits : size.bits = ok bits)
      (hag : FrAgA st OS {b | ∃ k : U64, k.val < 128 ∧ b = bufW (bufAddrOfA ptr baddr bits) k} s σ)
      (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
      (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = src)
      (hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (hrr : rr = .Ok ()) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none none none none
            (some (Fl4SpecA64.dataToVref baddr.bv,
              some (absCapA (.Frame ptr size rights false false false 0#u64 0#u64), κsrc))))).run σ1).1)
  | setTimeoutNull
      {slot lbl len buf t src : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {Clock : A → Fl4SpecA64.MachineState → Prop} {rr : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
      {κsrc : CslotPtr}
      (hCnt : CounterStepA σ) (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hlbl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 0#u64 = ok (.Ok src))
      (hnullh : capA st s src = .Null)
      (hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (hrr : rr = .Ok ()) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none
            (some (.nullCap, κsrc)) none none none)).run σ1).1)

  | setTimeoutNonNull
      {slot lbl len buf t src : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {Clock : A → Fl4SpecA64.MachineState → Prop} {rr : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
      {κs κsrc : CslotPtr}
      (hCnt : CounterStepA σ) (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 0#u64 = ok (.Ok src))
      (hnn : capA st s src ≠ .Null) (hValid : faults.valid_fault_handler (capA st s src) = ok true)
      (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
      (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = src)
      (hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (hrr : rr = .Ok ()) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none
            (some (absCapA (capA st s src), κsrc)) none none none)).run σ1).1)

  /-- SetSchedParams with a null fault handler (the deletion of slot 3 only), any target and any accepted SC change
  (`JSyscallA.setSchedParamsEpA` with the `Null` case of its install). -/
  | setSchedParamsNull
      {slot lbl len buf t authSlot scSlot fhSlot mcp prio auth v : U64} {blk call don : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {Clock : A → Fl4SpecA64.MachineState → Prop} {rr : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
      {κs κsrc : CslotPtr}
      (hCnt : CounterStepA σ) (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetSchedParams)
      (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 2#u64 = ok (.Ok authSlot))
      (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 2#u64 = ok (.Ok scSlot))
      (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 2#u64 = ok (.Ok fhSlot))
      (hmcp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok mcp)
      (hprio : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok prio)
      (harg : authSlot ∈ OS) (hac : capA st s authSlot = .Thread auth)
      (hle1 : ¬ L.mem s (mcpA auth) < mcp) (hle2 : ¬ L.mem s (mcpA auth) < prio)
      (hsc : tcb.sched_params_sc st s t scSlot = ok (.Ok v)) (hmin : fl4MinBudget = MIN_BUDGET)
      (hfh : capA st s fhSlot = .Null)
      (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
      (hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (hrr : rr = .Ok ()) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs (some (.nullCap, κsrc))
            (some (BitVec.ofNat 8 mcp.val, specPtr auth)) (some (BitVec.ofNat 8 prio.val, specPtr auth))
            (scUpdC (L.mem s (scA t)) v))).run σ1).1)

  /-- SetSchedParams with an endpoint fault handler (installed into slot 3 after the deletion when `still_valid`),
  any target (the caller included) and any accepted SC change (`JSyscallA.setSchedParamsEpA`; `scUpdC`). Not covered:
  the null handler with the caller as target or with a changed SC. -/
  | setSchedParamsEp
      {slot lbl len buf t authSlot scSlot fhSlot mcp prio auth v : U64} {blk call don : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {Clock : A → Fl4SpecA64.MachineState → Prop} {rr : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
      {κs κsrc : CslotPtr}
      (hCnt : CounterStepA σ) (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetSchedParams)
      (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 2#u64 = ok (.Ok authSlot))
      (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 2#u64 = ok (.Ok scSlot))
      (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 2#u64 = ok (.Ok fhSlot))
      (hmcp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok mcp)
      (hprio : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok prio)
      (harg : authSlot ∈ OS) (hac : capA st s authSlot = .Thread auth)
      (hle1 : ¬ L.mem s (mcpA auth) < mcp) (hle2 : ¬ L.mem s (mcpA auth) < prio)
      (hsc : tcb.sched_params_sc st s t scSlot = ok (.Ok v)) (hmin : fl4MinBudget = MIN_BUDGET)
      (hnn : capA st s fhSlot ≠ .Null) (hValid : faults.valid_fault_handler (capA st s fhSlot) = ok true)
      (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
      (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = fhSlot)
      (hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (hrr : rr = .Ok ()) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs
            (some (absCapA (capA st s fhSlot), κsrc))
            (some (BitVec.ofNat 8 mcp.val, specPtr auth)) (some (BitVec.ofNat 8 prio.val, specPtr auth))
            (scUpdC (L.mem s (scA t)) v))).run σ1).1)

  /-- SetHighVSpace with a null cap: slot 6 is deleted (`Preempted` not covered). -/
  | setHighVSpaceNull
      {slot lbl len buf t src : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {Clock : A → Fl4SpecA64.MachineState → Prop} {rr : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
      {κs κsrc : CslotPtr}
      (hCnt : CounterStepA σ) (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetHighVSpace)
      (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some src))
      (hn : capA st s src = .Null)
      (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
      (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = src)
      (hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (hrr : rr = .Ok ()) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok (), σ') ∈ ((invokeSetHighVSpace (Z := Unit)
            ⟨specPtr t, κs, absCapA (capA st s src), κsrc⟩).run σ1).1)

  /-- SetHighVSpace with a mapped window its ASID still names, copied into slot 6 (`Preempted` not covered). -/
  | setHighVSpaceLive
      {slot lbl len buf t src : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {Clock : A → Fl4SpecA64.MachineState → Prop} {rr : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
      {κs κsrc : CslotPtr}
      {p asid : U64}
      (hCnt : CounterStepA σ) (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetHighVSpace)
      (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some src))
      (hc : capA st s src = .HighVSpace p true asid) (hfind : vspace.find_high_asid st s asid = ok (.Ok p))
      (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
      (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = src)
      (hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (hrr : rr = .Ok ()) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok (), σ') ∈ ((invokeSetHighVSpace (Z := Unit)
            ⟨specPtr t, κs, absCapA (capA st s src), κsrc⟩).run σ1).1)

  /-- **ReadRegisters, `Call` clear, no source suspension** (tcbregr): the caller's `Restart`, the source read (no state
  change) and the caller's `Running`. [S] `h1`; decode-site facts `hlen`, `hf`, `hn`, `hlo`, `hhi`, `hself`, `hsuspend`. -/
  | readRegsSend
      {slot lbl len buf t flags count : U64} {blk don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBReadRegisters) (hlen : ¬ len < 2#u64)
      (hf : tcb.arg st s ⟨len, buf, false, slot, extra⟩ 0#u64 = ok flags)
      (hn : tcb.arg st s ⟨len, buf, false, slot, extra⟩ 1#u64 = ok count)
      (hlo : ¬ count < 1#u64) (hhi : ¬ 36#u64 < count) (hself : t ≠ L.curW s)
      (hsuspend : (flags &&& 1#u64) = 0#u64) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk false don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4PerformInvocation blk false don
            (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σ1).1)

  /-- **ReadRegisters, `Call` set, no source suspension** (tcbregr): the caller's `Restart`, the register reply (badge,
  words in the message registers and the caller's IPC buffer, message info) and the caller's `Running`. **[S] `hu`**
  (F2): the caller's receive-buffer frames are user frames (a selector at the reached state). -/
  | readRegsCall
      {slot lbl len buf t flags count : U64} {blk don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBReadRegisters) (hlen : ¬ len < 2#u64)
      (hf : tcb.arg st s ⟨len, buf, true, slot, extra⟩ 0#u64 = ok flags)
      (hn : tcb.arg st s ⟨len, buf, true, slot, extra⟩ 1#u64 = ok count)
      (hlo : ¬ count < 1#u64) (hhi : ¬ 36#u64 < count) (hself : t ≠ L.curW s)
      (hsuspend : (flags &&& 1#u64) = 0#u64)
      (hu : ∀ x, σ.kheap σ.curThread = some (.tcb x) → ∀ rp, ipcBufOfA true x = some rp → ∀ k, k < 128 →
        inUserFrame (bufAddr rp k) σ) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk true don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4PerformInvocation blk true don
            (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σ1).1)

  /-- **ReadRegisters, `Call` clear, source suspended** (tcbregr): `readRegsSend` with the suspension bit set. The source's
  VCPU run is cancelled and it is suspended (`JSyscallA.suspendMidA`) between the caller's `Restart` and `Running`.
  [P] `hmb`, `hmax`, `htu` (the Suspend arm's). -/
  | readRegsSendSusp
      {slot lbl len buf t flags count : U64} {blk don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBReadRegisters) (hlen : ¬ len < 2#u64)
      (hf : tcb.arg st s ⟨len, buf, false, slot, extra⟩ 0#u64 = ok flags)
      (hn : tcb.arg st s ⟨len, buf, false, slot, extra⟩ 1#u64 = ok count)
      (hlo : ¬ count < 1#u64) (hhi : ¬ 36#u64 < count) (hself : t ≠ L.curW s)
      (hsuspend : (flags &&& 1#u64) ≠ 0#u64) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk false don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4PerformInvocation blk false don
            (.invokeTCB (.readRegisters (specPtr t) true count.bv ArchDefaultExtraRegisters))).run σ1).1)

  /-- **ReadRegisters, `Call` set, source suspended** (tcbregr): `readRegsCall` with the suspension bit set. The source's
  VCPU run is cancelled and it is suspended (`JSyscallA.suspendMidA`) between the caller's `Restart` and `Running`.
  [P] `hmb`, `hmax`, `htu` (the Suspend arm's). **[S] `hu`** as `readRegsCall`. -/
  | readRegsCallSusp
      {slot lbl len buf t flags count : U64} {blk don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBReadRegisters) (hlen : ¬ len < 2#u64)
      (hf : tcb.arg st s ⟨len, buf, true, slot, extra⟩ 0#u64 = ok flags)
      (hn : tcb.arg st s ⟨len, buf, true, slot, extra⟩ 1#u64 = ok count)
      (hlo : ¬ count < 1#u64) (hhi : ¬ 36#u64 < count) (hself : t ≠ L.curW s)
      (hsuspend : (flags &&& 1#u64) ≠ 0#u64)
      (hu : ∀ x, σ.kheap σ.curThread = some (.tcb x) → ∀ rp, ipcBufOfA true x = some rp → ∀ k, k < 128 →
        inUserFrame (bufAddr rp k) σ) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk true don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4PerformInvocation blk true don
            (.invokeTCB (.readRegisters (specPtr t) true count.bv ArchDefaultExtraRegisters))).run σ1).1)
  /-- WriteRegisters without resume on another thread (Stage 4, line tcbregw). -/
  | writeRegs
      {slot lbl len buf t flags count tl : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {sbo : Option ObjRef}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBWriteRegisters) (hlen : ¬ len < 2#u64)
      (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
      (hn : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok count)
      (htail : len - 2#u64 = ok tl) (henough : ¬ tl < count) (hself : t ≠ L.curW s)
      (hres : flags &&& 1#u64 = 0#u64) (hlen120 : len.val ≤ 120)
      (hBN : sbo = none → buf = 0#u64)
      (hBS : ∀ sb, sbo = some sb → (buf, sb) ∈ Bf ∧ buf ≠ 0#u64) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.writeRegisters (specPtr t) false
            ((List.range count.val).map fun i =>
              specArgA xc.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory (i + 2))
            ArchDefaultExtraRegisters)).run σ1).1)

  /-- CopyRegisters, register transfer only (`flags & 3 = 0`), Stage 4 line tcbregw. -/
  | copyRegs
      {slot lbl len buf t src srcSlot flags : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBCopyRegisters)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok srcSlot))
      (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
      (harg : srcSlot ∈ OS) (hsc : capA st s srcSlot = .Thread src) (hself : t ≠ L.curW s)
      (hres1 : flags &&& 1#u64 = 0#u64) (hres2 : flags &&& 2#u64 = 0#u64) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.copyRegisters (specPtr t) (specPtr src) false false
            (testBit flags.bv 2) (testBit flags.bv 3) ArchDefaultExtraRegisters)).run σ1).1)

  /-- WriteRegisters with `resume` of a stopped thread other than the caller (Stage 4, line tcbregw). -/
  | writeRegsResume
      {slot lbl len buf t flags count tl : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {sbo : Option ObjRef} {y : Tcb} {sl : CslotPtr}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄) (hmbF : ∀ a, Fl4MinBudgetAgreeA ar a)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBWriteRegisters) (hlen : ¬ len < 2#u64)
      (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
      (hn : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok count)
      (htail : len - 2#u64 = ok tl) (henough : ¬ tl < count) (hself : t ≠ L.curW s)
      (hres : flags &&& 1#u64 ≠ 0#u64) (hlen120 : len.val ≤ 120)
      (hBN : sbo = none → buf = 0#u64)
      (hBS : ∀ sb, sbo = some sb → (buf, sb) ∈ Bf ∧ buf ≠ 0#u64)
      (hsl : specCapAtA σ sl = some (.threadCap (specPtr t)))
      (hy : σ.kheap (specPtr t) = some (.tcb y)) (hstop : ¬ runnable y.tcbState = true ∧ ¬ idle y.tcbState) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.writeRegisters (specPtr t) true
            ((List.range count.val).map fun i =>
              specArgA xc.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory (i + 2))
            ArchDefaultExtraRegisters)).run σ1).1)

  /-- CopyRegisters with the restart bit (`flags & 2`) of a stopped destination other than the caller. -/
  | copyRegsRestart
      {slot lbl len buf t src srcSlot flags : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {y : Tcb} {sl : CslotPtr}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄) (hmbF : ∀ a, Fl4MinBudgetAgreeA ar a)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBCopyRegisters)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok srcSlot))
      (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
      (harg : srcSlot ∈ OS) (hsc : capA st s srcSlot = .Thread src) (hself : t ≠ L.curW s)
      (hres1 : flags &&& 1#u64 = 0#u64) (hres2 : flags &&& 2#u64 ≠ 0#u64)
      (hsl : specCapAtA σ sl = some (.threadCap (specPtr t)))
      (hy : σ.kheap (specPtr t) = some (.tcb y)) (hstop : ¬ runnable y.tcbState = true ∧ ¬ idle y.tcbState) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.copyRegisters (specPtr t) (specPtr src) false true
            (testBit flags.bv 2) (testBit flags.bv 3) ArchDefaultExtraRegisters)).run σ1).1)

  /-- CopyRegisters (`flags & 3 = 0`) into the caller itself (reschedule). -/
  | copyRegsSelf
      {slot lbl len buf t src srcSlot flags : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBCopyRegisters)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok srcSlot))
      (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
      (harg : srcSlot ∈ OS) (hsc : capA st s srcSlot = .Thread src) (hself : t = L.curW s)
      (hres1 : flags &&& 1#u64 = 0#u64) (hres2 : flags &&& 2#u64 = 0#u64) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.copyRegisters (specPtr t) (specPtr src) false false
            (testBit flags.bv 2) (testBit flags.bv 3) ArchDefaultExtraRegisters)).run σ1).1)
  /-- CopyRegisters with the suspend bit (`flags & 1`, no restart bit): the source (an extra Thread cap, not the caller)
  is suspended first (`suspendMidA`), then the registers are transferred to the destination (not the caller). -/
  | copyRegsSusp
      {slot lbl len buf t src srcSlot flags : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBCopyRegisters)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok srcSlot))
      (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
      (harg : srcSlot ∈ OS) (hcovS : SlotCov st OS s srcSlot) (hsc : capA st s srcSlot = .Thread src)
      (hself : t ≠ L.curW s) (hsrcne : src ≠ L.curW s)
      (hres1 : flags &&& 1#u64 ≠ 0#u64) (hres2 : flags &&& 2#u64 = 0#u64) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.copyRegisters (specPtr t) (specPtr src) true false
            (testBit flags.bv 2) (testBit flags.bv 3) ArchDefaultExtraRegisters)).run σ1).1)
  /-- SetSpace: the fault handler (`Null` or an endpoint), the CSpace root (a CNode with its new guard) and the VSpace
  root (a native `Pml4` or a Stage-2 `Ept` level-0 root) installed into slots 3, 0, 1 after the caller's restart
  (`JSyscallA.setSpaceA`); the target may be the caller. The decode's derive facts (`hcc`, `hccap`, `hwfc`, `hencc`,
  `hvc`, `hvk`, `hvdr`) are state facts implied by `hRoots`. Both outcomes of the three deletions are in
  `TcbChainOutA` (`Preempted` not covered by this constructor). -/
  | setSpace
      {slot lbl len buf t fs cs vs cdata vdata : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {Clock : A → Fl4SpecA64.MachineState → Prop} {rr : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
      {ccap vcap : capability.Cap} {p r gs g gs' g' : U64} {κs κfs κcs κvs : CslotPtr}
      (hCnt : CounterStepA σ) (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetSpace)
      (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 2#u64 = ok (.Ok fs))
      (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 2#u64 = ok (.Ok cs))
      (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 2#u64 = ok (.Ok vs))
      (hcd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok cdata)
      (hvd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok vdata)
      (hRoots : tcb.derive_roots st s t cdata vdata cs vs = ok (.Ok (ccap, vcap)))
      (hfhv : faults.valid_fault_handler (capA st s fs) = ok true)
      (hcc : capA st s cs = .CNode p r gs g) (hccap : ccap = .CNode p r gs' g')
      (hwfc : CapWfA ccap) (hencc : CapRt.EncWf ccap)
      (hvc : capA st s vs = vcap) (hvk : TcbK vcap)
      (hvdr : ∀ s' : S, objects.derive_cap st s' vs vcap = ok (.Ok vcap))
      (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
      (hAf : AbsSlotA Z.th κfs) (hκf : cslotAddrA κfs = fs)
      (hAc : AbsSlotA Z.th κcs) (hκc : cslotAddrA κcs = cs)
      (hAv : AbsSlotA Z.th κvs) (hκv : cslotAddrA κvs = vs)
      (hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (hrr : rr = .Ok ()) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs (some (absCapA (capA st s fs), κfs))
            none (some (absCapA ccap, κcs)) (some (absCapA vcap, κvs)) none)).run σ1).1)

  /-- Configure with buffer address 0: the roots installed into slots 0 and 1 after the caller's restart, the buffer
  cleared (`JSyscallA.configureA`, `TcbMidA.bufStepA`); the target may be the caller. -/
  | configureBufZero
      {slot lbl len buf t cs vs bs cdata vdata : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {Clock : A → Fl4SpecA64.MachineState → Prop} {rr : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
      {ccap vcap : capability.Cap} {p r gs g gs' g' : U64} {κs κcs κvs κbs : CslotPtr}
      (hCnt : CounterStepA σ) (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBConfigure)
      (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 3#u64 = ok (.Ok cs))
      (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 3#u64 = ok (.Ok vs))
      (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 3#u64 = ok (.Ok bs))
      (hcd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok cdata)
      (hvd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok vdata)
      (hRoots : tcb.derive_roots st s t cdata vdata cs vs = ok (.Ok (ccap, vcap)))
      (hcc : capA st s cs = .CNode p r gs g) (hccap : ccap = .CNode p r gs' g')
      (hwfc : CapWfA ccap) (hencc : CapRt.EncWf ccap)
      (hvc : capA st s vs = vcap) (hvk : TcbK vcap)
      (hvdr : ∀ s' : S, objects.derive_cap st s' vs vcap = ok (.Ok vcap))
      (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
      (hAc : AbsSlotA Z.th κcs) (hκc : cslotAddrA κcs = cs)
      (hAv : AbsSlotA Z.th κvs) (hκv : cslotAddrA κvs = vs)
      (hAb : AbsSlotA Z.th κbs) (hκb : cslotAddrA κbs = bs)
      (hba : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 2#u64 = ok 0#u64)
      (hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (hrr : rr = .Ok ()) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none none (some (absCapA ccap, κcs))
            (some (absCapA vcap, κvs)) (some (Fl4SpecA64.dataToVref (0#u64).bv, none)))).run σ1).1)

  /-- Configure with a non-zero 1024-aligned buffer address and a non-device Frame source; `hag` is the entry agreement
  of the 128 words of the new buffer ([S]). -/
  | configureBuf
      {baddr ptr rights asid va bits : U64} {size : capability.FrameSize} {mp ep : Bool}
      {slot lbl len buf t cs vs bs cdata vdata : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      {Clock : A → Fl4SpecA64.MachineState → Prop} {rr : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
      {ccap vcap : capability.Cap} {p r gs g gs' g' : U64} {κs κcs κvs κbs : CslotPtr}
      (hCnt : CounterStepA σ) (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBConfigure)
      (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 3#u64 = ok (.Ok cs))
      (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 3#u64 = ok (.Ok vs))
      (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 3#u64 = ok (.Ok bs))
      (hcd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok cdata)
      (hvd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok vdata)
      (hRoots : tcb.derive_roots st s t cdata vdata cs vs = ok (.Ok (ccap, vcap)))
      (hcc : capA st s cs = .CNode p r gs g) (hccap : ccap = .CNode p r gs' g')
      (hwfc : CapWfA ccap) (hencc : CapRt.EncWf ccap)
      (hvc : capA st s vs = vcap) (hvk : TcbK vcap)
      (hvdr : ∀ s' : S, objects.derive_cap st s' vs vcap = ok (.Ok vcap))
      (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
      (hAc : AbsSlotA Z.th κcs) (hκc : cslotAddrA κcs = cs)
      (hAv : AbsSlotA Z.th κvs) (hκv : cslotAddrA κvs = vs)
      (hAb : AbsSlotA Z.th κbs) (hκb : cslotAddrA κbs = bs)
      (hba : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 2#u64 = ok baddr) (hbn : baddr ≠ 0#u64)
      (hbal : baddr.val % 1024 = 0)
      (hsrcF : capA st s bs = .Frame ptr size rights false mp ep asid va) (hbits : size.bits = ok bits)
      (hag : FrAgA st OS {b | ∃ k : U64, k.val < 128 ∧ b = bufW (bufAddrOfA ptr baddr bits) k} s σ)
      (hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (hrr : rr = .Ok ()) :
      TcbScopeA AR Z OS ar s a σ Bf lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none none (some (absCapA ccap, κcs))
            (some (absCapA vcap, κvs)) (some (Fl4SpecA64.dataToVref baddr.bv,
              some (absCapA (.Frame ptr size rights false false false 0#u64 0#u64), κbs))))).run σ1).1)

variable {st}

/-- **The TCB group is sound** (module docstring). -/
theorem TcbScopeA.soundOk [PlainStore st] {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : TcbScopeA st AR Z OS ar s a σ Bf lbl len slot blk call don fp buf extra Out) :
    DispPostOkA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | @resumeStopped _ _ _ _ t _ _ _ _ y _ hCs h1 hmb hmbF hmax htu hslot hcov hcap hext hSC hlbl hsl hy hstop =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, stk, J2, hm2, hsw, KB, htc⟩ :=
      J.resumeStoppedA hA hM hPl hfm hCs h1 hmb hmbF hmax htu hslot hcov hcap hext hSC hlbl hsl hy hstop
    subst e1
    have hy1 : (stUpdA σ σ.curThread xc .restart).kheap (specPtr t) = some (.tcb y) := by
      simp only [stUpdA, setObjA, Function.update_of_ne htc]; exact hy
    have B := Sched.BodyEndA.ofRestartCurA J hkc htc hy1 hstop hm2 hsw KB J2.sr.inv J2.sinv.zc
    exact ⟨_, _, σ2, hdec, ⟨xc, _, hkc, rfl, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2,
      A64RelS3.ofJ J2 B.1⟩
  | readFpu hCs h1 hslot hcov hcap hext hSC hlbl he hlen hoff hfcap hwrite halign hbits hroom hbuf hflush hk howner
      hfs =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.readFpuA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hlen hoff hfcap hwrite halign hbits hroom hbuf
        hflush hk howner hfs
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | suspend hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl =>
    obtain ⟨xc, σ1, σ2, s2, a2, hkc, e1, hsp, hspec, hdec, ea, Q, Rl, stk', J2, B2⟩ :=
      J.tcbSuspendA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl
    subst ea
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B2.2, A64RelS3.ofJ J2 B2.1⟩

  | unbindNtfn hCs h1 hslot hcov hcap hext hSC hlbl hb =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.unbindNtfnA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl hb
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | setMcp hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.setMcpA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | setPrioInactive hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hy hin =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, J2⟩ :=
      J.setPrioInactiveA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hy hin
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | setPrioPlain hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hy htc hpl =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, J2⟩ :=
      J.setPrioPlainA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hy htc hpl
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | setPrioEp hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hmb hmax htu hy htc hb =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.setPrioEpA hA hM hPl hfm hmb hmax htu hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hy htc hb
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | setPrioNtfn hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hmb hmax htu hy htc hb =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.setPrioNtfnA hA hM hPl hfm hmb hmax htu hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hy htc hb
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | setPrioQueued hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hy hrun hqc =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.setPrioQueuedA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hy hrun hqc
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | bindNtfn hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he hns hncap hfree hq hnfree =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.bindNtfnA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he hns hncap hfree hq hnfree
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | @writeRegs _ _ _ _ _ _ _ _ _ _ _ _ sbo hCs h1 hslot hcov hcap hext hSC hlbl hlen hf hn htail henough hself hres hlen120 hBN hBS =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.writeRegsA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl hlen hf hn htail henough hself hres (sbo := sbo) hBN hBS
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | copyRegs hCs h1 hslot hcov hcap hext hSC hlbl he hf harg hsc hself hres1 hres2 =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.copyRegsA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hf harg hsc hself hres1 hres2
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | @writeRegsResume _ _ _ _ _ _ _ _ _ _ _ _ sbo _ _ hCs h1 hmb hmbF hmax htu hslot hcov hcap hext hSC hlbl hlen hf hn htail henough hself hres hlen120 hBN hBS hsl hy hstop =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, stk, J2, B⟩ :=
      J.writeRegsResumeA hA hM hPl hfm hCs h1 hmb hmbF hmax htu hslot hcov hcap hext hSC hlbl hlen hf hn htail henough
        hself hres (sbo := sbo) hBN hBS hsl hy hstop
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩
  | copyRegsRestart hCs h1 hmb hmbF hmax htu hslot hcov hcap hext hSC hlbl he hf harg hsc hself hres1 hres2 hsl hy hstop =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, stk, J2, B⟩ :=
      J.copyRegsRestartA hA hM hPl hfm hCs h1 hmb hmbF hmax htu hslot hcov hcap hext hSC hlbl he hf harg hsc hself hres1
        hres2 hsl hy hstop
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩
  | copyRegsSelf hCs h1 hslot hcov hcap hext hSC hlbl he hf harg hsc hself hres1 hres2 =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2, B⟩ :=
      J.copyRegsSelfA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hf harg hsc hself hres1 hres2
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩
  | copyRegsSusp hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he hf harg hcovS hsc hself hsrcne hres1 hres2 =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, stk, J2, B⟩ :=
      J.copyRegsSuspA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he hf harg hcovS hsc hself hsrcne
        hres1 hres2
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩
  | setTls hCs h1 hslot hcov hcap hext hSC hlbl hlen hv hne =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.setTlsA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl hlen hv hne
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | setTimer hCs h1 hslot hcov hcap hext hSC hlbl hlen hd hbd =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.setTimerA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl hlen hd hbd
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | setTlsSelf hCs h1 hslot hcov hcap hext hSC hlbl hlen hv hself =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.setTlsSelfA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl hlen hv hself
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | setPacKeys hCs h1 hslot hcov hcap hext hSC hlbl k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 hlen hflags hmask hprobe hsupported
      hepoch hk hbuf g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 =>
    obtain ⟨xc, σ1, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.setPacKeysA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 hlen hflags hmask
        hprobe hsupported hepoch hk hbuf g0 g1 g2 g3 g4 g5 g6 g7 g8 g9
    exact ⟨_, _, σ1, hdec, ⟨xc, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | resumeRunnable hCs h1 hslot hcov hcap hext hlbl hy hrun =>
    obtain ⟨xc, σ1, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.resumeRunnableA hPl hCs h1 hslot hcov hcap hext hlbl hy hrun
    exact ⟨_, _, σ1, hdec, ⟨xc, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩

  | writeFpu hCs h1 hslot hcov hcap hext hSC hlbl he hlen hoff hfcap hread halign hroom hflush hsan hrel hk howner
      hfs =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.writeFpuA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hlen hoff hfcap hread halign hroom hflush hsan
        hrel hk howner hfs
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | setFlags hCs h1 hX hslot hcov hcap hext hSC hlbl hlen hclear hset hfl hrel hk howner =>
    obtain ⟨xc, σ1, σ2, d, σ3, s3, hkc, e1, hsp, hspec, hcur, hrun, hdec, -, Q, Rl, J2⟩ :=
      J.setFlagsA hA hM hPl hfm hCs h1 hX hslot hcov hcap hext hSC hlbl hlen hclear hset hfl hrel hk howner
    exact ⟨_, _, σ3, hdec, ⟨xc, σ1, σ2, d, hkc, e1, hsp, hspec, hcur, hrun⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩

  | @setIpcBufZero slot lbl len buf t src blk call don extra Clock rr s3 a3 hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl
      he harg hne hdec hrr =>
    obtain ⟨r', s3', a3', hdec', xc, σ1, σ3, hkc, e1, hsp, G', Q, R, hw, Ac', Bf', stack', J2, hres⟩ :=
      J.setIpcBufZeroA hA hM hPl s a σ m hfm hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he harg hne
    have e := okinj (hdec.symm.trans hdec')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1', e2', e3'⟩ := e
    subst e1' e2' e3'
    rcases hres with ⟨-, hspec, B⟩ | ⟨hr, -⟩
    · exact ⟨_, _, σ3, hrr ▸ hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2,
        A64RelS3.ofJ J2 B.1⟩
    · rw [hrr] at hr; cases hr
  | @setIpcBuf slot lbl len buf t src baddr ptr rights asid va bits size mp ep blk call don extra Clock rr s3 a3 κs κsrc
      hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he harg hbn hbal hsrcF hbits hag hAκ hκ hAsrc hκsrc hdec hrr =>
    obtain ⟨r', s3', a3', hdec', xc, σ1, σ3, hkc, e1, hsp, G', Q, R, hw, Ac', Bf', stack', J2, hres⟩ :=
      J.setIpcBufNzA hA hM hPl s a σ m hfm hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he harg hbn hbal hsrcF
        hbits hag hAκ hκ hAsrc hκsrc
    have e := okinj (hdec.symm.trans hdec')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1', e2', e3'⟩ := e
    subst e1' e2' e3'
    rcases hres with ⟨-, hspec, B⟩ | ⟨hr, -⟩
    · exact ⟨_, _, σ3, hrr ▸ hdec, ⟨xc, σ1, hkc, e1, hsp, hspec κs⟩, Sched.curW_keptA J.toJStage3A J2 B.2,
        A64RelS3.ofJ J2 B.1⟩
    · rw [hrr] at hr; cases hr
  | @setTimeoutNull slot lbl len buf t src blk call don extra Clock rr s3 a3 κsrc hCnt P hCl hCs h1 hslot hcov hcap hext hlbl
      he hnullh hdec hrr =>
    obtain ⟨r', s3', a3', hdec', xc, σ1, σ3, hkc, e1, hsp, G', Q, R, hw, Ac', Bf', stack', J2, hres⟩ :=
      J.setTimeoutNullA hA hM hPl s a σ m hCnt P hCl hCs h1 hslot hcov hcap hext hlbl he hnullh κsrc
    have e := okinj (hdec.symm.trans hdec')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1', e2', e3'⟩ := e
    subst e1' e2' e3'
    rcases hres with ⟨-, hspec, B⟩ | ⟨hr, -⟩
    · exact ⟨_, _, σ3, hrr ▸ hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2,
        A64RelS3.ofJ J2 B.1⟩
    · rw [hrr] at hr; cases hr
  | @setTimeoutNonNull slot lbl len buf t src blk call don extra Clock rr s3 a3 κs κsrc hCnt P hCl hCs h1 hslot hcov hcap
      hext hSC hlbl he hnn hValid hAκ hκ hAsrc hκsrc hdec hrr =>
    obtain ⟨r', s3', a3', hdec', xc, σ1, σ3, hkc, e1, hsp, G', Q, R, hw, Ac', Bf', stack', J2, hres⟩ :=
      J.setTimeoutNonNullA hA hM hPl s a σ m hfm hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he hnn hValid
        hAκ hκ hAsrc hκsrc
    have e := okinj (hdec.symm.trans hdec')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1', e2', e3'⟩ := e
    subst e1' e2' e3'
    rcases hres with ⟨-, hspec, B⟩ | ⟨hr, -⟩
    · exact ⟨_, _, σ3, hrr ▸ hdec, ⟨xc, σ1, hkc, e1, hsp, hspec κs⟩, Sched.curW_keptA J.toJStage3A J2 B.2,
        A64RelS3.ofJ J2 B.1⟩
    · rw [hrr] at hr; cases hr
  | @setSchedParamsNull slot lbl len buf t authSlot scSlot fhSlot mcp prio auth v blk call don extra Clock rr s3 a3 κs
      κsrc hCnt P hCl hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he0 he1 he2 hmcp hprio harg hac hle1 hle2 hsc
      hmin hfh hAκ hκ hdec hrr =>
    obtain ⟨hsrcM, hsrc0⟩ := tcbExtra2_memA he2
    obtain ⟨ss', ps, hss1, hss2, hss3, -⟩ := J.toJStage3A.cnSlot_of_covA (hSC _ hsrcM hsrc0)
    obtain ⟨r', s3', a3', hdec', xc, σ1, σ3, hkc, e1, hsp, G', Q, R, hw, Ac', Bf', stack', J2, hres⟩ :=
      J.setSchedParamsEpA hA hM hPl s a σ m hfm hCnt P hCl hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he0 he1
        he2 hmcp hprio harg hac hle1 hle2 hsc hmin (by rw [hfh]; rfl) hAκ hκ ⟨ps, hss1, Or.inl hss2⟩ hss3
    have e := okinj (hdec.symm.trans hdec')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1', e2', e3'⟩ := e
    subst e1' e2' e3'
    rcases hres with ⟨-, hspec, B⟩ | ⟨hr, -⟩
    · have hs : (.ok [], σ3) ∈ ((fl4InvokeTcb (Z := Unit) (.threadControlSched (specPtr t) κs (some (.nullCap, κsrc))
          (some (BitVec.ofNat 8 mcp.val, specPtr auth)) (some (BitVec.ofNat 8 prio.val, specPtr auth))
          (scUpdC (L.mem s (scA t)) v))).run σ1).1 := by
        have h0 := hspec κs
        rw [hfh] at h0
        simp only [fl4InvokeTcb] at h0 ⊢
        rwa [fl4InstallTcbCap_nullA (specPtr t) κs κs κsrc ss' 3]
      exact ⟨_, _, σ3, hrr ▸ hdec, ⟨xc, σ1, hkc, e1, hsp, hs⟩, Sched.curW_keptA J.toJStage3A J2 B.2,
        A64RelS3.ofJ J2 B.1⟩
    · rw [hrr] at hr; cases hr

  | @setSchedParamsEp slot lbl len buf t authSlot scSlot fhSlot mcp prio auth v blk call don extra Clock rr s3 a3 κs
      κsrc hCnt P hCl hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he0 he1 he2 hmcp hprio harg hac hle1 hle2 hsc
      hmin hnn hValid hAκ hκ hAsrc hκsrc hdec hrr =>
    obtain ⟨r', s3', a3', hdec', xc, σ1, σ3, hkc, e1, hsp, G', Q, R, hw, Ac', Bf', stack', J2, hres⟩ :=
      J.setSchedParamsEpA hA hM hPl s a σ m hfm hCnt P hCl hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he0 he1
        he2 hmcp hprio harg hac hle1 hle2 hsc hmin hValid hAκ hκ hAsrc hκsrc
    have e := okinj (hdec.symm.trans hdec')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1', e2', e3'⟩ := e
    subst e1' e2' e3'
    rcases hres with ⟨-, hspec, B⟩ | ⟨hr, -⟩
    · exact ⟨_, _, σ3, hrr ▸ hdec, ⟨xc, σ1, hkc, e1, hsp, hspec κs⟩, Sched.curW_keptA J.toJStage3A J2 B.2,
        A64RelS3.ofJ J2 B.1⟩
    · rw [hrr] at hr; cases hr

  | @setHighVSpaceNull slot lbl len buf t src blk call don extra Clock rr s3 a3 κs κsrc hCnt P hCl hCs h1 hslot hcov hcap
      hext hSC hlbl he hn hAκ hκ hAsrc hκsrc hdec hrr =>
    obtain ⟨r', s3', a3', hdec', xc, σ1, σ3, hkc, e1, hsp, G', Q, R, hw, Ac', Bf', stack', J2, hres⟩ :=
      J.setHighVSpaceA hA hM hPl s a σ m hfm hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he
        (Or.inl hn) hAκ hκ hAsrc hκsrc
    have e := okinj (hdec.symm.trans hdec')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1', e2', e3'⟩ := e
    subst e1' e2' e3'
    rcases hres with ⟨-, hspec, B⟩ | ⟨hr, -⟩
    · exact ⟨_, _, σ3, hrr ▸ hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2,
        A64RelS3.ofJ J2 B.1⟩
    · rw [hrr] at hr; cases hr

  | @setHighVSpaceLive slot lbl len buf t src blk call don extra Clock rr s3 a3 κs κsrc p asid hCnt P hCl hCs h1 hslot hcov hcap
      hext hSC hlbl he hc hfind hAκ hκ hAsrc hκsrc hdec hrr =>
    obtain ⟨r', s3', a3', hdec', xc, σ1, σ3, hkc, e1, hsp, G', Q, R, hw, Ac', Bf', stack', J2, hres⟩ :=
      J.setHighVSpaceA hA hM hPl s a σ m hfm hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he
        (Or.inr ⟨p, asid, hc, hfind⟩) hAκ hκ hAsrc hκsrc
    have e := okinj (hdec.symm.trans hdec')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1', e2', e3'⟩ := e
    subst e1' e2' e3'
    rcases hres with ⟨-, hspec, B⟩ | ⟨hr, -⟩
    · exact ⟨_, _, σ3, hrr ▸ hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2,
        A64RelS3.ofJ J2 B.1⟩
    · rw [hrr] at hr; cases hr

  | readRegsSend hCs h1 hslot hcov hcap hext hSC hlbl hlen hf hn hlo hhi hself hsuspend =>
    obtain ⟨xc, σ1, σ3, s3, hkc, e1, hsp, hspec, hdec, Q, Rl, J2, B⟩ :=
      J.readRegsSendA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl hlen hf hn hlo hhi hself hsuspend
    exact ⟨_, _, σ3, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩

  | readRegsCall hCs h1 hslot hcov hcap hext hSC hlbl hlen hf hn hlo hhi hself hsuspend hu =>
    obtain ⟨xc, σ1, σ3, s3, hkc, e1, hsp, hspec, hdec, Ac', Q, Rl, J2, B⟩ :=
      J.readRegsCallA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl hlen hf hn hlo hhi hself hsuspend hu
    exact ⟨_, _, σ3, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩
  | readRegsSendSusp hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl hlen hf hn hlo hhi hself hsuspend =>
    obtain ⟨xc, σ1, σ3, s3, hkc, e1, hsp, hspec, hdec, Q, Rl, stk', J2, B⟩ :=
      J.readRegsSendSuspA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl hlen hf hn hlo hhi hself hsuspend
    exact ⟨_, _, σ3, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩

  | readRegsCallSusp hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl hlen hf hn hlo hhi hself hsuspend hu =>
    obtain ⟨xc, σ1, σ3, s3, hkc, e1, hsp, hspec, hdec, Ac', Q, Rl, stk', J2, B⟩ :=
      J.readRegsCallSuspA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl hlen hf hn hlo hhi hself hsuspend hu
    exact ⟨_, _, σ3, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩
  | @setSpace slot lbl len buf t fs cs vs cdata vdata blk call don extra Clock rr s3 a3 ccap vcap p r gs g gs' g' κs κfs κcs
      κvs hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he0 he1 he2 hcd hvd hRoots hfhv hcc hccap hwfc hencc hvc hvk hvdr
      hAκ hκ hAf hκf hAc hκc hAv hκv hdec hrr =>
    obtain ⟨r', s3', a3', hdec', xc, σ1, hkc, e1, hsp, σ3, G', Q, R, hw, Ac', Bf', stack', J2, hres⟩ :=
      J.setSpaceA hA hM hPl s a σ m hfm hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he0 he1 he2 hcd hvd hRoots hfhv
        hcc hccap hwfc hencc hvc hvk hvdr hAκ hκ hAf hκf hAc hκc hAv hκv
    have e := okinj (hdec.symm.trans hdec')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1', e2', e3'⟩ := e
    subst e1' e2' e3'
    rcases hres with ⟨-, hspec, B⟩ | ⟨hr, -⟩
    · exact ⟨_, _, σ3, hrr ▸ hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2,
        A64RelS3.ofJ J2 B.1⟩
    · rw [hrr] at hr; cases hr

  | @configureBufZero slot lbl len buf t cs vs bs cdata vdata blk call don extra Clock rr s3 a3 ccap vcap p r gs g gs' g' κs
      κcs κvs κbs hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he0 he1 he2 hcd hvd hRoots hcc hccap hwfc hencc hvc hvk
      hvdr hAκ hκ hAc hκc hAv hκv hAb hκb hba hdec hrr =>
    have hag0 : FrAgA st OS (∅ : Set U64) s σ := fun _ h => absurd h (Set.notMem_empty _)
    obtain ⟨r', s3', a3', hdec', xc, σ1, hkc, e1, hsp, σ3, G', Q, R, hw, Ac', Bf', stack', J2, hres⟩ :=
      J.configureA hA hM hPl s a σ m hCnt hCl hag0 P hCs h1 hslot hcov hcap hext hSC hlbl he0 he1 he2 hcd hvd hba
        (tcbDeriveBuffer_zeroA (capA_eq s bs)) (fun h => absurd rfl h) (by decide) hRoots hcc hccap hwfc hencc hvc hvk hvdr
        hAκ hκ hAc hκc hAv hκv (Or.inl ⟨rfl, rfl, rfl⟩)
    have e := okinj (hdec.symm.trans hdec')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1', e2', e3'⟩ := e
    subst e1' e2' e3'
    rcases hres with ⟨-, hspec, B⟩ | ⟨hr, -⟩
    · exact ⟨_, _, σ3, hrr ▸ hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2,
        A64RelS3.ofJ J2 B.1⟩
    · rw [hrr] at hr; cases hr
  | @configureBuf baddr ptr rights asid va bits size mp ep slot lbl len buf t cs vs bs cdata vdata blk call don extra Clock
      rr s3 a3 ccap vcap p r gs g gs' g' κs κcs κvs κbs hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he0 he1 he2 hcd
      hvd hRoots hcc hccap hwfc hencc hvc hvk hvdr hAκ hκ hAc hκc hAv hκv hAb hκb hba hbn hbal hsrcF hbits hag hdec hrr =>
    obtain ⟨hbM, hb0⟩ := tcbExtra2_memA he2
    obtain ⟨r', s3', a3', hdec', xc, σ1, hkc, e1, hsp, σ3, G', Q, R, hw, Ac', Bf', stack', J2, hres⟩ :=
      J.configureA hA hM hPl s a σ m hCnt hCl hag P hCs h1 hslot hcov hcap hext hSC hlbl he0 he1 he2 hcd hvd hba
        (cfgDeriveBufNzA hbn hbal hsrcF) (fun _ => rfl) hbal hRoots hcc hccap hwfc hencc hvc hvk hvdr hAκ hκ hAc hκc hAv hκv
        (J.cfgHBnzA hslot hcov hcap hb0 (hext _ hbM hb0) (hSC _ hbM hb0) hbn hsrcF hbits Set.Subset.rfl hAκ hκ hAb hκb)
    have e := okinj (hdec.symm.trans hdec')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1', e2', e3'⟩ := e
    subst e1' e2' e3'
    rcases hres with ⟨-, hspec, B⟩ | ⟨hr, -⟩
    · exact ⟨_, _, σ3, hrr ▸ hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2 B.2,
        A64RelS3.ofJ J2 B.1⟩
    · rw [hrr] at hr; cases hr

/-- **The TCB group is sound** (module docstring). -/
theorem TcbScopeA.sound [PlainStore st] {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : TcbScopeA st AR Z OS ar s a σ Bf lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out :=
  (TcbScopeA.soundOk hA hM hPl J hfm h).post

end

end

end Fl4ProofsA64.P3
