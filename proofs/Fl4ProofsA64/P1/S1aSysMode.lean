import Fl4ProofsA64.P1.S1aActArmEntRv
import Fl4ProofsA64.P1.S1aActCallE
import Fl4ProofsA64.P1.S1aActCallEnt
import Fl4ProofsA64.P1.S1aActRecvC
import Fl4ProofsA64.P1.S1aActRecvD
import Fl4ProofsA64.P1.S1aActSendEEnt

/-!
P1 (aarch64, A64-P1 Wave-30 slot 4): **the entry-mode conditions of a `syscall` entry as one predicate**.

`SysEntryMode st s` says the entry is a system call from a thread in user mode: the current thread is not the idle thread
(the idle thread runs in the kernel's idle loop and makes no system call) and is not in `TS_RUNNING_VM` (a guest exits to
the kernel through the VM-exit entry, not through `syscall`). It states how the entry is reached, not an invariant.

`syscall.syscall.sendC.entCAm`, `sendC3.entCAm`, `sendG2.entCAm`, `sendE.entCAm`, `callC3.entCAm`, `callG2.entCAm`,
`callE.entCAm`, `recv.entCNm`, `recv.entCSm`: the matching entry with `ni` and `nvm` replaced by `SysEntryMode`.

**Premises**: those of the matching entry; nothing new. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

variable (st) in
/-- The entry-mode conditions of a `syscall` entry: the caller is not the idle thread and runs no guest. -/
def SysEntryMode (s : S) : Prop :=
  L.idleW s ≠ L.curW s ∧ L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM

set_option maxHeartbeats 2000000 in
/-- `sendC3.entCA` under `SysEntryMode`. -/
theorem syscall.syscall.sendC3.entCAm (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (hM : SysEntryMode st s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ CnCpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.sendC3.entCA hA a hnum D Pz hU hC hM.1 hM.2 hRV hpre

set_option maxHeartbeats 2000000 in
/-- `sendC.entCA` under `SysEntryMode`. -/
theorem syscall.syscall.sendC.entCAm (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (hM : SysEntryMode st s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ CnCpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.sendC.entCA hA a hnum D Pz hU hC hM.1 hM.2 hRV hpre

set_option maxHeartbeats 2000000 in
/-- `sendG2.entCA` under `SysEntryMode`. -/
theorem syscall.syscall.sendG2.entCAm (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (hM : SysEntryMode st s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ G2Arm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.sendG2.entCA hA a hnum D Pz hU hC hM.1 hM.2 hRV hpre

set_option maxHeartbeats 2000000 in
/-- `sendE.entCA` under `SysEntryMode`. -/
theorem syscall.syscall.sendE.entCAm (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (hM : SysEntryMode st s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → EpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.sendE.entCA hA a hnum D Pz hU hC hM.1 hM.2 hRV hpre

set_option maxHeartbeats 2000000 in
/-- `callC3.entCA` under `SysEntryMode`. -/
theorem syscall.syscall.callC3.entCAm (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (hM : SysEntryMode st s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ CnCpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.callC3.entCA hA a D Pz hU hC hM.1 hM.2 hRV hpre

set_option maxHeartbeats 2000000 in
/-- `callG2.entCA` under `SysEntryMode`. -/
theorem syscall.syscall.callG2.entCAm (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (hM : SysEntryMode st s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ G2Arm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.callG2.entCA hA a D Pz hU hC hM.1 hM.2 hRV hpre

set_option maxHeartbeats 2000000 in
/-- `callE.entCA` under `SysEntryMode`. -/
theorem syscall.syscall.callE.entCAm (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (hM : SysEntryMode st s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → EpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.callE.entCA hA a D Pz hU hC hM.1 hM.2 hRV hpre

set_option maxHeartbeats 2000000 in
/-- `recv.entCN` under `SysEntryMode`. -/
theorem syscall.syscall.recv.entCNm (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (hM : SysEntryMode st s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            RecvN st H ar s2 a2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.recv.entCN hA a hnum D Pz hU hC hM.1 hM.2 hRV hpre

set_option maxHeartbeats 2000000 in
/-- `recv.entCS` under `SysEntryMode`. -/
theorem syscall.syscall.recv.entCSm (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (hM : SysEntryMode st s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            RecvA st s2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.recv.entCS hA a hnum D Pz hU hC hM.1 hM.2 hRV hpre

end Fl4ProofsA64.P1.W7.R.ST
