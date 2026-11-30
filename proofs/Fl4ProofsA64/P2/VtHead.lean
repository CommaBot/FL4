-- GENERATED from Fl4Proofs/P2/AccessLvm.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line lvm, gen 3): #104's local VM entries on the guarded store, their checks (`PathObl.acc` heads)

`PathObl.acc` asks that an accepted run, on the store guarded to the path's read / write sets
(`PathObl.guard st R W`, or any `GRd` store), ends as the real run. Every #104 local VM body is a block of
read-only checks (the "head") followed by the work (the "tail": `update_timestamp` or `syscall_prefix`, then
`vcpu.check` / `vcpu.enter` / `vcpu.decode`, `check_budget`, `finish`). Here each body is split as
`head (tail)` by definition (`vexit_eq`, `venter_eq`, `vinv_eq`, `vtimer_eq`: `rfl`), and each head is proved to
read only the words listed in its hypotheses: on any store answering those reads as `st`, the body equals the
real one as soon as the tail does (`*_acc_head`). So `acc` for these entries reduces to `acc` of the tail,
started at the entry state with the values the head read.

* `vcpu.get.guard`, `ntfn_quiet.guard`, `vm_running.guard`, `current_vm_ok.guard`: the helpers;
* `vexit_acc_head` (`handle_vcpu_exit_local`, fl4-sync `local_vm_exit` with `NO_IRQ`);
* `vtimer_acc_head` (`handle_vm_timer_irq_local`, `local_vm_timer_irq`);
* `venter_acc_head` (`handle_vm_enter_local`, `local_vm_syscall` `SysVMEnter`);
* `vinv_acc_head` (`handle_vcpu_invocation_local`, `local_vm_syscall` VCPU state labels).

The heads read, besides the current thread's TCB words, the node words and the current SC's `CORE` word
(all rule 1 / 3 / 5 words this core holds or the gate's, as for the timer and I/O-port paths), two VCPU words:
`v.PENDING` (exit, timer: rule 7, `lock v`'s; `pending_rperm`) and `v.TCB` (invocation: the gate's,
`OwnMapV.rpermV_vtcb`), and the bound notification's `TAIL_STATE` (rule 4, the bound thread's home core). With
rule 7 (`P2/OwnMapVcpu.lean`) every head read is permitted; under `own` alone `v.PENDING` is already gate-owned
and readable, but the tails' VCPU writes are not writable (`OwnMapV.wpermV_vcpu` is what makes them so).

No named premises (the helper and head lemmas assume only the guarded store's answers on the listed words).

AArch64 copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): the declarations the VM-timer local path uses; a line
`-- a64: not ported` marks one left out; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.VtSplit  -- a64: x86_64 P2.FootTimerSetG
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1

/-! ## The bodies as head and tail (definitional) -/

section defs
variable {S : Type} {A : Type}

-- a64: not ported vexitTail

-- a64: not ported vexitHead

-- a64: not ported vexit_eq

-- a64: not ported venterTail

-- a64: not ported venterHead

-- a64: not ported venter_eq

end defs

section defs2
variable {S : Type} {A : Type}

-- a64: not ported vinvTail

-- a64: not ported vinvHead

-- a64: not ported vinv_eq

/-- `handle_vm_timer_irq_local`'s work after its checks. -/
def vtimerTail (m : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (irq : U64) (p : localtimer.TimerIrqPlan)
    (ct csc cpu : U64) : Result (Bool × S × A) := do
  let (s1, a1) ←
    sched.update_timestamp m ar
      s a
  let now ← sched.cur_time m s1
  let b5 ← localtimer.release_due m s1 cpu
  if b5
  then ok (false, s1, a1)
  else
    let i4 ← sched.consumed m s1
    let b6 ←
      sporadic.sufficient m ar
        s1 a1 csc i4
    let due ←
      localtimer.timer_due m s1 cpu now
    let ok1 ←
      if ¬ b6
      then
        if due
        then ok false
        else
          if ¬ b6
          then
            ok false  -- a64: an expired budget declines
          else
            if due
            then
              do
              let b7 ←
                localtimer.fire_ok m s1 cpu
                  ct p now
              if b7
              then
                if p.waiter = 0#u64
                then
                  if p.ntfn = 0#u64
                  then ok true
                  else
                    let i5 ← obj.Ntfn.state m p.ntfn s1
                    ok (i5 != obj.NTFN_WAITING)
                else ok false
              else ok false  -- a64: the plan has no waiter, its notification is not WAITING
            else ok true
      else
        if ¬ b6
        then
          ok false  -- a64: an expired budget declines
        else
          if due
          then
            do
            let b7 ←
              localtimer.fire_ok m s1 cpu ct
                p now
            if b7
            then
              if p.waiter = 0#u64
              then
                if p.ntfn = 0#u64
                then ok true
                else
                  let i5 ← obj.Ntfn.state m p.ntfn s1
                  ok (i5 != obj.NTFN_WAITING)
              else ok false
            else ok false  -- a64: the plan has no waiter, its notification is not WAITING
          else ok true
    if ok1
    then
      let (_, s3, a3) ←
        sched.check_budget m ar
          s1 a1  -- a64: no `vcpu::check` before
      let (s4, a4) ←
        interrupt.handle_interrupt m
          ar s3 a3 irq
      let (s5, a5) ←
        localvm.finish m ar s4
          a4
      ok (true, s5, a5)
    else ok (false, s1, a1)

/-- `handle_vm_timer_irq_local`'s checks, the work `T` abstracted. -/
def vtimerHead (m : machine.Store S) (s : S) (a : A) (irq : U64) (p : localtimer.TimerIrqPlan) (n : U64)
    (T : U64 → U64 → U64 → Result (Bool × S × A)) : Result (Bool × S × A) := do
  let cpu ← m.cur_cpu s
  if layout.NUM_DOMAINS != 1#u64
  then ok (false, s, a)
  else
    let i ← layout.irq.MAX
    if irq > i
    then ok (false, s, a)
    else
      let i1 ← interrupt.irq_state m s irq
      if i1 != interrupt.IRQ_TIMER
      then ok (false, s, a)
      else
        let tip ← localtimer.plan_objects m s
        let b ← localtimer.same_plan tip p
        if b
        then
          let ct ← sched.cur_thread m s
          let csc ← sched.cur_sc m s
          let i2 ← obj.Tcb.state m ct s
          if i2 != sched.TS_RUNNING_VM
          then ok (false, s, a)
          else
            let i3 ← obj.Tcb.bound_ntfn m ct s
            if i3 != n
            then ok (false, s, a)
            else
              let b1 ← localvm.ntfn_quiet m s n
              if b1
              then
                let b2 ← localvm.vm_running m s ct
                if b2
                then
                  let b3 ←
                    localvm.current_vm_ok m s cpu ct csc
                  if b3
                  then
                    let b4 ← localtimer.sched_quiet m s cpu
                    if b4
                    then
                      T ct csc cpu
                    else ok (false, s, a)
                  else ok (false, s, a)
                else ok (false, s, a)
              else ok (false, s, a)
        else ok (false, s, a)

theorem vtimer_eq (m : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (irq : U64)
    (p : localtimer.TimerIrqPlan) (n : U64) :
    localvm.handle_vm_timer_irq_local m ar s a irq p n = vtimerHead m s a irq p n (vtimerTail m ar s a irq p) := by
  rfl

end defs2

/-! ## The helpers on a guarded store -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]

-- a64: not ported vcpu.get.guard

-- a64: not ported ntfn_quiet.guard

-- a64: not ported vm_running.guard

-- a64: not ported current_vm_ok.guard

/-- The words the VM heads read of the current thread `ct`, its SC and the node / kernel state (as
`current_ok.guard` / `sched_quiet.guard` / `is_schedulable.guard` read them). -/
structure LvmRd (st : machine.Store S) [L : LawfulStore st] (R : U64 → Prop) (s : S) (ct csc : U64) : Prop where
  cur : R (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)
  curSc : R (L.nodeAt s (L.cpu s) layout.node.CUR_SC)
  rv : R (runVcpuA ct)  -- a64: `vm_running` reads `RUN_VCPU`
  bntfn : R (core.num.U64.wrapping_add ct 3368#u64)
  aff : R (affA ct)
  yld : R (yieldA ct)
  sc : R (scA ct)
  scCore : R (scCoreA csc)
  idle : R (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD)
  dom : R (domA ct)
  curDom : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN)
  state : R (stA ct)
  maxA : R (maxA (L.mem s (scA ct)))
  inq : R (inqA ct)
  act : R (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)
  domTime : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME)
  ipi : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING)
  ipiHi : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING_HI)  -- a64: `smp.none_pending`

-- a64: not ported vexitHead.guard

-- a64: not ported vexit_acc_head

-- a64: not ported venterHead.guard

-- a64: not ported venter_acc_head

-- a64: not ported vinvHead.guard

-- a64: not ported vinv_acc_head

-- a64: not ported vtimerHead.guard

-- a64: not ported vtimer_acc_head

end

/-! ## Rule 7 for the heads' VCPU reads -/

section
open OwnMapV
variable {K : KLayoutV}

-- a64: not ported pending_rperm

-- a64: not ported pending_wperm

end

end Fl4ProofsA64.P2
