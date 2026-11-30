/-
# P2 (localvm): the VCPU-invocation body in the generator's input form (line P2-LVM gen 1)

`xtask/scripts/gen_prog.py`'s generated equation of `localvm.handle_vcpu_invocation_local` itself fails: after
`let (r1, s2, a2) ← vcpu.decode …` the body matches on `r1`, a projection of the tuple, and the proof's `split`
pairs that match's arms wrongly (as `hinvIo`'s, `P2/IoProgSrc.lean`). Here the same body with that match a
function of its own on a parameter, and the text the extraction duplicates for `SysCall` / `SysSend` (Rust's `||`)
written once:

* `vinvPost`: the match on the decoded result (its replies and `set_thread_state`);
* `vinvTailG`: the body after the syscall-number check;
* `vinvBodyG` / **`vinv_eq_G`**: the body, equal to `localvm.handle_vcpu_invocation_local` by definition.

No premises.
-/
import Fl4Proofs.P2.ProgGenBase
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2.PathObl
open fl4_core

section
variable {S : Type}

/-- The match on `vcpu.decode`'s result, on the result as a parameter. -/
def vinvPost {A : Type} (machineStoreInst : machine.Store S) (s2 : S) (a2 : A) (ct : obj.Tcb) (number : Std.I64)
    (r1 : core.result.Result Unit error.Exc) : Result (S × A) := do
  match r1 with
  | core.result.Result.Ok _ =>
    do
    let i7 ←
      obj.Tcb.state machineStoreInst ct s2
    if i7 = sched.TS_RESTART
    then
      let s4 ←
        if number = fl4_abi.syscall.SysCall
        then
          msg.reply_success_empty
            machineStoreInst s2 ct
        else ok s2
      let s5 ←
        sched.set_thread_state
          machineStoreInst s4 ct
          sched.TS_RUNNING
      ok (s5, a2)
    else ok (s2, a2)
  | core.result.Result.Err e1 =>
    match e1 with
    | error.Exc.Fault _ => ok (s2, a2)
    | error.Exc.Lookup _ => ok (s2, a2)
    | error.Exc.Sys e2 =>
      do
      let t ←
        if number = fl4_abi.syscall.SysCall
        then
          syscall.reply_error
            machineStoreInst s2 ct e2
        else ok s2
      ok (t, a2)
    | error.Exc.Preempted => ok (s2, a2)

/-- The body after its syscall-number check. -/
def vinvTailG {A : Type} (machineStoreInst : machine.Store S) (machineArchInst : machine.Arch A) (s : S) (a : A)
    (ct : obj.Tcb) (cpu : Std.U64) (info : msginfo.MessageInfo) (number : Std.I64) (slot : obj.Slot) (v : Std.U64) :
    Result (Bool × S × A) := do
  let b ← localvm.is_vcpu_state_label info.label
  if b
  then
    if info.extra_caps != 0#u64
    then ok (false, s, a)
    else
      let i2 ← machineArchInst.virtualization a
      if i2 = 0#u64
      then ok (false, s, a)
      else
        if v = 0#u64
        then ok (false, s, a)
        else
          let c ← obj.Slot.cap machineStoreInst slot s
          let b1 ←
            core.cmp.PartialEq.ne.trait_default
              capability.Cap.Insts.CoreCmpPartialEqCap c
              (capability.Cap.Vcpu v)
          if b1
          then ok (false, s, a)
          else
            let i3 ← vcpu.get machineStoreInst s v vcpu.TCB
            if i3 != ct
            then ok (false, s, a)
            else
              let i4 ← vcpu.bound machineStoreInst s ct
              if i4 != v
              then ok (false, s, a)
              else
                let csc ← sched.cur_sc machineStoreInst s
                let b2 ←
                  localvm.current_vm_ok machineStoreInst s cpu ct csc
                if b2
                then
                  let i5 ← obj.Tcb.state machineStoreInst ct s
                  if i5 != sched.TS_RUNNING
                  then ok (false, s, a)
                  else
                    let b3 ← sched.is_schedulable machineStoreInst s ct
                    if b3
                    then
                      let b4 ←
                        localtimer.sched_quiet machineStoreInst s cpu
                      if b4
                      then
                        let (s1, a1) ←
                          localvm.syscall_prefix machineStoreInst
                            machineArchInst s a ct
                        let now ← sched.cur_time machineStoreInst s1
                        let i6 ← sched.consumed machineStoreInst s1
                        let b5 ←
                          sporadic.sufficient machineStoreInst
                            machineArchInst s1 a1 csc i6
                        if b5
                        then
                          let b6 ←
                            localvm.awaken_quiet machineStoreInst s1 cpu
                              now
                          if b6
                          then
                            let buf ←
                              msg.lookup_ipc_buffer machineStoreInst s1
                                false ct
                            let r ←
                              ipc.lookup_extra_caps machineStoreInst s1
                                ct buf info
                            match r with
                            | core.result.Result.Ok e =>
                              let length ←
                                if info.length > msg.N_MSG_REGISTERS
                                then
                                  if buf = 0#u64
                                  then ok msg.N_MSG_REGISTERS
                                  else ok info.length
                                else ok info.length
                              let (r1, s2, a2) ←
                                vcpu.decode machineStoreInst
                                  machineArchInst s1 a1 info.label length
                                  v (number = fl4_abi.syscall.SysCall)
                                  buf e
                              let (s3, a3) ← vinvPost machineStoreInst s2 a2 ct number r1
                              let (s4, a4) ←
                                localvm.finish machineStoreInst
                                  machineArchInst s3 a3
                              ok (true, s4, a4)
                            | core.result.Result.Err _ =>
                              ok (false, s1, a1)
                          else ok (false, s1, a1)
                        else ok (false, s1, a1)
                      else ok (false, s, a)
                    else ok (false, s, a)
                else ok (false, s, a)
  else ok (false, s, a)

/-- `localvm.handle_vcpu_invocation_local` with its tail as `vinvTailG`. -/
def vinvBodyG {A : Type} (machineStoreInst : machine.Store S) (machineArchInst : machine.Arch A) (s : S) (a : A)
    (number : Std.I64) (slot : obj.Slot) (v : Std.U64) : Result (Bool × S × A) := do
  let ct ← sched.cur_thread machineStoreInst s
  let cpu ← machineStoreInst.cur_cpu s
  let info ← msg.msg_info machineStoreInst s ct
  if layout.NUM_DOMAINS != 1#u64
  then ok (false, s, a)
  else
    let i ← obj.Tcb.flags machineStoreInst ct s
    let i1 ← lift (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS)
    if i1 != 0#u64
    then ok (false, s, a)
    else
      if number != fl4_abi.syscall.SysCall
      then
        if number != fl4_abi.syscall.SysSend
        then ok (false, s, a)
        else vinvTailG machineStoreInst machineArchInst s a ct cpu info number slot v
      else vinvTailG machineStoreInst machineArchInst s a ct cpu info number slot v

theorem vinv_eq_G {A : Type} (m : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (number : Std.I64)
    (slot : obj.Slot) (v : Std.U64) :
    localvm.handle_vcpu_invocation_local m ar s a number slot v = vinvBodyG m ar s a number slot v := by
  rfl

end

end Fl4Proofs.P2.PathObl
