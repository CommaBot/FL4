/-
# P2 (AArch64 vcpu run): the `ARMVCPURun` body in the generator's input form (line P2-A64V, gen 1)

`xtask/scripts/gen_prog.py`'s generated equation of AArch64's `localvm.handle_arm_vcpu_run_local` itself fails:
after `let (r1, s2, a2) ← vcpu.decode …` the body matches on `r1`, a projection of the tuple, and the proof's
`split` pairs that match's arms wrongly (goals with `heq : Err (Exc.Sys _) = Err (Exc.Fault _)`), as x86_64's
`handle_vcpu_invocation_local` (`Fl4Proofs/P2/LvmInvProgSrc.lean`, line P2-LVM). Here the same body with that
match a function of its own on a parameter:

* `vrunPost`: the match on the decoded result (the reply and `set_thread_state` of a restarted caller, or the
  error reply);
* `vrunBodyG` / **`vrun_eq_G`**: the body, equal to `localvm.handle_arm_vcpu_run_local` by definition (with
  #130's `lr_error_overlap` decline after the buffer lookup, as P1's `lvrTail`);
* `nd_option_branch` / `nd_option_from_residual`: `?` on an `Option` never diverges (`reif_simps`, for the
  generated `vcpu.read_vgic_frame_loop`).

No premises.
-/
import Fl4ProofsA64.P2.ProgGenBase
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64

/-! `?` on an `Option` (`FunsExternal`; `vcpu.read_vgic_frame_loop`, #139) never diverges: `interp_liftR`'s side
condition for the generated trees. -/

@[reif_simps] theorem nd_option_branch {T : Type} (o : Option T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch o ≠ div := by
  cases o <;> simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, ok_not_div]

@[reif_simps] theorem nd_option_from_residual (T : Type) (r : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T r ≠ div := by
  simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, ok_not_div]

section
variable {S : Type}

/-- The match on `vcpu.decode`'s result, on the result as a parameter. -/
def vrunPost {A : Type} (machineStoreInst : machine.Store S) (s2 : S) (a2 : A) (ct : obj.Tcb)
    (r1 : core.result.Result Unit error.Exc) : Result (S × A) := do
  match r1 with
  | core.result.Result.Ok _ =>
    do
    let i12 ← obj.Tcb.state machineStoreInst ct s2
    let t ←
      if i12 = sched.TS_RESTART
      then
        do
        let s4 ← msg.reply_success_empty machineStoreInst s2 ct
        sched.set_thread_state machineStoreInst s4 ct sched.TS_RUNNING
      else ok s2
    ok (t, a2)
  | core.result.Result.Err e1 =>
    do
    let t ←
      match e1 with
      | error.Exc.Fault _ => ok s2
      | error.Exc.Lookup _ => ok s2
      | error.Exc.Sys e2 => syscall.reply_error machineStoreInst s2 ct e2
      | error.Exc.Preempted => ok s2
    ok (t, a2)

/-- `localvm.handle_arm_vcpu_run_local` with the match on the decoded result as `vrunPost`. -/
def vrunBodyG {A : Type} (machineStoreInst : machine.Store S) (machineArchInst : machine.Arch A) (s : S) (a : A)
    (number : Std.I64) (slot : obj.Slot) (vc : Std.U64) (n : Std.U64) (hw_ok : Bool) :
    Result (Bool × S × A) := do
  let ct ← sched.cur_thread machineStoreInst s
  let cpu ← machineStoreInst.cur_cpu s
  let info ← msg.msg_info machineStoreInst s ct
  if layout.NUM_DOMAINS != 1#u64
  then ok (false, s, a)
  else
    if number != fl4_abi.syscall.SysCall
    then ok (false, s, a)
    else
      let i ← obj.Tcb.flags machineStoreInst ct s
      let i1 ← lift (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS)
      if i1 != 0#u64
      then ok (false, s, a)
      else
        if info.label != fl4_abi.label.ARMVCPURun
        then ok (false, s, a)
        else
          if info.extra_caps != 0#u64
          then ok (false, s, a)
          else
            if vc = 0#u64
            then ok (false, s, a)
            else
              let c ← obj.Slot.cap machineStoreInst slot s
              let b ←
                core.cmp.PartialEq.ne.trait_default
                  capability.Cap.Insts.CoreCmpPartialEqCap c
                  (capability.Cap.Vcpu vc)
              if b
              then ok (false, s, a)
              else
                let i2 ← obj.Tcb.bound_ntfn machineStoreInst ct s
                if i2 != n
                then ok (false, s, a)
                else
                  let b1 ← localvm.ntfn_quiet machineStoreInst s n
                  if b1
                  then
                    let guest ← localvm.vcpu_guest machineStoreInst s vc
                    let b2 ← obj.Tcb.is_null guest
                    if b2
                    then ok (false, s, a)
                    else
                      let b3 ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq guest ct
                      if b3
                      then ok (false, s, a)
                      else
                        let i3 ← obj.Tcb.state machineStoreInst guest s
                        if i3 != sched.TS_INACTIVE
                        then ok (false, s, a)
                        else
                          let i4 ← vcpu.bound machineStoreInst s guest
                          if i4 != vc
                          then ok (false, s, a)
                          else
                            let i5 ←
                              lift (core.num.U64.wrapping_add vc
                                vcpu.RUN_CALLER)
                            let i6 ← machineStoreInst.read s i5
                            if i6 != 0#u64
                            then ok (false, s, a)
                            else
                              let i7 ←
                                lift (core.num.U64.wrapping_add vc
                                  vcpu.OWNER_CPU)
                              let i8 ← machineStoreInst.read s i7
                              let i9 ←
                                lift (core.num.U64.wrapping_add cpu 1#u64)
                              if i8 != i9
                              then ok (false, s, a)
                              else
                                if hw_ok
                                then
                                  let csc ← sched.cur_sc machineStoreInst s
                                  let b4 ←
                                    localtimer.current_ok machineStoreInst s
                                      cpu ct csc
                                  if b4
                                  then
                                    let i10 ←
                                      obj.Tcb.state machineStoreInst ct s
                                    if i10 != sched.TS_RUNNING
                                    then ok (false, s, a)
                                    else
                                      let b5 ←
                                        sched.is_schedulable machineStoreInst s
                                          ct
                                      if b5
                                      then
                                        let b6 ←
                                          localtimer.sched_quiet
                                            machineStoreInst s cpu
                                        if b6
                                        then
                                          let (s1, a1) ←
                                            localvm.syscall_prefix
                                              machineStoreInst machineArchInst
                                              s a ct
                                          let now ←
                                            sched.cur_time machineStoreInst s1
                                          let i11 ←
                                            sched.consumed machineStoreInst s1
                                          let b7 ←
                                            sporadic.sufficient
                                              machineStoreInst machineArchInst
                                              s1 a1 csc i11
                                          if b7
                                          then
                                            let b8 ←
                                              localvm.awaken_quiet
                                                machineStoreInst s1 cpu now
                                            if b8
                                            then
                                              let buf ←
                                                msg.lookup_ipc_buffer
                                                  machineStoreInst s1 false ct
                                              let b9 ←
                                                localvm.lr_error_overlap
                                                  machineStoreInst s1 ct buf
                                              if b9
                                              then ok (false, s1, a1)
                                              else
                                                let r ←
                                                  ipc.lookup_extra_caps
                                                    machineStoreInst s1 ct buf
                                                    info
                                                match r with
                                                | core.result.Result.Ok e =>
                                                  let length ←
                                                    if info.length >
                                                      msg.N_MSG_REGISTERS
                                                    then
                                                      if buf = 0#u64
                                                      then ok msg.N_MSG_REGISTERS
                                                      else ok info.length
                                                    else ok info.length
                                                  let (r1, s2, a2) ←
                                                    vcpu.decode machineStoreInst
                                                      machineArchInst s1 a1
                                                      info.label length vc true
                                                      buf e
                                                  let (s3, a3) ← vrunPost machineStoreInst s2 a2 ct r1
                                                  let (s4, a4) ←
                                                    localvm.finish
                                                      machineStoreInst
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
                  else ok (false, s, a)

theorem vrun_eq_G {A : Type} (m : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (number : Std.I64)
    (slot : obj.Slot) (vc n : Std.U64) (hw_ok : Bool) :
    localvm.handle_arm_vcpu_run_local m ar s a number slot vc n hw_ok = vrunBodyG m ar s a number slot vc n hw_ok := by
  rfl

end

end Fl4ProofsA64.P2.PathObl
