import Fl4ProofsA64.P1.S1aActRv

/-!
P1 (aarch64, A64-P1 Wave-29 slot 1): **what `nvm` is** (a note; no theorem).

The `Send` family (`send.entCN`, `sendC/sendC3/sendG2.entCA`) takes `nvm : stA (curW s) ≠ TS_RUNNING_VM` at the start state and does
not return it at the exit. Question: can the exit of `syscall::finish` (`schedule; activate_thread; vcpu::check`) be proved to satisfy it?

**No, and it must not be.** (Rust, read: `vcpu.rs:1119`, `vcpu.rs:1126`, `sched.rs:106,715`.)
* `TS_RUNNING_VM` is set by `vcpu::vm_enter` (`vcpu.rs:1119`; AArch64's `ARMVCPURun`, `arch/aarch64/vcpu.rs:893`) and left by `report`
  (`vcpu::check`, `detach`). A thread in `TS_RUNNING_VM` is runnable (`sched.rs:106`) for `schedule` / `activate_thread`.
* `vcpu::check` of the current thread returns at once unless it is in `TS_RUNNING_VM`; in that state it reports only when the VCPU has a
  pending exit, the bound notification is active, or there is no VCPU. Otherwise the thread stays in `TS_RUNNING_VM` at the exit.
* [J] `RunVcpuInv` (`RunVcpu.lean`) is one-directional (`RUN_VCPU ≠ 0 → STATE = TS_RUNNING_VM`); it forbids no `TS_RUNNING_VM` thread.
So the exit state of `finish` may have `curW` in `TS_RUNNING_VM`: **`nvm` is a condition on the way the next entry is taken** (through
the syscall entry; a VM thread enters the kernel by the VM-exit path, which does not run `syscall::syscall`), not a state invariant
of the exit. In the `Send` family `nvm` is the per-entry premise of that entry and stays so; a composition `entry; user; entry`
of two syscall entries takes it for the second entry as the fact "the thread that traps is not a VM thread".
-/
