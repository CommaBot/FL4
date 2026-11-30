/-
# P2 (localvm, line P2-LVM gen 3): **`vcpu.decode` at each VCPU state label, unfolded once**

`vcpu.decode` (vcpu.rs l. 822-1064) is one `if` chain on the label after a common prefix (`stall`, `cur_thread`,
`virtualization`, the first two syscall arguments); its extraction duplicates the text of every `||` arm and every
sequential `if` (≈2000 lines). For a literal label the chain decides by `decide`, so each of the eight labels of
`localvm.is_vcpu_state_label` (the ones `handle_vcpu_invocation_local` passes to `vcpu.decode`) has a short arm:

* `vdec`: the common prefix, continued by an arm;
* the arms `decWR` (`X86VCPUWriteRegisters`), `decFL` (`FlushTLB`), `decRVMCS` / `decWVMCS`, `decRVMCB` /
  `decWVMCB`, `decRMSR` / `decWMSR`, written once (the extraction's copies of `WriteMSR`'s checks collapse:
  `msrW` / `msrT` / `msrX` / `msrC` are its write, `IBPB_DEFER`, `XCR0` and canonical-address steps);
* **`vcpu.decode_wr` … `vcpu.decode_wmsr`**: `vcpu.decode m ar s a LBL … = vdec m ar s a … (arm)`, for any store
  and Arch instance (by unfolding and deciding the label tests).

No premises.
-/
import Fl4Proofs.P2.LvmInvProgSrc
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core

section defs
variable {S : Type} {A : Type}

/-- `vcpu.decode`'s result type. -/
abbrev DecR (S A : Type) := (core.result.Result Unit error.Exc) × S × A

/-- **`vcpu.decode`'s common prefix**, continued by `k` at the state after the stall, the current thread, the
virtualization kind and the first two syscall arguments. -/
def vdec {X : Type} (m : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (length v buf : Std.U64)
    (k : S → A → obj.Tcb → Std.U64 → Std.U64 → Std.U64 → Result X) : Result X := do
  let (s1, a1) ← vcpu.stall m ar s a v
  let ct ← sched.cur_thread m s1
  let i ← ar.virtualization a1
  let f ← if length > 0#u64 then msg.syscall_arg m s1 ct buf 0#u64 else ok 0#u64
  let value ← if length > 1#u64 then msg.syscall_arg m s1 ct buf 1#u64 else ok 0#u64
  k s1 a1 ct i f value

/-- `X86VCPUWriteRegisters`. -/
def decWR (m : machine.Store S) (s1 : S) (a1 : A) (ct : obj.Tcb) (i length v buf : Std.U64) :
    Result (DecR S A) :=
  if length < 15#u64 then do
    let r ← error.truncated Unit
    ok (r, s1, a1)
  else do
    let s2 ← vcpu.decode_loop0 m s1 v buf ct 0#u64
    let s3 ← if i = 2#u64 then do
        let val ← vcpu.get m s2 v vcpu.REGS
        let i1 ← vcpu.svm.RAX
        vcpu.set m s2 v i1 val
      else ok s2
    let s4 ← sched.set_thread_state m s3 ct sched.TS_RESTART
    ok (core.result.Result.Ok (), s4, a1)

/-- `X86VCPUFlushTLB`. -/
def decFL (m : machine.Store S) (s1 : S) (a1 : A) (ct : obj.Tcb) (v : Std.U64) : Result (DecR S A) := do
  let s2 ← vcpu.set m s1 v vcpu.SVM_CPU 0#u64
  let s3 ← sched.set_thread_state m s2 ct sched.TS_RESTART
  ok (core.result.Result.Ok (), s3, a1)

/-- `X86VCPUReadVMCS`. -/
def decRVMCS (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (i f length v : Std.U64)
    (call : Bool) : Result (DecR S A) :=
  if i = 2#u64 then do
    let r ← error.illegal Unit
    ok (r, s1, a1)
  else
    if length < 1#u64 then do
      let r ← error.illegal Unit
      ok (r, s1, a1)
    else do
      let s2 ← lift vcpu.READ_FIELDS.to_slice
      let b ← vcpu.contains s2 f
      if b = true then do
          let a2 ← ar.vcpu_sync a1 v f
          let supported ←
            if f = vcpu.vmx.GUEST_PERF_GLOBAL_CTRL then do
                let i2 ← ar.vcpu_capability a2 1156#u64
                let i3 ← i2 >>> 32#i32
                let i4 ← 1#u64 <<< 13#i32
                let i5 ← lift (i3 &&& i4)
                if i5 = 0#u64 then ok false
                  else
                    if f = vcpu.vmx.GUEST_PREEMPTION_TIMER_VALUE then do
                      let i6 ← ar.vcpu_capability a2 1153#u64
                      let i7 ← i6 >>> 32#i32
                      let i8 ← 1#u64 <<< 6#i32
                      let i9 ← lift (i7 &&& i8)
                      if i9 = 0#u64 then ok false else ok true
                    else ok true
              else
                if f = vcpu.vmx.GUEST_PREEMPTION_TIMER_VALUE then do
                  let i2 ← ar.vcpu_capability a2 1153#u64
                  let i3 ← i2 >>> 32#i32
                  let i4 ← 1#u64 <<< 6#i32
                  let i5 ← lift (i3 &&& i4)
                  if i5 = 0#u64 then ok false else ok true
                else ok true
          let val ← if supported = true then vcpu.read_vmcs m s1 v f else ok 0#u64
          let s3 ← vcpu.reply m s1 call val
          ok (core.result.Result.Ok (), s3, a2)
        else do
          let r ← error.illegal Unit
          ok (r, s1, a1)

/-- `X86VCPUWriteVMCS`'s flush test: a write of the guest's paging state clears `SVM_CPU`. -/
def vmcsFlush (m : machine.Store S) (s2 : S) (v f : Std.U64) : Result S :=
  if f = vcpu.vmx.GUEST_CR0 then vcpu.set m s2 v vcpu.SVM_CPU 0#u64
  else if f = vcpu.vmx.GUEST_CR3 then vcpu.set m s2 v vcpu.SVM_CPU 0#u64
  else if f = vcpu.vmx.GUEST_CR4 then vcpu.set m s2 v vcpu.SVM_CPU 0#u64
  else if f = vcpu.vmx.GUEST_EFER then vcpu.set m s2 v vcpu.SVM_CPU 0#u64
  else if f = vcpu.vmx.GUEST_PAT then vcpu.set m s2 v vcpu.SVM_CPU 0#u64
  else if f = vcpu.vmx.GUEST_PDPTE0 then vcpu.set m s2 v vcpu.SVM_CPU 0#u64
  else if f = vcpu.vmx.GUEST_PDPTE1 then vcpu.set m s2 v vcpu.SVM_CPU 0#u64
  else if f = vcpu.vmx.GUEST_PDPTE2 then vcpu.set m s2 v vcpu.SVM_CPU 0#u64
  else if f = vcpu.vmx.GUEST_PDPTE3 then vcpu.set m s2 v vcpu.SVM_CPU 0#u64
  else if f = vcpu.vmx.CONTROL_ENTRY_CONTROLS then vcpu.set m s2 v vcpu.SVM_CPU 0#u64
  else ok s2

/-- `X86VCPUWriteVMCS`. -/
def decWVMCS (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (i f value length v : Std.U64)
    (call : Bool) : Result (DecR S A) :=
  if i = 2#u64 then do
    let r ← error.illegal Unit
    ok (r, s1, a1)
  else
    if length < 2#u64 then do
      let r ← error.illegal Unit
      ok (r, s1, a1)
    else do
      let r ← vcpu.sanitize_vmcs ar a1 f value
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let a2 ← ar.vcpu_sync a1 v f
        let s2 ← vcpu.write_vmcs m s1 v f val
        let s3 ← vmcsFlush m s2 v f
        let s4 ← vcpu.reply m s3 call val
        ok (core.result.Result.Ok (), s4, a2)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame error.Exc) residual
        ok (r1, s1, a1)

/-- `X86VCPUReadVMCB`. -/
def decRVMCB (m : machine.Store S) (s1 : S) (a1 : A) (ct : obj.Tcb) (i f value length v : Std.U64) (call : Bool) :
    Result (DecR S A) :=
  if i = 2#u64 then
    if length < 2#u64 then do
      let r ← error.truncated Unit
      ok (r, s1, a1)
    else do
      let i1 ← lift (f &&& 7#u64)
      if (i1 != 0#u64) = true then do
          let r ← error.invalid_arg Unit 0#u64
          ok (r, s1, a1)
        else do
          let i2 ← vcpu.svm.END
          if f ≥ i2 then do
              let r ← error.invalid_arg Unit 0#u64
              ok (r, s1, a1)
            else
              if value = 0#u64 then do
                let r ← error.invalid_arg Unit 0#u64
                ok (r, s1, a1)
              else
                if value > 64#u64 then do
                  let r ← error.invalid_arg Unit 0#u64
                  ok (r, s1, a1)
                else do
                  let i3 ← i2 - f
                  let i4 ← i3 / 8#u64
                  if value > i4 then do
                      let r ← error.invalid_arg Unit 0#u64
                      ok (r, s1, a1)
                    else
                      if call = true then do
                        let b ← msg.lookup_ipc_buffer m s1 true ct
                        let (s2, n) ← vcpu.decode_loop1 m s1 v ct f value b 0#u64 0#u64
                        let s3 ← obj.Tcb.set_reg m ct s2 layout.reg.BADGE 0#u64
                        let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 n
                        let s4 ← msg.set_msg_info m s3 ct mi
                        let s5 ← sched.set_thread_state m s4 ct sched.TS_RUNNING
                        ok (core.result.Result.Ok (), s5, a1)
                      else do
                        let s2 ← sched.set_thread_state m s1 ct sched.TS_RUNNING
                        ok (core.result.Result.Ok (), s2, a1)
  else do
    let r ← error.illegal Unit
    ok (r, s1, a1)

/-- `X86VCPUWriteVMCB`. -/
def decWVMCB (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (i f value length v : Std.U64)
    (call : Bool) : Result (DecR S A) :=
  if i = 2#u64 then
    if length < 2#u64 then do
      let r ← error.truncated Unit
      ok (r, s1, a1)
    else do
      let i1 ← vcpu.svm.END
      let old ←
        if f < i1 then do
          let i2 ← lift (f &&& 7#u64)
          if i2 = 0#u64 then vcpu.get m s1 v f else ok 0#u64
        else ok 0#u64
      let r ← vcpu.sanitize_vmcb ar a1 f old value
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let s2 ← vcpu.set m s1 v f val
        let b ←
          match f with
          | 1368#uscalar => ok true
          | 1360#uscalar => ok true
          | 1352#uscalar => ok true
          | 1232#uscalar => ok true
          | 1640#uscalar => ok true
          | _ => ok false
        let s3 ← if b = true then vcpu.set m s2 v vcpu.SVM_CPU 0#u64 else ok s2
        let i2 ← vcpu.svm.RAX
        let s4 ← if f = i2 then vcpu.set m s3 v vcpu.REGS val else ok s3
        let s5 ← vcpu.reply m s4 call val
        ok (core.result.Result.Ok (), s5, a1)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame error.Exc) residual
        ok (r1, s1, a1)
  else do
    let r ← error.illegal Unit
    ok (r, s1, a1)

/-- `X86VCPUReadMSR`. -/
def decRMSR (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (i f length v : Std.U64) (call : Bool) :
    Result (DecR S A) :=
  if length < 1#u64 then do
    let r ← error.illegal Unit
    ok (r, s1, a1)
  else
    if f = 1157#u64 then
      if i = 2#u64 then do
        let s2 ← vcpu.reply m s1 call 0#u64
        ok (core.result.Result.Ok (), s2, a1)
      else do
        let i2 ← ar.vcpu_capability a1 f
        let s2 ← vcpu.reply m s1 call i2
        ok (core.result.Result.Ok (), s2, a1)
    else do
      let o ← vcpu.msr_addr v f (decide (i = 2#u64))
      match o with
      | none => do
        let r ← error.illegal Unit
        ok (r, s1, a1)
      | some x => do
        let i2 ← m.read s1 x
        let s4 ← vcpu.reply m s1 call i2
        ok (core.result.Result.Ok (), s4, a1)

/-- `X86VCPUWriteMSR`'s write and read-back. -/
def msrW (m : machine.Store S) (s1 : S) (a1 : A) (x value : Std.U64) (call : Bool) : Result (DecR S A) := do
  let s2 ← m.write s1 x value
  let i3 ← m.read s2 x
  let s3 ← vcpu.reply m s2 call i3
  ok (core.result.Result.Ok (), s3, a1)

/-- `X86VCPUWriteMSR`'s `IBPB_DEFER` check, then the write. -/
def msrT (m : machine.Store S) (s1 : S) (a1 : A) (x f value : Std.U64) (call : Bool) : Result (DecR S A) :=
  if f = vcpu.MSR_VM_IBPB_DEFER then
    if value > 1#u64 then do
      let r ← error.invalid_arg Unit 1#u64
      ok (r, s1, a1)
    else msrW m s1 a1 x value call
  else msrW m s1 a1 x value call

/-- `X86VCPUWriteMSR`'s `XCR0` check, then `msrT`. -/
def msrX (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (x f value : Std.U64) (call : Bool) :
    Result (DecR S A) :=
  if f = 4294967294#u64 then do
    let i3 ← ar.vcpu_capability a1 0#u64
    let b1 ← vcpu.valid_xcr0 value i3
    if b1 = true then msrT m s1 a1 x f value call
    else do
      let r ← error.invalid_arg Unit 1#u64
      ok (r, s1, a1)
  else msrT m s1 a1 x f value call

/-- `X86VCPUWriteMSR`'s canonical-address check, then `msrX`. -/
def msrC (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (x f value : Std.U64) (call : Bool) :
    Result (DecR S A) := do
  let i2 ← ar.vcpu_capability a1 1#u64
  let b ← vcpu.canonical value i2
  if b = true then msrX m ar s1 a1 x f value call
  else do
    let r ← error.invalid_arg Unit 1#u64
    ok (r, s1, a1)

/-- `X86VCPUWriteMSR`. -/
def decWMSR (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (i f value length v : Std.U64)
    (call : Bool) : Result (DecR S A) :=
  if length < 2#u64 then do
    let r ← error.illegal Unit
    ok (r, s1, a1)
  else do
    let o ← vcpu.msr_addr v f (decide (i = 2#u64))
    match o with
    | none => do
      let r ← error.illegal Unit
      ok (r, s1, a1)
    | some x =>
      if f = 3221225602#u64 then msrC m ar s1 a1 x f value call
      else if f = 3221225603#u64 then msrC m ar s1 a1 x f value call
      else if f = 3221225730#u64 then msrC m ar s1 a1 x f value call
      else msrX m ar s1 a1 x f value call

end defs

/-- The label tests of `vcpu.decode` decided (the label is a constant). -/
local macro "vlbl" : tactic => `(tactic|
  simp (config := { decide := true }) only [fl4_abi.label.X86VCPUSetTCB, fl4_abi.label.X86VCPUWriteRegisters,
    fl4_abi.label.X86VCPUFlushTLB, fl4_abi.label.X86VCPUReadVMCS, fl4_abi.label.X86VCPUWriteVMCS,
    fl4_abi.label.X86VCPUReadVMCB, fl4_abi.label.X86VCPUWriteVMCB, fl4_abi.label.X86VCPUReadMSR,
    fl4_abi.label.X86VCPUWriteMSR, fl4_abi.label.X86VCPUEnableIOPort, fl4_abi.label.X86VCPUDisableIOPort,
    ite_true, ite_false, bind_ok, ite_self])

section eqs
variable {S : Type} {A : Type} (m : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (length v buf : Std.U64)
  (call : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)

set_option maxHeartbeats 4000000 in
theorem vcpu.decode_wr : vcpu.decode m ar s a fl4_abi.label.X86VCPUWriteRegisters length v call buf ex =
    vdec m ar s a length v buf (fun s1 a1 ct i _ _ => decWR m s1 a1 ct i length v buf) := by
  unfold vcpu.decode vdec decWR; vlbl

set_option maxHeartbeats 4000000 in
theorem vcpu.decode_fl : vcpu.decode m ar s a fl4_abi.label.X86VCPUFlushTLB length v call buf ex =
    vdec m ar s a length v buf (fun s1 a1 ct _ _ _ => decFL m s1 a1 ct v) := by
  unfold vcpu.decode vdec decFL; vlbl

set_option maxHeartbeats 4000000 in
theorem vcpu.decode_rvmcs : vcpu.decode m ar s a fl4_abi.label.X86VCPUReadVMCS length v call buf ex =
    vdec m ar s a length v buf (fun s1 a1 _ i f _ => decRVMCS m ar s1 a1 i f length v call) := by
  unfold vcpu.decode vdec decRVMCS; vlbl

set_option maxHeartbeats 4000000 in
theorem vcpu.decode_wvmcs : vcpu.decode m ar s a fl4_abi.label.X86VCPUWriteVMCS length v call buf ex =
    vdec m ar s a length v buf (fun s1 a1 _ i f value => decWVMCS m ar s1 a1 i f value length v call) := by
  unfold vcpu.decode vdec decWVMCS vmcsFlush; vlbl
  rfl

set_option maxHeartbeats 4000000 in
theorem vcpu.decode_rvmcb : vcpu.decode m ar s a fl4_abi.label.X86VCPUReadVMCB length v call buf ex =
    vdec m ar s a length v buf (fun s1 a1 ct i f value => decRVMCB m s1 a1 ct i f value length v call) := by
  unfold vcpu.decode vdec decRVMCB; vlbl

set_option maxHeartbeats 4000000 in
theorem vcpu.decode_wvmcb : vcpu.decode m ar s a fl4_abi.label.X86VCPUWriteVMCB length v call buf ex =
    vdec m ar s a length v buf (fun s1 a1 _ i f value => decWVMCB m ar s1 a1 i f value length v call) := by
  unfold vcpu.decode vdec decWVMCB; vlbl
  rfl

set_option maxHeartbeats 4000000 in
theorem vcpu.decode_rmsr : vcpu.decode m ar s a fl4_abi.label.X86VCPUReadMSR length v call buf ex =
    vdec m ar s a length v buf (fun s1 a1 _ i f _ => decRMSR m ar s1 a1 i f length v call) := by
  unfold vcpu.decode vdec decRMSR; vlbl
  rfl

set_option maxHeartbeats 4000000 in
theorem vcpu.decode_wmsr : vcpu.decode m ar s a fl4_abi.label.X86VCPUWriteMSR length v call buf ex =
    vdec m ar s a length v buf (fun s1 a1 _ i f value => decWMSR m ar s1 a1 i f value length v call) := by
  unfold vcpu.decode vdec decWMSR msrC msrX msrT msrW; vlbl
  rfl

end eqs

end Fl4Proofs.P2
