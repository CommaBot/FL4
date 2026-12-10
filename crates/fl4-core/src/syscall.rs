//! Kernel entry points (seL4 api/syscall.c, MCS, and the x86 c_traps.c
//! dispatch). The architecture glue saves the user registers into the
//! current TCB and calls one of the `handle_*` functions; when it returns,
//! the glue restores whichever thread is now current.

use crate::capability::Cap;
use crate::cnode;
use crate::cspace;
use crate::debug;
use crate::endpoint;
use crate::error::{Exc, Fault, KResult, LookupFault, SysError};
use crate::faults;
use crate::interrupt;
use crate::ioport;
use crate::ipc;
use crate::layout::{reg, node};
use crate::machine::{Arch, Store};
use crate::msg;
use crate::msginfo::MessageInfo;
use crate::notification;
use crate::obj::{node_set, Ntfn, Reply, Slot, Tcb};
use crate::sched;
use crate::schedcontext;
use crate::sporadic;
use crate::tcb;
use crate::untyped;
use crate::vspace;
use fl4_abi::consts::tcb_flag;
use fl4_abi::syscall as sc;

/// seL4 `MCS_DO_IF_BUDGET`'s guard.
fn budget_ok<S: Store, A: Arch>(s: &mut S, a: &mut A) -> bool {
    sched::update_timestamp(s, a);
    sched::check_budget_restart(s, a)
}

fn finish<S: Store, A: Arch>(s: &mut S, a: &mut A) {
    sched::schedule(s, a);
    sched::activate_thread(s, a);
    crate::vcpu::check(s, a, sched::cur_thread(s));
}

/// seL4 `replyFromKernel_error` with `setMRs_syscall_error`.
pub(crate) fn reply_error<S: Store>(s: &mut S, t: Tcb, e: SysError) {
    let buf = msg::lookup_ipc_buffer(s, true, t);
    t.set_reg(s, reg::BADGE, 0);
    let len = error_mrs(s, t, buf, e);
    // KernelInvocationReportErrorIPC: the error string follows. FL4 keeps
    // no error strings, so it is always empty (l4h 0008: never the string
    // of an earlier invocation); like strlcpy, only its NUL byte is written.
    let len = if fl4_abi::config::KERNEL_INVOCATION_REPORT_ERROR_IPC && buf != 0 {
        let w = msg::buf_get(s, buf, DEBUG_MESSAGE_START + 1);
        msg::buf_set(s, buf, DEBUG_MESSAGE_START + 1, w & !0xff);
        len.wrapping_add(1)
    } else {
        len
    };
    msg::set_msg_info(s, t, MessageInfo::new(e.code(), 0, 0, len));
}

/// The message registers describing a syscall error; returns the length.
fn error_mrs<S: Store>(s: &mut S, t: Tcb, buf: u64, e: SysError) -> u64 {
    match e {
        SysError::InvalidArgument { arg } => msg::set_mr(s, t, buf, 0, arg),
        SysError::InvalidCapability { arg } => msg::set_mr(s, t, buf, 0, arg),
        SysError::RangeError { min, max } => {
            msg::set_mr(s, t, buf, 0, min);
            msg::set_mr(s, t, buf, 1, max)
        }
        SysError::FailedLookup { source, lf } => {
            msg::set_mr(s, t, buf, 0, if source { 1 } else { 0 });
            faults::set_mrs_lookup_failure_at(s, t, buf, lf, 1)
        }
        SysError::NotEnoughMemory { bytes } => msg::set_mr(s, t, buf, 0, bytes),
        _ => 0,
    }
}

/// seL4 `decodeInvocation` (MCS).
#[allow(clippy::too_many_arguments)]
fn decode_invocation<S: Store, A: Arch>(
    s: &mut S,
    a: &mut A,
    lbl: u64,
    length: u64,
    slot: Slot,
    cap: Cap,
    block: bool,
    call: bool,
    can_donate: bool,
    first_phase: bool,
    buf: u64,
    extra: &[Slot; 3],
) -> KResult<()> {
    let ct = sched::cur_thread(s);
    match cap {
        Cap::Null | Cap::Zombie { .. } => Err(Exc::Sys(SysError::InvalidCapability { arg: 0 })),
        Cap::Endpoint { ptr, badge, send, grant, grant_reply, .. } => {
            if !send {
                return Err(Exc::Sys(SysError::InvalidCapability { arg: 0 }));
            }
            sched::set_thread_state(s, ct, sched::TS_RESTART);
            endpoint::send_ipc(s, a, block, call, badge, grant, grant_reply, can_donate, ct, ptr);
            Ok(())
        }
        Cap::Notification { ptr, badge, send, .. } => {
            if !send {
                return Err(Exc::Sys(SysError::InvalidCapability { arg: 0 }));
            }
            sched::set_thread_state(s, ct, sched::TS_RESTART);
            notification::send_signal(s, a, ptr, badge);
            Ok(())
        }
        Cap::Reply { ptr, grant } => {
            sched::set_thread_state(s, ct, sched::TS_RESTART);
            ipc::do_reply_transfer(s, a, ct, Reply(ptr), grant);
            Ok(())
        }
        Cap::Thread { ptr } => {
            if first_phase {
                return Err(Exc::Sys(SysError::InvalidCapability { arg: 0 }));
            }
            let c = tcb::Ctx { length, buf, call, slot, extra };
            tcb::decode(s, a, lbl, Tcb(ptr), &c)
        }
        Cap::Domain => {
            if first_phase {
                return Err(Exc::Sys(SysError::InvalidCapability { arg: 0 }));
            }
            crate::domain::decode(s, a, lbl, length, buf, extra)
        }
        Cap::CNode { .. } => {
            if first_phase {
                return Err(Exc::Sys(SysError::InvalidCapability { arg: 0 }));
            }
            cnode::decode(s, a, lbl, length, cap, buf, extra)
        }
        Cap::Untyped { .. } => untyped::decode(s, a, lbl, length, slot, cap, buf, extra),
        Cap::IrqControl => interrupt::decode_irq_control(s, a, lbl, length, slot, buf, extra),
        Cap::IrqHandler { irq } => interrupt::decode_irq_handler(s, a, lbl, irq, extra),
        Cap::SchedControl { cpu } => {
            if first_phase {
                return Err(Exc::Sys(SysError::InvalidCapability { arg: 0 }));
            }
            schedcontext::decode_sched_control(s, a, lbl, cpu, length, buf, extra)
        }
        Cap::SchedContext { ptr, .. } => {
            if first_phase {
                return Err(Exc::Sys(SysError::InvalidCapability { arg: 0 }));
            }
            schedcontext::decode(s, a, lbl, crate::obj::Sc(ptr), call, extra)
        }
        Cap::Vcpu { ptr } => crate::vcpu::decode(s, a, lbl, length, ptr, call, buf, extra),
        Cap::Ept { .. } => crate::ept::decode(s, a, lbl, length, cap, slot, buf, extra),
        Cap::IoPortControl => ioport::decode_control(s, a, lbl, length, slot, buf, extra),
        Cap::IoPort { .. } => ioport::decode(s, a, lbl, length, cap, call, buf),
        Cap::TdxControl => crate::tdx::decode(s, a, lbl, length, call, buf, extra),
        Cap::Frame { .. }
        | Cap::PageTable { .. }
        | Cap::PageDirectory { .. }
        | Cap::Pdpt { .. }
        | Cap::Pml4 { .. }
        | Cap::AsidControl
        | Cap::AsidPool { .. } => vspace::decode(s, a, lbl, length, slot, cap, call, buf, extra),
        #[cfg(feature = "aarch64")]
        Cap::HighVSpace { .. } => vspace::decode(s, a, lbl, length, slot, cap, call, buf, extra),
    }
}

/// seL4 `handleInvocation`. Returns Err only for preemption.
fn handle_invocation<S: Store, A: Arch>(s: &mut S, a: &mut A, is_call: bool, blocking: bool, can_donate: bool, first_phase: bool, cptr: u64) -> KResult<()> {
    let t = sched::cur_thread(s);
    let info = msg::msg_info(s, t);
    let (cap, slot) = match cspace::lookup_slot(s, t, cptr) {
        Ok(r) => (r.slot.cap(s), r.slot),
        Err(lf) => {
            if blocking {
                faults::handle_fault(s, a, t, Fault::Cap { addr: cptr, in_recv: false, lf });
            }
            return Ok(());
        }
    };
    let buf = msg::lookup_ipc_buffer(s, false, t);
    let extra = match ipc::lookup_extra_caps(s, t, buf, info) {
        Ok(e) => e,
        Err(f) => {
            if blocking {
                faults::handle_fault(s, a, t, f);
            }
            return Ok(());
        }
    };
    let mut length = info.length;
    if length > msg::N_MSG_REGISTERS && buf == 0 {
        length = msg::N_MSG_REGISTERS;
    }
    match decode_invocation(s, a, info.label, length, slot, cap, blocking, is_call, can_donate, first_phase, buf, &extra) {
        Err(Exc::Preempted) => return Err(Exc::Preempted),
        Err(Exc::Sys(e)) => {
            if is_call {
                reply_error(s, t, e);
            }
            return Ok(());
        }
        Err(_) => return Ok(()),
        Ok(()) => {}
    }
    if t.state(s) == sched::TS_RESTART {
        if is_call {
            msg::reply_success_empty(s, t);
        }
        sched::set_thread_state(s, t, sched::TS_RUNNING);
    }
    Ok(())
}

/// Where KernelInvocationReportErrorIPC puts the error string (seL4
/// DEBUG_MESSAGE_START).
pub(crate) const DEBUG_MESSAGE_START: u64 = 6;

fn cap_fault_recv<S: Store, A: Arch>(s: &mut S, a: &mut A, cptr: u64, lf: LookupFault) {
    let t = sched::cur_thread(s);
    faults::handle_fault(s, a, t, Fault::Cap { addr: cptr, in_recv: true, lf });
}

/// seL4 `handleRecv` (MCS).
#[inline(always)]
fn handle_recv<S: Store, A: Arch>(s: &mut S, a: &mut A, blocking: bool, can_reply: bool) {
    let t = sched::cur_thread(s);
    let ep_cptr = t.reg(s, reg::CAP);
    let cap = match cspace::lookup_cap(s, t, ep_cptr) {
        Ok(c) => c,
        Err(Exc::Lookup(lf)) => return cap_fault_recv(s, a, ep_cptr, lf),
        Err(_) => return,
    };
    let missing = LookupFault::MissingCapability { bits_left: 0 };
    match cap {
        Cap::Endpoint { recv, .. } => {
            if !recv {
                return cap_fault_recv(s, a, ep_cptr, missing);
            }
            let mut reply_cap = Cap::Null;
            if can_reply {
                let rptr = t.reg(s, reg::REPLY);
                match cspace::lookup_cap(s, t, rptr) {
                    Ok(c @ Cap::Reply { .. }) => reply_cap = c,
                    Ok(_) => return cap_fault_recv(s, a, rptr, missing),
                    Err(Exc::Lookup(lf)) => return cap_fault_recv(s, a, rptr, lf),
                    Err(_) => return,
                }
            }
            endpoint::receive_ipc(s, a, t, cap, blocking, reply_cap);
        }
        Cap::Notification { ptr, recv, .. } => {
            let bound = Ntfn(ptr).bound_tcb(s);
            if !recv || (bound != 0 && bound != t.0) {
                return cap_fault_recv(s, a, ep_cptr, missing);
            }
            notification::receive_signal(s, a, t, ptr, blocking);
        }
        _ => cap_fault_recv(s, a, ep_cptr, missing),
    }
}

/// seL4 `mcsPreemptionPoint`.
fn mcs_preemption_point<S: Store, A: Arch>(s: &mut S, a: &mut A) {
    let ct = sched::cur_thread(s);
    if sched::is_schedulable(s, ct) {
        sched::check_budget(s, a);
    } else if sporadic::sc_active(s, sched::cur_sc(s)) {
        let c = sched::consumed(s);
        sched::charge_budget(s, a, c, false);
    } else {
        let cpu = s.cur_cpu();
        node_set(s, cpu, node::CONSUMED, 0);
    }
}

fn handle_yield<S: Store, A: Arch>(s: &mut S, a: &mut A) {
    let csc = sched::cur_sc(s);
    let total = csc.consumed(s).wrapping_add(sched::consumed(s));
    let head = sporadic::head(s, csc);
    sched::charge_budget(s, a, head.amount, false);
    csc.set_consumed(s, total);
}

#[inline(always)]
fn after_invocation<S: Store, A: Arch>(s: &mut S, a: &mut A, r: KResult<()>) -> bool {
    match r {
        Ok(()) => true,
        Err(_) => {
            mcs_preemption_point(s, a);
            let irq = a.take_pending_irq();
            check_interrupt(s, a, irq);
            false
        }
    }
}

fn check_interrupt<S: Store, A: Arch>(s: &mut S, a: &mut A, irq: u64) {
    if irq != NO_IRQ {
        interrupt::handle_interrupt(s, a, irq);
    }
}

/// `Arch::take_pending_irq` when no interrupt is pending.
pub const NO_IRQ: u64 = u64::MAX;

arch_items!("syscall.rs");

/// seL4 `handleSyscall` and `slowpath`: `number` is the syscall number
/// from RDX (as a signed value).
// (On AArch64 the number is from x7.)
#[inline(always)]
pub fn handle_syscall<S: Store, A: Arch>(s: &mut S, a: &mut A, number: i64) {
    let _ = syscall(s, a, number, true);
}

/// `handle_syscall`; true if one of its fast paths (`fastpath`) ran.
pub fn handle_syscall_fast<S: Store, A: Arch>(s: &mut S, a: &mut A, number: i64) -> bool {
    syscall(s, a, number, true)
}

/// `handle_syscall` without the fast paths, which must leave the state
/// exactly as this does.
pub fn handle_syscall_general<S: Store, A: Arch>(s: &mut S, a: &mut A, number: i64) {
    let _ = syscall(s, a, number, false);
}

/// The fast paths alone, for a core entering without the serial gate
/// (fl4-sync `run_syscall`): true if one ran. Otherwise the state differs
/// from the one at entry only by the `FAULT_IP` write and
/// `update_timestamp`, which `handle_syscall` then repeats: the same write,
/// and with one domain two timestamp updates leave what the later one alone
/// would. The budget is checked first without charging it.
///
/// For ReplyRecv, `found` is what `fastpath::reply_caps` returned.
pub fn handle_syscall_local<S: Store, A: Arch>(s: &mut S, a: &mut A, number: i64, found: (u64, u64)) -> bool {
    let t = sched::cur_thread(s);
    let trap = t.flags(s) & tcb_flag::TRAP_SYSCALLS != 0;
    if crate::layout::NUM_DOMAINS != 1 || (!trap && number != sc::SysReplyRecv) {
        return false;
    }
    let next = t.reg(s, reg::NEXT_IP);
    t.set_reg(s, reg::FAULT_IP, next.wrapping_sub(syscall_insn_len!()));
    sched::update_timestamp(s, a);
    let csc = sched::cur_sc(s);
    if !sporadic::sufficient(s, a, csc, sched::consumed(s)) {
        return false;
    }
    if trap {
        crate::fastpath::fault(s, a, t, trapped_syscall_number!(s, t, number))
    } else {
        crate::fastpath::reply_recv_found(s, a, t, found.0, found.1)
    }
}

/// A VM fault of the current thread beside the serial gate (fl4-sync
/// `run_vm_fault`): `handle_vm_fault` when its fast path
/// (`fastpath_vm::vm_fault`) runs, after `budget_ok`'s timestamp update
/// with the budget checked without charging it, as `handle_syscall_local`
/// does. Otherwise the state differs from the one at entry only by the
/// timestamp, which the general path's update then supersedes.
pub fn handle_vm_fault_local<S: Store, A: Arch>(s: &mut S, a: &mut A, addr: u64, code: u64) -> bool {
    if crate::layout::NUM_DOMAINS != 1 {
        return false;
    }
    sched::update_timestamp(s, a);
    let csc = sched::cur_sc(s);
    if !sporadic::sufficient(s, a, csc, sched::consumed(s)) {
        return false;
    }
    let t = sched::cur_thread(s);
    let instruction = instruction_fault!(code);
    crate::fastpath_vm::vm_fault(s, a, t, vspace::vm_fault(addr, code, instruction))
}

/// `handle_syscall_local` for a ReplyRecv that answers a VM fault
/// (`fastpath_vm::reply_recv_vm_found`); `found` as there.
pub fn handle_reply_recv_vm_local<S: Store, A: Arch>(s: &mut S, a: &mut A, found: (u64, u64)) -> bool {
    let t = sched::cur_thread(s);
    if crate::layout::NUM_DOMAINS != 1 || t.flags(s) & tcb_flag::TRAP_SYSCALLS != 0 {
        return false;
    }
    let next = t.reg(s, reg::NEXT_IP);
    t.set_reg(s, reg::FAULT_IP, next.wrapping_sub(syscall_insn_len!()));
    sched::update_timestamp(s, a);
    let csc = sched::cur_sc(s);
    if !sporadic::sufficient(s, a, csc, sched::consumed(s)) {
        return false;
    }
    crate::fastpath_vm::reply_recv_vm_found(s, a, t, found.0, found.1)
}

/// An I/O port invocation (`SysCall` or `SysSend` on an IoPort cap) run
/// beside the serial gate (fl4_sync::run_syscall): the general path's own
/// code, `syscall` through `finish`, once reads show that it writes only
/// the caller, the port and this core's scheduler state. That takes no
/// reschedule pending or due on this core (`schedulable_here`), budget
/// left, and a valid access (`ioport::invocation_ok`); the decode then
/// neither faults nor blocks, and `schedule()` keeps the caller. Returns
/// false, having written only `FAULT_IP` and the timestamp, which the
/// general path repeats, otherwise.
pub fn handle_ioport_local<S: Store, A: Arch>(s: &mut S, a: &mut A, number: i64) -> bool {
    let t = sched::cur_thread(s);
    let info = msg::msg_info(s, t);
    if crate::layout::NUM_DOMAINS != 1
        || t.flags(s) & tcb_flag::TRAP_SYSCALLS != 0
        || (number != sc::SysCall && number != sc::SysSend)
        || !ioport::is_port_label(info.label)
    {
        return false;
    }
    // As `syscall` and `budget_ok` begin; the rest only reads.
    let next = t.reg(s, reg::NEXT_IP);
    t.set_reg(s, reg::FAULT_IP, next.wrapping_sub(syscall_insn_len!()));
    sched::update_timestamp(s, a);
    let cptr = t.reg(s, reg::CAP);
    let csc = sched::cur_sc(s);
    if sched::action(s) != sched::ACTION_RESUME_CURRENT
        || t.yield_to(s) != 0
        || info.extra_caps != 0
        || !ioport::invocation_ok(s, t, cptr, info)
        || !sporadic::sufficient(s, a, csc, sched::consumed(s))
        || !crate::fastpath::schedulable_here(s, t)
    {
        return false;
    }
    // `budget_ok` after its update_timestamp: sufficient, the domain not
    // expired, so it writes nothing.
    let call = number == sc::SysCall;
    let r = handle_invocation(s, a, call, true, call, false, cptr);
    after_invocation(s, a, r);
    finish(s, a);
    true
}

/// An NBWait (`SysNBWait`) of the current thread on the notification `n`,
/// the one its capability register names (`fl4-sync` `local_nbwait` found
/// it, and holds the locks of the slots that lookup read and of `n`),
/// beside the serial gate: the general path's own `handle_recv`, which
/// polls `n` without blocking, and `finish`, once reads show that it writes
/// only the caller, `n` and this core's scheduler state. That takes, as
/// for an I/O port access, no reschedule pending or due on this core and
/// budget left; and a notification the caller may receive on (else a cap
/// fault), with no scheduling context to donate (`n` has none) and the
/// caller running on its own (`receive_signal`'s `unblock_check` then
/// writes nothing). An l4h vCPU polls its bound notification for every
/// event it finds by itself (a timer deadline passed, an IPI's reason), at
/// some 500 a second on each vCPU. Returns false, having written only
/// `FAULT_IP` and the timestamp, which the general path repeats, otherwise.
pub fn handle_nbwait_local<S: Store, A: Arch>(s: &mut S, a: &mut A, number: i64, n: u64) -> bool {
    let t = sched::cur_thread(s);
    if crate::layout::NUM_DOMAINS != 1 || number != sc::SysNBWait || t.flags(s) & tcb_flag::TRAP_SYSCALLS != 0 {
        return false;
    }
    // As `syscall` and `budget_ok` begin; the rest only reads.
    let next = t.reg(s, reg::NEXT_IP);
    t.set_reg(s, reg::FAULT_IP, next.wrapping_sub(syscall_insn_len!()));
    sched::update_timestamp(s, a);
    let csc = sched::cur_sc(s);
    let ntfn = Ntfn(n);
    let bound = ntfn.bound_tcb(s);
    let may_receive = match cspace::lookup_cap(s, t, t.reg(s, reg::CAP)) {
        Ok(Cap::Notification { ptr, recv, .. }) => ptr == n && recv && (bound == 0 || bound == t.0),
        _ => false,
    };
    if !may_receive
        || ntfn.sc(s) != 0
        || t.sc(s) != csc.0
        || sched::action(s) != sched::ACTION_RESUME_CURRENT
        || t.yield_to(s) != 0
        || !sporadic::sufficient(s, a, csc, sched::consumed(s))
        || !crate::fastpath::schedulable_here(s, t)
    {
        return false;
    }
    // `budget_ok` after its update_timestamp: sufficient, the domain not
    // expired, so it writes nothing.
    handle_recv(s, a, false, false);
    finish(s, a);
    true
}

/// A Signal (`SysSend` or `SysNBSend` on a notification cap with the send
/// right, as `seL4_Signal` makes it) of the current thread on the
/// notification `n` its capability register names, beside the serial gate
/// (`fl4-sync` `local_signal` found it, and holds the locks of the slots
/// that lookup read and of `n`): the general path's own
/// `handle_invocation` and `finish`, once reads show that it writes only
/// the caller, `n`, a waiter it wakes on this core and this core's state
/// (`notification::signal_local_plan`). That takes, as for an I/O port
/// access, no reschedule pending or due on this core, budget left and no
/// extra caps. l4h signals a vCPU's or a device server's notification for
/// every I/O completion and interrupt it forwards; under the gate each
/// such signal closed it for every core. Returns false, having written
/// only `FAULT_IP` and the timestamp, which the general path repeats,
/// otherwise.
pub fn handle_signal_local<S: Store, A: Arch>(s: &mut S, a: &mut A, number: i64, n: u64) -> bool {
    let t = sched::cur_thread(s);
    if crate::layout::NUM_DOMAINS != 1
        || (number != sc::SysSend && number != sc::SysNBSend)
        || t.flags(s) & tcb_flag::TRAP_SYSCALLS != 0
    {
        return false;
    }
    // As `syscall` and `budget_ok` begin; the rest only reads.
    let next = t.reg(s, reg::NEXT_IP);
    t.set_reg(s, reg::FAULT_IP, next.wrapping_sub(syscall_insn_len!()));
    sched::update_timestamp(s, a);
    let csc = sched::cur_sc(s);
    let cptr = t.reg(s, reg::CAP);
    let may_send = match cspace::lookup_cap(s, t, cptr) {
        Ok(Cap::Notification { ptr, send, .. }) => ptr == n && send,
        _ => false,
    };
    if !may_send
        || msg::msg_info(s, t).extra_caps != 0
        || sched::action(s) != sched::ACTION_RESUME_CURRENT
        || t.yield_to(s) != 0
        || !sporadic::sufficient(s, a, csc, sched::consumed(s))
        || !crate::fastpath::schedulable_here(s, t)
        || crate::notification::signal_local_plan(s, a, n).is_none()
    {
        return false;
    }
    // `budget_ok` after its update_timestamp: sufficient, the domain not
    // expired, so it writes nothing. `dispatch_syscall`'s Send or NBSend.
    let r = handle_invocation(s, a, false, number == sc::SysSend, false, false, cptr);
    after_invocation(s, a, r);
    finish(s, a);
    true
}

/// A frame-cap invocation (`localinv`) run beside the serial gate with its
/// plan's words locked: the general path's own decode, as
/// `handle_invocation` runs it, on the plan's invoked slot and extra caps,
/// once the plan resolves again to the same words and, as for an I/O port
/// access, no reschedule is pending or due on this core and budget is
/// left. The decode then writes only the caller, the locked words and this
/// core's state, and neither faults nor blocks (a frame cap's deletion
/// finishes in its first round, before any preemption point). Returns
/// false, having written only `FAULT_IP` and the timestamp, which the
/// general path repeats, otherwise.
pub fn handle_invocation_local<S: Store, A: Arch>(s: &mut S, a: &mut A, number: i64, p: &crate::localinv::Plan) -> bool {
    let t = sched::cur_thread(s);
    let info = msg::msg_info(s, t);
    if crate::layout::NUM_DOMAINS != 1
        || t.flags(s) & tcb_flag::TRAP_SYSCALLS != 0
        || number != sc::SysCall
        || !crate::localinv::is_local_label(info.label)
    {
        return false;
    }
    let next = t.reg(s, reg::NEXT_IP);
    t.set_reg(s, reg::FAULT_IP, next.wrapping_sub(syscall_insn_len!()));
    sched::update_timestamp(s, a);
    let csc = sched::cur_sc(s);
    if sched::action(s) != sched::ACTION_RESUME_CURRENT
        || t.yield_to(s) != 0
        || !sporadic::sufficient(s, a, csc, sched::consumed(s))
        || !crate::fastpath::schedulable_here(s, t)
    {
        return false;
    }
    if !p.still_holds(s) {
        return false;
    }
    // `handle_invocation`'s decode and reply, on the plan's slots.
    let buf = msg::lookup_ipc_buffer(s, false, t);
    let mut length = info.length;
    if length > msg::N_MSG_REGISTERS && buf == 0 {
        length = msg::N_MSG_REGISTERS;
    }
    let cap = p.slot.cap(s);
    let r = match decode_invocation(s, a, info.label, length, p.slot, cap, true, true, true, false, buf, &p.extra) {
        Err(Exc::Preempted) => Err(Exc::Preempted),
        Err(Exc::Sys(e)) => {
            reply_error(s, t, e);
            Ok(())
        }
        Err(_) => Ok(()),
        Ok(()) => {
            if t.state(s) == sched::TS_RESTART {
                msg::reply_success_empty(s, t);
                sched::set_thread_state(s, t, sched::TS_RUNNING);
            }
            Ok(())
        }
    };
    after_invocation(s, a, r);
    finish(s, a);
    true
}

/// Returns whether a fast path ran.
#[inline(always)]
fn syscall<S: Store, A: Arch>(s: &mut S, a: &mut A, number: i64, fast: bool) -> bool {
    let t = sched::cur_thread(s);
    // The syscall instruction is two bytes long.
    let next = t.reg(s, reg::NEXT_IP);
    t.set_reg(s, reg::FAULT_IP, next.wrapping_sub(syscall_insn_len!()));
    // l4h 0001: a thread with trapSyscalls set never makes seL4 calls.
    if t.flags(s) & tcb_flag::TRAP_SYSCALLS != 0 {
        return unknown_syscall_fault(s, a, trapped_syscall_number!(s, t, number), fast);
    }
    if number < sc::SYSCALL_MIN || number > sc::SYSCALL_MAX {
        return handle_unknown_syscall(s, a, number, fast);
    }
    if budget_ok(s, a) {
        if fast && number == sc::SysReplyRecv && crate::fastpath::reply_recv(s, a) {
            return true;
        }
        dispatch_syscall(s, a, number);
    }
    finish(s, a);
    false
}

/// The API syscalls, once the caller's budget is checked.
#[inline(always)]
fn dispatch_syscall<S: Store, A: Arch>(s: &mut S, a: &mut A, number: i64) {
    let t = sched::cur_thread(s);
    let cptr = t.reg(s, reg::CAP);
    let reply = t.reg(s, reg::REPLY);
    if number == sc::SysSend {
        let r = handle_invocation(s, a, false, true, false, false, cptr);
        after_invocation(s, a, r);
    } else if number == sc::SysNBSend {
        let r = handle_invocation(s, a, false, false, false, false, cptr);
        after_invocation(s, a, r);
    } else if number == sc::SysCall {
        let r = handle_invocation(s, a, true, true, true, false, cptr);
        after_invocation(s, a, r);
    } else if number == sc::SysRecv {
        handle_recv(s, a, true, true);
    } else if number == sc::SysNBRecv {
        handle_recv(s, a, false, true);
    } else if number == sc::SysWait {
        handle_recv(s, a, true, false);
    } else if number == sc::SysNBWait {
        handle_recv(s, a, false, false);
    } else if number == sc::SysReplyRecv {
        let r = handle_invocation(s, a, false, false, true, true, reply);
        if after_invocation(s, a, r) {
            handle_recv(s, a, true, true);
        }
    } else if number == sc::SysNBSendRecv {
        let dest = t.reg(s, reg::NBSEND_RECV_DEST);
        let r = handle_invocation(s, a, false, false, true, true, dest);
        if after_invocation(s, a, r) {
            handle_recv(s, a, true, true);
        }
    } else if number == sc::SysNBSendWait {
        let r = handle_invocation(s, a, false, false, true, true, reply);
        if after_invocation(s, a, r) {
            handle_recv(s, a, true, false);
        }
    } else if number == sc::SysYield {
        handle_yield(s, a);
    }
}

/// The thread's fault handler gets an UnknownSyscall fault. Every syscall
/// instruction of a thread with trapSyscalls comes here, whatever RDX
/// holds: none of them is interpreted, SetTLSBase included (GitHub
/// issue #7).
#[inline(always)]
fn unknown_syscall_fault<S: Store, A: Arch>(s: &mut S, a: &mut A, number: u64, fast: bool) -> bool {
    if budget_ok(s, a) {
        let t = sched::cur_thread(s);
        if fast && crate::fastpath::fault(s, a, t, number) {
            return true;
        }
        faults::handle_fault(s, a, t, Fault::UnknownSyscall { number });
    }
    finish(s, a);
    false
}

/// seL4 `SysSetTLSBase` (`KernelSetTLSBaseSelf`): the caller sets its own
/// TLS base from the capability register.
fn set_tls_base_self<S: Store, A: Arch>(s: &mut S, a: &mut A) {
    if budget_ok(s, a) {
        let t = sched::cur_thread(s);
        let base = t.reg(s, reg::CAP);
        t.set_reg(s, reg::TLS_BASE, crate::regs::sanitise(reg::TLS_BASE, base));
    }
    finish(s, a);
}

/// Debug syscalls and everything else outside the API range
/// (seL4 `handleUnknownSyscall`).
fn handle_unknown_syscall<S: Store, A: Arch>(s: &mut S, a: &mut A, number: i64, fast: bool) -> bool {
    let t = sched::cur_thread(s);
    if fl4_abi::config::PRINTING && number == sc::SysDebugPutChar {
        let c = t.reg(s, reg::CAP);
        a.putc(c & 0xff);
        return false;
    }
    if fl4_abi::config::PRINTING && number == sc::SysDebugDumpScheduler {
        return false;
    }
    if fl4_abi::config::DEBUG_BUILD && debug_syscall(s, a, t, number) {
        return false;
    }
    if fl4_abi::config::SET_TLS_BASE_SELF && number == sc::SysSetTLSBase {
        set_tls_base_self(s, a);
        return false;
    }
    if number == sc::SysVMEnter && a.virtualization() != 0 && crate::vcpu::bound(s, t) != 0 {
        if budget_ok(s, a) { crate::vcpu::enter(s, a, t); }
        finish(s, a);
        return false;
    }
    unknown_syscall_fault(s, a, number as u64, fast)
}

/// The debug syscalls of a debug build; false if `number` is none of them.
fn debug_syscall<S: Store, A: Arch>(s: &mut S, a: &mut A, t: Tcb, number: i64) -> bool {
    if number == sc::SysDebugHalt {
        a.halt();
    } else if number == sc::SysDebugSnapshot {
    } else if number == sc::SysDebugCapIdentify {
        let c = invoked_cap(s, t);
        t.set_reg(s, reg::CAP, cap_type_code(c));
    } else if number == sc::SysDebugNameThread {
        debug_name_thread(s, a, t);
    } else if fl4_abi::config::ENABLE_SMP_SUPPORT && number == sc::SysDebugGetThreadAffinity {
        match thread_of(invoked_cap(s, t)) {
            Some(target) => {
                let aff = target.affinity(s);
                t.set_reg(s, reg::CAP, aff);
            }
            None => a.halt(),
        }
    } else if fl4_abi::config::ENABLE_SMP_SUPPORT && number == sc::SysDebugSendIPI {
    } else {
        return false;
    }
    true
}

/// The cap a debug syscall names in the CAP register (null if none).
fn invoked_cap<S: Store>(s: &S, t: Tcb) -> Cap {
    let cptr = t.reg(s, reg::CAP);
    match cspace::lookup_cap_and_slot(s, t, cptr) {
        Ok((c, _)) => c,
        Err(_) => Cap::Null,
    }
}

fn thread_of(c: Cap) -> Option<Tcb> {
    match c {
        Cap::Thread { ptr } => Some(Tcb(ptr)),
        _ => None,
    }
}

/// `seL4_DebugNameThread`: halts on a bad cap or a missing IPC buffer.
fn debug_name_thread<S: Store, A: Arch>(s: &mut S, a: &mut A, t: Tcb) {
    let target = match thread_of(invoked_cap(s, t)) {
        Some(x) => x,
        None => {
            a.halt();
            return;
        }
    };
    let buf = msg::lookup_ipc_buffer(s, true, t);
    if buf == 0 {
        a.halt();
        return;
    }
    name_thread(s, target, buf.wrapping_add(8));
}

/// seL4 `cap_get_capType` numbering, as DebugCapIdentify reports it.
fn cap_type_code(c: Cap) -> u64 {
    match c {
        Cap::Null => 0,
        Cap::Untyped { .. } => 2,
        Cap::Endpoint { .. } => 4,
        Cap::Notification { .. } => 6,
        Cap::Reply { .. } => 8,
        Cap::CNode { .. } => 10,
        Cap::Thread { .. } => 12,
        Cap::IrqControl => 14,
        Cap::IrqHandler { .. } => 16,
        Cap::Zombie { .. } => 18,
        Cap::Domain => 20,
        Cap::SchedContext { .. } => 22,
        Cap::SchedControl { .. } => 24,
        Cap::Frame { .. } => 1,
        Cap::PageTable { .. } => 3,
        Cap::PageDirectory { .. } => 5,
        Cap::Pdpt { .. } => 7,
        Cap::Pml4 { .. } => 9,
        Cap::AsidControl => 11,
        Cap::AsidPool { .. } => 13,
        Cap::IoPort { .. } => 19,
        Cap::IoPortControl => 31,
        Cap::TdxControl => 33,
        Cap::Vcpu { .. } => 21,
        Cap::Ept { level, .. } => if level == 0 { 29 } else if level == 39 { 27 } else if level == 30 { 25 } else { 23 },
        // FL4 AArch64 `ArmHighVSpace` (no seL4 counterpart).
        #[cfg(feature = "aarch64")]
        Cap::HighVSpace { .. } => 35,
    }
}

/// Copy a NUL-terminated name of at most 63 bytes into the TCB.
fn name_thread<S: Store>(s: &mut S, t: Tcb, src: u64) {
    let mut w: u64 = 0;
    let mut done = false;
    while w < 8 {
        let mut v = if done { 0 } else { s.read(src.wrapping_add(w * 8)) };
        if !done {
            let n = nonzero_bytes(v);
            if n < 8 {
                // The name ends in this word: keep the bytes before the NUL.
                done = true;
                v &= if n == 0 { 0 } else { (1u64 << ((n * 8) & 63)).wrapping_sub(1) };
            }
        }
        if w == 7 {
            v &= 0x00ff_ffff_ffff_ffff;
        }
        s.write(t.name_addr().wrapping_add(w * 8), v);
        w += 1;
    }
}

/// How many bytes of `v`, from the lowest, come before the first zero
/// byte (8 if none is zero).
fn nonzero_bytes(v: u64) -> u64 {
    let mut k: u64 = 0;
    while k < 8 && (v >> (k * 8)) & 0xff != 0 {
        k += 1;
    }
    k
}

/// An interrupt arrived while user code ran (seL4 `handleInterruptEntry`).
pub fn handle_interrupt_entry<S: Store, A: Arch>(s: &mut S, a: &mut A, irq: u64) {
    sched::update_timestamp(s, a);
    sched::check_budget(s, a);
    interrupt::handle_interrupt(s, a, irq);
    finish(s, a);
}

/// A user-level exception other than page faults and debug traps
/// (seL4 `handleUserLevelFault`).
pub fn handle_user_exception<S: Store, A: Arch>(s: &mut S, a: &mut A, number: u64, code: u64) {
    if budget_ok(s, a) {
        let t = sched::cur_thread(s);
        faults::handle_fault(s, a, t, Fault::UserException { number, code });
    }
    finish(s, a);
}

/// A user page fault (seL4 `handleVMFaultEvent`).
pub fn handle_vm_fault<S: Store, A: Arch>(s: &mut S, a: &mut A, addr: u64, code: u64) {
    if budget_ok(s, a) {
        let t = sched::cur_thread(s);
        let instruction = instruction_fault!(code);
        faults::handle_fault(s, a, t, vspace::vm_fault(addr, code, instruction));
    }
    finish(s, a);
}

/// #DB and #BP with the hardware debug API. The time the thread ran is
/// charged even when no fault is delivered (a pending multi-step).
pub fn handle_debug_exception<S: Store, A: Arch>(s: &mut S, a: &mut A, vector: u64, dr6: u64) {
    sched::update_timestamp(s, a);
    let t = sched::cur_thread(s);
    if let Some(f) = debug::debug_exception(s, t, vector, dr6) {
        faults::handle_fault(s, a, t, f);
    }
    sched::check_budget(s, a);
    finish(s, a);
}

/// A VM exit has saved its results before remote calls could stall its
/// thread. Charge guest time, handle host IRQs, and complete pending exits
/// before delivering bound notifications. A stall has already settled the
/// guest's time and detached its SC; only the accepted host IRQ remains.
pub fn handle_vcpu_exit<S: Store, A: Arch>(s: &mut S, a: &mut A, irq: u64, stalled: bool) {
    if !stalled {
        sched::update_timestamp(s, a);
        let ct = sched::cur_thread(s);
        crate::vcpu::check(s, a, ct);
        sched::check_budget(s, a);
    }
    if irq != NO_IRQ { interrupt::handle_interrupt(s, a, irq); }
    finish(s, a);
}
