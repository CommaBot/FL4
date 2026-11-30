//! AArch64: a thread in an `ARMVCPURun` (`RUN_VCPU != 0`) is never also
//! bound to a VCPU (`VCPU != 0`). `ARMVCPUSetTCB` ends the target's run
//! before binding it, and `ARMVCPURun` refuses a bound caller, so its
//! registers stay its own and the kernel's entry treats it as a host VMM
//! thread only.
#![cfg(feature = "aarch64")]

use fl4_abi::consts::{vcpu_run_stop, vcpu_state_mask as sm};
use fl4_abi::label;
use fl4_abi::syscall as sc;
use fl4_core::capability::{Cap, FrameSize, VM_READ_WRITE};
use fl4_core::error::{Exc, SysError};
use fl4_core::layout::{ks, node, reg, tcb as tl};
use fl4_core::machine::{Arch, Store};
use fl4_core::msginfo::MessageInfo;
use fl4_core::obj::{ks_set, node_set, Sc, Slot, Tcb};
use fl4_core::{msg, sched, sporadic, syscall, vcpu};
use std::collections::HashMap;

#[derive(Clone, Default)]
struct Memory {
    m: HashMap<u64, u64>,
    cpu: u64,
}
impl Store for Memory {
    fn fetch_and(&mut self, a: u64, m: u64) -> u64 {
        let old = self.read(a);
        self.write(a, old & m);
        old
    }
    fn read(&self, a: u64) -> u64 {
        *self.m.get(&a).unwrap_or(&0)
    }
    fn write(&mut self, a: u64, v: u64) {
        self.m.insert(a, v);
    }
    fn zero(&mut self, a: u64, len: u64) {
        for i in (0..len).step_by(8) {
            self.write(a + i, 0);
        }
    }
    fn clear_free(&mut self, a: u64, len: u64) {
        self.zero(a, len)
    }
    fn ks_base(&self) -> u64 {
        KS_BASE
    }
    fn cur_cpu(&self) -> u64 {
        self.cpu
    }
}

/// Records the VCPU state flushes (`vcpu_flush_state`), the one `Arch`
/// effect these tests look at.
#[derive(Clone, Default)]
struct Machine {
    flushed: Vec<(u64, u64)>,
}
impl Arch for Machine {
    fn now(&mut self) -> u64 {
        NOW
    }
    fn set_deadline(&mut self, _: u64) {}
    fn us_to_ticks(&self, x: u64) -> u64 {
        x
    }
    fn ticks_to_us(&self, x: u64) -> u64 {
        x
    }
    fn max_us(&self) -> u64 {
        u64::MAX
    }
    fn kernel_wcet_ticks(&self) -> u64 {
        1
    }
    fn irq_pending(&mut self) -> bool {
        false
    }
    fn take_pending_irq(&mut self) -> u64 {
        u64::MAX
    }
    fn mask_irq(&mut self, _: u64, _: bool) {}
    fn ack_irq(&mut self, _: u64) {}
    fn set_vspace(&mut self, _: u64, _: u64) {}
    fn vcpu_flush_state(&mut self, vc: u64, mask: u64) {
        self.flushed.push((vc, mask));
    }
    fn invalidate_page(&mut self, _: u64, _: u64) {}
    fn invalidate_asid(&mut self, _: u64) {}
    fn invalidate_page_structures(&mut self, _: u64) {}
    fn ioapic_map(&mut self, _: u64, _: u64, _: u64, _: u64, _: u64) -> bool {
        false
    }
    fn ioapic_map_remapped(&mut self, _: u64, _: u64, _: u64, _: u64, _: u64, _: u64) -> bool {
        false
    }
    fn num_ioapics(&self) -> u64 {
        0
    }
    fn ioapic_pins(&self, _: u64) -> u64 {
        0
    }
    fn port_in(&mut self, _: u64, _: u64) -> u64 {
        0
    }
    fn port_out(&mut self, _: u64, _: u64, _: u64) {}
    fn fpu_flush(&mut self, _: u64) {}
    fn fpu_sanitise(&mut self, _: u64) {}
    fn fpu_reload(&mut self, _: u64) {}
    fn fpu_release(&mut self, _: u64) {}
    fn remote_stall(&mut self, _: u64) {}
    fn send_reschedule(&mut self, _: u128) {}
    fn cache_op(&mut self, _: u64, _: u64, _: u64, _: u64, _: u64, _: u64) {}
    fn hw_access_flag(&self) -> bool {
        true
    }
    fn max_spi(&self) -> u64 {
        0
    }
    fn configure_irq(&mut self, _: u64, _: bool, _: u64) {}
    fn putc(&mut self, _: u64) {}
    fn get_char(&mut self) -> u64 {
        0
    }
    fn halt(&mut self) {}
}

const KS_BASE: u64 = 0x1000_0000;
const CPU: u64 = 1;
const IDLE: Tcb = Tcb(0x40_0000);
const IDLE_SC: Sc = Sc(0x41_0000);
/// The VMM thread (`T_vmm`).
const VMM: Tcb = Tcb(0x20_0000);
const VMM_SC: Sc = Sc(0x21_0000);
/// Another native thread, which makes the `ARMVCPUSetTCB` invocation.
const W: Tcb = Tcb(0x22_0000);
const W_SC: Sc = Sc(0x23_0000);
/// The guest thread `g1`, bound to `V1`.
const G1: Tcb = Tcb(0x24_0000);
const V1: u64 = 0x80_0000;
/// An unbound VCPU.
const V2: u64 = 0x81_0000;
const IPC: u64 = 0x60_0000;
const ROOT_CNODE: u64 = 0xa0_0000;
const V1_CPTR: u64 = 3;
const VMM_CPTR: u64 = 4;
const STATE_OFF: u64 = 1024;
const NOW: u64 = 1_000_000;
const BUDGET: u64 = 5_000;
const GUEST_X0: u64 = 0x1234_5678;

fn sc_setup(s: &mut Memory, t: Tcb, sc: Sc) {
    t.set_sc(s, sc.0);
    sc.set_tcb(s, t.0);
    sc.set_cpu(s, CPU);
    sporadic::refill_new(s, sc, 4, BUDGET, 10 * BUDGET);
}

/// Core `CPU` running `VMM` (native, budget left) with a RAM IPC buffer
/// frame; `V1` bound to the inactive guest `G1`; `V2` unbound; slot
/// `V1_CPTR` of the CSpace a cap to `V1`, slot `VMM_CPTR` one to `VMM`.
fn fixture() -> (Memory, Machine) {
    let mut s = Memory { m: HashMap::new(), cpu: CPU };
    let a = Machine::default();
    node_set(&mut s, CPU, node::CUR_TIME, NOW - 100);
    ks_set(&mut s, ks::DOMAIN_TIME, 1);
    IDLE.set_sc(&mut s, IDLE_SC.0);
    IDLE_SC.set_tcb(&mut s, IDLE.0);
    IDLE_SC.set_cpu(&mut s, CPU);
    sporadic::refill_new(&mut s, IDLE_SC, 4, 1 << 40, 0);
    node_set(&mut s, CPU, node::IDLE_THREAD, IDLE.0);
    node_set(&mut s, CPU, node::IDLE_SC, IDLE_SC.0);
    IDLE.set_affinity(&mut s, CPU);
    for (t, sc) in [(VMM, VMM_SC), (W, W_SC)] {
        t.set_affinity(&mut s, CPU);
        t.set_prio(&mut s, 100);
        sc_setup(&mut s, t, sc);
        t.slot(tl::SLOT_CTABLE).set_cap(&mut s, Cap::CNode { ptr: ROOT_CNODE, radix: 4, guard_size: 60, guard: 0 });
    }
    VMM.set_state(&mut s, sched::TS_RUNNING);
    W.set_state(&mut s, sched::TS_RUNNING);
    node_set(&mut s, CPU, node::CUR_THREAD, VMM.0);
    node_set(&mut s, CPU, node::CUR_SC, VMM_SC.0);
    node_set(&mut s, CPU, node::ARMED, NOW + BUDGET);
    G1.set_affinity(&mut s, CPU);
    G1.set_reg(&mut s, 0, GUEST_X0);
    vcpu::init(&mut s, &a, V1);
    vcpu::init(&mut s, &a, V2);
    s.write(V1 + vcpu::TCB, G1.0);
    s.write(G1.0 + tl::VCPU, V1);
    s.write(V1 + vcpu::OWNER_CPU, CPU + 1);
    VMM.slot(tl::SLOT_BUFFER).set_cap(
        &mut s,
        Cap::Frame { ptr: IPC, size: FrameSize::Small, rights: VM_READ_WRITE, is_device: false, mapped: true, is_ept: false, asid: 1, vaddr: 0x1000 },
    );
    Slot::index(ROOT_CNODE, V1_CPTR).set_cap(&mut s, Cap::Vcpu { ptr: V1 });
    Slot::index(ROOT_CNODE, VMM_CPTR).set_cap(&mut s, Cap::Thread { ptr: VMM.0 });
    VMM.set_reg(&mut s, reg::NEXT_IP, 0x4004);
    (s, a)
}

/// `ARMVCPURun(V1)`'s message registers on `VMM`, out mask the GPRs.
fn run_regs(s: &mut Memory) {
    VMM.set_reg(s, reg::MSG_INFO, MessageInfo::new(label::ARMVCPURun, 0, 0, 3).to_word());
    VMM.set_reg(s, reg::CAP, V1_CPTR);
    VMM.set_reg(s, msg::msg_register(0), STATE_OFF);
    VMM.set_reg(s, msg::msg_register(1), 0);
    VMM.set_reg(s, msg::msg_register(2), sm::GPRS);
}

/// `VMM` in an `ARMVCPURun` of `V1`, through `handle_syscall`.
fn running(s: &mut Memory, a: &mut Machine) {
    run_regs(s);
    syscall::handle_syscall(s, a, sc::SysCall);
    assert_eq!(VMM.state(s), sched::TS_RUNNING_VM);
    assert_eq!(s.read(VMM.0 + tl::RUN_VCPU), V1);
    assert_eq!(s.read(V1 + vcpu::RUN_CALLER), VMM.0);
    assert_eq!(vcpu::bound(s, VMM), 0);
    a.flushed.clear();
}

/// `ARMVCPUSetTCB(V2, VMM)`, invoked by the current thread.
fn set_tcb_v2_to_vmm(s: &mut Memory, a: &mut Machine) {
    let ex = [Slot::index(ROOT_CNODE, VMM_CPTR), Slot(0), Slot(0)];
    let r = vcpu::decode(s, a, label::ARMVCPUSetTCB, 0, V2, true, 0, &ex);
    assert!(r == Ok(()), "ARMVCPUSetTCB failed");
}

fn assert_bound_to_v2_and_unrun(s: &Memory) {
    assert_eq!(s.read(VMM.0 + tl::RUN_VCPU), 0, "VMM still in an ARMVCPURun of V1");
    assert_eq!(s.read(V1 + vcpu::RUN_CALLER), 0, "V1 still names VMM as its run caller");
    assert_eq!(vcpu::bound(s, VMM), V2);
    assert_eq!(s.read(V2 + vcpu::TCB), VMM.0);
}

#[test]
fn decode_set_tcb_completes_active_vcpu_run_before_binding() {
    let (mut s, mut a) = fixture();
    running(&mut s, &mut a);
    // `W` runs now; `VMM` is off this core in its guest (`TS_RUNNING_VM`).
    node_set(&mut s, CPU, node::CUR_THREAD, W.0);
    node_set(&mut s, CPU, node::CUR_SC, W_SC.0);
    set_tcb_v2_to_vmm(&mut s, &mut a);
    assert_bound_to_v2_and_unrun(&s);
    // The run completed as an interrupt: `(INTERRUPT, 0, 0, 0)` in MR0..MR3.
    assert_eq!(VMM.state(&s), sched::TS_RUNNING);
    assert_eq!(VMM.reg(&s, msg::msg_register(0)), vcpu_run_stop::INTERRUPT);
    assert_eq!(VMM.reg(&s, msg::msg_register(1)), 0);
    assert_eq!(VMM.reg(&s, msg::msg_register(2)), 0);
    assert_eq!(VMM.reg(&s, msg::msg_register(3)), 0);
    assert_eq!(MessageInfo::from_word(VMM.reg(&s, reg::MSG_INFO)).length, 4);
    // `V1` was flushed with the out mask, and its guest's GPRs written to
    // `VMM`'s state frame.
    assert_eq!(a.flushed, vec![(V1, sm::GPRS)]);
    assert_eq!(s.read(IPC + STATE_OFF + 64 * 8), GUEST_X0);
    // `V1` itself stays bound to its guest.
    assert_eq!(s.read(V1 + vcpu::TCB), G1.0);
    assert_eq!(vcpu::bound(&s, G1), V1);
}

/// A stale run association on a thread no longer in `TS_RUNNING_VM` is
/// cancelled (both sides cleared), with no completion delivered.
#[test]
fn decode_set_tcb_cancels_stale_vcpu_run_before_binding() {
    let (mut s, mut a) = fixture();
    running(&mut s, &mut a);
    VMM.set_state(&mut s, sched::TS_INACTIVE);
    node_set(&mut s, CPU, node::CUR_THREAD, W.0);
    node_set(&mut s, CPU, node::CUR_SC, W_SC.0);
    let mr0 = VMM.reg(&s, msg::msg_register(0));
    set_tcb_v2_to_vmm(&mut s, &mut a);
    assert_bound_to_v2_and_unrun(&s);
    assert_eq!(VMM.state(&s), sched::TS_INACTIVE);
    assert_eq!(VMM.reg(&s, msg::msg_register(0)), mr0, "a cancelled run delivers no result");
    assert!(a.flushed.is_empty(), "a cancelled run flushes nothing: {:?}", a.flushed);
}

/// The invoker binding a VCPU to itself with a stale run association:
/// `decode_set_tcb` set it `TS_RESTART`, so the run is cancelled.
#[test]
fn decode_set_tcb_on_the_invoker_cancels_its_stale_vcpu_run() {
    let (mut s, mut a) = fixture();
    running(&mut s, &mut a);
    VMM.set_state(&mut s, sched::TS_RUNNING);
    set_tcb_v2_to_vmm(&mut s, &mut a);
    assert_bound_to_v2_and_unrun(&s);
    assert_eq!(VMM.state(&s), sched::TS_RESTART);
    assert!(a.flushed.is_empty(), "a cancelled run flushes nothing: {:?}", a.flushed);
}

#[test]
fn decode_run_refuses_bound_caller() {
    let (mut s, mut a) = fixture();
    s.write(V2 + vcpu::TCB, VMM.0);
    s.write(VMM.0 + tl::VCPU, V2);
    run_regs(&mut s);
    let r = vcpu::decode(&mut s, &mut a, label::ARMVCPURun, 3, V1, true, 0, &[Slot(0); 3]);
    assert!(r == Err(Exc::Sys(SysError::IllegalOperation)), "ARMVCPURun from a bound caller was not refused");
    assert_eq!(s.read(VMM.0 + tl::RUN_VCPU), 0);
    assert_eq!(s.read(V1 + vcpu::RUN_CALLER), 0);
    assert_eq!(vcpu::bound(&s, VMM), V2);
    assert_ne!(VMM.state(&s), sched::TS_RUNNING_VM);
}
