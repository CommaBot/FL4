//! Cross-core requests: remote calls (stall, TLB invalidation, FPU state,
//! VMCLEAR) and reschedule IPIs. A remote call is made with the serial
//! gate held, or, for a TLB invalidation or a VMCLEAR, by a local path
//! beside it (fl4-sync's frame invocations; a VCPU state invocation's
//! `vm::sync`). Each core makes its calls through its own mailbox
//! (`CALLS`) and posts them in each target's inbox (`INBOX`), so calls of
//! several cores (128 of them shooting down TLBs) proceed at once rather
//! than one after another through a single mailbox. Targets service every
//! call in their inbox in their interrupt handler or while spinning (on
//! the gate, or waiting for their own call's acknowledgements; fl4-kernel),
//! and a caller waits for every acknowledgement.
//!
//! The gate holder makes calls only in its body, after the local paths
//! drained, and none starts until it leaves: so the gate holder's calls
//! (a stall among them) never run alongside a local path's, and only local
//! paths, which make only TLB invalidations and VMCLEARs, have calls in
//! flight together. A caller waiting for its acknowledgements services its
//! own inbox, so two local paths that call each other both finish; a
//! stall, which only the gate holder makes, cannot reach a core waiting
//! there. Code outside both (`vm::run`, after the gate is released) makes
//! no remote call, and no call's service makes one. Every core a caller
//! waits for is in user code, idle, or in the kernel heading for a loop
//! that services calls (local paths wait only here), so the wait ends.
#[allow(dead_code)]
#[path = "../../atomic_cores.rs"]
mod atomic_cores;
use atomic_cores::Cores;

use crate::{apic, percpu};
use core::sync::atomic::{AtomicU64, Ordering};
use fl4_core::layout::irq;
use fl4_core::machine::{core_bit, CoreMask};

pub const REMOTE_CALL_VECTOR: u32 = (irq::REMOTE_CALL_IPI + irq::INT_OFFSET) as u32;
pub const RESCHEDULE_VECTOR: u32 = (irq::RESCHEDULE_IPI + irq::INT_OFFSET) as u32;

pub const CALL_STALL: u64 = 1;
pub const CALL_INVLPG: u64 = 2;
pub const CALL_FLUSH_TLB: u64 = 3;
pub const CALL_FPU_DROP: u64 = 5;
pub const CALL_EPT: u64 = 6;
pub const CALL_FPU_RELEASE: u64 = 7;
pub const CALL_CVM_INVLPG: u64 = 8;
/// VMCLEAR a VCPU's VMCS here: it is to be loaded on another core or
/// deleted (`vm::load`, `vm::release`).
pub const CALL_VMCLEAR: u64 = 9;

/// Kernel entries by how they ran, on all cores (DESIGN.md §7).
pub static SERIAL_ENTRIES: AtomicU64 = AtomicU64::new(0);

const _: () = assert!(percpu::MAX_CPUS <= CoreMask::BITS as usize);

/// Cores that have finished starting.
static ONLINE: Cores = Cores::new(1);
static NUM_ONLINE: AtomicU64 = AtomicU64::new(1);

/// One core's mailbox: the call it is making. Each on its own pair of
/// cache lines: targets read it and acknowledge in `pending`.
#[repr(C, align(128))]
struct Call {
    kind: AtomicU64,
    arg0: AtomicU64,
    arg1: AtomicU64,
    _padding: [u8; 40],
    /// Cores that still have to service the call, on their own cache line.
    pending: Cores,
}

const _: () = assert!(core::mem::offset_of!(Call, pending) == 64 && core::mem::size_of::<Call>() == 128);

/// One core's inbox: the cores whose calls it has yet to service.
#[repr(C, align(128))]
struct Inbox {
    words: [AtomicU64; 2],
    #[cfg(test)]
    round_rmws: [AtomicU64; 2],
}

impl Inbox {
    const fn new() -> Self {
        Self {
            words: [const { AtomicU64::new(0) }; 2],
            #[cfg(test)]
            round_rmws: [const { AtomicU64::new(0) }; 2],
        }
    }

    fn post(&self, src: usize) {
        self.words[src / 64].fetch_or(1 << (src % 64), Ordering::Release);
    }

    fn snapshot(&self, word: usize) -> u64 {
        let pending = &self.words[word];
        // Empty polls stay read-only. A later post raises its own IPI.
        if pending.load(Ordering::Relaxed) == 0 {
            return 0;
        }
        #[cfg(test)]
        self.round_rmws[word].fetch_add(1, Ordering::Relaxed);
        pending.swap(0, Ordering::AcqRel)
    }

    fn restore(&self, word: usize, mask: u64) {
        #[cfg(test)]
        self.round_rmws[word].fetch_add(1, Ordering::Relaxed);
        self.words[word].fetch_or(mask, Ordering::AcqRel);
    }
}

/// The remote-call protocol of `n` cores, free of hardware access (its
/// host tests run it on threads): each core's mailbox and inbox.
pub(crate) struct Mailboxes<const N: usize> {
    calls: [Call; N],
    inbox: [Inbox; N],
}

impl<const N: usize> Mailboxes<N> {
    pub(crate) const fn new() -> Self {
        Mailboxes {
            calls: [const {
                Call { kind: AtomicU64::new(0), arg0: AtomicU64::new(0), arg1: AtomicU64::new(0), _padding: [0; 40], pending: Cores::new(0) }
            }; N],
            inbox: [const { Inbox::new() }; N],
        }
    }

    /// Post core `me`'s call to `targets` (not `me`), telling each with
    /// `notify` (an IPI) once its inbox names `me`.
    pub(crate) fn post(&self, me: usize, kind: u64, arg0: u64, arg1: u64, targets: CoreMask, mut notify: impl FnMut(usize)) {
        let call = &self.calls[me];
        // No call's service makes one (module comment): the mailbox is free.
        debug_assert!(call.pending.load(Ordering::Relaxed) == 0, "nested remote call");
        call.kind.store(kind, Ordering::Relaxed);
        call.arg0.store(arg0, Ordering::Relaxed);
        call.arg1.store(arg1, Ordering::Relaxed);
        // Before any inbox names `me`: a target reads the call once its
        // inbox does.
        call.pending.store(targets, Ordering::Release);
        let mut t = targets;
        while t != 0 {
            let c = t.trailing_zeros() as usize;
            t &= t - 1;
            self.inbox[c].post(me);
            notify(c);
        }
    }

    /// Every target of `me`'s call has serviced it.
    pub(crate) fn done(&self, me: usize) -> bool {
        self.calls[me].pending.load(Ordering::Acquire) == 0
    }

    #[cfg(test)]
    fn inbox(&self, me: usize) -> CoreMask {
        let [lo, hi] = &self.inbox[me].words;
        (hi.load(Ordering::Acquire) as u128) << 64 | lo.load(Ordering::Acquire) as u128
    }

    /// Service one snapshot of each inbox word, lowest caller first. A
    /// caller cannot overwrite its arguments until every target acknowledges.
    /// If a stall must use the full entry, restore it and return true.
    /// Posts after a word's snapshot remain queued and have their own IPI.
    pub(crate) fn round(&self, me: usize, skip_stalls: bool, mut run: impl FnMut(u64, u64, u64)) -> bool {
        let inbox = &self.inbox[me];
        let snapshots = [inbox.snapshot(0), inbox.snapshot(1)];
        let mut deferred = false;
        for (word, mut left) in snapshots.into_iter().enumerate() {
            let mut stalls = 0;
            while left != 0 {
                let bit = left.trailing_zeros() as usize;
                left &= left - 1;
                let call = &self.calls[word * 64 + bit];
                let kind = call.kind.load(Ordering::Relaxed);
                if skip_stalls && kind == CALL_STALL {
                    stalls |= 1 << bit;
                    continue;
                }
                run(kind, call.arg0.load(Ordering::Relaxed), call.arg1.load(Ordering::Relaxed));
                call.pending.set(me, false, Ordering::AcqRel);
            }
            if stalls != 0 {
                inbox.restore(word, stalls);
                deferred = true;
            }
        }
        deferred
    }
}

static MAILBOXES: Mailboxes<{ percpu::MAX_CPUS }> = Mailboxes::new();

pub fn set_online(c: usize) {
    ONLINE.set(c, true, Ordering::AcqRel);
    NUM_ONLINE.fetch_add(1, Ordering::AcqRel);
}

pub fn online_mask() -> CoreMask {
    ONLINE.load(Ordering::Acquire)
}

pub fn num_online() -> u64 {
    NUM_ONLINE.load(Ordering::Acquire)
}

/// More than one core runs the kernel: the serial gate and IPIs are needed.
pub fn multi() -> bool {
    num_online() > 1
}

/// Run `f` on each core in `mask`, lowest first.
fn each(mut mask: CoreMask, mut f: impl FnMut(usize)) {
    while mask != 0 {
        f(mask.trailing_zeros() as usize);
        mask &= mask - 1;
    }
}

fn ipi(c: usize, vector: u32) {
    // Fixed delivery, physical destination, assert.
    apic::send_ipi(percpu::apic_id(c), vector | (1 << 14));
}

/// Make the cores in `mask` (other than this one) run a remote call, and
/// wait until all have. The caller holds the serial gate, or is a local
/// path making a TLB invalidation or a VMCLEAR (module comment).
pub fn remote_call(kind: u64, arg0: u64, arg1: u64, mask: CoreMask) {
    let me = percpu::cpu_index();
    let targets = mask & !core_bit(me as u64) & online_mask();
    if targets == 0 {
        return;
    }
    MAILBOXES.post(me, kind, arg0, arg1, targets, |c| ipi(c, REMOTE_CALL_VECTOR));
    while !MAILBOXES.done(me) {
        // Another local path's invalidation, which may be waiting for
        // this core. No stall can come here (module comment).
        let _ = service(|| debug_assert!(false, "stall while waiting for a remote call"));
        core::hint::spin_loop();
    }
}

/// Run a call of `kind` here. Returns whether it was a stall (run by
/// `stall`, if still given).
fn run_call(kind: u64, a0: u64, a1: u64, stall: &mut Option<impl FnOnce()>) -> bool {
    match kind {
        CALL_STALL => {
            if let Some(f) = stall.take() {
                f()
            }
        }
        CALL_INVLPG => crate::tlb::remote_invalidate_page(a0, a1),
        CALL_FLUSH_TLB => crate::tlb::remote_invalidate_asid(a0),
        CALL_EPT => crate::vm::invalidate_local(a0),
        CALL_FPU_DROP => crate::fpu::forget_local(a0),
        CALL_FPU_RELEASE => crate::fpu::release_local(a0),
        CALL_CVM_INVLPG => crate::cvm::invalidate_aliases(a0, a1),
        CALL_VMCLEAR => crate::vm::vmclear_local(a0),
        _ => {}
    }
    kind == CALL_STALL
}

/// Service the remote calls addressed to this core (one round: those its
/// inbox holds on entry, `Mailboxes::round`). A stall runs `stall`
/// (kernel logic, on behalf of the gate holder) before it is acknowledged;
/// only the gate holder makes one, so there is at most one. Returns
/// whether a stall was serviced.
pub fn service(stall: impl FnOnce()) -> bool {
    let me = percpu::cpu_index();
    let mut stall = Some(stall);
    let mut stalled = false;
    MAILBOXES.round(me, false, |kind, a0, a1| stalled |= run_call(kind, a0, a1, &mut stall));
    stalled
}

/// `service` for the remote calls that are no stall, from user mode before
/// the thread's registers are saved (one round): false, with a stall left
/// pending (it needs the kernel entry), if one is addressed here. A call
/// posted after the round's snapshot raises its own IPI, taken once this
/// one returns. A call addressed to
/// this core cannot change while it is pending: its caller waits for it.
pub fn service_unless_stall() -> bool {
    let me = percpu::cpu_index();
    let mut none = Some(|| debug_assert!(false, "stall in service_unless_stall"));
    !MAILBOXES.round(me, true, |kind, a0, a1| {
        run_call(kind, a0, a1, &mut none);
    })
}

/// Send reschedule IPIs to the cores in `mask` other than this one.
pub fn reschedule(mask: CoreMask) {
    let me = core_bit(percpu::cpu_index() as u64);
    let targets = mask & !me & online_mask();
    each(targets, |c| ipi(c, RESCHEDULE_VECTOR));
}


/// Whether an idle core polls before it halts (fl4-kernel's fl4_idle):
/// with other cores to wake it, under a hypervisor (CPUID.1:ECX[31]),
/// where a halt and the wakeup from it are exits, and not in a CVM, where
/// the poll's RDTSC may itself exit. On bare metal HLT is cheap and the
/// spin would only burn power and an SMT sibling's share. Decided once.
pub fn idle_polls() -> bool {
    static POLLS: core::sync::atomic::AtomicU8 = core::sync::atomic::AtomicU8::new(0);
    // Cores come online after boot: only the platform is decided once.
    multi()
        && match POLLS.load(Ordering::Relaxed) {
            1 => false,
            2 => true,
            _ => {
                let on = crate::cpu::cpuid(1, 0).ecx & (1 << 31) != 0 && !crate::cvm::active();
                POLLS.store(if on { 2 } else { 1 }, Ordering::Relaxed);
                on
            }
        }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use std::sync::atomic::AtomicUsize;
    use std::vec::Vec;

    /// Cores on both sides of the word boundaries of a `Cores` set.
    const CORES: [usize; 8] = [0, 1, 62, 63, 64, 65, 126, 127];

    /// Calls of several cores at once, each to a changing set of the
    /// others, every caller servicing its inbox while it waits (as
    /// `remote_call` does), and every core servicing until all are done:
    /// each call is run exactly once by each of its targets, with the
    /// arguments it was posted with, and no caller waits forever.
    #[test]
    fn concurrent_calls_reach_every_target_once() {
        const ROUNDS: u64 = 3000;
        let mb: &'static Mailboxes<128> = std::boxed::Box::leak(std::boxed::Box::new(Mailboxes::new()));
        // Per target: calls run and the sum of their arguments; per
        // caller's view: the same, expected.
        let got: &'static [(AtomicU64, AtomicU64); 128] = std::boxed::Box::leak(std::boxed::Box::new([const { (AtomicU64::new(0), AtomicU64::new(0)) }; 128]));
        let want: &'static [(AtomicU64, AtomicU64); 128] = std::boxed::Box::leak(std::boxed::Box::new([const { (AtomicU64::new(0), AtomicU64::new(0)) }; 128]));
        let finished: &'static AtomicUsize = std::boxed::Box::leak(std::boxed::Box::new(AtomicUsize::new(0)));
        let service = move |me: usize| {
            mb.round(me, false, |kind, a0, a1| {
                assert_eq!(kind, CALL_INVLPG);
                assert_eq!(a1, a0 ^ (a0 >> 32), "arguments as posted");
                got[me].0.fetch_add(1, Ordering::Relaxed);
                got[me].1.fetch_add(a0, Ordering::Relaxed);
            });
        };
        let threads: Vec<_> = CORES
            .iter()
            .enumerate()
            .map(|(k, &me)| {
                std::thread::spawn(move || {
                    let mut x = 0x9e37_79b9_7f4a_7c15u64 ^ me as u64;
                    for round in 0..ROUNDS {
                        x ^= x << 13;
                        x ^= x >> 7;
                        x ^= x << 17;
                        let mut targets: CoreMask = 0;
                        for (j, &c) in CORES.iter().enumerate() {
                            if j != k && (x >> j) & 1 != 0 {
                                targets |= fl4_core::machine::core_bit(c as u64);
                            }
                        }
                        if targets == 0 {
                            continue;
                        }
                        let a0 = (me as u64) << 32 | round;
                        let mut t = targets;
                        while t != 0 {
                            let c = t.trailing_zeros() as usize;
                            t &= t - 1;
                            want[c].0.fetch_add(1, Ordering::Relaxed);
                            want[c].1.fetch_add(a0, Ordering::Relaxed);
                        }
                        mb.post(me, CALL_INVLPG, a0, a0 ^ me as u64, targets, |_| {});
                        while !mb.done(me) {
                            service(me);
                            core::hint::spin_loop();
                        }
                    }
                    finished.fetch_add(1, Ordering::AcqRel);
                    // Idle, still taking calls, until every core is done.
                    while finished.load(Ordering::Acquire) < CORES.len() {
                        service(me);
                        core::hint::spin_loop();
                    }
                    service(me);
                })
            })
            .collect();
        for t in threads {
            t.join().unwrap();
        }
        for &c in &CORES {
            assert!(want[c].0.load(Ordering::Relaxed) > 0);
            assert_eq!(got[c].0.load(Ordering::Relaxed), want[c].0.load(Ordering::Relaxed), "calls run on core {c}");
            assert_eq!(got[c].1.load(Ordering::Relaxed), want[c].1.load(Ordering::Relaxed), "arguments on core {c}");
            assert!(mb.inbox(c) == 0 && mb.done(c));
        }
    }

    /// `service_unless_stall`'s view: the calls other than a stall are
    /// taken, the stall stays pending for the kernel entry, and is then
    /// taken by `service`'s.
    #[test]
    fn a_stall_stays_pending_for_the_kernel_entry() {
        let mb: Mailboxes<128> = Mailboxes::new();
        mb.post(127, CALL_STALL, 0, 0, fl4_core::machine::core_bit(64), |_| {});
        mb.post(3, CALL_FLUSH_TLB, 7, 0, fl4_core::machine::core_bit(64) | 1, |_| {});
        let mut ran = Vec::new();
        assert!(mb.round(64, true, |k, a0, a1| ran.push((k, a0, a1))));
        assert_eq!(ran, [(CALL_FLUSH_TLB, 7, 0)]);
        assert_eq!(mb.inbox(64), core_bit(127));
        assert!(!mb.done(127));
        assert_eq!(mb.inbox[64].round_rmws.each_ref().map(|n| n.load(Ordering::Relaxed)), [1, 2]);
        assert!(!mb.done(3), "core 0 has not serviced it");
        mb.round(0, true, |_, _, _| {});
        assert!(mb.done(3));
        ran.clear();
        mb.round(64, false, |k, a0, a1| ran.push((k, a0, a1)));
        assert_eq!(ran, [(CALL_STALL, 0, 0)]);
        assert!(mb.inbox(64) == 0 && mb.done(127));
    }

    /// A stall posted after both snapshots triggers a fresh IPI. Its
    /// shallow entry defers the stall and the full entry handles it once.
    #[test]
    fn stall_posted_after_snapshot_reaches_the_full_entry() {
        let mb: Mailboxes<128> = Mailboxes::new();
        let target = 64usize;
        let caller = 127usize;
        let ready = std::sync::Barrier::new(2);
        let posted = std::sync::Barrier::new(2);
        let ipis = AtomicUsize::new(0);
        mb.post(0, CALL_INVLPG, 1, 0, core_bit(target as u64), |_| {});
        std::thread::scope(|scope| {
            scope.spawn(|| {
                ready.wait();
                mb.post(caller, CALL_STALL, 2, 3, core_bit(target as u64), |cpu| {
                    assert_eq!(cpu, target);
                    ipis.fetch_add(1, Ordering::Relaxed);
                });
                posted.wait();
            });
            assert!(!mb.round(target, true, |kind, _, _| {
                assert_eq!(kind, CALL_INVLPG);
                ready.wait();
                posted.wait();
            }));
        });
        assert_eq!(ipis.load(Ordering::Relaxed), 1);
        assert!(mb.round(target, true, |_, _, _| panic!("stall needs the full entry")));
        assert!(!mb.done(caller));
        let mut ran = Vec::new();
        mb.round(target, false, |kind, a0, a1| ran.push((kind, a0, a1)));
        assert_eq!(ran, [(CALL_STALL, 2, 3)]);
        assert!(mb.done(caller) && mb.inbox(target) == 0);
    }

    /// A round takes only what the inbox held when it began: a call posted
    /// during the round waits for the next, and a high caller's call is
    /// not held back by a low caller that keeps posting.
    #[test]
    fn a_round_takes_its_snapshot_only() {
        let mb: Mailboxes<128> = Mailboxes::new();
        assert!(!mb.round(5, false, |_, _, _| panic!("empty inbox")));
        assert_eq!(mb.inbox[5].round_rmws.each_ref().map(|n| n.load(Ordering::Relaxed)), [0, 0]);

        mb.post(127, CALL_INVLPG, 1, 0, fl4_core::machine::core_bit(5), |_| {});
        let mut seen = Vec::new();
        mb.round(5, false, |k, a0, _| {
            seen.push((k, a0));
            // Core 0 posts while core 5 services: next round.
            if a0 == 1 {
                mb.post(0, CALL_INVLPG, 2, 0, fl4_core::machine::core_bit(5), |_| {});
            }
        });
        assert_eq!(seen, [(CALL_INVLPG, 1)]);
        assert_eq!(mb.inbox[5].round_rmws.each_ref().map(|n| n.load(Ordering::Relaxed)), [0, 1]);
        assert!(mb.done(127) && !mb.done(0));
        assert_eq!(mb.inbox(5), 1);
        mb.round(5, false, |_, _, _| {});
        assert!(mb.done(0) && mb.inbox(5) == 0);
    }
}
