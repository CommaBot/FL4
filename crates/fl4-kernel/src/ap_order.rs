//! The order `smp::start_aps` brings the application processors up in.
//! Free of hardware access, so the backend's host tests run it.

/// The most listings `select` weighs (`acpi::MAX_CPUS`).
pub const MAX_LISTINGS: usize = 1024;

/// The cores to start, as `(cpu index, APIC ID)` with indices from 1: at
/// most `max - 1` (`max` counts the boot core, `bsp`) and `out.len()`.
/// `eligible(i, id)` is asked once for each of the first `MAX_LISTINGS`
/// listings, in MADT order.
///
/// When every eligible listing fits, they are taken in MADT order. When
/// they do not and the SMT shift is known (`smt_shift`: the APIC ID bits
/// below a physical core's), one thread of each physical core comes first
/// (the boot core's counts as taken), in MADT order, and then the other
/// threads, in MADT order: firmware may list every core's first thread
/// before any second one, or interleave them, and the cores a limited
/// kernel runs should be as many physical cores as it can have. With
/// `spec::no_smt` the caller's `eligible` (`spec::allow_ap`) already left
/// out every thread but each core's first.
pub fn select(
    apic_ids: &[u32],
    max: usize,
    bsp: u32,
    smt_shift: Option<u32>,
    mut eligible: impl FnMut(usize, u32) -> bool,
    out: &mut [(usize, u32)],
) -> usize {
    let ids = &apic_ids[..apic_ids.len().min(MAX_LISTINGS)];
    let mut ok = [0u64; MAX_LISTINGS / 64];
    let mut count = 0;
    for (i, &id) in ids.iter().enumerate() {
        if eligible(i, id) {
            ok[i / 64] |= 1 << (i % 64);
            count += 1;
        }
    }
    let is_ok = |ok: &[u64; MAX_LISTINGS / 64], i: usize| ok[i / 64] & (1 << (i % 64)) != 0;
    let room = max.saturating_sub(1).min(out.len());
    let mut n = 0;
    let mut take = |ok: &mut [u64; MAX_LISTINGS / 64], i: usize, n: &mut usize| {
        out[*n] = (*n + 1, ids[i]);
        *n += 1;
        ok[i / 64] &= !(1 << (i % 64));
    };
    if let (true, Some(shift)) = (count > room, smt_shift) {
        let core = |id: u32| id.checked_shr(shift).unwrap_or(0);
        // A core is taken once a thread of it is: the boot core's first.
        let mut cores = [0u32; MAX_LISTINGS + 1];
        cores[0] = core(bsp);
        let mut n_cores = 1;
        for i in 0..ids.len() {
            if n >= room {
                break;
            }
            let c = core(ids[i]);
            if is_ok(&ok, i) && !cores[..n_cores].contains(&c) {
                take(&mut ok, i, &mut n);
                cores[n_cores] = c;
                n_cores += 1;
            }
        }
    }
    // MADT order: every eligible listing, or those the first pass left.
    for i in 0..ids.len() {
        if n >= room {
            break;
        }
        if is_ok(&ok, i) {
            take(&mut ok, i, &mut n);
        }
    }
    n
}

/// Start `aps` one after another. Under SEV-SNP each AP's page-state
/// changes (`prepare`: its GHCB page becoming shared, its VMSA page
/// becoming a VMSA) all happen first, while only the boot core runs.
/// A started AP waits at the boot barrier with interrupts off, so it
/// cannot take the remote invalidation an RMP change needs (sev.rs
/// `steps`), and the kernel windows map every AP's pages with global
/// large pages that it may already hold in its TLB. Without SNP nothing
/// is prepared.
pub fn bring_up(
    aps: &[(usize, u32)],
    snp: bool,
    mut prepare: impl FnMut(usize, u32),
    mut start: impl FnMut(usize, u32),
) {
    if snp {
        for &(c, id) in aps {
            prepare(c, id);
        }
    }
    for &(c, id) in aps {
        start(c, id);
    }
}

/// Whether a TD may start `cores` cores (the boot core included) with
/// `vcpus` vCPUs and a kernel limit of `max`: every vCPU, so that none
/// stays in firmware out of the kernel's hands, and so no more vCPUs than
/// the kernel can run.
pub fn tdx_cores_match(cores: usize, vcpus: usize, max: usize) -> bool {
    vcpus >= 1 && vcpus <= max && cores == vcpus
}

/// How a started core came up (`wait_start`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Started {
    /// The guest is poisoned (a TDX AP was rejected): stop at once.
    Poisoned,
    /// The core refused this reason (`smp::reject_ap`).
    Rejected(u8),
    Online,
    TimedOut,
}

/// Wait for a core to come up: poison first, on every pass and even when
/// the core is online before the first, then a rejection, then the core
/// online, then the deadline.
pub fn wait_start(
    poisoned: impl Fn() -> bool,
    rejected: impl Fn() -> u8,
    online: impl Fn() -> bool,
    expired: impl Fn() -> bool,
) -> Started {
    loop {
        if poisoned() {
            return Started::Poisoned;
        }
        match rejected() {
            0 => {}
            r => return Started::Rejected(r),
        }
        if online() {
            return Started::Online;
        }
        if expired() {
            return Started::TimedOut;
        }
        core::hint::spin_loop();
    }
}

/// The next piece of the memory being accepted for this core to take
/// (`smp::help_accept`): none once the guest is poisoned, when nothing is
/// taken, or once every piece is.
pub fn next_accept_chunk(poisoned: bool, next: &core::sync::atomic::AtomicU64, chunks: u64) -> Option<u64> {
    use core::sync::atomic::Ordering::Relaxed;
    if poisoned || next.load(Relaxed) >= chunks {
        return None;
    }
    let index = next.fetch_add(1, Relaxed);
    (index < chunks).then_some(index)
}
