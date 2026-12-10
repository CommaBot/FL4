//! Audit r12 F2: under SEV-SNP the boot core changes the RMP state of
//! every AP's GHCB (private to shared) and VMSA pages. A started AP waits
//! at the boot barrier with interrupts off, so it cannot take the remote
//! invalidation such a change needs, while the kernel windows map all of
//! `APS` with global large pages it may hold. Every change must therefore
//! happen before the first AP starts.
#![cfg(target_arch = "x86_64")]

#[allow(dead_code)]
#[path = "../../fl4-kernel/src/acpi.rs"]
mod acpi;

#[macro_export]
macro_rules! kprintln {
    ($($args:tt)*) => { eprintln!($($args)*) };
}

#[allow(dead_code)]
#[path = "../../fl4-kernel/src/ap_order.rs"]
mod ap_order;

const SMP: &str = include_str!("../../fl4-kernel/src/smp.rs");
const SNP: &str = include_str!("../../fl4-kernel/src/snp.rs");

#[derive(Debug, PartialEq, Clone, Copy)]
enum Ev {
    Prepare(usize, u32),
    Start(usize, u32),
}

fn record(aps: &[(usize, u32)], snp: bool) -> Vec<Ev> {
    let log = std::cell::RefCell::new(Vec::new());
    ap_order::bring_up(
        aps,
        snp,
        |c, id| log.borrow_mut().push(Ev::Prepare(c, id)),
        |c, id| log.borrow_mut().push(Ev::Start(c, id)),
    );
    log.into_inner()
}

#[test]
fn snp_prepares_every_ap_before_starting_any() {
    let aps = [(1, 2), (2, 4), (3, 6)];
    let log = record(&aps, true);
    assert_eq!(log.len(), 6);
    let first_start = log.iter().position(|e| matches!(e, Ev::Start(..))).unwrap();
    assert!(log[..first_start].iter().all(|e| matches!(e, Ev::Prepare(..))));
    assert_eq!(first_start, aps.len());
    for (i, &(c, id)) in aps.iter().enumerate() {
        assert_eq!(log[i], Ev::Prepare(c, id));
        assert_eq!(log[aps.len() + i], Ev::Start(c, id));
    }
    // Without SNP there is no page state to change.
    assert_eq!(record(&aps, false), aps.iter().map(|&(c, id)| Ev::Start(c, id)).collect::<Vec<_>>());
    assert!(record(&[], true).is_empty());
}

#[test]
fn ap_selection_numbers_eligible_cores_up_to_the_limit() {
    let ids = [0, 2, 3, 2, 4, 6, 8];
    let mut out = [(0, 0); 8];
    // The boot core (0) and an ineligible core (3) are skipped; indices
    // stay dense; `max` counts the boot core.
    let n = ap_order::select(&ids, 4, 0, None, |i, id| id != 0 && id != 3 && !ids[..i].contains(&id), &mut out);
    assert_eq!(&out[..n], &[(1, 2), (2, 4), (3, 6)]);
    let n = ap_order::select(&ids, 64, 0, None, |_, id| id != 0, &mut out[..2]);
    assert_eq!(&out[..n], &[(1, 2), (2, 3)]);
    assert_eq!(ap_order::select(&ids, 1, 0, None, |_, _| true, &mut out), 0);
}

/// What `start_aps` asks of each listing, as on hardware: not the boot
/// core, the first listing of its ID, and with `no_smt` (`spec::allow_ap`)
/// only the first thread of a core other than the boot core's.
fn eligible(ids: &[u32], bsp: u32, shift: Option<u32>, no_smt: bool) -> impl FnMut(usize, u32) -> bool + '_ {
    move |i, id| {
        if id == bsp || ids[..i].contains(&id) {
            return false;
        }
        if !no_smt {
            return true;
        }
        let Some(shift) = shift else { return false };
        id & ((1 << shift) - 1) == 0 && id >> shift != bsp >> shift
    }
}

fn pick(ids: &[u32], max: usize, bsp: u32, shift: Option<u32>, no_smt: bool) -> Vec<u32> {
    let mut out = [(0, 0); 128];
    let n = ap_order::select(ids, max, bsp, shift, eligible(ids, bsp, shift, no_smt), &mut out);
    for (k, &(c, _)) in out[..n].iter().enumerate() {
        assert_eq!(c, k + 1, "indices are dense from 1");
    }
    out[..n].iter().map(|&(_, id)| id).collect()
}

/// A large machine lists more threads than the kernel runs (MADT
/// truncation, then the limit): one thread of each physical core comes
/// first, whether firmware interleaves SMT siblings or lists every core's
/// first thread first, and only then second threads.
#[test]
fn ap_selection_prefers_one_thread_per_physical_core_past_the_limit() {
    // 2 threads per core (shift 1), 200 threads, siblings interleaved.
    let interleaved: Vec<u32> = (0..200).collect();
    let got = pick(&interleaved, 64, 0, Some(1), false);
    assert_eq!(got, (1..64).map(|c| c * 2).collect::<Vec<_>>(), "63 distinct physical cores");
    // The same at the 128-core limit: 127 cores, none the boot core's.
    let wide: Vec<u32> = (0..400).collect();
    let got = pick(&wide, 128, 0, Some(1), false);
    assert_eq!(got, (1..128).map(|c| c * 2).collect::<Vec<_>>());
    // 100 cores for 127 slots: every core's first thread (99), then 28
    // siblings in MADT order, the boot core's first.
    let got = pick(&interleaved, 128, 0, Some(1), false);
    assert_eq!(got.len(), 127);
    assert!(got[..99].iter().all(|id| id & 1 == 0 && id >> 1 != 0));
    assert_eq!(&got[99..], &(0..28).map(|c| c * 2 + 1).collect::<Vec<_>>()[..]);
    // All first threads, then all second ones: the same cores.
    let split: Vec<u32> = (0..100).map(|c| c * 2).chain((0..100).map(|c| c * 2 + 1)).collect();
    assert_eq!(pick(&split, 64, 0, Some(1), false), (1..64).map(|c| c * 2).collect::<Vec<_>>());
    // Fewer cores than the limit: every core's first thread, then the
    // siblings in MADT order (the boot core's sibling among them).
    let small: Vec<u32> = (0..80).collect();
    let got = pick(&small, 64, 0, Some(1), false);
    let mut want: Vec<u32> = (1..40).map(|c| c * 2).collect();
    want.extend([1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47]);
    assert_eq!(got, want);
    // A boot core that is a second thread: its core is taken.
    let got = pick(&interleaved, 64, 5, Some(1), false);
    assert!(!got.contains(&4) && !got.contains(&5) && got.len() == 63);
}

/// Everything fits: MADT order, siblings where firmware lists them.
#[test]
fn ap_selection_keeps_madt_order_when_everything_fits() {
    let ids: Vec<u32> = (0..64).collect();
    assert_eq!(pick(&ids, 64, 0, Some(1), false), (1..64).collect::<Vec<_>>());
    assert_eq!(pick(&ids, 128, 0, Some(1), false), (1..64).collect::<Vec<_>>());
    // Without a known SMT shift, MADT order past the limit too.
    let ids: Vec<u32> = (0..200).collect();
    assert_eq!(pick(&ids, 64, 0, None, false), (1..64).collect::<Vec<_>>());
}

/// Sparse x2APIC IDs (above 255, gaps between packages, 4 threads per core)
/// and duplicate listings.
#[test]
fn ap_selection_handles_sparse_x2apic_ids_and_duplicates() {
    // Two packages at 0x000 and 0x400, 48 cores each, 4 threads (shift 2),
    // each core's threads listed together; one listing repeated.
    let mut ids = Vec::new();
    for pkg in [0u32, 0x400] {
        for core in 0..48u32 {
            for t in 0..4 {
                ids.push(pkg + core * 4 + t);
            }
        }
    }
    ids.insert(10, 0x404);
    let got = pick(&ids, 128, 0, Some(2), false);
    assert_eq!(got.len(), 127);
    // 95 cores besides the boot core's, one thread each, first: the
    // first threads of all 96 cores but the boot core's.
    let firsts: Vec<u32> = got[..95].to_vec();
    assert!(firsts.iter().all(|id| id & 3 == 0 && *id != 0), "{firsts:x?}");
    let mut cores: Vec<u32> = firsts.iter().map(|id| id >> 2).collect();
    cores.sort();
    cores.dedup();
    assert_eq!(cores.len(), 95);
    assert!(firsts.iter().any(|&id| id > 0x400), "IDs above 255");
    // Then second threads, in MADT order.
    assert!(got[95..].iter().all(|id| id & 3 != 0));
    let mut seen = got.clone();
    seen.sort();
    seen.dedup();
    assert_eq!(seen.len(), got.len(), "each ID once");
}

/// `spec::no_smt`: `allow_ap` leaves out every sibling, and the boot core's
/// own core, so only first threads of other cores run, however many fit.
#[test]
fn ap_selection_with_no_smt_runs_first_threads_only() {
    let interleaved: Vec<u32> = (0..512).collect();
    let got = pick(&interleaved, 128, 0, Some(1), true);
    assert_eq!(got, (1..128).map(|c| c * 2).collect::<Vec<_>>());
    let small: Vec<u32> = (0..40).collect();
    assert_eq!(pick(&small, 128, 0, Some(1), true), (1..20).map(|c| c * 2).collect::<Vec<_>>());
    // Without a topology `allow_ap` starts no other core.
    assert!(pick(&small, 128, 0, None, true).is_empty());
}

/// The first `acpi::MAX_CPUS` listings are weighed; more are ignored.
#[test]
fn ap_selection_weighs_at_most_max_listings() {
    let ids: Vec<u32> = (0..(acpi::MAX_CPUS as u32 + 64)).collect();
    let mut asked = 0;
    let mut out = [(0, 0); 128];
    ap_order::select(&ids, 128, 0, Some(1), |_, id| {
        asked += 1;
        id != 0
    }, &mut out);
    assert_eq!(asked, acpi::MAX_CPUS);
}

/// The kernel uses the ordered bring-up, and `start_ap` itself changes no
/// page state (no PVALIDATE/PSC through `prepare_cpu`, no RMPADJUST).
#[test]
fn kernel_starts_snp_aps_only_after_all_page_state_changes() {
    let body = |src: &'static str, sig: &str| {
        let at = src.find(sig).unwrap_or_else(|| panic!("{sig} missing"));
        &src[at..at + src[at..].find("\n}\n").unwrap()]
    };
    let start_aps = body(SMP, "pub fn start_aps(");
    assert!(start_aps.contains("crate::ap_order::bring_up(&aps[..n], snp_guest,"), "{start_aps}");
    let prepare = start_aps.find("crate::snp::prepare_ap(").expect("prepare_ap");
    let start = start_aps.find("crate::snp::start_ap(").expect("start_ap");
    assert!(prepare < start);
    assert_eq!(start_aps.matches("crate::snp::").count(), 2);
    let start_ap = body(SNP, "pub fn start_ap(");
    for forbidden in ["prepare_cpu", "rmpadjust", "transition"] {
        assert!(!start_ap.contains(forbidden), "{forbidden} in start_ap");
    }
    let prepare_ap = body(SNP, "pub fn prepare_ap(");
    assert!(prepare_ap.contains("snp::prepare_cpu(") && prepare_ap.contains("rmpadjust"));
    assert!(!prepare_ap.contains("start_cpu"));
}

/// Audit (TDX r1, fix 1; r2, R1-2): a TD starts every vCPU it has, so that
/// none stays in firmware out of the kernel's hands (the VMM writes the
/// MADT and could otherwise hold one back), and so does not boot with more
/// vCPUs than the kernel can run.
#[test]
fn a_td_starts_every_vcpu_and_no_more() {
    assert!(ap_order::tdx_cores_match(1, 1, 64));
    assert!(ap_order::tdx_cores_match(4, 4, 64));
    assert!(ap_order::tdx_cores_match(64, 64, 64));
    // More cores than vCPUs.
    assert!(!ap_order::tdx_cores_match(2, 1, 64));
    assert!(!ap_order::tdx_cores_match(5, 4, 64));
    // A vCPU left out of the MADT (or filtered out).
    assert!(!ap_order::tdx_cores_match(3, 4, 64));
    assert!(!ap_order::tdx_cores_match(1, 2, 64));
    // More vCPUs than the kernel runs: refused, not left parked.
    assert!(!ap_order::tdx_cores_match(64, 100, 64));
    assert!(!ap_order::tdx_cores_match(64, 65, 64));
    assert!(!ap_order::tdx_cores_match(0, 0, 64));
}

/// Audit (TDX r2, R1-6): the boot core stops on a poisoned guest first,
/// on every pass and even when the core it started is already online.
#[test]
fn a_poisoned_guest_stops_the_wait_before_anything_else() {
    use ap_order::{wait_start, Started};
    use std::cell::Cell;
    // Online before the first look, and poisoned: poisoned.
    assert_eq!(wait_start(|| true, || 0, || true, || false), Started::Poisoned);
    assert_eq!(wait_start(|| true, || 3, || true, || true), Started::Poisoned);
    // Poisoned while waiting.
    let passes = Cell::new(0);
    let r = wait_start(|| { passes.set(passes.get() + 1); passes.get() > 3 }, || 0, || false, || false);
    assert_eq!((r, passes.get()), (Started::Poisoned, 4));
    // Otherwise a rejection, then online, then the deadline.
    assert_eq!(wait_start(|| false, || 2, || true, || true), Started::Rejected(2));
    assert_eq!(wait_start(|| false, || 0, || true, || true), Started::Online);
    assert_eq!(wait_start(|| false, || 0, || false, || true), Started::TimedOut);
}

/// The checks around it in `start_aps`: before any core starts, and the
/// boot core stops as soon as the guest is poisoned, at every point it
/// commits to something.
#[test]
fn start_aps_checks_tdx_cores_first_and_stops_on_poison() {
    let at = SMP.find("pub fn start_aps(").unwrap();
    let f = &SMP[at..at + SMP[at..].find("\n}\n").unwrap()];
    let check = f.find("ap_order::tdx_cores_match(n + 1, vcpus, max)").expect("check");
    let bring = f.find("crate::ap_order::bring_up(").unwrap();
    assert!(check < bring);
    let start = &f[f.find("}, |c, id| {").unwrap()..];
    assert!(start.trim_start_matches("}, |c, id| {").trim_start().starts_with("halt_if_poisoned();"), "before each wakeup");
    let wait = start.find("crate::ap_order::wait_start(").unwrap();
    assert!(start[wait..].contains("fl4_arch_x86_64::cvm::poisoned,"));
    let after = wait + start[wait..].find(");\n").unwrap();
    assert!(start[after..].trim_start_matches(");").trim_start().starts_with("halt_if_poisoned();"), "after the wait");
    let finish = f.find("crate::tdx::finish_wakeup();").unwrap();
    assert!(f[..finish].trim_end().ends_with("if f.tdx_wakeup.is_some() {"));
    let tail = &f[f.rfind("crate::fail(\"AP startup timed out").unwrap()..];
    let (before_finish, after_finish) = tail.split_at(tail.find("crate::tdx::finish_wakeup();").unwrap());
    assert!(before_finish.contains("halt_if_poisoned();") && after_finish.contains("halt_if_poisoned();"));
    for loop_of in ["pub fn accept_memory(", "pub fn sync_patched_text("] {
        let g = &SMP[SMP.find(loop_of).unwrap()..];
        let g = &g[..g.find("\n}\n").unwrap()];
        let w = g.find("    while ").unwrap();
        assert!(g[..w].trim_end().ends_with("halt_if_poisoned();"), "{loop_of} before its loop");
        assert!(g[w..].lines().nth(1).unwrap().trim() == "halt_if_poisoned();", "{loop_of} in its loop");
    }
    let main = &SMP[SMP.find("extern \"C\" fn fl4_ap_main(").unwrap()..];
    let idt = main.find("gdt::load_boot_idt();").unwrap();
    let reg = main.find("fl4_arch_x86_64::tdx::register_ap();").expect("register_ap");
    assert!(idt < reg && reg < main.find("cpu::write_cr3(paging::root_paddr())").unwrap());
    // The core the VMM woke must be the one the boot core asked for, by
    // the one ID it reads (audit TDX r3, R2-1), checked before it is kept.
    let main = &main[..main.find("\n}\n").unwrap()];
    assert_eq!(main.matches("apic::id()").count(), 1, "read once");
    let read = main.find("let apic_id = apic::id();").expect("one read");
    let check = main.find("apic_id != WOKEN_APIC_ID[c as usize].load(Ordering::Acquire)").expect("APIC ID check");
    let reject = main.find("reject_ap(REJECT_APIC_ID);").unwrap();
    let keep = main.find("percpu::set_apic_id(apic_id);").expect("the checked ID kept");
    assert!(read < check && check < reject && reject < keep && keep < main.find("smp::set_online(c as usize);").unwrap());
    assert!(start.find("WOKEN_APIC_ID[c].store(id, Ordering::Release);").unwrap() < start.find("crate::tdx::start_ap(w, c, id);").unwrap());
}

/// Audit (TDX r3, R2-5): a poisoned guest takes no more memory to accept:
/// no piece is taken (the counter stays), and none past the last.
#[test]
fn a_poisoned_guest_takes_no_piece_to_accept() {
    use std::sync::atomic::{AtomicU64, Ordering};
    let next = AtomicU64::new(0);
    assert_eq!(ap_order::next_accept_chunk(true, &next, 4), None);
    assert_eq!(next.load(Ordering::Relaxed), 0, "nothing taken");
    assert_eq!(ap_order::next_accept_chunk(false, &next, 4), Some(0));
    assert_eq!(ap_order::next_accept_chunk(false, &next, 4), Some(1));
    assert_eq!(ap_order::next_accept_chunk(true, &next, 4), None);
    assert_eq!(next.load(Ordering::Relaxed), 2);
    assert_eq!(ap_order::next_accept_chunk(false, &next, 4), Some(2));
    assert_eq!(ap_order::next_accept_chunk(false, &next, 4), Some(3));
    assert_eq!(ap_order::next_accept_chunk(false, &next, 4), None);
    assert_eq!(next.load(Ordering::Relaxed), 4, "no claim once all are taken");
    // A claim that raced past the last piece is none either.
    let next = AtomicU64::new(9);
    assert_eq!(ap_order::next_accept_chunk(false, &next, 4), None);
    // In the kernel: poison is checked before anything is published, before
    // each claim, and in the TDX module call's own loop.
    let accept = &SMP[SMP.find("pub fn accept_memory(").unwrap()..];
    assert!(accept.find("halt_if_poisoned();").unwrap() < accept.find("ACCEPT_CHUNKS.store(").unwrap());
    let help = &SMP[SMP.find("fn help_accept() {").unwrap()..];
    let help = &help[..help.find("\n}\n").unwrap()];
    let l = help.find("    loop {\n        halt_if_poisoned();\n        let Some(index) = crate::ap_order::next_accept_chunk(fl4_arch_x86_64::cvm::poisoned(), &ACCEPT_NEXT, chunks) else { break };").expect("claim loop");
    assert!(!help[..l].contains("ACCEPT_NEXT.fetch_add") && !help[l..].contains("ACCEPT_NEXT.fetch_add"));
    let tdx = include_str!("../src/tdx.rs");
    let pages = &tdx[tdx.find("pub fn accept_pages(").unwrap()..];
    let w = pages.find("    while cur < end {\n").unwrap();
    assert!(pages[w..].lines().skip(1).take(3).any(|l| l.trim() == "cvm::halt_if_poisoned();"));
}
