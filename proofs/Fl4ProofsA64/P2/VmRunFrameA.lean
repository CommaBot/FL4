/-
# P2 (AArch64 top, stage-2 prep): **the A64 hardware-write premise `VmRunFrameA` [P]** (draft)

AArch64's counterpart of x86_64's `OwnMapV.VmRunFrame` (`Fl4Proofs/P2/OwnMapVcpu.lean`), stated, like `AvoidW`
(`P2/AvoidWA.lean`), over `own`'s `KLayout`, the VCPU object set `Vc` and the gate-only record `vcpuOf` (P2-A64V's
`KLayoutV.vcpus` / `vcpuOf`), not over `ownV`. A statement only: its users (`HwStepV`, `SerialHw`) come with the
stage-2 lift.

**`VmRunFrameA K Vc vcpuOf v m m'`**: from memory `m` to `m'`, while `v`'s guest runs (or the entry glue / the
trusted EL2 code saves or restores it), every changed word is

1. a **user word** (the guest's and its VMM's memory; Stage-2 mapped frames), or
2. a **rule-7 word of `v`**: a word of the VCPU object `v ∈ Vc` other than its binding word `TCB` (offset 0),
   i.e. one of `ownV`'s `lock v` words, or
3. a **rule-8 lock word of `v`'s guest**: a word of a TCB `t` with `vcpuOf t = v ≠ 0` at a register offset or in
   its FP/SIMD image (`RegOffA`: `REGS[0 .. reg::COUNT)`, `0x100 ..< 0x228`, and `FpOffA`, `0x440 ..< 0x688`), i.e. one
   of `ownV`'s `lock (vcpuOf t)` words. Never the guest's `STATE` (rule 8's gate word) nor any other TCB word.

Code it is read off (file:line, at this branch's head):

* Clause 3, the guest's registers, saved on every exception from the guest:
  - `crates/fl4-kernel-aarch64/src/entry.S:1-8` (while a thread runs at EL0 / a guest at EL1, `SP_EL1` points at
    its TCB's `tcb::REGS`) and `:60-87` (`user_entry`: `x0 .. x30`, `SP_EL0`, `ELR`, `SPSR`, `TPIDR_EL0`,
    `TPIDRRO_EL0` stored at `[sp, #8 * 0 .. 36]`, i.e. `REGS[0 .. 36]`, all below `reg::COUNT = 37`);
  - restored by `fl4_restore_user(regs)` (`entry.S:160-187`), called with `guest + tl::REGS` for an
    `ARMVCPURun` guest (`entry.rs:823-850`: `ct` `TS_RUNNING_VM`, `guest = RUN_VCPU(ct).TCB`), with `ct + tl::REGS`
    for a thread with a bound VCPU (`entry.rs:852-884`) and from `resume` (`entry.rs:142-175`, `target =
    RUN_VCPU(ct).TCB` or `ct`);
  - nVHE: `crates/fl4-arch-aarch64/src/hyp_nvhe.S:672-701` (`fl4_hyp_guest_exit_common`: the same 37 words at
    `regs_pa`, the guest TCB's `REGS`, `entry.rs:838-839` / `:866-869`);
  - the entry glue's own register writes on the bound thread before any lock: `entry.rs:514` (IRQ:
    `t.set_reg(FAULT_IP, elr)`), `:551` / `:565` (`v != 0`: `FAULT_IP`), `:416` / `:434` (the HVC exit's
    `ELR_EL1` rewind / re-advance of `guest_tcb = RUN_VCPU(t).TCB`, `entry.rs:463-466`). `FAULT_IP` (34) and
    `ELR_EL1` (32) are registers: `crates/fl4-core/src/arch/aarch64/layout.rs:24` (`tcb::REGS = 0x100`),
    `:128` / `:130` / `:133` (`ELR_EL1 = 32`, `FAULT_IP = 34`, `COUNT = 37`).
* Clause 2, the VCPU's words (`crates/fl4-core/src/arch/aarch64/vcpu.rs:15-22`: a 4 KiB object, `TCB` at 0, then
  `OWNER_CPU`, `VPPI_MASKED`, `RUN_*`, the register file `REGS = 0x40`, `reg_addr` `:92-94`), written by the trusted
  EL2 code in `crates/fl4-arch-aarch64/src/vcpu.rs` through `wr_vcpu` (`:22-25`, `reg_addr`, never offset 0):
  `record_exit_regs` (`:198-207`, `FAR_EL2` / `HPFAR_EL2` / `ESR_EL2`; called at `entry.rs:389`, `:397`, `:552`,
  `:566`), `nvhe_post_exit` (`:149-170`, GICv2 state), `save_vgic` (`:409`), `suspend` (`:481-494`), `save`
  (`:508-550`), reached from `switch_to` (`:593-631`) and `flush_local` (`:633-651`); nVHE `hyp_nvhe.S:711`
  (guest EL1 sysregs, timer, VGICv3 at `vcpu_pa + 0x40`).
* Clause 1: the guest's Stage-2 memory and the VMM's run frame are user words (`E2E.UserOK`, `K.user`).

* Clause 3, the guest's FP/SIMD image (the Architect's ruling of 21:29Z): `tcb::FPU = 0x440`, `FPU_SIZE = 576`,
  `FPU_USE = 0x680`, so `[0x440, 0x688)` (`crates/fl4-core/src/arch/aarch64/layout.rs:28-32`), saved and restored
  lazily by the entry glue (`crates/fl4-arch-aarch64/src/fpu.rs:21-27`, `:255-268`). For a guest bound to `v` the
  image is in rule 8's lock words (`RegOffA` includes `FpOffA`), so it is in `AvoidW`'s read and write cut.
  A **native** thread's (`vcpuOf t = 0`) `[0x440, 0x688)` stays core-owned (its home core's, `own`'s TCB rule); the
  lazy FPU switch writes it only on that core, outside any local path; no local path's code accesses an FPU
  offset (its word sets may name a native caller's whole home range, which is core-owned under both `own` and
  `ownV`), so a native image needs no frame clause. x86_64's frame has no FPU clause.

Why no other core holds `lock v` meanwhile (as x86_64's): a local path locks `v` only for the VCPU bound to or run
by its own current thread (fl4-sync `vm_locks` / `vcpu_locks`, `crates/fl4-sync/src/lib.rs:904-987`), and a thread
runs on one core; a bound thread's own entries go to the gate (`entry.rs:549`).

Proved: `VmRunFrameA.refl`, and **`VmRunFrameA.cut`**: a kernel word the frame changes is exactly one `AvoidW`'s
write cut excludes (`¬ NcW`), so the hardware's writes and the cut local paths' writes are disjoint.

Premises: `VmRunFrameA` itself [P] (per hardware step, at integration).
-/
import Fl4ProofsA64.P2.AvoidWA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout region InW)

/-- **`VmRunFrameA`** [P] (module docstring, with the code citations there): from `m` to `m'` only user words,
`v`'s non-binding VCPU words and the registers and FP/SIMD image (`RegOffA`) of `v`'s bound guest change. -/
def VmRunFrameA (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (v : U64) (m m' : U64 → U64) : Prop :=
  ∀ b, m' b ≠ m b → b ∈ K.user ∨ (v ∈ Vc ∧ InW v 4096 b ∧ b.val - v.val ≠ 0) ∨
    (∃ t, region K b = .tcb t ∧ v ≠ 0#u64 ∧ vcpuOf t = v ∧ RegOffA (b.val - t.val))

theorem VmRunFrameA.refl (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (v : U64) (m : U64 → U64) :
    VmRunFrameA K Vc vcpuOf v m m := fun _ h => absurd rfl h

/-- **The frame's kernel words are `AvoidW`'s cut words**: a changed non-user word is a rule-7 or rule-8 word. -/
theorem VmRunFrameA.cut {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} {v : U64} {m m' : U64 → U64}
    (h : VmRunFrameA K Vc vcpuOf v m m') {b : U64} (hb : m' b ≠ m b) (hu : b ∉ K.user) :
    ¬ NcW K Vc vcpuOf b := by
  rintro ⟨hg, hv⟩
  rcases h b hb with h1 | ⟨h1, h2, -⟩ | ⟨t, hr, h0, ht, ho⟩
  · exact hu h1
  · exact hv ⟨v, h1, h2⟩
  · exact hg ⟨t, hr, by rw [ht]; exact h0, Or.inl ho⟩

end Fl4ProofsA64.P2.AvoidWA
