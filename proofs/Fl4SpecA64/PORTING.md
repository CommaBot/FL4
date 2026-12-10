# Porting the seL4 abstract spec to Lean: AArch64

`Fl4SpecA64` is the Lean port of seL4's Isabelle abstract specification, MCS
version, for AArch64 (DESIGN.md §9, "The abstract spec"). It is a Lake library
of its own (`lean_lib Fl4SpecA64`), independent of the x86 port: from `Fl4Spec`
it imports only `Fl4Spec.Monad` (the nondeterministic monad, not duplicated),
and nothing from `Fl4Proofs`, `Fl4Core` or `Fl4CoreA64`. Everything is in the
namespace `Fl4SpecA64` (with `open Fl4Spec` for the monad), so the two ports can
be imported together.

## Source

l4v branch `rt` at **f44de69e426184f5edff14aeb8d8e03385f33c01** (2026-11-06),
the commit the x86 port names (`Fl4Spec/PORTING.md`); it is an ancestor of the
`rt` tip (f3aa07fe, 2026-11-26, 5 commits ahead). Directories `spec/abstract`
(generic), `spec/abstract/AARCH64`, `spec/machine`, `spec/machine/AARCH64`,
`spec/design/m-skel/AARCH64`, `spec/design/skel`, `spec/design/skel/AARCH64`,
and the Haskell they include (`spec/haskell/src/SEL4/...`).

l4v's AArch64 spec is the hypervisor (EL2) configuration: VCPUs, the VGIC,
virtual timer events and Stage-2-style VSpaces are part of it. On `rt` the
AArch64 theories are MCS already, so, unlike the x86 port, nothing is taken
from another architecture.

## Rules

The rules of `Fl4Spec/PORTING.md` apply unchanged (transliterate; cite every
definition as `l4v: <Theory>.<name>`; Isabelle `snake_case` → Lean `camelCase`;
the monad; words; underspecified machine operations stay underspecified;
records → structures; arch locales → plain definitions; executable where
deterministic; no `sorry` / `axiom`). In addition, as ruled for this library:

- **Strict `Ext/` isolation.** `Fl4SpecA64/*` outside `Ext/` mirrors l4v
  exactly. Every FL4-only feature, value or behaviour (FL4's label numbers,
  ASID width, `MAX_PERIOD_US`, `ArmHighVSpace`, TCB timers, frame batches,
  `ARMVCPURun`, multi-core idle threads and affinity, ...) goes in
  `Fl4SpecA64/Ext/`, never into a ported file. The x86 port's FL4 deviations
  inside ported files (its "FL4 deviation" items) are **not** carried over.
  The **sole** in-port change is the uniform `ext` hook on l4v's closed
  types (Architect's ruling of generation 3, decision 1 (i); "The `ext`
  hook" below): one `| ext …` constructor or `ext` field per type, its
  payload in `Ext/ArchTypes`, every ported function unchanged on every
  non-`ext` value, with two named exceptions in value (not in shape): `userVtop := fl4UserVtop` (`Machine.lean`,
  generation 7) and the `Decode.lean` flush bound `end > userVtop` (generation 8), Architect's rulings in "Two FL4 hooks"
  (ll. 424–439). One function also tests an `ext` value outside a match
  (`end_timeslice`, Architect's ruling of generation 4; "In-port hooks"
  below).
- **Multi-core-ready.** Nothing in the port or in `Ext/` assumes a single core
  (no x86 `only_idle`-style "every TCB's affinity is the current core"). The
  ported state is l4v's single-core state, read as one core's view; the
  per-core idle thread / SC and the per-TCB affinity are `Ext/MultiCore`'s
  `McState`, beside the ported state.
- **Flat state, minimal platform interface.** Records are l4v's (one
  `extends` where l4v has a record extension, `vcpu = vcpu_state + ...`); the
  platform is only `Kernel_Config`'s constants (one opaque `kernelConfig`).

### No non-tail `return ()` in a `do` `match` / `if`

**Permanent rule: never write a non-tail `return ()` inside a `do` `match` or `if` arm; always use `pure ()`.** In
Lean's `do` notation `return` is an *early exit* of the whole block, so `match x with | some y => f y | _ => return ()`
followed by more statements skips every following statement in the other arm, while Isabelle's `case x of None ⇒ return ()
| Some y ⇒ f y` is an ordinary value and the statements after it still run. (Found by the 2026-12-03 audit,
`handoff/spec-return-audit.md`: A64 `performPgInvUnmap`, `performPtInvUnmap`, `prepareThreadDelete`, and five sites in
`AARCH64/VCPU.lean`.) Source for the l4v texts: seL4/l4v `rt`, commit `c98d70ad`.

## Module map

| Lean module                       | l4v theories                                                                 |
|-----------------------------------|------------------------------------------------------------------------------|
| `Fl4SpecA64/Machine.lean`         | Lib/Word_Lib helpers, Kernel_Config (+ Kernel_Config_Lemmas, AARCH64/Arch_Kernel_Config_Lemmas facts), machine/AARCH64/Platform, machine/Time, m-skel/AARCH64/MachineTypes (Haskell RegisterSet/AARCH64.hs, Structures/AARCH64.hs `VPPIEventIRQ`, Hardware/AARCH64.hs), machine/MachineMonad, machine/AARCH64/MachineOps, abstract/AARCH64/Machine_A, MiscMachine_A |
| `Fl4SpecA64/Types.lean`           | CapRights_A, VMRights_A, ExceptionTypes_A, AARCH64/ArchInvocationLabels_H, InvocationLabels_H, AARCH64/ArchLabelFuns_H, InvocationLabels_A |
| `Fl4SpecA64/AARCH64/Structs.lean` | AARCH64/ArchVMAttributes_A, Structs_B, AARCH64/Arch_Structs_B, AARCH64/Arch_Structs_A |
| `Fl4SpecA64/Structures.lean`      | Structures_A                                                                 |
| `Fl4SpecA64/Deterministic.lean`   | List_Lib helpers, Deterministic_A, Exceptions_A (KHeap_A imports them)       |
| `Fl4SpecA64/KHeap.lean`           | KHeap_A, AARCH64/ArchVSpaceAcc_A (+ Reader_Option_Monad `oapply`, `oapply2`) |
| `Fl4SpecA64/CSpaceAcc.lean`       | CSpaceAcc_A, Sporadic_A                                                      |
| `Fl4SpecA64/Invocations.lean`     | AARCH64/ArchInvocation_A, Invocations_A                                      |
| `Fl4SpecA64/Retype.lean`          | AARCH64/ArchRetype_A, AARCH64/ArchIpcCancel_A, Retype_A                      |
| `Fl4SpecA64/AARCH64/VCPU.lean`    | AARCH64/FPU_A, AARCH64/ArchTcb_A, AARCH64/VCPUAcc_A                          |
| `Fl4SpecA64/AARCH64/VSpace.lean`  | AARCH64/ArchVSpace_A, AARCH64/ArchCSpace_A                                   |
| `Fl4SpecA64/TcbAcc.lean`          | TcbAcc_A                                                                     |
| `Fl4SpecA64/IpcCancel.lean`       | IpcCancel_A                                                                  |
| `Fl4SpecA64/SchedContext.lean`    | SchedContext_A                                                               |
| `Fl4SpecA64/CSpace.lean`          | CSpace_A                                                                     |
| `Fl4SpecA64/AARCH64/Arch.lean`    | AARCH64/VCPU_A, AARCH64/Arch_A                                               |
| `Fl4SpecA64/Schedule.lean`        | Schedule_A                                                                   |
| `Fl4SpecA64/Tcb.lean`             | Tcb_A, AARCH64/ArchFault_A                                                   |
| `Fl4SpecA64/Ipc.lean`             | Ipc_A                                                                        |
| `Fl4SpecA64/Interrupt.lean`       | AARCH64/ArchInterrupt_A, Interrupt_A                                         |
| `Fl4SpecA64/Decode.lean`          | AARCH64/ArchDecode_A, Decode_A                                               |
| `Fl4SpecA64/Init.lean`            | AARCH64/Init_A                                                               |
| `Fl4SpecA64/Syscall.lean`         | Event_H (Haskell `SEL4/API/Syscall.lhs`), AARCH64/Hypervisor_A, Syscall_A    |
| `Fl4SpecA64/Ext/*.lean`           | FL4 only (see "Ext boundary"): ArchTypes, MultiCore, Platform, Label, IrqControl, VSpace, Tcb, Stage2, ARMVCPURun, Finalise, ArmHighVSpace, Invocation, ReplyError, Entry, GuestTrap, Timer, Tick, TcbSize, IrqNode, SchedControl, SchedBudget, SchedTail, Timestamp, Reply |

The module order is l4v `rt`'s AARCH64 import graph: KHeap_A (with
ArchVSpaceAcc_A) → CSpaceAcc_A → Sporadic_A → ArchInvocation_A/Invocations_A
→ ArchRetype_A, ArchIpcCancel_A → Retype_A → FPU_A → ArchTcb_A → VCPUAcc_A →
ArchVSpace_A → ArchCSpace_A → TcbAcc_A → IpcCancel_A → SchedContext_A →
CSpace_A → VCPU_A → Arch_A → Schedule_A → Tcb_A → ArchFault_A → Ipc_A →
ArchInterrupt_A → Interrupt_A → ArchDecode_A → Decode_A → Init_A →
Hypervisor_A → Syscall_A. Unlike x86, ArchTcb_A comes before VCPUAcc_A (l4v
imports FPU_A → ArchTcb_A → VCPUAcc_A), so it is in `AARCH64/VCPU`, and VCPU_A
(which imports TcbAcc_A) is in `AARCH64/Arch`. IpcCancel_A imports Init_A in
l4v only for `idle_sc_ptr`, which AARCH64 has in Machine_A (`Machine.lean`), so
Init comes after Decode, as in the x86 port. The single entry point is
`Fl4SpecA64.callKernel` (Syscall_A `call_kernel`); the dummy initial state is
`Fl4SpecA64.initASt`.

## Near-copies of x86 files

The Architect ruled separate libraries, so these copies of the x86 port's
generic parts are accepted (generic l4v theories at the same commit, which
differ from the x86 port only in the arch types they mention):

- `Machine.lean` §"Lib and Word_Lib helpers": verbatim from
  `Fl4Spec/Machine.lean` (word operations, `undefined`, `the`, `The`,
  `partialInv`, `setMax`, `theIndex`, `dom`, `ran`).
- `Machine.lean` §"Time" and §"MachineMonad": from `Fl4Spec/Machine.lean`,
  without the x86 `maxPeriodUs` field (see Deviations).
- `Types.lean` §CapRights_A, §VMRights_A, §ExceptionTypes_A, §InvocationLabels_H:
  verbatim from `Fl4Spec/Types.lean` (`Fault` carries the AArch64 `ArchFault`).
- `AARCH64/Structs.lean` §Structs_B: verbatim from `Fl4Spec/X64/Structs.lean`.
- `Structures.lean`: `Fl4Spec/Structures.lean` without the x86 port's three
  in-port FL4 deviations, so l4v's Structures_A again: no `RunningVM` thread
  state (and its `runnable` / `ipc_queued_thread_state` arms), no sixth TCB
  slot `tcbEpt` (`tcb_cnode_map` has l4v's five slots), no state field
  `idleSc` (the ported operations will read l4v's constant `idle_sc_ptr`,
  `idleScPtr`; the per-core idle SC is `Ext/MultiCore`'s). Generation 4
  adds the `ext` hook (below), which brings back a thread state and TCB
  slots in l4v's own shape: one `ext` constructor and one `tcbExt` field.
- `KHeap.lean` §KHeap_A: verbatim from `Fl4Spec/KHeap.lean`'s KHeap_A part.
  Its ArchVSpaceAcc_A part is written from AARCH64/ArchVSpaceAcc_A.
- `CSpaceAcc.lean`: `Fl4Spec/CSpaceAcc.lean` without the x86 `tcbEpt` arm of
  `set_cap`, and with the `ext` hook's two slot arms (generation 4).
- `Deterministic.lean`: verbatim from `Fl4Spec/Deterministic.lean` except
  `free_asid_pool_select`, whose `ucast` is to l4v's `asid` (16 bits here; the
  x86 port casts to its 64-bit `asid`).

- `Invocations.lean` §Invocations_A, `Retype.lean` §Retype_A,
  `Interrupt.lean` §Interrupt_A, `Decode.lean` (label enumerations and
  §Decode_A), `Syscall.lean` (§Event_H and §Syscall_A), `TcbAcc.lean`,
  `Schedule.lean`: verbatim from the x86 files, apart from the imports, the
  namespace, and two x86 hard-codings: `decode_irq_control_invocation` casts
  the IRQ word to `irq_len` (x86: `ucast 8`), and `Tcb.lean` qualifies
  `Fl4SpecA64.setFlags`.
- `IpcCancel.lean` (`sched_context_unbind_all_tcbs`), `SchedContext.lean`
  (`commit_time`) and `Ipc.lean` (`charge_budget`) compare with l4v's
  constant `idle_sc_ptr` (`idleScPtr`), where the x86 files read their FL4
  state field `idleSc`.
- `Ipc.lean`'s `end_timeslice` has the x86 file's FL4 case (no timeout
  fault for a thread running a guest) as the `ext` guard of "In-port hooks"
  (`.ext .runningVM`; x86: `.runningVM`).
- `CSpace.lean`'s `finalise_cap` of a final thread cap returns a zombie of
  `fl4TcbSlotCount` = 7 slots, l4v's 5 and the `ext` hook's 2 (x86: 6, its
  `tcbEpt`).
- `Tcb.lean` §Tcb_A: verbatim; its ArchTcb_A part is the AARCH64 one in
  `AARCH64/VCPU.lean`.
- `Init.lean`: the shape of the x86 file, the content from AARCH64/Init_A.
- `Ext/Tick.lean`, `Ext/TcbSize.lean` and `Ext/Timer.lean` (the
  `fl4TimerSignal` ... `fl4Awaken` part): verbatim from the x86 `Ext/` files
  (FL4's clock reading, timer firing and TCB size are the same on both
  architectures). In both, `fl4TimerSignal` (B1, Wave 4) signals the bound notification of some thread
  (`∃ t tc n b`); Rust `timer.rs:375-387` `fire` signals the firing thread's (`send_signal(t.bound_ntfn(s), badge)`),
  which the definition does not name (the AArch64 proofs instantiate it with that thread); `Ext/IrqNode.lean`: the x86 module with FL4's AArch64 IRQ
  count, the 13-bit `irq` and the AArch64 initial heap.

Everything else in these files is written from the AARCH64 sources.

## Encodings (in addition to `Fl4Spec/PORTING.md`'s)

- **Concrete widths** (Step 0 of generation 2, ruled by the Architect: no
  opaque type widths). Every type width is a numeral the refinement can match
  definitionally with `fl4-core`'s fixed AArch64 widths (as the x86 port's
  `irq = BitVec 8`); only runtime/config *values* (`numDomains`,
  `resetChunkBits`, `retypeFanOutLimit`, `maxIRQ`, `physBase`, the GIC
  version, ...) stay in the opaque `kernelConfig`. `Machine.lean` and
  `AARCH64/Structs.lean` check each width with `example : … := rfl`.
  - `irqBits` (Kernel_Config) is `13`: `irq` is `BitVec 13`, the width of
    FL4's AArch64 IRQ numbers (`fl4-core` `arch/aarch64/layout.rs` `irq`:
    SPIs up to 1019, each core's banked SGIs/PPIs at `1024 + 32 * core` for
    128 cores, 256 LPIs, `MAX = 5375 < 2^13`). `maxIRQ` is a value with
    `maxIRQ < 2^13` (l4v `maxIRQ_less_2p_irqBits`).
  - `config_ARM_PA_SIZE_BITS_40` is the concrete `false`: `vs_index` is
    `BitVec 9` (512-entry top-level table), `vm_level` is `Fin 5` (four
    page-table levels and the ASID pool level), `ipa_size = 44`, so `ppn` is
    `BitVec 32`. This is FL4's 4 KiB-granule, 4-level VSpace. `pt_index` is
    l4v's `BitVec 9` (always).
  - `sgi_target` is `BitVec 32` (l4v: `gicNumTargets_bits` bits, 32 under
    GICv3, 3 under GICv2). The GIC version stays a configured value
    (`config_ARM_GIC_V3`; FL4 reads it at boot); under GICv2 the values
    agree because `decode_sgi_signal_invocation` checks `target <
    gicNumTargets` before the cast. FL4 has no SGI-signal caps.
  - **The physical-memory bound (Architect's ruling, option (a)):** l4v's
    AArch64 `ppn` has `ipa_size - pageBits = 32` bits, so a page-table
    descriptor's output address is below 2^44 (16 TiB). FL4's descriptors
    carry 48-bit output addresses (`vspace.rs` `ADDR_MASK`), and l4v has no
    48-bit configuration (its `ipa_size` is 40 or 44). The port keeps l4v's
    32-bit `ppn` untouched, and `paddr < 2^44` is a **[P]** platform premise
    of P3: every physical address FL4's AArch64 kernel maps (RAM and device
    frames, page tables) is below 2^44. No `Ext/` widening: it would replace
    the `pte` type every VSpace function of the port reads, i.e. a second
    copy of ArchVSpaceAcc_A / ArchVSpace_A, for machines no FL4 platform
    has (every platform FL4 boots on has less than 16 TiB of physical
    address space in use).
- **`vm_level`** is `Fin vmLevelCount` (`vmLevelCount = 5`), with a `NeZero`
  instance (Isabelle numeral types and `Fin` have the same modular arithmetic
  and `maxBound`).
- **`Kernel_Config.maxIRQ`** is a generic numeral in l4v; here
  `maxIRQ {w} : BitVec w` (the configured number at every word length).
- **Kernel_Config** is one opaque `kernelConfig : KernelConfig` carrying the
  generated constants the spec uses (`numDomains`, `resetChunkBits`,
  `retypeFanOutLimit`, `maxIRQ`, `physBase`, `config_ARM_GIC_V3`,
  `config_DISABLE_WFI_WFE_TRAPS`, `CONFIG_L1_CACHE_LINE_SIZE_BITS`) and the
  facts `Kernel_Config_Lemmas` / `Arch_Kernel_Config_Lemmas` prove of them by
  unfolding (`numDomains_not_zero`, `numDomains_fits_domainBits`,
  `maxIRQ_less_2p_irqBits`, `irqVTimerEvent_le_maxIRQ`, `cacheLineBits_sanity`);
  the other lemmas of those files follow from these. The witness is a
  GICv3, 44-bit-PA configuration. `config_HAVE_FPU` is `true` (every AArch64
  configuration has an FPU).
- **Axiomatizations** (`irq_oracle` with `irq_oracle_max_irq`; Time.thy's
  `consts` and axioms) are opaque structures inhabited by a witness, the axioms
  theorems projected from them, as in the x86 port. No Lean `axiom`.
- **Name clashes.** MachineTypes and Arch_Structs_A both define
  `default_gic_vcpu_interface` (MachineTypes' without `vgicHCRTALL0`): the
  abstract spec's (Arch_Structs_A) is `defaultGicVcpuInterface`, MachineTypes'
  is `MachineTypes.defaultGicVcpuInterface`. Arch_Structs_A's
  `parse_time_arg` is `parseTimeArgA` (Arch_Structs_B's `parseTimeArg` keeps
  the plain name). Machine_A's `pptr_base`, `kdev_base`, `kernel_elf_base`,
  `msg_info_register`, ... keep their l4v names next to Platform's
  `pptrBase`, `kdevBase`, `kernelELFBase` and the Haskell `msgInfoRegister`.
- **Haskell `Enum` ranges** of registers (`[X0 .. X8]`, `[X9 .. X15]`, ...) are
  explicit lists `Register.x0ToX8` etc.; `fromEnum` on `VCPUReg` is its
  position in `VCPUReg.enum`.
- **`discs_sels`** of `arch_kernel_obj`: the discriminators (`is_ASIDPool`,
  ...) are ported as `ArchKernelObj.isAsidPool` etc.; the generated
  selectors of its unnamed fields are not ported (l4v names none of them).
- **Reader-option combinators** missing from `Fl4Spec.Monad` (which this
  library may not edit): `oapply`, `oapply2` (KHeap). The existing ones are
  `Lookup.oreturn`, `Lookup.oassert`, ... (qualified: they are in
  `Fl4Spec.Lookup`).
- **Recursion on `vm_level`.** `pt_walk` and `pt_lookup_from_level` (Isabelle
  `fun`s recursing on `level - 1`) take a fuel argument equal to `level.val`
  (`ptWalkN`, `ptLookupFromLevelN`; the module header of KHeap gives the
  argument why this is l4v's function); `ptWalk` / `ptLookupFromLevel` are the
  l4v functions.
- **The `level_type` coercion** (`declare [[coercion level_type]]`) is not a
  Lean coercion: later modules call `levelType` explicitly.

## Deviations

- **Not ported:** lemmas and sanity checks (`attribs_from_to_word`,
  `ppn_len_def'`, `vs_index_ptTranslationBits`, `pt_index_ptTranslationBits`,
  `ppn_len`, `loadWord_storeWord_is_return`, `upto0_7_def`, Time.thy's
  lemmas, the Arch_Kernel_Config_Lemmas lemmas beyond the five facts above),
  `translations`, code-equation declarations. MachineTypes' `ONLY` list
  names `vmFaultTypeFSR`, which the Haskell at f44de69 does not define.
- **Haskell types excluded by `#INCLUDE_HASKELL ... NOT`** (`FPUState`,
  `UserContext`, `newContext`, ...) are not ported from the Haskell; their
  Isabelle versions are (`fpu_state`, `user_context`, `new_context`).
- **`vcpuRegNum`** (Haskell `Int`) is a `Nat`.
- **rt AARCH64 gaps.** A few AARCH64 theories on `rt` still carry non-MCS
  values; as in the x86 port (its "rt X64 gaps"), the port uses the MCS
  values of C seL4 (and of RISCV64 / ARM `rt`), each marked "rt AARCH64 gap"
  in its docstring:
  - `lookup_ipc_buffer` (ArchVSpace_A) reads the non-MCS slot
    `tcb_cnode_index 4`, which in the MCS TCB is the timeout handler; the IPC
    frame cap is slot 2 (`tcb_cnode_map`, C MCS `tcbBuffer`), which
    `lookupIpcBuffer` reads.
  - `make_arch_fault_msg` (ArchFault_A) has the non-MCS labels (VMFault 5,
    VGICMaintenance 6, VCPUFault 7, VPPIEvent 8); with `CONFIG_KERNEL_MCS`
    C's ARM tags are 6, 7, 8, 9 (after `Timeout` 5; libsel4
    `arch_include/arm/sel4/arch/shared_types.bf`, FL4's `fl4-abi`).
  - `ntfn_bits` (Arch_Structs_A) is the non-MCS 5; the port has the MCS 6
    (found by the audit below).

### MCS audit of the AARCH64 theories (generation 3)

Every AARCH64 theory on `rt` was checked for further non-MCS leftovers of
the kind above, against C seL4 MCS at FL4's `vendor/seL4` pin (c98d70ad,
files cited by path) and FL4's `fl4-abi`. Method: a diff against RISCV64
`rt` (MCS, maintained) of each AARCH64 theory with a RISCV64 counterpart,
then each item below against the C source.

| item | l4v AARCH64 `rt` | C seL4 MCS / fl4-abi | result |
|---|---|---|---|
| TCB slot indices | `tcb_cnode_map` 0..4 (ctable, vtable, ipcframe, fault handler, timeout handler); Tcb_A `get_tcb_*_ptr` 0, 1, 3, 4, `set_ipc_buffer` 2; ArchVSpace_A `set_vm_root` 1; **`lookup_ipc_buffer` 4** | `include/object/structures.h` MCS `tcbCTable 0, tcbVTable 1, tcbBuffer 2, tcbFaultHandler 3, tcbTimeoutHandler 4` | gap 1 (gen 2, fixed: slot 2); the rest agree |
| fault labels | **ArchFault_A 5/6/7/8**; generic `make_fault_msg` CapFault 1, UnknownSyscall 2, UserException 3, Timeout 5 | `libsel4/arch_include/arm/sel4/arch/shared_types.bf` MCS: VMFault 6, VGICMaintenance 7, VCPUFault 8, VPPIEvent 9; fl4-abi `fault` | gap 2 (gen 2, fixed: 6/7/8/9); generic labels agree |
| fault message contents | VMFault `pc # addr # [0/1, fsr && mask 32]`; VGICMaintenance `[idx]` or `[-1]`; VCPUFault `[hsr]`; VPPIEvent `[irq]` | `src/arch/arm/api/faults.c` `Arch_setMRs_fault` (IP, Addr, PrefetchFault, FSR; idx or -1; hsr; irq) | agree |
| MCS fault paths | ArchInterrupt_A `vgic_maintenance`, `vppi_event` return when the current thread is queued or not schedulable; Syscall_A `HypervisorEvent` runs `check_budget_restart` first | `src/arch/arm/object/vcpu.c` `VPPIEvent`, `VGICMaintenance` (`#ifdef CONFIG_KERNEL_MCS` queued / `isSchedulable`), `handleVCPUFault` (`MCS_DO_IF_BUDGET`) | agree |
| message registers | `capRegister = badgeRegister = X0`, `msgInfoRegister = X1`, `msgRegisters = X2..X5`, `replyRegister = X6`, `nbsendRecvDest = X8`, `exceptionMessage` 3, `syscallMessage` 12, `timeoutMessage` 34 (`FaultIP, SP_EL0, SPSR_EL1, X0..X30`) | `include/arch/arm/arch/64/mode/machine/registerset.h` (MCS `replyRegister = 6`, `nbsendRecvDest = 8`, `n_exceptionMessage 3`, `n_syscallMessage 12`, `n_timeoutMessage 34`, `TIMEOUT_REPLY_MESSAGE`) | agree |
| object sizes | `tcb_bits 11`, `endpoint_bits 4`, **`ntfn_bits 5`**, `reply_bits 5`, `vcpuBits 12`, page / page table / VSpace root (not PA40) / ASID pool 12, `min_sched_context_bits 7`, untyped 4..47, `sizeof_sched_context_t` 96 bytes | `libsel4/sel4_arch_include/aarch64/sel4/sel4_arch/constants.h` (`seL4_TCBBits 11` without `HARDWARE_DEBUG_API`, MCS `seL4_NotificationBits 6`, `seL4_ReplyBits 5`, `seL4_VCPUBits 12`, `seL4_VSpaceBits 12`); `libsel4/include/sel4/constants.h` (`seL4_MinSchedContextBits 7`, `seL4_CoreSchedContextBytes` minus two refills = 96) | **gap 3: `ntfn_bits`, fixed to 6** (`AARCH64/Structs.lean`); the rest agree (FL4's 4 KiB TCB is `Ext/TcbSize`) |
| object type numbers | `arch_data_to_obj_type`: HugePage, VSpace, SmallPage, LargePage, PageTable, VCPU at 7..12 (Decode_A MCS `n - 7`) | `seL4_ARM_HugePageObject = seL4_NonArchObjectTypeCount` (7) ... `seL4_ARM_VCPUObject` (12); fl4-abi `object` | agree; FL4's 13 (`ArmStage2VSpace`) and 14 (`ArmHighVSpace`) are `Ext/` |
| invocation labels | generic labels in the C MCS order without SMP or debug; arch labels VSpace flush ×4, SMCCall, PageTable ×2, Page ×7, ASIDControl, ASIDPool, VCPU ×5, IRQIssueIRQHandlerTrigger, IRQIssueSGISignal | `libsel4/include/interfaces/object-api.xml` and the ARM / aarch64 XML (non-SMP configuration) | agree with C; FL4's numbering (its own TCB/page/IRQ/VCPU methods, SMP `GetTriggerCore` instead of `IssueSGISignal`) is `Ext/Invocation`'s `Fl4Label` |
| timer IRQ | Platform `timerIRQ = maxIRQ` | C `KERNEL_TIMER_IRQ` is a platform PPI | not an MCS leftover: kept (l4v's abstract placeholder); FL4's per-core timer PPI is platform data for P3 |

No other AARCH64 theory has an MCS-specific definition that differs from C:
ArchVSpace_A (but `lookup_ipc_buffer`), ArchCSpace_A, ArchRetype_A,
ArchIpcCancel_A, ArchTcb_A, FPU_A, VCPUAcc_A, VCPU_A, Arch_A, ArchDecode_A,
ArchInterrupt_A (above), Hypervisor_A, Init_A (MCS idle TCB and idle SC,
`cur_sc`, `cur_time`) and Machine_A have the definition set of RISCV64
`rt` plus the hypervisor parts (RISCV64 has three more, none of them MCS:
the alias `timeout_message`, which Ipc_A does not use (it reads
`timeoutMessage`), and the RISCV64-only helpers `page_bits` and
`check_slot`).
- **Recursion and partial functions** of the generic theories are encoded as
  in the x86 port (`resolve_address_bits'` well-founded, `rec_del` and
  `cap_revoke` least fixed points; `Fl4Spec/PORTING.md`).
- **Discriminators of `arch_cap`** used by the spec (`is_FrameCap`,
  `is_PageTableCap`, `is_SMCCap`, `is_SGISignalCap`) are defined in
  `AARCH64/VSpace`; Isabelle `toEnum` / `[a .e. b]` on `vcpureg` are
  `VCPUReg.toEnum` / `VCPUReg.uptoEnum`; Word_Lib's `word_ctz` is `wordCtz`
  (Interrupt); Isabelle's interval `{a ..< b}` in `init_vspace_uses` is
  written out (words have no `Preorder` instance here).
- **Not ported:** `KernelInit_A` (unused and out of date in l4v), the
  `msg_align_bits` lemma, `declare ... [simp]`.

FL4 differences from l4v are not deviations of the port: they are `Ext/`
modules. In particular the x86 port's in-port deviations do not apply here:
`MAX_PERIOD_US` is l4v's one hour (x86: a platform constant), ASIDs are l4v's
16 bits (`asid_high_len = 7`, which is also FL4's AArch64 value), labels are
numbered by l4v's `Enum` (x86: FL4's ABI numbers), and `idle_sc_ptr` is l4v's
constant (x86: a per-core state field).

## The `ext` hook (generation 4)

The Architect's ruling of generation 3 (decision 1, option (i)): each
closed type of the port has **one** uniform hook, the sole in-port change,
with its payload in the leaf module `Ext/ArchTypes` (which imports only
`Machine` and `Types`; the x86 `Ext/VirtObj` layout):

| port type (l4v) | hook | payload (`Ext/ArchTypes`) |
|---|---|---|
| `ArchCap` (`arch_cap`) | `ext (c : ExtArchCap)` | `stage2VSpaceCap obj mapData`, `highVSpaceCap obj mapData` (FL4 `Cap::Ept { level: 0 }`, `Cap::HighVSpace`), `stage2FrameCap obj rights size isDevice mapData` (generation 6: FL4 `Cap::Frame { is_ept: true }`) |
| `ArchKernelObj` (`arch_kernel_obj`) | `ext (o : ExtArchObj PTE)` | `stage2Root` (1024 top entries), `highVSpace` (its level-1 table) |
| `AObjectType` (`aobject_type`) | `ext (t : ExtAObjectType)` | FL4's object types 13 and 14 |
| `AAType` (`aa_type`) | `ext (t : ExtAAType)` | `aStage2Root`, `aHighVSpace` (generation 5) |
| `ThreadState` (`thread_state`) | `ext (st : ExtThreadState)` | `runningVM` (`TS_RUNNING_VM`) |
| `Tcb` (`tcb`) | field `tcbExt : ExtTcb Cap` | the sixth and seventh slots (`SLOT_EPT` = 5, `SLOT_HIGH_VSPACE` = 6), `RUN_VCPU` |
| `Vcpu` (`vcpu`) | field `vcpuExt : ExtVcpu` | FL4's register file indices 25..63 (only the FL4-only ones read), `OWNER_CPU`, `RUN_CALLER`, `RUN_OFFSET`, `RUN_OUT_MASK` |

`ExtArchObj` and `ExtTcb` take the port's `PTE` and `Cap` as parameters
(the leaf cannot name them). Every ported function is unchanged on every
non-`ext` value, except the two value changes of "Two FL4 hooks" (`userVtop` in `Machine.lean`, generation 7; the `Decode.lean`
flush bound, generation 8). The `ext` arms, each marked `FL4 hook` in the source:

| function (l4v) | `ext` arm | why |
|---|---|---|
| `acap_obj` | the cap's object (`ExtArchCap.objRef`) | total selector; `aobj_ref` (`c => some (acap_obj c)`) then gives the object |
| `arch_obj_size`, `arch_kobj_size` | 13 (`extObjBits`) | total data functions; `obj_bits_api` of types 13 / 14 follows |
| `arch_default_cap`, `default_arch_object` | `ExtAObjectType.defaultCap` / `defaultObject` (unassigned, all entries invalid) | total over `aobject_type`; retype of 13 / 14 |
| `aa_type` | `.ext o.aaType` (`ExtArchObj.aaType`: `aStage2Root` / `aHighVSpace`) | no l4v case; invariants tell a Stage-2 root from a high window (Architect's ruling of generation 4) |
| `runnable` | `ExtThreadState.runnable` (`runningVM` is runnable: FL4 `sched::is_runnable`) | no l4v case, total `Bool` function |
| `ipc_queued_thread_state` | `false` | no l4v case: in no IPC queue |
| `default_tcb`, `init_kheap`'s idle TCB (and `Ext/IrqNode`'s) | `ExtTcb.default NullCap` | record field |
| `tcb_cnode_map` | slots 5 and 6 map to the two caps | the slots exist in FL4's TCB CNode (so they hold CDT caps and are deleted with the TCB) |
| `set_cap` (CSpaceAcc_A) | writes slots 5 and 6 | as above; l4v's `fail` for other indices unchanged |
| `finalise_cap` of a final thread cap (CSpace_A) | `Zombie r None 7` (`fl4TcbSlotCount`; l4v 5) | the zombie must clear all seven slots |
| `arch_derive_cap` | root assigned: the cap; root unassigned: `IllegalOperation`; Stage-2 frame: the unmapped plain `FrameCap` (`ExtArchCap.deriveWith`) | no l4v case; FL4 `derive_cap` (`objects.rs:234`: a `Frame` becomes `mapped: false, is_ept: false`), l4v's rule for page tables |
| `arch_same_region_as` | root: same kind and object (`ExtArchCap.sameObject`); Stage-2 frame: l4v's frame region rule against any frame (`ExtArchCap.sameRegionWith`, `frameInRegion`) | no l4v case; FL4 `same_region_as` (`Frame` with `Frame`, whatever `is_ept`) |
| `arch_decode_invocation` | the monad's failure | no l4v case; `Ext/Invocation` decodes FL4's caps |

**The frame hooks (generation 6, Architect's ruling (b′) of A64-P3 ExtVsA gen 2).**
FL4's frame cap carries `is_ept` (`capability.rs:61`, set by `ept::map_frame`,
`ept.rs:283`); l4v's `FrameCap` has no such field and, unlike the x86 port
(whose `.vmEptMap` is a value of l4v's own map-type field), no in-port place
for one. A frame mapped in a Stage-2 VSpace is therefore the cap
`ExtArchCap.stage2FrameCap`, and the `ext` arms of l4v's frame functions treat
it as the frame FL4 sees. Each is one line delegating to `Ext/ArchTypes`; no
l4v constructor and no non-`ext` arm changed:

| function (l4v) | file | `ext` arm (FL4 source) |
|---|---|---|
| `is_FrameCap` | `AARCH64/VSpace` | `e.isFrame` (a Stage-2 frame is a frame) |
| `acap_rights`, `acap_fsize`, `acap_is_device`, `acap_map_data` | `AARCH64/Structs` | `e.rights`, `e.fsize`, `e.acapIsDevice`, `e.frameMapData` (the frame's fields; a root keeps l4v's `undefined`) |
| `update_map_data` | `AARCH64/Structs` | `.ext (e.updateMapData m)` (a Stage-2 frame keeps its kind; a root `undefined`) |
| `arch_cap_is_device` | `AARCH64/Structs` | `e.isDevice` (FL4 `is_device`; a root `false`) |
| `acap_rights_update` | `AARCH64/Structs` | `.ext (e.rightsUpdate R)` (FL4 `mask_cap_rights`, `capability.rs:374`, masks a frame's rights whatever `is_ept`: `validate_vm_rights`) |
| `arch_derive_cap` | `AARCH64/VSpace` | `e.deriveWith …` (above) |
| `arch_same_region_as` | `AARCH64/VSpace` | `e.sameRegionWith c'.isFrameCap c'.acapObj c'.acapFsize (root rule)` (FL4 `same_region_as`, `objects.rs:109`) |
| `same_aobject_as` | `AARCH64/VSpace` | `e.sameAobjectWith c'.isFrameCap c'.acapObj c'.acapFsize (arch_cap_is_device c') (arch_same_region_as)` (FL4 `same_object_as`, `objects.rs:147`: same address, size and device flag) |

`arch_obj_size` of a Stage-2 frame is `pageBitsForSize` (`ExtArchCap.objSize`).
`Ext/*` dispatches on the cap's kind as FL4 on `is_ept`: `decodeS2PageMap`
gives a `stage2FrameCap` when the rights mask leaves rights (else the
unmapped plain frame, FL4's `e == 0`) and refuses a plain frame mapped
elsewhere (`InvalidCapability 1`); `fl4FinaliseCap` unmaps a Stage-2 frame
cap with `extUnmapPage .stage2` only, a plain frame cap with `extUnmapPage
.high` when its ASID names a high window, nothing when it names a Stage-2
root, l4v's `unmap_page` otherwise; `ARMPageUnmap` (`performExtVSpace`), the
cache labels (`decodeExtPageFlush`) and `ARMPageTestAndClearAccessed`
(`decodeExtTestAndClearAccessed`) likewise; the other labels on a Stage-2
frame cap are l4v's on its plain view (`Ext/Invocation`). One l4v arm keeps
its value against a Stage-2 frame: `same_aobject_as (FrameCap …) (ext …)`
falls through l4v's `_` arm to the frame region rule (FL4: same address,
size and device), so two caps to different-size frames, one inside the
other, are the same object only with the plain frame first.

**The high-window guard** (generation 6, the same ruling): FL4 walks a
frame's address in an `ArmHighVSpace` from the window's level-0 table, the
model from its level-1 table (`ExtRootKind.high.geom` reads bits 12..38
only). `extVaOk k va` (`k ≠ .high` or level-0 index `HIGH_L0_INDEX` = 511)
guards `extUnmapPage` and the high-window `extMappedEntry` lookups of
`decodeExtPageFlush` / `decodeExtTestAndClearAccessed`: at another index the
model finds nothing, as FL4 (whose level-0 entries 0..255 are zero).

Every other match on these types has an l4v "other" case, which the `ext`
value takes (e.g. `arch_finalise_cap`: `(NullCap, NullCap)`, whose FL4
behaviour is `Ext/Finalise`'s; `arch_is_physical`: `True`;
`is_valid_vtable_root`: `False`; `activate_thread`: `fail`, whose FL4
behaviour is `Ext/Entry`'s `fl4ActivateThread`).

Where l4v's function is a pure total function with a case per constructor
("no l4v case" above), the ruling's "`fail` where l4v has no case" has no
monadic failure to take; the `ext` arm is then the payload's own function
in `Ext/ArchTypes` (FL4's value). The Architect confirmed this in
generation 4; no arm is `undefined`.

### In-port hooks (generation 5)

One in-port change is not an `ext` arm of a match: **`end_timeslice`**
(`Ipc.lean`, Architect's ruling of generation 4, option (a)). It reads the
current thread's state and, for `.ext .runningVM` (`TS_RUNNING_VM`), takes
`valid := false`, so a thread running a guest gets no timeout fault and is
requeued or postponed (FL4 `sched.rs` `end_timeslice`, `ct.state !=
TS_RUNNING_VM`; the x86 port's `Fl4Spec/Ipc.lean` has the same line). On
every non-`ext` state it is l4v's `is_valid_timeout_handler` (the added
`get_thread_state` of the current thread only reads).

### Two FL4 hooks (generation 7, Architect's ruling of A64-P3 S3 gen 18)

Two one-line `-- FL4 hook` lines, each identical to l4v on every l4v state
that has no FL4 object:

- **`userVtop`** (`Machine.lean`, `Machine_A.user_vtop`) is
  **`fl4UserVtop`** (`Ext/UserTop`, a leaf module `Machine.lean` imports):
  FL4's `fl4_abi::consts::USER_TOP = 0x0000_7fff_ffff_ffff` (2^47 - 1,
  `crates/fl4-abi/src/consts.rs:126-129`, "AArch64 without EL2 has the same
  value"), not l4v's hypervisor-mode `pptrUserTop` (`mask 44`). l4v's
  `decode_fr_inv_map` (`vtop > user_vtop`) and `decode_pt_inv_map`
  (`user_vtop < vaddr`) then reject exactly what FL4's `decode_page_map`
  (`vspace.rs` 771, `last > USER_TOP`) and `decode_page_table` (1131,
  `vaddr > USER_TOP`) reject. (Generation 8, third hook, Architect's ruling
  of A64-P3 S3 gen 19: `decode_vs_inv_flush`'s `end > pptrUserTop`, which l4v
  states with `pptrUserTop` directly, reads `userVtop` (`Decode.lean`, one
  `-- FL4 hook` line), as FL4's `vspace.rs` 933 compares with `USER_TOP`.)
  This is a difference in value, not in shape: FL4's AArch64 kernel runs at
  EL1 with a 48-bit Stage-1 user half, l4v's AARCH64 at EL2.
- **`findVspaceForAsid`** (`AARCH64/VSpace.lean`,
  `ArchVSpace_A.find_vspace_for_asid`) hides FL4's roots: the pool entry's
  root is dropped (`InvalidRoot`) when it is a Stage-2 root or an
  `ArmHighVSpace` (an `ext` object), as FL4's `find_asid` answers
  `FailedLookup false InvalidRoot` for a `ROOT_S2` / `ROOT_HIGH` tag. So a
  stale Stage-1 cap whose ASID now names an FL4 root fails as in FL4
  (`check_vspace`, `unmap_page`, `unmap_page_table`, `set_vm_root`), not
  with `InvalidCapability` or a walk of the FL4 root. The ruling named
  `vspace_for_asid`; the hook sits one function later because
  `Ext/Stage2.asidRootKind` reads `vspace_for_asid` to find FL4's roots.
  FL4's own lookups use **`findAnyRootForAsid`** (`Ext/Stage2`, l4v's
  `find_vspace_for_asid` body, FL4's `find_asid_raw`): `findExtRoot` calls
  it instead of `findVspaceForAsid`.

## Ext boundary

**`Ext/GuestTrap`** (bound-VCPU guest trap entries, not inside an `ARMVCPURun`): `fl4VcpuFaultBody` is FL4 `handle_vcpu_fault`
(budget gate, `FaultIP := NextIP`, l4v's `handleHypervisorFault` unmodified under the [S] guard `hsr₃₂ ≠ 0x2000000`: FL4 delivers a
`VCPUFault` for EC = 0 where l4v delivers a user exception; likewise [S] `hw32`: ESR_EL2[63:32] = 0 (no ISS2), because FL4 delivers all 64 bits of `esr` where seL4 delivers the 32-bit field). `fl4VgicMaint eisr` differs from l4v's `vgicMaintenance`: FL4's entry
hands the EISR bits in (l4v reads GIC EISR0/1 and MISR), FL4 rewrites no list register (l4v clears `EOIIRQEN`), and delivers `none` for
`eisr = 0` (scope [S]: `eisr ≠ 0` at the decode site, `FaultOKA`). `fl4VppiEvent irq` tests "the current thread is bound to a VCPU"
where l4v tests `armCurrentVcpu = some (_, true)`, and has no `runnable` re-check (FL4 guards by `schedulable` and queue absence).

The two interrupt variants run under `fl4AcceptedIrqBody` and are proved against FL4 in `P3/Stage3KEntryVgicA` / `Stage3KEntryVppiA`.
FL4's guard is `bound ≠ 0 ∧ is_schedulable ∧ in_queues = 0`; `in_queues` is the whole `inq` word, the spec's guard only the ready-queue
membership, so the proof uses `SchedQueuesInvX.inqLt` (the word has only the two queue bits; no premise). After an exhausted budget charge the
current thread is requeued or postponed and the guard fails on both sides (`P3/Stage3ChargeGuardA`); the timeout-fault-IPC branch is proved at spec level too (`P3/Stage3ChargeTmoA`: the sender ends
blockedOnSend / blockedOnReply / inactive, so it fails the guard); the entry tops' `hSend` is `kentryChargeIrqA`'s, unchanged.

`Fl4SpecA64/Ext/` holds FL4's differences, modelled on FL4's AArch64 Rust
(`crates/fl4-core/src/arch/aarch64`, `crates/fl4-core/src/*.rs`) as the x86
port's `Fl4Spec/Ext/*` models the x86 ones. The port depends only on
`Ext/ArchTypes` (the hook's payloads) and (generation 7) `Ext/UserTop`.

| module | what it is | x86 counterpart |
|---|---|---|
| `Ext/ArchTypes` | the `ext` hook's payloads (above) | `Ext/VirtObj` |
| `Ext/UserTop` | (generation 7) FL4's `USER_TOP`, `fl4UserVtop` (the `userVtop` hook, above) | none |
| `Ext/MultiCore` | `CoreId`, `PerCore`, `McState` (current core, per-core idle thread and SC, per-TCB affinity), `McState.WF`, `McView`, `onCore`, `switchTo` | none (x86 has `idleSc` in-port) |
| `Ext/Platform` | FL4's boot-time values (`maxSpi`, `numNodes`, `hasPauth`, `hwAccessFlag`, `s2IpaBits`, `vgicVtr`, `vcpuMidr`; opaque, with their bounds) and FL4's IRQ numbering `fl4IrqOf` | `x64Plat` (in-port) |
| `Ext/SchedControl` | FL4's platform-dependent maximum scheduling-context period, release-time limit and ConfigureFlags decoder | `TimeConsts.maxPeriodUs` (in-port) |
| `Ext/SchedBudget` | The FL4 release-time and minimum-budget guards in charging, ConfigureFlags execution, and the kernel entry budget check | in-port scheduling-context proofs |
| `Ext/Timestamp` | Raw AArch64 counter observation with wrapping elapsed and accumulated time, as used by the syscall and interrupt budget checks | `Machine.getCurrentTime` and `updateTimeStamp` |
| `Ext/UntypedVirt` | FL4's virtualization check of `Retype` (`fl4A64Virt`, `fl4DecodeUntypedInvocationVirt`, conservativity) | none |
| `Ext/Label` | FL4's 74 AArch64 labels (`fl4Numbering`, `fl4LabelOf`, `specLabelWord`) | `fl4Numbering` (in-port) |
| `Ext/IrqControl` | FL4's IRQControl: plain, `GetTrigger` with an SPI route to core 0, `GetTriggerCore`, `GetMSI` | `Ext/IrqControl` |
| `Ext/VSpace` | `ARMPageTestAndClearAccessed` (frames in l4v's tables), `ARMPageDeriveSubframe`; (P3 S3 gen 33) FL4's EL1 cache-maintenance decoders `decodeFl4VsInvFlush` / `decodeFl4FrInvFlush` (below) | `Ext/VSpace` (frame part) |
| `Ext/Tcb` | `TCBReadFPU`/`WriteFPU` (520 bytes, l4v's AArch64 FPU state), `TCBSetTimer`, FL4's `TCBSetFlags`, `TCBSetPACKeys` | `Ext/Tcb` (no debug API on AArch64) |
| `Ext/Stage2` | FL4's roots (`rootKindAt`: the kind of object an ASID pool entry names, FL4's `ROOT_*` tag), FL4's walk (`extLookupSlot`), unmapping; Stage-2 VSpaces: `ARMPageMap` / `ARMPageTableMap` into one, its cache invocations, `ARMASIDPoolAssign` of an FL4 root; frames in FL4 roots: the frame cache invocations and `ARMPageTestAndClearAccessed` (`decodeExtPageFlush`, `decodeExtTestAndClearAccessed`) | `Ext/VirtEpt`, `Ext/VirtEptInv` |
| `Ext/ARMVCPURun` | FL4's 64-register view, the state window, `ARMVCPUReadState` / `WriteState` / `Run`, FL4's `ARMVCPUReadReg` / `WriteReg` / `InjectIRQ` / `AckVPPI`, `complete_run`, `vcpu::check`, `cancel_run`, guest exits, `vcpu::init` | `Ext/VirtVcpu`, `Ext/VirtEntry` |
| `Ext/Finalise` | `fl4FinaliseCap` and the delete / revoke / TCB copies, suspension's `cancel_run`, retype with `vcpu::init` | `Ext/VirtFinalise` |
| `Ext/ArmHighVSpace` | `ArmHighVSpace`: `ARMPageMap` / `ARMPageTableMap` into one, `TCBSetHighVSpace` | none (AArch64 only) |
| `Ext/Invocation` | the dispatcher: `fl4DecodeInvocation`, `fl4PerformInvocation`, `fl4HandleInvocation` | `Ext/Invocation`, `Ext/VirtDispatch` |
| `Ext/FaultReply` | `fl4SanitiseRegister`, FL4's `TIMEOUT_REPLY_MESSAGE`, `fl4HandleFaultReply` ("Fault reply" below) | `Ipc_A.handle_fault_reply` |
| `Ext/Reply` | FL4 Reply refill sufficiency, timeout consumed-time IPC and FL4's fault reply | `Ipc_A.do_reply_transfer` |
| `Ext/ReplyError` | the `KERNEL_INVOCATION_REPORT_ERROR_IPC` error reply | verbatim copy |
| `Ext/IrqSignal` | A signalled IRQ is masked and Ack unmasks it whatever the GIC version (`fl4ArchMaskIrqSignal`, `fl4HandleInterrupt`, `fl4MaybeHandleInterrupt`, `fl4InvokeIrqHandler`; `crates/fl4-core/src/interrupt.rs` `handle_interrupt` and `IRQAckIRQ`). l4v masks only without GICv3. `Ext/Invocation` and `Ext/Entry` (the interrupt event and `fl4PreemptionPathIrq`) use them | `ArchInterrupt_A.arch_mask_irq_signal` (in-port, unchanged) |
| `Ext/Entry` | FL4 event and guest-exit entry, syscall `FaultIP := NextIP - 4`, activation with YieldTo completion before the state dispatch, and the post-activation VCPU check | `Ext/Entry` |
| `Ext/SchedTail` | Local scheduler model. TCB timers fire before release-queue processing. The domain advance uses the bounded schedule and duration sentinel. Root writes are observed at execution and FPU/VCPU changes at return. The timer compares the computed deadline with the armed and custom timer words. | `Schedule_A` |
| `Ext/Timer`, `Ext/Tick`, `Ext/TcbSize`, `Ext/IrqNode` | TCB timers, the clock tick, 4 KiB TCBs and FL4's object type numbers (`fl4DataToObjType`), the 5376-IRQ node | copies (gen 2) |

FL4's AArch64 `GetTrigger` (label 65) configures the trigger and routes the SPI
to core 0. The extension therefore uses the same trigger-and-route invocation
as `GetTriggerCore` (label 66), with a fixed core argument. The lemma
`invokeFl4IrqControl_coreZero_conservative` recovers the ported trigger-only
invocation when the core-zero machine operation equals `setIRQTrigger`.

**No frame batch on AArch64** (generation 3 finding, Architect's decision
2 of generation 3): the only frame-batch method is `X86PML4FrameBatch`,
whose condition in `interfaces/object-api-extensions.xml` is `not
CONFIG_ARCH_AARCH64`, and `arch/aarch64/vspace.rs` has no batch path. The
generation 1 stub `Ext/FrameBatch` was deleted in generation 4; the frame
batch is x86-only.

### Scheduling-context time bound

Pinned seL4 `c98d70ad`, `include/kernel/sporadic.h:36–50`, sets the
maximum period to `getMaxUsToTicks() / 8` when
`CONFIG_KERNEL_STATIC_MAX_PERIOD_US = 0`, and reserves five maximum
periods in ticks when computing `MAX_RELEASE_TIME`.
FL4 implements those formulas in `crates/fl4-core/src/sporadic.rs:30–38`.
`Ext/SchedControl` supplies the opaque platform value `fl4MaxPeriodUs`
and derives `fl4MaxReleaseTime`. Its `fl4UsToTicks` models the u128
multiply and divide followed by saturation in
`crates/fl4-arch-aarch64/src/timer.rs`. The decoder and release-time
limit use that full-width conversion, as does `fl4MinBudget` for the
kernel WCET. The named platform premise `Fl4MinBudgetPos` requires
the tick minimum to be positive for scheduler refinement. This matches
l4v's `MIN_BUDGET_pos'` and excludes counters so slow that the converted
kernel WCET rounds to zero. The ConfigureFlags decoder uses the platform
maximum for the time checks and range-error bounds. The minimum-budget
and budget-versus-period checks compare ticks, as in seL4
`src/object/schedcontrol.c:118–140`. Error payloads stay in microseconds.
The release-time limit agrees with l4v when the maximum periods and
their conversions agree. Decoder agreement requires the same maximum,
matching argument conversions, and agreement on the three guards.
`Ext/SchedBudget` uses the dynamic release time in the overrun loop
and the partial charge, including when `sched::commit_time` charges a
bound current SC during ConfigureFlags. The entry budget check uses the
same charge operation. The corresponding l4v operations agree when the
release-time limit and minimum budget in ticks agree.

### Reply budget and timeout consumed time

The Reply tail uses the same effective timer frequency and
`fl4MinBudget`. `Ext/SchedControl.fl4TicksToUs` computes the exact product by 1,000,000 and
divides by the frequency before truncating to u64, as in
`fl4-arch-aarch64/src/timer.rs`. `fl4SchedContextUpdateConsumed` uses
the full u64 tick cap from `schedcontext.rs:update_consumed`. It
writes the remaining ticks and returns the converted amount.
`Fl4TicksToUsAgreeA` relates the concrete timer operation to the conversion.
`fl4RefillSufficient` compares saturating head capacity with
`fl4MinBudget`, including with zero usage in `ipc.rs:do_reply_transfer`.
`Fl4MinBudgetAgreeA` relates the concrete minimum to the same FL4 value.

`Ext/Reply` threads the converted timeout payload through fault
transfer and send. Its `fl4DoReplyTransfer` uses both the FL4 refill
test and timeout helper, and FL4's fault reply (below).
`Ext/Invocation.fl4PerformInvocation` calls that operation for Reply.
It is not equal to the ported `doReplyTransfer` on a fault reply, so
there is no `eq_l4v` theorem for it; `fl4SendIpc`, `fl4DoIpcTransfer`
and `fl4HandleTimeout` keep theirs.

### Fault reply

`Ext/FaultReply.fl4HandleFaultReply` follows `faults.rs:handle_fault_reply`
and differs from `Ipc_A.handle_fault_reply` in two points:

- `Timeout`: the reply registers are FL4's `TIMEOUT_REPLY_MESSAGE`
  (`arch/aarch64/faults.rs`), seL4 C's order (`FaultIP, SP_EL0, SPSR_EL1,
  X0..X8, X16..X18, X29, X30, X9..X15, X19..X28`). The ported
  `timeoutMessage` is `X0..X30` in sequence; they agree on 12 words.
- every register arm sanitises with `fl4SanitiseRegister`
  (`arch/aarch64/regs.rs:sanitise_for_tcb`): without a VCPU it is
  `sanitiseRegister false` (`fl4SanitiseRegister_native`); with one,
  `SPSR_EL1` keeps `VCPU_PSTATE_ALLOWED` and EL0t / EL1t / EL1h, an
  illegal mode becoming EL1h (l4v keeps or replaces the whole word).

The long-form `UnknownSyscall` reply of FL4's trapped syscalls is not
modelled (DESIGN.md §9).

### EL1 cache maintenance (P3 S3 gen 33, Architect ruling 02:15Z)

l4v's AARCH64 `decode_vs_inv_flush` / `decode_fr_inv_flush` (ported unchanged
as `decodeVsInvFlush` / `decodeFrInvFlush`) are seL4's
`CONFIG_ARM_HYPERVISOR_SUPPORT` (EL2) path: they flush through the kernel
window, so a `pstart` outside `[paddrBase, paddrTop]` is `IllegalOperation`.
FL4's kernel runs at EL1 and implements seL4's `#ifndef` branch
(`src/arch/arm/64/kernel/vspace.c` at c98d70ad, 1499–1506, 1779–1807):
`mmu::cache_op` borrows the user page table when the range is outside the
window, `ARMVSpaceInvalidate_Data` / `ARMPageInvalidate_Data` need a
read-write mapping, and a frame cap whose recorded mapping is stale is
`InvalidCapability 0`. This is FL4 behaviour, not a port deviation:
`Ext/VSpace` defines `decodeFl4VsInvFlush` and `decodeFl4FrInvFlush` from
FL4's `decode_vspace_flush` / `decode_page_flush` (FL4's check order, l4v's
`.invokeVSpace` / `.invokePage` invocations, `lookupFramePte` for the
descriptor's rights), and `fl4ArchDecodeInvocation` (`Ext/Invocation`)
dispatches the VSpace cache labels of a `VSRootPT_T` cap and the frame cache
labels of a frame in l4v's tables to them. The ported decoders are not
called by FL4's dispatcher.

### Untyped retype without virtualization (A64-P3 Untyped, Architect D3)

FL4's `untyped::decode` (`crates/fl4-core/src/untyped.rs`) refuses a retype
into `ArmVcpu` (12) or `ArmStage2VSpace` (13) with `InvalidArgument 0` when
`Arch::virtualization()` is 0 (AArch64 without EL2), after the label, length
and extra-cap checks and before every other argument check. l4v's
`decode_untyped_invocation` has no such arm (seL4 decides virtualization at
build time). `Ext/UntypedVirt` adds it on top of `fl4DecodeUntypedInvocation`:
`opaque fl4A64Virt` and `fl4DecodeUntypedInvocationVirt`, which
`fl4DecodeInvocation`'s untyped arm (`Ext/Invocation`) calls. With
virtualization it is `fl4DecodeUntypedInvocation`
(`fl4DecodeUntypedInvocationVirt_virt`). No ported file is changed.

### The three extensions (generation 4)

- **Stage-2 VSpaces** (`Ext/Stage2`): object 13 and its cap; an ASID pool
  entry naming one is FL4's `ROOT_S2`. A guest thread's Stage-2 root is its
  VSpace cap in slot 1 (FL4 `set_stage2_root` reads `SLOT_VTABLE`, as seL4's
  ARM hypervisor mode); FL4's sixth slot `SLOT_EPT` is written only by the
  x86-only `TCBSetEPTRoot`, so on AArch64 it stays null (it is still a slot
  of the TCB). Tables below the root are l4v `PageTable` objects with l4v
  `PTE`s (FL4 maps a `Cap::PageTable` into a Stage-2 VSpace); the geometry
  is `ept::geom` of the platform's IPA size (`s2Geom`, `s2IpaLimit`).
- **`ArmHighVSpace`** (`Ext/ArmHighVSpace`): object 14 and its cap, its
  level-1 table the state; map and unmap in the window, ASID assignment,
  `TCBSetHighVSpace` into the seventh slot, finalisation.
- **`ARMVCPURun` / `ReadState` / `WriteState`** (`Ext/ARMVCPURun`):
  `TS_RUNNING_VM`, the run links, the 64-register view over l4v's `vcpu`
  record and `ExtVcpu`, the state window with FL4's sanitizing, the run's
  end on a pending signal, a guest exit, an unbinding, a re-binding or a
  suspension.

The dispatcher no longer has `fl4NotModelled`: every FL4 AArch64 label is
decoded.

### Remaining, and not modelled

Not modelled (no abstract effect; each named in its module): TLB and cache
maintenance of FL4's roots, break-before-make, SMP remote stalls, the
`OWNER_CPU` FPU hand-over, and the address-space registers of
`set_vm_root` / `set_stage2_root` (`VTTBR_EL2`, the high window in TTBR1).

Known differences from FL4 left for P3:

1. (Closed in generation 6.) **A frame's `is_ept`** was not modelled (the
   model read the kind of the root its ASID names, `extKindOfAsid`, which
   differed for a cap whose ASID was deleted and reassigned to a root of
   another kind, and for a high-window alias outside `HIGH_L0_INDEX`). It
   is now the cap `stage2FrameCap` with the frame hooks, and the
   high-window guard `extVaOk` (above, "The frame hooks").
2. **`SLOT_EPT`** (FL4's sixth TCB slot) is null on AArch64: only the
   x86-only `TCBSetEPTRoot` writes it; a guest's Stage-2 root is its
   VSpace, slot 1.

Resolved in generation 5 (Architect's rulings of generation 4):

- **`end_timeslice`**: the in-port `ext` guard ("In-port hooks").
- **`aa_type`**: `AAType.ext` (`ExtAAType`) in place of `undefined`.
- **The VCPU register labels**: `ARMVCPUReadReg`, `WriteReg`, `InjectIRQ`
  and `AckVPPI` are FL4's decoders (`Ext/ARMVCPURun`,
  `decodeFl4VcpuReadReg` / `WriteReg` / `InjectIrq` / `AckVppi`, from
  `vcpu.rs`), not l4v's: FL4's 64 registers; `ReadReg` and `WriteReg`
  check the LR index against `num_lrs`; `WriteReg` refuses FL4's read-only
  registers (`FAR_EL2`, `HPFAR_EL2`, `ESR_EL2`, `VGIC_VTR`, `MISR`,
  `EISR`, `ELRSR`) and sanitizes `HCR_EL2`, the VGIC `HCR` and an LR
  (`InvalidArgument 1` for an illegal INTID), then recomputes the derived
  VGIC status; `ReadReg` of `VGIC_VTR` is the ABI value and a GICv2 VCPU's
  `AP1R` reads 0 (writes ignored); `InjectIRQ` checks the LR index
  (`RangeError 0 (num_lrs - 1)`), the group (`RangeError 0 1`) and the
  INTID (`RangeError 0 1019`, LPIs from 8192 on a GICv3), flushes the VCPU
  and refuses a non-empty LR (`DeleteFirst`) before writing FL4's LR
  value; `AckVPPI` takes only the vTimer's INTID 27 (`InvalidArgument 0`).
  The values are read and written in FL4's 64-register view after
  `fl4VcpuFlush` (FL4 `stall_vcpu`), not in l4v's hardware registers of
  the current VCPU.
- **`TestAndClearAccessed` and the frame cache invocations of frames in
  FL4 roots** (`Ext/Stage2`): a Stage-2 frame's `TestAndClearAccessed` is
  `IllegalOperation`; a high-window frame's walks the window's tables. The
  frame flush labels of a frame mapped in an FL4 root take FL4's checks
  (`decodeExtPageFlush`: the mapping still in place at the cap's size,
  `InvalidCapability 0`; `Invalidate` only of a writable mapping,
  `IllegalOperation`); a device frame in a Stage-2 VSpace is not flushed
  (FL4 `ept::flush_frame`).

### Details of the generation 2 modules

- **`Ext/Timer`**: an armed TCB timer (`Fl4TcbTimer`: deadline, badge) and
  FL4's timer step `fl4Awaken` (fired timers signal through l4v's
  `send_signal`), as on x86; `Ext/SchedTail`'s `fl4Schedule` runs it first.
- **`Ext/IrqSignal`**: FL4 always masks a signalled IRQ and unmasks it on
  `IRQAckIRQ`, GICv3 included, where l4v's `arch_mask_irq_signal` does nothing
  and `arch_invoke_irq_handler` deactivates. `fl4HandleEvent_other` takes
  `config_ARM_GIC_V3 = false` for the interrupt event.
- **`Ext/Entry` exits** (`fl4CallKernel`, `fl4CallKernelRunExit`,
  `fl4KernelEntrySyscall`): they schedule with `fl4Schedule limit timer`
  instead of the ported `schedule`, whose `arch_switch_to_thread` runs
  `vcpu_switch`; FL4's `sched::schedule` never calls `vcpu_switch`.
- **`Ext/Tick`**: one clock-oracle reading as an environment step
  (`fl4ClockTick`; a declined fl4-sync local entry), as on x86.
- **`Ext/TcbSize`**: 4 KiB TCBs (`fl4TcbBits = 12`; l4v AARCH64 `tcb_bits =
  11`): the untyped decode / retype / invoke functions with `obj_bits_api` as a
  parameter, l4v's the `objBitsApi` instance (by `rfl`), as on x86.
- **`Ext/IrqNode`**: the IRQ node covers FL4's 5376 AArch64 IRQs only
  (`validIrqNodeFl4`, `irqNodeDomFl4`, `IrqNodeFl4`), and the initial state
  with that node (`initAStAt`, `initAStFl4`; `initAStAt_l4v` gives l4v's at
  all `2^13` IRQs). The x86 module's AArch64 counterpart.
- `Ext/Finalise.lean` (generation 4): the x86 port's
  `Fl4Spec/Ext/VirtFinalise.lean` layout and its copies of `rec_del`,
  `cap_delete`, `cap_revoke`, `invoke_cnode`, `install_tcb_cap`,
  `install_tcb_frame_cap` and `invoke_tcb`'s thread-control cases
  (verbatim, with `fl4FinaliseCap` for `finaliseCap`); the hooks of
  `fl4FinaliseCap` are AArch64's. For a final `.threadCap t`,
  `fl4FinaliseCap` runs `fl4CancelRun t` followed by `fl4VcpuEndRun v`
  when `t` is bound to a VCPU `v`, matching `vcpu::detach`
  (`crates/fl4-core/src/arch/aarch64/vcpu.rs:324-330`; a no-op when
  `runCaller = none`), before `finaliseCap`.

### AArch64 TCB invocation refinements

- `Ext/Tcb` and `Ext/Invocation` accept mapped native and Stage-2
  VSpace roots in the ordinary TCB VTable slot for Configure and SetSpace.
  The decode keeps the ported error order, including Configure's buffer
  check first and SetSpace's handler check after the root checks. The
  conditional equations use the original decoders on the native path.
  Compare `fl4-core/src/arch/aarch64/vspace.rs:315–317` and the pinned
  [AArch64 native root check](https://github.com/seL4/seL4/blob/c98d70adf15e8be7d3b99085c28d057069ba7155/src/arch/arm/64/kernel/vspace.c#L855-L868).
- `Ext/Finalise` uses full Ext deletion for TCB slot replacement, then
  reads both the source and invoking caps. The frame identity check uses
  base, size and device bit across both mapping kinds. It retains the
  capped object's existing derivation and CDT insertion semantics.
- Suspension through Suspend, CopyRegisters and ReadRegisters cancels
  the FL4 run link first. Copy and Write use `fl4SanitiseRegister`.
  The native SPSR case agrees with the port. The guest case follows
  FL4's mask and illegal-mode fallback, with a conditional equality on
  legal inputs whose bits are unchanged. Resume re-reads the SC after
  IPC cancellation and Restart. In the local view, SetSchedParams bind
  and Resume use the shared `fl4RefillSufficient` from `Ext/SchedControl`.
  Both use MCS-18's `fl4SchedContextResume` from `Ext/SchedBudget`,
  including its bound-thread assertion and ready-queue check before
  postponing an active runnable thread.
- ReadFPU and WriteFPU accept native and Stage-2 frames with the same
  rights, non-device, alignment and bounds checks. The saved image is
  520 bytes. WriteFPU applies the FPSR and FPCR masks and forgets the
  local owner without loading the new image. The platform relation
  carries saved words and local owner state. Remote owner effects use
  the multicore boundary.
- SetFlags computes the raw word with FL4's two-bit set mask, projects
  the ported flag set and releases the FPU if disabled. ReadRegisters
  and SetFlags complete the concrete-style reply at perform time,
  writing it for Call and making the caller Running for Call and Send.
  PAC keys, flags and epoch occupy FL4-only TCB words, with the concrete
  frame and epoch observation at the platform boundary.
- SetTimer projects the local ordered timer queue's remove/reinsert and
  earliest decision into the port's reprogram flag. The timer tree
  remains a related Store footprint. Deadline zero disarms. Nonzero
  deadlines are raw ticks, and a new entry follows all equal deadlines
  already on the current core. The existing MCS timer/return boundary
  owns firing and hardware reprogramming.

### AArch64 VCPU transcription fixes & refinement deltas (S4)

- **Lean 4 `do`-block early `return ()` transcription fix (`AARCH64/VCPU.lean`)**:
  Replaced the five non-tail `return ()` branches inside `do` blocks with
  `pure ()`: `disableVirtTimer` (`:177`), `vcpuDisable` (`:214`),
  `vcpuInvalidateActive` (`:246`), and `associateVcpuTcb` (`:373`, `:377`).
  In Lean 4 `do` notation, `return ()` exits the enclosing `do` block early
  (skipping subsequent statements), whereas Isabelle's `return ()` in the
  pinned seL4/l4v spec (`c98d70ad`) is a no-op. This is a transcription fix
  toward seL4 `c98d70ad`, not an `Ext` delta.
  **Permanent rule:** `Fl4Spec*` code must use `pure ()`, never `return ()`,
  for no-op branches inside `do`.

- **`VGIC_VMCR` (reg 36) 64-bit view (`Ext/ARMVCPURun`)**: `fl4VcpuRegGet`
  reads register `36` (`vrVgicVmcr`) from `v.vcpuExt.regs ⟨36, _⟩ : Word`
  and `fl4VcpuRegSet` writes both `v.vcpuExt.regs ⟨36, _⟩` and
  `v.vcpuVgic.vgicVmcr := ucast 32 w`. *Conservativity*
  (`P3/VcpuSpecA.fl4VcpuRegGet_vmcr_u32`): whenever the upper 32 bits of
  register 36 are 0 (including at `defaultVcpu`, `fl4VcpuInit defaultVcpu`,
  and every architectural 32-bit `ICH_VMCR_EL2` / `GICH_VMCR` value), the
  view agrees with `ucast 64 v.vcpuVgic.vgicVmcr`; `syncVgicStatus` only
  reads bits 0 and 1. *Minor kernel note*: FL4 stores and returns all 64
  bits of `VGIC_VMCR` in `Store` without masking the upper 32 architectural
  RES0 bits (`crates/fl4-core/src/arch/aarch64/vcpu.rs`).
- **`fl4AssociateVcpuTcb` / `fl4DissociateVcpuTcb` (`Ext/ARMVCPURun`)**:
  `fl4PerformVcpuInv (.setTcb vc t)` uses `fl4AssociateVcpuTcb` instead of
  the ported `associateVcpuTcb`, omitting the eager `vcpuSwitch (some vc)`
  when `t = curThread` (FL4 switches VCPU sysregs lazily at kernel exit and
  tracks `vspace::set_vm_root` at the `Z.hw` / `ScArchSwA` boundary) and
  resetting `vcpuExt.ownerCpu := 0` on dissociation. *Conservativity*
  (`P3/VcpuSpecA.fl4AssociateVcpuTcb_ne_cur`): when `t ≠ σ.curThread`,
  every ported state field (`kheap` modulo `ownerCpu`, `archState`,
  `machineState`, scheduler/CSpace state) agrees with `associateVcpuTcb`.
- **Deterministic `fl4CompleteRun` (`Ext/ARMVCPURun`)**: `fl4CompleteRun`
  omits the trailing `NonDet.when (ct = cur) <| setVmRoot ct`, matching
  `Ext/SchedTail.fl4SwitchToThread`; the concrete refinements of
  `vcpu::complete_run` and `vcpu::decode_set_tcb` still verify the real
  `vspace::set_vm_root` call through `Z.hw` / `ScArchSwA` / `HwTieA`.
  *Side lemma* (`P3/VcpuSpecA.setVmRoot_preserves_state`): every outcome
  `(_, τ) ∈ (setVmRoot ct σ).1` leaves every non-`machineState` field of
  `State` unchanged except the VMID cache (`armAsidMap`, `armVmidTable`,
  `armNextVmid`) inside `archState`, and leaves
  `machineState.underlyingMemory` unchanged.

### Machine-checked `l4v` equivalence (`Fl4SpecEquivA64`)

The standalone machine-checked equivalence suite in
`proofs/Fl4SpecEquivA64/` (`proofs/Fl4SpecEquivA64/REPORT.md`) proves
single-step equivalence (conditional on `CallKernelSafe`) between
`Fl4SpecA64` and upstream Isabelle `l4v` AArch64 MCS `ASpec`
(`seL4/l4v@f44de69e`) modulo the six documented `PORTING.md` deltas
above plus one `init_kheap` high-IRQ difference:

- **`init_kheap` high IRQ CNodes (`Init.lean`)**: because `irqBits` is
  widened from upstream `l4v`'s `9` (`BitVec 9`, 512 IRQs) to `13`
  (`BitVec 13`, 8,192 IRQs), `Fl4SpecA64.initKheap` populates `8,192`
  empty IRQ-node CNodes (`0..8191`) where upstream `l4v` `Init_A.init_kheap`
  populates `512` (`0..511`), introducing `7,680` extra empty CNodes at
  `512 ≤ irq < 8192` (machine-checked as `L4vRefA64.Equiv.Init.initKheap_delta_high_irqs`;
  see `proofs/Fl4SpecEquivA64/REPORT.md` §4 for the full divergence inventory).

## P3x: the extensions are conservative (AArch64)

DESIGN.md §2 superset rule, §9 P3x; the x86 twin is `Fl4Spec/Ext/VirtP3x.lean` (VIRT-PLAN.md §10).
Statement: with no Stage-2 VSpace, `ArmHighVSpace` or VCPU object and no cap to one, FL4's extended spec
(`Fl4SpecA64/Ext/*`) is the ported spec up to an explicit list of exceptions. The chain to l4v is

**Tier A ∘ Tier B ∘ #157** (`Fl4SpecEquivA64`: `Fl4SpecA64` core = l4v AArch64 MCS `ASpec`).

A64 has no separate virtualization layer (x86's `fl4…V` over `fl4…`): the Stage-2, high-window and VCPU hooks are
inline in `fl4DecodeInvocation`, `fl4ArchDecodeInvocation` and `fl4FinaliseCap`, and the Ext also carries FL4
differences that need no extension object. So P3x has two tiers.

**Tier A (proved: `Ext/P3xBase`, `P3xDecode`, `P3xHooks`, `P3xTop`; 0 sorry, axioms propext / Classical.choice /
Quot.sound).** On `NoExtObjects σ` (no `ext` or VCPU object, no thread bound to or running a VCPU, none `runningVM`,
no current VCPU) and caps that are not extension caps (`IsExtCap`; `NoExtCaps` supplies this):

| theorem | says |
|---|---|
| `fl4FinaliseCap_eq` | `fl4FinaliseCap = finaliseCap` on a non-extension cap (a thread cap needs its TCB; the thread hook `fl4CancelRun` / `fl4VcpuEndRun` does nothing, `threadHook_noExt`) |
| `fl4ArchDecodeInvocation_{plain,asidPool,vsRoot,pt,frame}` | the arch decode is l4v's `arch_decode_invocation`, off the labels of X3 / B4 |
| `fl4DecodeInvocation_plain`, `fl4DecodeTcbInvocation_{spec,configure,setSpace}` | the top-level decode is l4v's `decode_invocation` (endpoint, notification, reply, IRQ handler, domain, scheduling context, CNode; thread caps off X2 / X3) |
| `fl4DecodeInvocation_arch`, `fl4DecodeInvocation_thread` (`Ext/P3xTop`) | the top-level decode is l4v's `decode_invocation` **case by case, not as one closed equation**: for an arch cap, `_arch` reduces it to the arch decode and takes the per-label equality `fl4ArchDecodeInvocation_*` as its hypothesis `h` (the arch-cap case is listed on its own); for a thread cap, `_thread` reduces it to the TCB decode (`fl4DecodeTcbInvocation_*`, hypothesis `h`). The cases are composed from `_plain`, `_arch` and `_thread`; there is no single top-level equation over all caps |
| `fl4DecodeUntypedInvocationVirt_noExt` | off the retype gate X1, l4v's untyped decode with FL4's object sizes (B2) |
| `fl4PerformInvocation_spec` | every invocation outside `PerformSubst` is performed by the ported `perform_invocation` |
| `fl4InvokeUntypedA64_eq` | off a retype to `ArmVcpu`, `vcpu::init` does nothing |
| `fl4VcpuCheck_not_runningVM`, `fl4BoundSchedGuard_noExt`, `fl4VgicMaint_noExt`, `fl4VppiEvent_noExt`, `fl4ActivateState_eq` | the guest and entry hooks do nothing (the `runningVM` arm of the activation is unreachable) |

**Kernel-level `NoExtObjects ∧ NoExtCaps` preservation** (x86 VIRT-PLAN.md §11 R7), **stage V1 proved** (`Fl4ProofsA64/P3/ExtPres{Core,Inst,E,Fin,Rec,Del,Top,Wit}A`, not a conjunct of any P3 record): `NE σ` is `NoExtObjects σ ∧ NoExtCaps σ` (`NE_iff`); FL4's finalisation (`fl4FinaliseCap_ok`), `rec_del` (`fl4RecDel_noExt`, induction on the least fixed point), `cap_delete` and `cap_revoke` (`fl4CapRevoke_noExt`) keep it, the callees of `finalise_cap` being covered by a `PresR`-style calculus (`PI NeR`, `pie`); it is inhabited at `w1`'s state (`w1_noExt`). **Closed (V2): the whole kernel step** (`Fl4ProofsA64/P3/ExtPres{Krn,Facts,Wit2}A`): `epf_callKernel_closed` (`ExtPresFactsA`) shows every outcome of `fl4CallKernel` on any event keeps `NE` from `NE σ` and the retype gate `epk_Gate σ` alone, the syscall arm through `epk_entry_ne` (`ExtPresKrnA`) with the decode carry `epf_decCarry`. The gate is **not** an invariant: `NoExtObjects` is not an invariant of the unrestricted kernel, because a Retype to type 14 `ArmHighVSpace` succeeds even without virtualization (and to 13 / 12 with it), so `epk_Gate σ` (the first message register of the current thread is not an `Untyped` / VCPU / `ext` type, `{0, 12, 13, 14}`; l4v `OffExtRetype`) is a premise [S] on every state the theorem is applied to; it is not discharged for a state reached after an arbitrary retype.

**Tier B (exceptions; documentation, no new proof).** Where FL4 differs from l4v even with no extension object.
Tier A's exceptions (routes that exist without an extension object, the analogue of x86's three) first:

| id | exception | l4v / FL4 | status |
|---|---|---|---|
| X1 | retype gate: object type 14 (`ArmHighVSpace`) is created even when `fl4A64Virt = false`; 13 (Stage-2 VSpace) and 12 (VCPU) when virtualization is on; 12 is refused when it is off (also B5) | l4v: 13 / 14 `InvalidArgument 0` | new; `ExtRetypeGate` parameterises `fl4DecodeUntypedInvocationVirt_noExt`; `NoExtObjects` does **not** follow from `¬ virt` as on x86 |
| X2 | `TCBSetHighVSpace` on a thread cap without a high-window extra cap | FL4 `TruncatedMessage` / `InvalidCapability 1`; l4v `IllegalOperation` (label unknown) | new |
| X3 | FL4-only labels with an FL4 decoder on non-extension caps: `TCBReadFPU`, `TCBWriteFPU`, `TCBSetTimer`, `TCBSetPACKeys`, `TCBSetFlags`, `ARMPageDeriveSubframe`, `ARMPageTestAndClearAccessed` (plain frame), `ARMIRQIssueIRQHandlerTriggerCore`, `GetMSI` | FL4 answers; l4v `IllegalOperation` | labels in `Ext/Label`; now explicit |
| B1 | label numbering (`fl4LabelOf`, `specLabelWord`): every theorem is relative to the translation | — | known |
| B2 | 4 KiB TCBs (`fl4ObjBitsApi`: retype of a TCB, alignment, `NotEnoughMemory`, free index); `Zombie r None 7` vs 5: a thread delete runs two more null-slot steps of `rec_del` (a different preemption-point and zombie-count trace, same final state) | `Ext/TcbSize`, `finalise_cap` hook | size known; trace consequence new |
| B3 | `userVtop` = 2^47 − 1 (not `pptrUserTop`), `decode_vs_inv_flush`'s bound | gen 7 / 8 | known |
| B4 | EL1 cache maintenance `decodeFl4VsInvFlush` / `decodeFl4FrInvFlush` | EL2 path in l4v | known (gen 33) |
| B6 | IRQControl (`GetTrigger` routes the SPI to core 0), `fl4ArchMaskIrqSignal` (masks on GICv3; `_eq_l4v` needs `config_ARM_GIC_V3 = false`) | `Ext/IrqControl`, `Ext/IrqSignal` | known |
| B7 | scheduling-context budget, release time, SchedControl `ConfigureFlags` (`_eq_l4v` under `hlimit hmin hcap hconv htime`); Reply refill sufficiency and timeout consumed time; FL4's fault reply `fl4SanitiseRegister` | `Ext/SchedBudget`, `Reply`, `FaultReply` | known |
| B8 | entry: `FaultIP := NextIP − 4` on a syscall, the 64-bit `esr` (`fl4VmFault_eq_masked` needs `esr &&& mask 32 = esr`), `fl4NativeSyncFault`; **[S] EC = 0** (FL4 `VCPUFault`, l4v user exception), **[S] ESR width** (`hw32`) | `Ext/Entry`, `GuestTrap` | known |
| B9 | `Ext/SchedTail` (local scheduler), split below | — | new split |
| B10 | VGIC list register, `eisr = 0` (`fl4VgicMaint`): only with a bound VCPU, so it is Tier A when `NoExtObjects` | `Ext/GuestTrap` | known [S] |

**B9 split.** Inert without FL4 timer calls (an empty timer tree and no custom timer: `earliest = 0`, so `fl4Deadline`'s
`earliest` clause and the timers that fire before release-queue processing do nothing; the reprogram decision
`fl4KeepsDeadline` / `fl4ProgrammedDeadline` is the hardware compare value, not abstract state; root writes observed at
execution and FPU / VCPU changes at return have no abstract effect without a VCPU). The **intentional seL4-callable deltas**
are two: (i) YieldTo completion before the activation of every thread state (`fl4ActivateThread` runs
`fl4CompleteYieldTo`, FL4's tick-to-µs conversion, before the state dispatch; equal to `activateThread` when the thread
has no YieldTo and the conversions agree: `completeYieldToWith_eq_l4v`, `fl4ActivateState_eq`); (ii) the bounded domain
schedule (`fl4NextDomainIndex`: the advance is compared with the allocation limit before the zero-duration sentinel
restarts at `domainStartIndex`, where l4v's `next_domain` wraps at the schedule's length).
