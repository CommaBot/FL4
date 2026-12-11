import Fl4ProofsA64.P1.S1aActClose
import Fl4ProofsA64.P1.S1aActUtEntD
import Fl4ProofsA64.P1.S1aActUtInvRun
import Fl4ProofsA64.P1.S1aActExitNS
import Fl4ProofsA64.P1.S1aActEntVg
import Fl4ProofsA64.P1.S1aActEntRun
import Fl4ProofsA64.P1.S1aActRunSA
import Fl4ProofsA64.P1.S1aActReplyEpD
import Fl4ProofsA64.P1.S1aEntryW30S5Ent
import Fl4ProofsA64.P1.S1aActUserR
import Fl4ProofsA64.P1.S1aActVppiW31
import Fl4ProofsA64.P1.S1aActExh
import Fl4ProofsA64.P1.S1aActIntrExh
import Fl4ProofsA64.P1.S1aActNsExh
import Fl4ProofsA64.P1.S1aActIdleExh
import Fl4ProofsA64.P1.S1aActUserVc
import Fl4ProofsA64.P1.S1aActTrapExit
import Fl4ProofsA64.P1.S1aActFast
import Fl4ProofsA64.P1.S1aActRunExh
import Fl4ProofsA64.P1.S1aActVppiExh
import Fl4ProofsA64.P1.S1aActScEnt
import Fl4ProofsA64.P1.S1aActEntTcb
import Fl4ProofsA64.P1.S1aActEntFail

/-!
P1 (aarch64, Wave 30 slot 5 / Wave 31): **runs over the syscall entries (exhausted-budget one included), the eight non-syscall entries and the reply-receive entries.**

`S1aActClose` (Slot 1) closes `S1aExitState` under "user step; syscall entry" for the covered syscalls (`S1aEntryOK`, `S1aRun`). This file adds the
interrupt, user-exception, VM-fault, VCPU-fault, vGIC-maintenance, vPPI-event, VCPU-run-exit and VPPI-run-exit entries (S1aActExitNS, S1aActEntVg,
S1aActEntRun, S1aActVppiW31), the exhausted-budget syscall entry (S1aActExh), the `TRAP_SYSCALLS` syscall entries (S1aActTrapExit), the insufficient-budget interrupt and fault entries (S1aActIntrExh, S1aActNsExh, S1aActIdleExh) and the
`ReplyRecv` / `NBSendRecv` / `NBSendWait` entries with an Endpoint-send or a Reply-cap first phase (S1aActReplyEpD, Slot 2):

* **`S1aStepAny … extra slot s s'`**: `s'` is reached from `s` by one entry — a covered syscall (`S1aEntryOK`), an exhausted-budget syscall, a `TRAP_SYSCALLS` syscall (either budget), one of the eight non-syscall entries (`intr`, `userExc`, `vmFault`, `vcpuFault`, `vgicMaint`, `vppiEvent`, `vcpuRunExit`, `vcpuRunVppi`; six of them also with an insufficient budget, below), or
  one of the two reply-receive entries — with that entry's per-run premise (the fault entries' premise is the interrupt entry's plus
  `stA cur ≠ TS_RUNNING_VM`: `CanBlock` and `stA cur ≠ TS_INACTIVE` after `update_timestamp` come from `CurRun`).
  `userExc` / `vmFault` / `vcpuFault` / `vgicMaint` require `stA cur ≠ TS_RUNNING_VM`, so they do not cover events taken while the current thread is in an
  `ARMVCPURun` guest. In `fl4-kernel-aarch64/src/entry.rs` that case does not call these handlers: `fl4_entry_vcpu_run` goes to `handle_vcpu_run_exit`
  (guest faults and VGIC maintenance: `vcpuRunExit`), `handle_interrupt_entry` (`intr`) or `handle_vcpu_run_vppi` (`vcpuRunVppi`); `vppiEvent` is the
  bound-VCPU path of `fl4_entry` only. `recvF` (the receive entries, cap-fault arm included, no arm condition) is part of `sys`.
  `sysExhausted` (S1aActExh): any syscall number in range on the insufficient-budget branch (no arm condition; threads with a timeout handler included).
  All premises of `exh.exit` hold together at `S2` (`s2_exh`, S1aActExhS2): that is an empty budget (`sl = 0`), a different parameter choice from the
  `MIN_BUDGET ≤ sl` assumed by other `S2` theorems.
  `sysFast` (S1aActFast, Wave 32 slot 1): every other entry theorem and constructor here is `fast = false` (`handle_syscall_general`); `fast = true` (`handle_syscall_fast`: the
  fastpath misses, or hits `reply_recv` / the fault fastpath) is reduced once to the general run by W16's `syscall.syscall.fast_of_general`. `hgen` (the general run ends in an exit state) is a
  semantic premise: the coverage is that of the general entries × `FastPre`, no independent coverage. New per-run premises `FastPre` [V?] (its witness is vacuous: `Yield` does not enter the reply fast path, so `rr` holds by the absence of a reply cap, and the hit branch has no witness) and [P] `StoreTotal`, `StoreExt`.
  `StoreExt bst` holds (`S1aActFastWit.storeExt_bst`, from `BootWit.bs_ext`: `BS` keeps only the aligned words), and `FastPre` holds at `S2` for
  `Yield` (`s2_fastPre_yield`, S1aActFastS2; its `rr` field vacuously, there being no reply cap): `s2_yield_fast_decline` is the declining
  `fast = true` entry. No fast-path hit (`reply_recv`) has a witness.
  `sysTrap` / `sysTrapExh` (S1aActTrapExit, Wave 32 slot 1): a syscall with `TRAP_SYSCALLS` set takes `unknown_syscall_fault` whatever the number, with a sufficient / an
  insufficient budget; the flag word is `≠ 0` there, so at `S2` (flags `= 0`) they have no witness [V?]. With `sys` and `sysExhausted`, the flag condition and `BudgetSuff` of a
  syscall entry are case splits, not premises; what is left of each run's premise is the arm condition, `SysPlace` and [J] `RunVcpuInv` after `update_timestamp`, and the way the
  entry was taken (`nvm`, `idle ≠ cur`).
  The receive phase of the two reply-receive entries is covered on every arm (`handle_recv.allArms`).
  Other single steps from `S2` than the `Yield` of `s2_run_exists` (S1aActCloseS2): `s2_exh`, `s2_recv_closed` (`Recv`, S1aActRecvS2W31) and, for the
  premise of `S1aEntryOK.unkVm`, `s2_unkVm` (S1aActVmWit). No concrete run of two or more entries is shown.
* **`S1aStepAny.exit`**: from an entry state, one such entry ends in an exit state.
* **`S1aRunG … g s g' s'`** (`S1aRunK … s s'`: its case `g' = g`, with the quantities as parameters): `g`, `g'` (`S1aG`: heap, object sets, level maps,
  type predicate) describe the objects at `s` and at `s'`. A step, then any number of "user step; step". The user step is a frame write as in `S1aRun` (`idle ≠ cur`, [W] `hW`, `WritesIn`,
  the next entry's own `SysPlace` after it) followed by [W] `UserRegs` (S1aActUserR): any finitely many writes to saved registers `r < 37` of threads of
  the heap (so also the guest's on a trap from `TS_RUNNING_VM`), followed by [W] `UserVcpu` (S1aActUserVc): any finitely many writes to the VCPU objects' words at
  offsets in `[64, 4096)` (what `record_exit_regs`, `save_vgic`, `nvhe_post_exit` and `sync_exit_hcr` write on a VM exit, all before the kernel entry, through `vcpu + 0x40 + 8·idx`;
  the guest's register image written while a guest runs is therefore inside the user step); the next entry starts from the state after them. `UserVcpu.refl` keeps every run without a VCPU write. At `S2` `Vc = ∅`: no non-trivial `UserVcpu` has a concrete witness. Constructor `intrExit`: an interrupt entry taken directly from the previous exit state, with no
  user step and no `idle ≠ cur` (**`S1aExitState.intr`**), so the relation has a step for an interrupt entry after an exit that switched to the idle thread
  (`fl4_kernel_irq` of `fl4-kernel-aarch64/src/entry.rs`, its serial path; the idle loop saves no registers). Its per-run premise (`BudgetSuff`, `SysPlace`,
  [J] `RunVcpuInv` after `update_timestamp`) is that of `S1aStepAny.intr` and is instantiated at no concrete state [V?]; whether `BudgetSuff` can hold
  when the current thread is the idle thread was not checked. **Insufficient budget** (Wave 32): `intrExh` / `intrExhExit` (`handle_interrupt_entry` after `update_timestamp` with `¬ BudgetSuff`: `check_budget` charges the
  budget, timeout fault included, and the interrupt is still handled; S1aActIntrExh) and `userExcExh` / `vmFaultExh` / `vcpuFaultExh` (`budget_ok` false, only `finish` runs;
  S1aActNsExh). Their per-run premises are instantiated at no concrete state [V?]. `intrExhExit` takes `idle ≠ cur` at the previous exit state; `intrExhIdleExit` (S1aActIdleExh, Wave 32 slot 2) takes `idle = cur` there and, in its per-run premise, the [S] `IdleSk`
  (when idle is current: its `STATE` is not runnable and the current SC is its `SC` field; `charge_budget` skips the accounting for `idle_sc` and runs `end_timeslice` only for a schedulable
  thread; the initial refill of the idle SC was not checked). `IdleSk` is not an invariant of the chain; its witnesses are `boot_idleSk` (S1aActIdleWit: the boot state, idle = cur) and the trivial case `idle ≠ cur`. `vcpuRunExitExh` / `vcpuRunVppiExh` (S1aActRunExh, S1aActVppiExh, Wave 32 slot 1): the two VM-exit entries with `¬ BudgetSuff` after `complete_run` (the guest's exit is saved and the budget is
  then insufficient). **Not covered**: `vgicMaint`, `vppiEvent` and `debug`-type entries with an insufficient budget (a guest's vGIC / vPPI events go through `vcpuRunExit` / `vcpuRunVppi`; the native `vgicMaint` /
  `vppiEvent` paths are taken only when a non-VM thread receives them). The other entries (`intr`, `intrExit`, `userExc`, `vmFault`, `vcpuFault`, `vgicMaint`, `vppiEvent`, `vcpuRunExit`, `vcpuRunVppi`) each
  take a `BudgetSuff` premise (after `update_timestamp`, or after `complete_run` for the two `vcpuRun*` constructors).
* **`S1aRunG.exit`**: from an entry state, every run ends in an exit state of the quantities `g'` it ends with (induction on the run);
  **`S1aRunK.exit`** is its case `g' = g`. The quantities change only through `S1aStepG.utRetype` (an Endpoint or Notification
  `Retype`), which `first` and `next` may take.
  **`S1aRunG` is the run relation; `S1aRunK` is its fixed-heap case (a definition, with `first` / `next` / `intr…` as lemmas), kept so that the earlier
  statements read as before. New constructors are added to `S1aRunG` only**, so a statement over `S1aRunK` says nothing about a run that ends with another `g'`.
* **`s2_run_exit`**: every run from the concrete state `S2` (`s2_entryState`) ends in an exit state; no premise besides the run itself.

**Named premises `[S]` (four, each inside the per-run premise `hpre` of one constructor)**: `intrExhIdleExit` takes `IdleSk` (above). `tcb` (its `TcbArm.ssp`) takes `NullOrEp` of the old fault-handler slot and `SnMcp` (below). `schedCtl` takes `hsz` (below). `vppiEvent` takes either
`vcpu.handle_vppi_event ⦃ SchedAct ∧ RunVcpuInv ⦄` at the state after `update_timestamp` ([S], kept so that the premise only weakened) or
`stA cur ≠ TS_RUNNING_VM` there (no `[S]`, S1aActVppiW31). The `replyRecv` constructor (Reply-cap first phase) no longer takes `TlcHook`: the timeout-fault tail of the
reply keeps `BXI`, `PC` and `RunVcpuInv` by `bxiPCC` (S1aActTlcCc, Wave 32 slot 1). `schedCtl` (W36 slot 4: `Send` / `NBSend` / `Call` of `SchedControl_ConfigureFlags`, S1aActScEnt: the exit chain is over some set of active SCs (existentially quantified, as in the exit state `S1aExitState`; for an SC of the heap membership is decided by the state's `refill_max` word); per-run premise `ScArm`: [J] `cpu ∈ Cs`, **[S] `hsz`** (an SC cap's recorded size is the object's size in the heap)). `replyRecvEp` (Endpoint-send first phase), `tcb` (W36 slot 2: `Send` / `NBSend` / `Call` of a TCB-family arm, S1aActEntTcb: the gate is the named inductive `TcbGate`, the per-run premise the named inductive `TcbArm` — one constructor per arm, each arm's per-run conditions inside its own arm predicate: `WriteRegisters` (`WriteRegsArm`) and `Configure` over `Null` old slots with a zero buffer address (`CfgArm`); **[V?]**: no state is shown to satisfy either arm's premise yet (the main line's steps 6 and 5 are to give them); the **[P]** field `hP : ∃ hPl : ArchPlat ar, n = hPl.ipa` is what the arms over the IS / Configure chain (at `hPl.ipa`) need; every `tcb` step gives it, also a `WriteRegisters` step), `vcpuRunExit` (S1aActRunSA), `vcpuRunVppi` and the
other constructors have none.
  `invFail` (S1aActEntFail, W36): a `Send` / `NBSend` / `Call` that FAILS (cap lookup, extra-cap lookup, or a decode `Err` other than `Preempted`; per-run premise
  `InvFail`). It does not cover a successful invocation of a type or label without an arm, a decode that returns `Preempted`, a failing send phase of
  `ReplyRecv` / `NBSendRecv` / `NBSendWait`, a caller in `TS_RUNNING_VM`, or a decode `Err` on the x86-only cap kinds `PageDirectory`, `Pdpt`, `IoPortControl`,
  `IoPort`, `TdxControl`. [P] `hCs`, `numNodes = 1` (single core). Witnesses (S1aActEntFailS2): `s2_nullSend_fail` (a decode `Err` on a `Null` cap) and
  `s2_lookupFail_fail` (a lookup failure, through `handle_fault`); the failed-`Call` and arch-cap branches have none [V?].

**Witnesses at `S2`** (the per-run premises are otherwise instantiated at no concrete state [V?]): the six budget-sufficient non-syscall entries `s2_ns_closed` (S1aActNsS2,
Wave 32 slot 4); the insufficient-budget `intrExh`, `userExcExh`, `vmFaultExh`, `vcpuFaultExh` (`s2_nsExh`, `s2_intrExh_run`: a run whose first step is `intrExh`, S1aActIntrExhS2).

**Premises**: [P] `P0.ArchTotal` (`ar1_total` at `S2`); [J] `RunVcpuInv` (inside the states); [W] `hW`, `UserRegs` and `UserVcpu`; the `utRetype`
step: [P] `KTab` and `hRet` (`UtRetHook`) [V?], no witness in this file; each entry's per-run premise (those of the
non-syscall and reply-receive entries are not instantiated at a concrete state anywhere); the `[S]` above. Not covered: `SysDebugNameThread`, FPU-area
writes and writes to the VCPU objects' words below offset 64. The full list is in `DESIGN.md` §9.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

/-- **The quantities of a run that object creation can change**: the first and last index of `S1aRunK` (module docstring). Every set, level map and
type predicate of `S1aEntryState` that speaks of kernel objects is a field, so a creation that changes one of them is a new value, not a new parameter. -/
structure S1aG (S : Type _) where
  H : Heap
  Cs : Set U64
  OS : Set U64
  Vc : Set U64
  Uq : Set U64
  Pt : Set U64
  Pp : Set U64
  Tb : Set U64
  Hr : Set U64
  Te : Set U64
  U : Set U64
  Lv : U64 → Nat
  bits : U64 → Nat
  Ty : S → Prop

/-- The `S1aG` of the given quantities (the one positional constructor; call sites outside this file use it or `{ g with … }`). -/
abbrev S1aG.of {S : Type _} (H : Heap) (Cs OS Vc Uq Pt Pp Tb Hr Te U : Set U64) (Lv bits : U64 → Nat) (Ty : S → Prop) : S1aG S :=
  { H := H, Cs := Cs, OS := OS, Vc := Vc, Uq := Uq, Pt := Pt, Pp := Pp, Tb := Tb, Hr := Hr, Te := Te, U := U, Lv := Lv, bits := bits, Ty := Ty }

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq U Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **One entry: a covered syscall, an exhausted-budget syscall, one of the eight non-syscall entries (six also with an insufficient budget) or a reply-receive entry** (module docstring; `[S]` in one disjunct of `vppiEvent`'s `hpre`). -/
inductive S1aStepAny {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (H : Heap)
    (Cs OS Vc Uq Pt Pp Tb Hr Te Kt U : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop)
    (Ty : S → Prop) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) : S → S → Prop
  | sys {s s' : S} {a a' : A} {number : Std.I64} {r}
      (k : S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a number)
      (e : syscall.syscall st ar s a number false = ok (r, s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | sysExhausted {s s' : S} {a a' : A} {number : Std.I64} {r}
      (hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX)
      (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
        obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
          obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
            sched.update_timestamp st ar s1 a ⦃ s2 a2 => ¬ BudgetSuff st ar s2 a2 ⦄ ⦄ ⦄ ⦄)
      (e : syscall.syscall st ar s a number false = ok (r, s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | sysTrap {s s' : S} {a a' : A} {number : Std.I64} {r}
      (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
        obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
          obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) ≠ 0#u64 ∧
            obj.Tcb.reg st (L.curW s) s1 layout.reg.X8 ⦃ _x8 =>
              sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
                SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ RunVcpuInv st H.tcbs s2 ⦄ ⦄ ⦄ ⦄ ⦄)
      (e : syscall.syscall st ar s a number false = ok (r, s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | sysTrapExh {s s' : S} {a a' : A} {number : Std.I64} {r}
      (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
        obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
          obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) ≠ 0#u64 ∧
            obj.Tcb.reg st (L.curW s) s1 layout.reg.X8 ⦃ _x8 =>
              sched.update_timestamp st ar s1 a ⦃ s2 a2 => ¬ BudgetSuff st ar s2 a2 ⦄ ⦄ ⦄ ⦄ ⦄)
      (e : syscall.syscall st ar s a number false = ok (r, s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | sysFast {s s' : S} {a a' : A} {number : Std.I64} {r : Bool}
      (hS : P0.StoreTotal st) (hX : StoreExt st) (hP : Fl4ProofsA64.P1.FastPre (L := L) ar s a number)
      (hgen : syscall.syscall st ar s a number false ⦃ _ s' _ =>
        S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄)
      (e : syscall.syscall st ar s a number true = ok (r, s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | vcpuRunExitExh {s s' : S} {a a' : A} {stop w1 w2 w3 : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
        vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 => ¬ BudgetSuff st ar s2 a2 ⦄ ⦄)
      (e : syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | vcpuRunVppiExh {s s' : S} {a a' : A} {irq : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
        ∀ s2, (s2 = s1 ∨ s2 = L.wr s1 (core.num.U64.wrapping_add (L.mem s1 (core.num.U64.wrapping_add (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED)
            (L.mem s1 (core.num.U64.wrapping_add (L.mem s1 (core.num.U64.wrapping_add (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64)) →
          machine.Store.cur_cpu st s2 ⦃ c => layout.irq.of irq c ⦃ i3 => machine.Arch.mask_irq ar a1 i3 true ⦃ a2 =>
            vcpu.complete_run st ar s2 a2 (L.curW s1) fl4_abi.consts.vcpu_run_stop.VPPI irq 0#u64 0#u64 ⦃ s3 a3 =>
              ¬ BudgetSuff st ar s3 a3 ⦄ ⦄ ⦄ ⦄ ⦄)
      (e : syscall.handle_vcpu_run_vppi st ar s a irq = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | intr {s s' : S} {a a' : A} {irq : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄)
      (e : syscall.handle_interrupt_entry st ar s a irq = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | intrExh {s s' : S} {a a' : A} {irq : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄)
      (e : syscall.handle_interrupt_entry st ar s a irq = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | userExcExh {s s' : S} {a a' : A} {number code : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
        L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄)
      (e : syscall.handle_user_exception st ar s a number code = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | vmFaultExh {s s' : S} {a a' : A} {addr code : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
        L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄)
      (e : syscall.handle_vm_fault st ar s a addr code = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | vcpuFaultExh {s s' : S} {a a' : A} {hsr : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
        L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄)
      (e : syscall.handle_vcpu_fault st ar s a hsr = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | userExc {s s' : S} {a a' : A} {number code : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
        L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄)
      (e : syscall.handle_user_exception st ar s a number code = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | vmFault {s s' : S} {a a' : A} {addr code : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
        L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄)
      (e : syscall.handle_vm_fault st ar s a addr code = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | vcpuFault {s s' : S} {a a' : A} {hsr : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
        L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄)
      (e : syscall.handle_vcpu_fault st ar s a hsr = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | vgicMaint {s s' : S} {a a' : A} {eisr : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
        L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄)
      (e : syscall.handle_vgic_maintenance_entry st ar s a eisr = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | vppiEvent {s s' : S} {a a' : A} {irq : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
        (vcpu.handle_vppi_event st ar s1 a1 irq ⦃ s3 _ => SchedAct st s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ ∨
          L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM) ⦄)
      (e : syscall.handle_vppi_event_entry st ar s a irq = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | vcpuRunExit {s s' : S} {a a' : A} {stop w1 w2 w3 : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
        vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 =>
          BudgetSuff st ar s2 a2 ⦄ ⦄)
      (e : syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | vcpuRunVppi {s s' : S} {a a' : A} {irq : U64}
      (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
        ∀ s2, (s2 = s1 ∨ s2 = L.wr s1 (core.num.U64.wrapping_add (L.mem s1 (core.num.U64.wrapping_add (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED)
            (L.mem s1 (core.num.U64.wrapping_add (L.mem s1 (core.num.U64.wrapping_add (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64)) →
          machine.Store.cur_cpu st s2 ⦃ c => layout.irq.of irq c ⦃ i3 => machine.Arch.mask_irq ar a1 i3 true ⦃ a2 =>
            vcpu.complete_run st ar s2 a2 (L.curW s1) fl4_abi.consts.vcpu_run_stop.VPPI irq 0#u64 0#u64 ⦃ s3 a3 =>
              BudgetSuff st ar s3 a3 ⦄ ⦄ ⦄ ⦄ ⦄)
      (e : syscall.handle_vcpu_run_vppi st ar s a irq = ok (s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | replyRecvEp {s s' : S} {a a' : A} {number : Std.I64} {rg : U64} {blk rep : Bool} {r}
      (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
        (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
        (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
      (hpre : ∀ (Ac Ub : Set U64), S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s →
        obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
          obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
            obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
              sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
                RrQG st ar H Cs OS U Ac extra slot (fun s c => SnDecE st H Cs OS U Ac s c) (fun s c => EpArm st s c) rg blk rep s2 a2 ⦄ ⦄ ⦄ ⦄)
      (e : syscall.syscall st ar s a number false = ok (r, s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | replyRecv {s s' : S} {a a' : A} {number : Std.I64} {rg : U64} {blk rep : Bool} {r}
      (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
        (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
        (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
      (hpre : ∀ (Ac Ub : Set U64), S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s →
        obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
          obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
            obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
              sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
                RrQG st ar H Cs OS U Ac extra slot (fun s c => RrDec st H Cs OS U Ac s c) (fun _ _ => True) rg blk rep s2 a2 ⦄ ⦄ ⦄ ⦄)
      (e : syscall.syscall st ar s a number false = ok (r, s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | schedCtl {s s' : S} {a a' : A} {number : Std.I64} {blk : Bool} {r}
      (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false) ∨
        (number = fl4_abi.syscall.SysCall ∧ blk = true))
      (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : S1aPre st ar s a (S1aCapArm st (ScArm st H Cs)))
      (e : syscall.syscall st ar s a number false = ok (r, s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | tcb {s s' : S} {a a' : A} {number : Std.I64} {blk : Bool} {r}
      (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa)
      (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false) ∨
        (number = fl4_abi.syscall.SysCall ∧ blk = true))
      (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : S1aPre st ar s a (S1aCapArm st fun s c => TcbArm st H s c))
      (e : syscall.syscall st ar s a number false = ok (r, s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'
  | invFail {s s' : S} {a a' : A} {number : Std.I64} {blk call : Bool} {r}
      (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true ∧ call = false) ∨
        (number = fl4_abi.syscall.SysNBSend ∧ blk = false ∧ call = false) ∨
        (number = fl4_abi.syscall.SysCall ∧ blk = true ∧ call = true))
      (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : S1aPre st ar s a (fun s2 a2 => InvFail st ar s2 a2 blk call))
      (hCs : ∀ c ∈ Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
      (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
      (e : syscall.syscall st ar s a number false = ok (r, s', a')) :
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s'

/-- **From an entry state, one entry ends in an exit state** (module docstring). -/
theorem S1aStepAny.exit (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s s' : S}
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (k : S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s') :
    S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' := by
  cases k with
  | sys k e =>
    have h := spec_of_eq (S1aEntryState.entry hA E k) e
    simpa only [WP.uncurry'_pair] using h
  | sysExhausted hmm nvm hpre e =>
    have h := spec_of_eq (syscall.syscall.exh.exit hA _ hmm E nvm hpre) e
    simpa only [WP.uncurry'_pair] using h
  | intr hpre e =>
    have h := spec_of_eq (syscall.handle_interrupt_entry.exit hA _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | sysTrap nvm hpre e =>
    have h := spec_of_eq (syscall.syscall.trap.exit hA _ E nvm hpre) e
    simpa only [WP.uncurry'_pair] using h
  | sysTrapExh nvm hpre e =>
    have h := spec_of_eq (syscall.syscall.trap.exh.exit hA _ E nvm hpre) e
    simpa only [WP.uncurry'_pair] using h
  | sysFast hS hX hP hgen e =>
    have h := spec_of_eq (syscall.syscall.fast.exit hS hA hX hP hgen) e
    simpa only [WP.uncurry'_pair] using h
  | vcpuRunExitExh hpre e =>
    have h := spec_of_eq (syscall.handle_vcpu_run_exit.exh.exit hA _ _ _ _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | vcpuRunVppiExh hpre e =>
    have h := spec_of_eq (syscall.handle_vcpu_run_vppi.exh.exit hA _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | intrExh hpre e =>
    have h := spec_of_eq (syscall.handle_interrupt_entry.exh.exit hA _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | userExcExh hpre e =>
    have h := spec_of_eq (syscall.handle_user_exception.exh.exit hA _ _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | vmFaultExh hpre e =>
    have h := spec_of_eq (syscall.handle_vm_fault.exh.exit hA _ _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | vcpuFaultExh hpre e =>
    have h := spec_of_eq (syscall.handle_vcpu_fault.exh.exit hA _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | userExc hpre e =>
    have h := spec_of_eq (syscall.handle_user_exception.exit hA _ _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | vmFault hpre e =>
    have h := spec_of_eq (syscall.handle_vm_fault.exit hA _ _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | vcpuFault hpre e =>
    have h := spec_of_eq (syscall.handle_vcpu_fault.exit hA _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | vgicMaint hpre e =>
    have h := spec_of_eq (syscall.handle_vgic_maintenance_entry.exit hA _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | vppiEvent hpre e =>
    have h := spec_of_eq (syscall.handle_vppi_event_entry.exitX hA _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | vcpuRunExit hpre e =>
    have h := spec_of_eq (syscall.handle_vcpu_run_exit.exitS hA _ _ _ _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | vcpuRunVppi hpre e =>
    have h := spec_of_eq (syscall.handle_vcpu_run_vppi.exit hA _ _ E hpre) e
    simpa only [WP.uncurry'_pair] using h
  | @replyRecvEp a _ number rg blk rep r hnum hpre e =>
    obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, -⟩ := E
    have h2 : syscall.syscall st ar s a number false ⦃ _ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ :=
      WP.spec_mono (syscall.syscall.replyRecvEp.entD hA a hnum D Pz hU (SchedAct.ofCurRun hC) (hpre Ac Ub D))
        fun r h => by
          obtain ⟨x, s', a'⟩ := r
          simp only [WP.uncurry'_pair] at h ⊢
          exact S1aExitState.ofEntD h
    have h := spec_of_eq h2 e
    simpa only [WP.uncurry'_pair] using h
  | @replyRecv a _ number rg blk rep r hnum hpre e =>
    obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, -⟩ := E
    have hp := hpre Ac Ub D
    have h2 : syscall.syscall st ar s a number false ⦃ _ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ :=
      WP.spec_mono (syscall.syscall.replyRecv.entD hA a hnum D Pz hU (SchedAct.ofCurRun hC) hp)
        fun r h => by
          obtain ⟨x, s', a'⟩ := r
          simp only [WP.uncurry'_pair] at h ⊢
          exact S1aExitState.ofEntD h
    have h := spec_of_eq h2 e
    simpa only [WP.uncurry'_pair] using h
  | @schedCtl a _ number blk r hnum nvm hpre e =>
    obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
    have h2 : syscall.syscall st ar s a number false ⦃ _ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ :=
      WP.spec_mono (syscall.syscall.schedCtl.entD hA a hnum D Pz hU hC ni nvm hRV hpre)
        fun r h => by
          obtain ⟨x, s', a'⟩ := r
          simp only [WP.uncurry'_pair] at h ⊢
          exact S1aExitState.ofEntD h
    have h := spec_of_eq h2 e
    simpa only [WP.uncurry'_pair] using h
  | @tcb a _ number blk r hP hnum nvm hpre e =>
    obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
    have h2 : syscall.syscall st ar s a number false ⦃ _ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ :=
      WP.spec_mono (syscall.syscall.tcb.entD hA hP a hnum D Pz hU hC ni nvm hRV hpre)
        fun r h => by
          obtain ⟨x, s', a'⟩ := r
          simp only [WP.uncurry'_pair] at h ⊢
          exact S1aExitState.ofEntD h
    have h := spec_of_eq h2 e
    simpa only [WP.uncurry'_pair] using h
  | @invFail a _ number blk call r hnum nvm hpre hCs h1 e =>
    obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
    have h2 : syscall.syscall st ar s a number false ⦃ _ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ :=
      WP.spec_mono (syscall.syscall.invFail.entD hA a hnum D Pz hU hC ni nvm hRV hpre hCs h1)
        fun r h => by
          obtain ⟨x, s', a'⟩ := r
          simp only [WP.uncurry'_pair] at h ⊢
          exact S1aExitState.ofEntD h
    have h := spec_of_eq h2 e
    simpa only [WP.uncurry'_pair] using h

/-- **The interrupt entry taken directly from an exit state** (no user step, no `idle ≠ cur`; module docstring). -/
theorem S1aExitState.intr (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (irq : U64)
    (E : S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, hSE, hsa, -, -⟩ := E
  refine WP.spec_mono (syscall.handle_interrupt_entry.entD hA a irq D hSE.2.2.2.2.1 hsa hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

/-- **The chain over a smaller user-frame set**: the `Ub`-dependent fields (`col`, `kc`) only say `∀ b ∈ Ub, …`. -/
theorem S1aChainD.subUb {Ub Ub2 Ac : Set U64} {s : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) (hsub : Ub2 ⊆ Ub) :
    S1aChainD st ar H Cs OS Vc Uq Ub2 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s :=
  { D with
    ch := { D.ch with
      col := { D.ch.col with
        kb := { D.ch.col.kb with ksU := fun b hb => D.ch.col.kb.ksU b (hsub hb) }
        nt := fun b hb => D.ch.col.nt b (hsub hb)
        pool := fun i h b hb => D.ch.col.pool i h b (hsub hb) }
      kc := { D.ch.kc with uf := fun b hb => D.ch.kc.uf b (hsub hb) } } }

/-- **One entry that may change the quantities** (module docstring): `S1aStepG … extra slot g s g' s'`. `same` is an entry of `S1aStepAny`, which keeps
`g`. `utRetype` is a `Send` / `NBSend` / `Call` on an Untyped cap whose `Retype` creates Endpoints or Notifications: it constrains the type **this run created** (`RtFam` (was `UtNtOK`),
inside `UtRetHook`: `nt = 2`, or `nt = 3` from an Untyped in the kernel window; [V?] no witness creates a Notification), not the type the user asked for; a `Retype` of any other type is not a step. Its per-run premises: [P] `KTab`, `hpre` (the entry's
prefix and arm) and `hRet` (`UtRetHook`) [V?]. A new entry that changes the quantities is a new constructor here, whatever its position in a run. -/
inductive S1aStepG {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A)
    (Kt : Set U64) (Re KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) : S1aG S → S → S1aG S → S → Prop
  | same {g : S1aG S} {s s' : S}
      (k : S1aStepAny st ar g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n ia ie K g.Ty extra slot s s') :
      S1aStepG st ar Kt Re KLv n ia ie K extra slot g s g s'
  | utRetype {g : S1aG S} {s s' : S} {a a' : A} {number : Std.I64} {blk : Bool} {r} {Arm : S → U64 → Prop} {Ca : A → Prop} {H' : Heap} {OS1 : Set U64} {q : S}
      {aligned nt us win : U64}
      (KT : KTab ar Kt KLv)
      (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false) ∨
        (number = fl4_abi.syscall.SysCall ∧ blk = true))
      (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : S1aPre st ar s a (fun s2 a2 => S1aCapArm st Arm s2 a2 ∧ Ca a2))
      (hRet : UtRetHook st ar g.H g.Cs g.OS g.Vc g.Uq ia ie g.U extra slot blk Arm Ca H' OS1 q aligned nt us win)
      (e : syscall.syscall st ar s a number false = ok (r, s', a')) :
      S1aStepG st ar Kt Re KLv n ia ie K extra slot g s
        { g with
          H := H', OS := s1aRtSlots OS1 false nt us aligned win,
          Hr := HvRt st (s1aRtSlots OS1 false nt us aligned win) q,
          U := rtUserSet g.U aligned nt us win }
        s'

/-- **From an entry state of `g`, one entry ends in an exit state of `g'`** (module docstring). -/
theorem S1aStepG.exit (hA : P0.ArchTotal ar) {g g' : S1aG S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s s' : S}
    (E : S1aEntryState st ar g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n ia ie K g.Ty extra slot s)
    (k : S1aStepG st ar Kt Re KLv n ia ie K extra slot g s g' s') :
    S1aExitState st ar g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te Kt g'.U g'.Lv Re g'.bits KLv n ia ie K g'.Ty s' := by
  cases k with
  | same k => exact S1aStepAny.exit hA E k
  | utRetype KT hnum nvm hpre hRet e =>
    obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
    -- `entD` wants aligned user-frame words, which the chain does not carry: it runs over the aligned part of `Ub`
    have D2 := D.subUb (Ub2 := {b | b ∈ Ub ∧ Aligned b}) (fun _ h => h.1)
    have h := spec_of_eq (syscall.syscall.utRetype.entD hA KT _ hnum D2 Pz hU hC ni nvm hRV hpre (fun _ h => h.2) hRet) e
    simp only [WP.uncurry'_pair] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, Ac', Ub', -, c⟩ := h
    exact ⟨⟨Ac', Ub', c⟩, h1, h2, h3, h4⟩

/-- **A run: entries separated by user steps, or an interrupt directly after an exit** (module docstring). `S1aRunG … g s g' s'`: from `s`, whose
objects are described by `g`, to `s'`, described by `g'`. `first` and `next` take one entry of `S1aStepG`, which may change the quantities
(an Endpoint or Notification `Retype`); the `intr…` constructors keep them. -/
inductive S1aRunG {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A)
    (Kt : Set U64) (Re KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop) : S1aG S → S → S1aG S → S → Prop
  | first {g g' : S1aG S} {s s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
      (hP : SysPlace st g.H g.Cs g.H.frame g.H.replies g.H.ntfns g.OS s extra slot)
      (k : S1aStepG st ar Kt Re KLv n ia ie K extra slot g s g' s') :
      S1aRunG st ar Kt Re KLv n ia ie K g s g' s'
  | next {g g1 g2 : S1aG S} {s s1 s2 s3 s4 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {W : Set U64}
      (prev : S1aRunG st ar Kt Re KLv n ia ie K g s g1 s1)
      (ni : L.idleW s1 ≠ L.curW s1) (hW : ∀ b ∈ W, b ∈ g1.Uq ∧ FrBw g1.H g1.OS b ∧ FrCw st g1.OS s1 b)
      (w : WritesIn st s1 s2 (fun b => b ∈ W)) (hP : SysPlace st g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS s2 extra slot)
      (u : UserRegs st g1.H.tcbs s2 s3) (uv : UserVcpu st g1.Vc s3 s4)
      (k : S1aStepG st ar Kt Re KLv n ia ie K extra slot g1 s4 g2 s') :
      S1aRunG st ar Kt Re KLv n ia ie K g s g2 s'
  | intrExit {g g1 : S1aG S} {s s1 s' : S} {a a' : A} {irq : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
      (prev : S1aRunG st ar Kt Re KLv n ia ie K g s g1 s1)
      (hpre : sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
        SysPlace st g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS s2 extra slot ∧ RunVcpuInv st g1.H.tcbs s2 ⦄)
      (e : syscall.handle_interrupt_entry st ar s1 a irq = ok (s', a')) :
      S1aRunG st ar Kt Re KLv n ia ie K g s g1 s'
  | intrExhIdleExit {g g1 : S1aG S} {s s1 s' : S} {a a' : A} {irq : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
      (prev : S1aRunG st ar Kt Re KLv n ia ie K g s g1 s1)
      (hid : L.idleW s1 = L.curW s1)
      (hpre : sched.update_timestamp st ar s1 a ⦃ s2 a2 => ¬ BudgetSuff st ar s2 a2 ∧
        SysPlace st g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS s2 extra slot ∧ RunVcpuInv st g1.H.tcbs s2 ∧ IdleSk st s2 ⦄)
      (e : syscall.handle_interrupt_entry st ar s1 a irq = ok (s', a')) :
      S1aRunG st ar Kt Re KLv n ia ie K g s g1 s'
  | intrExhExit {g g1 : S1aG S} {s s1 s' : S} {a a' : A} {irq : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
      (prev : S1aRunG st ar Kt Re KLv n ia ie K g s g1 s1)
      (ni : L.idleW s1 ≠ L.curW s1)
      (hpre : sched.update_timestamp st ar s1 a ⦃ s2 a2 => ¬ BudgetSuff st ar s2 a2 ∧
        SysPlace st g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS s2 extra slot ∧ RunVcpuInv st g1.H.tcbs s2 ⦄)
      (e : syscall.handle_interrupt_entry st ar s1 a irq = ok (s', a')) :
      S1aRunG st ar Kt Re KLv n ia ie K g s g1 s'

/-- **From an entry state, every run ends in an exit state of the quantities it ends with** (module docstring). -/
theorem S1aRunG.exit (hA : P0.ArchTotal ar) {g g' : S1aG S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s s' : S}
    (E : S1aEntryState st ar g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n ia ie K g.Ty extra slot s)
    (run : S1aRunG st ar Kt Re KLv n ia ie K g s g' s') :
    S1aExitState st ar g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te Kt g'.U g'.Lv Re g'.bits KLv n ia ie K g'.Ty s' := by
  revert E
  induction run with
  | first hP k => exact fun E => S1aStepG.exit hA ⟨E.1, hP, E.2.2⟩ k
  | next _ ni hW w hP u uv k ih =>
    exact fun E => S1aStepG.exit hA (S1aEntryState.userVcpu (S1aEntryState.userRegs (S1aExitState.user (ih E) ni hW w hP) u).1 uv).1 k
  | intrExit _ hpre e ih =>
    intro E
    have h := spec_of_eq (S1aExitState.intr hA _ _ (ih E) hpre) e
    simpa only [WP.uncurry'_pair] using h
  | intrExhIdleExit _ hid hpre e ih =>
    intro E
    have h := spec_of_eq (syscall.handle_interrupt_entry.exhI.exitX hA _ _ (ih E) hid hpre) e
    simpa only [WP.uncurry'_pair] using h
  | intrExhExit _ ni hpre e ih =>
    intro E
    have h := spec_of_eq (syscall.handle_interrupt_entry.exh.exitX hA _ _ (ih E) ni hpre) e
    simpa only [WP.uncurry'_pair] using h

/-- **A run over one fixed heap**: `S1aRunG` that ends with the quantities it starts with (module docstring). -/
def S1aRunK {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (H : Heap)
    (Cs OS Vc Uq Pt Pp Tb Hr Te Kt U : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop)
    (Ty : S → Prop) (s s' : S) : Prop :=
  S1aRunG st ar Kt Re KLv n ia ie K (S1aG.of H Cs OS Vc Uq Pt Pp Tb Hr Te U Lv bits Ty) s
    (S1aG.of H Cs OS Vc Uq Pt Pp Tb Hr Te U Lv bits Ty) s'

/-- `S1aRunG.first` over one fixed heap. -/
theorem S1aRunK.first {s s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
      (hP : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
      (k : S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s') :
    S1aRunK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s s' :=
  S1aRunG.first hP (S1aStepG.same k)

/-- `S1aRunG.next` over one fixed heap. -/
theorem S1aRunK.next {s s1 s2 s3 s4 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {W : Set U64}
      (prev : S1aRunK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s s1)
      (ni : L.idleW s1 ≠ L.curW s1) (hW : ∀ b ∈ W, b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s1 b)
      (w : WritesIn st s1 s2 (fun b => b ∈ W)) (hP : SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot)
      (u : UserRegs st H.tcbs s2 s3) (uv : UserVcpu st Vc s3 s4)
      (k : S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s4 s') :
    S1aRunK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s s' :=
  S1aRunG.next prev ni hW w hP u uv (S1aStepG.same k)

/-- `S1aRunG.intrExit` over one fixed heap. -/
theorem S1aRunK.intrExit {s s1 s' : S} {a a' : A} {irq : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
      (prev : S1aRunK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s s1)
      (hpre : sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ RunVcpuInv st H.tcbs s2 ⦄)
      (e : syscall.handle_interrupt_entry st ar s1 a irq = ok (s', a')) :
    S1aRunK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s s' :=
  S1aRunG.intrExit prev hpre e

/-- `S1aRunG.intrExhIdleExit` over one fixed heap. -/
theorem S1aRunK.intrExhIdleExit {s s1 s' : S} {a a' : A} {irq : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
      (prev : S1aRunK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s s1)
      (hid : L.idleW s1 = L.curW s1)
      (hpre : sched.update_timestamp st ar s1 a ⦃ s2 a2 => ¬ BudgetSuff st ar s2 a2 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ RunVcpuInv st H.tcbs s2 ∧ IdleSk st s2 ⦄)
      (e : syscall.handle_interrupt_entry st ar s1 a irq = ok (s', a')) :
    S1aRunK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s s' :=
  S1aRunG.intrExhIdleExit prev hid hpre e

/-- `S1aRunG.intrExhExit` over one fixed heap. -/
theorem S1aRunK.intrExhExit {s s1 s' : S} {a a' : A} {irq : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
      (prev : S1aRunK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s s1)
      (ni : L.idleW s1 ≠ L.curW s1)
      (hpre : sched.update_timestamp st ar s1 a ⦃ s2 a2 => ¬ BudgetSuff st ar s2 a2 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ RunVcpuInv st H.tcbs s2 ⦄)
      (e : syscall.handle_interrupt_entry st ar s1 a irq = ok (s', a')) :
    S1aRunK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s s' :=
  S1aRunG.intrExhExit prev ni hpre e

/-- **From an entry state, every run ends in an exit state** (module docstring). -/
theorem S1aRunK.exit (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s s' : S}
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (run : S1aRunK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s s') :
    S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' := by
  exact S1aRunG.exit hA E run

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

/-- **Every run from the concrete state `S2` ends in an exit state** (module docstring). -/
theorem s2_run_exit {s' : BS} (Re bits KLv : U64 → Nat) (n : U64)
    (run : S1aRunK bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv Re bits KLv n
      (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q (s2entK r mt sl uw Re bits) (witS r wNow mt sl uw) s') :
    S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv Re bits KLv n
      (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q (s2entK r mt sl uw Re bits) s' :=
  S1aRunK.exit Wit2.ar1_total (s2_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits KLv n) run

end

end Fl4ProofsA64.P3.Wit
