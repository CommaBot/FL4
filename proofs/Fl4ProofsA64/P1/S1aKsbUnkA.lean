/-
P1 (aarch64, Wave 19 slot 1, part A): **`syscall.syscall.unk.entK`: the out-of-range `syscall` (not `NameThread` / `VMEnter`) with the kernel base kept, without `[S] hksb`**.

* **`curreg_set.chainDK`**: a register write of the current thread keeps `S1aKD` and the placement (`curreg_set.chainD` + `obj.Tcb.set_reg.wrK` + `L.ksb_wr`).
* **`syscall.debug_syscall.chainDK`**: `syscall.debug_syscall.chainD` with the kernel base kept (`b = true`: `S1aKD`; `b = false`: the state kept).
* **`syscall.unknown_syscall_fault.chainK`**: `budget_ok.chainDK`, `faults.handle_fault.chainDK` and `finish.chainK`, ending in `S1aChain` and `L.ksb s' = L.ksb s`.
* **`syscall.handle_unknown_syscall.chainK`**: `handle_unknown_syscall.chain` with the kernel base kept (the `set_tls_base_self` arm inline).
* **`syscall.syscall.unkGen.chainK`**: the out-of-range `syscall` prefix (the `FAULT_IP` write, the `TRAP_SYSCALLS` test) once, over any handler: an internal combinator, whose handler
  premise `hh` is discharged by every exported `*.entK` (never left as a premise there).
* **`syscall.unknown_syscall_fault.entK`**: the statement of `unknown_syscall_fault.ent` with `hksb` dropped.
* **`syscall.syscall.unk.entK`**: the statement of `syscall.syscall.unk.ent` with `hksb` dropped.
(Wave 21, rule R: `curreg_set.chainDK`, `debug_syscall.chainDK`, `unknown_syscall_fault.chainK`, `handle_unknown_syscall.chainK` and `unkGen.chainK` now live in S1aEntrySysUnkA, where the `.chainD` / `.chain` are their corollaries.)
Named premises: [P] `P0.ArchTotal`; the per-run `UnkPre` fact of `unk.ent`; no [S] `hksb`, no new [J]/[W]; no undischarged `∀ σ` hook on the exported `*.entK`. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbD
import Fl4ProofsA64.P1.S1aKsbFin
import Fl4ProofsA64.P1.S1aEntrySysUnkA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 16000000 in
/-- **The out-of-range `syscall`'s `S1aStepEnt` without `[S] hksb`** (`unk.ent` with `hksb` dropped; `S1aStepEnt.ofChain` on `unkGen.chainK`). -/
theorem syscall.syscall.unk.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN2 : number ≠ fl4_abi.syscall.SysVMEnter)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPre st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.syscall.unkGen.chainK hA a hu D Pz
    (P := fun s1 => UnkPre st ar H Ac Cs OS extra slot number s1 a) hpre
    (fun hP D1 Pz1 => syscall.handle_unknown_syscall.chainK hA a number hN1 hN2 D1 Pz1 hP)) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

set_option maxHeartbeats 16000000 in
/-- **`syscall.unknown_syscall_fault`'s `S1aStepEnt` without `[S] hksb`** (`unknown_syscall_fault.ent` with `hksb` dropped; `S1aStepEnt.ofChain` on `.chainK`). -/
theorem syscall.unknown_syscall_fault.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      faults.handle_fault st ar s1 a1 (L.curW s1) (.UnknownSyscall number) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.unknown_syscall_fault st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.unknown_syscall_fault.chainK hA a number D hpre) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
