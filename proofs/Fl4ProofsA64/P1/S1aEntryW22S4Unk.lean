/-
P1 (aarch64, Wave 22 slot 4, part 2): **the out-of-range `syscall` witnesses of the entry theorem** (prefix `s2unk_`).

`syscall.syscall.unk.entK` and `syscall.syscall.unkTotal.entK` (`S1aKsbUnkA` / `S1aKsbUnkB`) at the concrete root-current state `S2 = witS r wNow mt sl uw` over `AR1`, for a number outside
`[SYSCALL_MIN, SYSCALL_MAX]` that is none of `SysDebugNameThread` / `SysVMEnter` / `SysSetTLSBase` (e.g. `0`). The per-run `UnkPre` fact is discharged:
* the prefix (`NEXT_IP` read, `FAULT_IP` write, `TRAP_SYSCALLS` test) is the identity at `S2` (`wit_faultIP_id`, `s2_flags0`), as in `s2_prefix`;
* `debug_syscall` declines (`debug_syscall.chainDK`: `b = false` keeps the state and arch state);
* `update_timestamp` returns `(S2, a1)` with a sufficient budget (`wit_budget_id`, `budgetSuff_of_restart`); `SysPlace` (`s2_sysPlace`), `CanBlock` (`s2_canBlock`), `STATE ≠ TS_INACTIVE` (`s2_rt_running`),
  `RunVcpuInv` (`s2_runVcpu_zero`) and the fault's `RunVcpuInv` (`s2_fault_rv`, the handler slot is `Null`).
`unkTotal` adds nothing: `UnkPre2`'s other two arms are vacuous at this number.

Named premises: [P] `Wit2.OpaqueWA`. Witness-parameter conditions (not [P]) as in `s2_prefix`. No [J]/[S]/[W], no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW22S4Flt
import Fl4ProofsA64.P1.S1aKsbUnkB
import Fl4ProofsA64.P1.S1aEntryW20S2Top

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r wNow mt sl uw
local notation "H1" => w1H KB IB 1
local notation "SL2" => (bwv (RRb + 64))

/-- **The entry prefix at `S2` without the budget update** (`UnkPre` sits behind the `TRAP_SYSCALLS` test): the `FAULT_IP` write is the identity. -/
theorem s2_pfx (Q : BS → Prop) (hQ : Q S2) :
    obj.Tcb.reg bst (bL.curW S2) S2 layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg bst (bL.curW S2) S2 layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags bst (bL.curW S2) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧ Q s1 ⦄ ⦄ ⦄ := by
  rw [tcb_reg_eqA]
  refine (WP.spec_ok _).2 ?_
  rw [ut_set_regA]
  refine (WP.spec_ok _).2 ?_
  have fid := wit_faultIP_id (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rw [fid, flags_ok, curW2]
  refine (WP.spec_ok _).2 ⟨?_, hQ⟩
  rw [s2_flags0 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)]
  first | simp | (apply UScalar.eq_of_val_eq; simp)

/-- **`UnkPre` at `(S2, a)`** for a number that is not `NameThread` / `VMEnter` / `SetTLSBase` (`[P] OpaqueWA`, witness-parameter conditions as `s2_prefix`). -/
theorem s2_unkPre (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) {number : Std.I64}
    (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN3 : number ≠ fl4_abi.syscall.SysSetTLSBase) :
    UnkPre bst AR1 (w1H KB IB 1) (w1H KB IB 1).scs (bootCs 1) (w1OS KB IB 1) witExtra SL2 number (witS r wNow mt sl uw) a := by
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  obtain ⟨a1, hb, hup⟩ := wit_budget_id (c0 := WitMsg.copy) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  have bs : BudgetSuff bst AR1 S2 a1 := by
    unfold syscall.budget_ok at hb
    rw [hup] at hb
    simp only [bind_ok] at hb
    exact budgetSuff_of_restart hb
  intro _ _
  refine WP.spec_mono (syscall.debug_syscall.chainDK Wit2.ar1_total a number hN1 D s2_sysPlace) ?_
  rintro ⟨b, s1, a1'⟩ ⟨-, hF⟩ hb0
  obtain ⟨e1, e2⟩ := hF hb0
  subst e1 e2
  refine ⟨fun h => absurd h hN3, fun _ => ?_⟩
  rw [hup]
  refine (WP.spec_ok _).2 ⟨bs, s2_sysPlace, ?_, ?_, ?_, ?_⟩
  · rw [curW2]; exact s2_canBlock (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  · rw [curW2, s2_rt_running]
    first | decide | simp [sched.TS_RUNNING, sched.TS_INACTIVE]
  · exact fun y hy h0 => absurd (s2_runVcpu_zero hy) h0
  · rw [curW2]
    exact s2_fault_rv _ _

/-- **`syscall.syscall.unk.entK` at the root-current state `S2`** (module docstring). -/
theorem s2_unk_entK (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN2 : number ≠ fl4_abi.syscall.SysVMEnter)
    (hN3 : number ≠ fl4_abi.syscall.SysSetTLSBase) :
    syscall.syscall bst AR1 (witS r wNow mt sl uw) a number false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  exact syscall.syscall.unk.entK Wit2.ar1_total a hu hN1 hN2 D s2_sysPlace
    (s2_pfx (fun s => UnkPre bst AR1 H1 (H1).scs (bootCs 1) (w1OS KB IB 1) witExtra SL2 number s a)
      (s2_unkPre O hsl hr a ha hN1 hN3)) s2_decPre.user

/-- **`syscall.syscall.unkTotal.entK` at the root-current state `S2`** (module docstring). -/
theorem s2_unkTotal_entK (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN2 : number ≠ fl4_abi.syscall.SysVMEnter)
    (hN3 : number ≠ fl4_abi.syscall.SysSetTLSBase) :
    syscall.syscall bst AR1 (witS r wNow mt sl uw) a number false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  exact syscall.syscall.unkTotal.entK Wit2.ar1_total a hu D s2_sysPlace
    (s2_pfx (fun s => UnkPre2 bst AR1 H1 (H1).scs (bootCs 1) (w1OS KB IB 1) witExtra SL2 number s a)
      ⟨fun h1 h2 => s2_unkPre O hsl hr a ha h1 hN3, fun h => absurd h hN1, fun h => absurd h hN2⟩) s2_decPre.user

/-- The number `0` is out of range and none of `NameThread` / `VMEnter` / `SetTLSBase`. -/
theorem s2_zero_facts :
    ((0#i64) < fl4_abi.syscall.SYSCALL_MIN ∨ (0#i64) > fl4_abi.syscall.SYSCALL_MAX) ∧
    (0#i64) ≠ fl4_abi.syscall.SysDebugNameThread ∧ (0#i64) ≠ fl4_abi.syscall.SysVMEnter ∧
    (0#i64) ≠ fl4_abi.syscall.SysSetTLSBase := by
  refine ⟨Or.inr (by first | decide | simp [fl4_abi.syscall.SYSCALL_MAX]), ?_, ?_, ?_⟩
  · first | decide | simp [fl4_abi.syscall.SysDebugNameThread]
  · first | decide | simp [fl4_abi.syscall.SysVMEnter]
  · first | decide | simp [fl4_abi.syscall.SysSetTLSBase]

/-- **`unk.entK` (`number = 0`): witness parameters exist for which it holds for every arch state of the clock**; only `[P] OpaqueWA`. -/
theorem s2_unk_entK_ex (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64), Fl4SpecA64.MIN_BUDGET ≤ sl.bv ∧ specPtr r = Fl4SpecA64.armGlobalPtPtr ∧
      ∀ a : WA, Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState →
        syscall.syscall bst AR1 (witS r wNow mt sl uw) a 0#i64 false ⦃ _ s' _ =>
          S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨hu, n1, n2, n3⟩ := s2_zero_facts
  exact ⟨r, 0#u64, sl, uw, hsl, hr, fun a ha => s2_unk_entK O hsl hr a ha hu n1 n2 n3⟩

/-- **The closed entry witness for `unk.entK`**: parameters and an arch state exist for which its conclusion holds; only `[P] OpaqueWA`. -/
theorem s2_unk_entK_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      syscall.syscall bst AR1 (witS r wNow mt sl uw) a 0#i64 false ⦃ _ s' _ =>
        S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨r, mt, sl, uw, -, -, h⟩ := s2_unk_entK_ex O
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow mt sl uw).machineState
  exact ⟨r, mt, sl, uw, a, h a ha⟩

/-- **The closed entry witness for `unkTotal.entK`** (`number = 0`), from `s2_unkTotal_entK`; only `[P] OpaqueWA`. -/
theorem s2_unkTotal_entK_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      syscall.syscall bst AR1 (witS r wNow mt sl uw) a 0#i64 false ⦃ _ s' _ =>
        S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨hu, n1, n2, n3⟩ := s2_zero_facts
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  exact ⟨r, 0#u64, sl, uw, a, s2_unkTotal_entK O hsl hr a ha hu n1 n2 n3⟩

end

end Fl4ProofsA64.P3.Wit
