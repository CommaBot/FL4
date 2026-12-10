import Fl4ProofsA64.P1.S1aActRecvS2W31
import Fl4ProofsA64.P1.S1aActExitNS
import Fl4ProofsA64.P1.S1aActVppiW31
import Fl4ProofsA64.P1.S1aEntryW20S2Top

/-!
P1 (aarch64, Wave 32 slot 4): **the `hpre` of the non-syscall entries (budget-sufficient branch) is satisfied at `S2`.**

The constructors `intr`, `userExc`, `vmFault`, `vcpuFault`, `vgicMaint`, `vppiEvent` of `S1aStepAny` (and `intrExit` through `S1aExitState.intr`) take
`update_timestamp ⦃ BudgetSuff ∧ SysPlace ∧ RunVcpuInv [∧ cur ≠ TS_RUNNING_VM] ⦄`.

* **`s2_tsPre`**: that fact at `(S2, a)` for the first three conjuncts and `cur ≠ TS_RUNNING_VM` (`update_timestamp` is the identity on the state, `wit_budget_id`).
* **`s2_ns_closed`**: at the entry state `S2`, for every `irq`, `code`, `addr`, `hsr`, `eisr`, the six handlers `handle_interrupt_entry`, `handle_user_exception`,
  `handle_vm_fault`, `handle_vcpu_fault`, `handle_vgic_maintenance_entry`, `handle_vppi_event_entry` (right disjunct of its `hpre`) end in `S1aExitState`
  (`syscall.*.exit` applied to `s2_entryState` and `s2_tsPre`).

Not covered here: the budget-insufficient branch (Slot 5), `vcpuRunExit` / `vcpuRunVppi` (their `hpre` runs `vcpu.complete_run`, which needs a VCPU object, and `S2` has none) [V?],
the `vppiEvent` left disjunct. Premises: [P] `Wit2.OpaqueWA`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r wNow mt sl uw

/-- **The `update_timestamp` premise of the non-syscall entries at `S2`** (module docstring). -/
theorem s2_tsPre (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    sched.update_timestamp bst AR1 S2 a ⦃ s1 a1 => BudgetSuff bst AR1 s1 a1 ∧
      SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s1
        witExtra (bwv (RRb + 64)) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s1 ∧
      bL.mem s1 (stA (bL.curW s1)) ≠ sched.TS_RUNNING_VM ⦄ := by
  obtain ⟨a1, hb, hup⟩ := wit_budget_id (c0 := WitMsg.copy) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  have bs : BudgetSuff bst AR1 S2 a1 := by
    unfold syscall.budget_ok at hb
    rw [hup] at hb
    simp only [bind_ok] at hb
    exact budgetSuff_of_restart hb
  have rv : RunVcpuInv bst (w1H KB IB 1).tcbs S2 := fun y hy h0 => absurd (s2_runVcpu_zero hy) h0
  have nvm : bL.mem S2 (stA (bL.curW S2)) ≠ sched.TS_RUNNING_VM := by
    rw [curW2, s2_rt_running]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  rw [hup]
  exact (WP.spec_ok _).2 ⟨bs, s2_sysPlace, rv, nvm⟩

set_option maxHeartbeats 16000000 in
/-- **The six non-syscall entries from `S2` end in an exit state** (module docstring). -/
theorem s2_ns_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra (bwv (RRb + 64)) (witS r wNow mt sl uw) ∧
      ∀ (irq code addr hsr eisr : U64),
        (syscall.handle_interrupt_entry bst AR1 (witS r wNow mt sl uw) a irq ⦃ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄) ∧
        (syscall.handle_user_exception bst AR1 (witS r wNow mt sl uw) a irq code ⦃ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄) ∧
        (syscall.handle_vm_fault bst AR1 (witS r wNow mt sl uw) a addr code ⦃ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄) ∧
        (syscall.handle_vcpu_fault bst AR1 (witS r wNow mt sl uw) a hsr ⦃ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄) ∧
        (syscall.handle_vgic_maintenance_entry bst AR1 (witS r wNow mt sl uw) a eisr ⦃ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄) ∧
        (syscall.handle_vppi_event_entry bst AR1 (witS r wNow mt sl uw) a irq ⦃ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄) := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine ⟨r, 0#u64, sl, uw, a, E, fun irq code addr hsr eisr => ?_⟩
  have T := s2_tsPre (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha
  have T3 : sched.update_timestamp bst AR1 (witS r wNow 0#u64 sl uw) a ⦃ s1 a1 => BudgetSuff bst AR1 s1 a1 ∧
      SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s1
        witExtra (bwv (RRb + 64)) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s1 ⦄ :=
    WP.spec_mono T fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  have T4 : sched.update_timestamp bst AR1 (witS r wNow 0#u64 sl uw) a ⦃ s1 a1 => BudgetSuff bst AR1 s1 a1 ∧
      SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s1
        witExtra (bwv (RRb + 64)) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s1 ∧
      (vcpu.handle_vppi_event bst AR1 s1 a1 irq ⦃ s3 _ => SchedAct bst s3 ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s3 ⦄ ∨
        bL.mem s1 (stA (bL.curW s1)) ≠ sched.TS_RUNNING_VM) ⦄ :=
    WP.spec_mono T fun _ h => ⟨h.1, h.2.1, h.2.2.1, Or.inr h.2.2.2⟩
  exact ⟨syscall.handle_interrupt_entry.exit Wit2.ar1_total a irq E T3,
    syscall.handle_user_exception.exit Wit2.ar1_total a irq code E T,
    syscall.handle_vm_fault.exit Wit2.ar1_total a addr code E T,
    syscall.handle_vcpu_fault.exit Wit2.ar1_total a hsr E T,
    syscall.handle_vgic_maintenance_entry.exit Wit2.ar1_total a eisr E T,
    syscall.handle_vppi_event_entry.exitX Wit2.ar1_total a irq E T4⟩

end

end Fl4ProofsA64.P3.Wit
