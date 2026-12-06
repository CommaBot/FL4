/-
P3 (aarch64, A64-P4 non-vacuity witness for the VM-exit tops, part 4): **`kernelEntry_runExitA` and
`kernelEntry_runVppiA` at the witness.**

* `wit_exitHyps` / `wit_vppiHyps`: an inhabitant of `ExitEntryHyps` / `VppiEntryHyps` (the tops' binders) at the Send
  witness's state `witS` / `witSA` (the root task running, no VCPU), for every `stop`, `w1 w2 w3`, `irq`: the model arch
  `AR1` and `witArchSwOf`, `WClock'` (`A64Wit3ClockA`), the entry record of `wit_entryIn`, `VcpuExitInA.ofWit` with the
  the activation state and run state of the root TCB (`wit_ctAct`, `wit_ctRun`), `hGap` from `wit2b_hGapA` and `hNat`
  from `NoVmA` at the body's one outcome (`A64Wit3RunA`). `.concl` is the tops' conclusion there.
* `wit_runexit_nonvacuous` / `wit_runvppi_nonvacuous`: with `OpaqueWA` the only hypothesis, every witness-side parameter
  is existential.

Scope: the witness covers the budget-sufficient exit of a current thread with no VCPU (`complete_run`'s `none` arm). A
guest entry with a VCPU object (Tier 1: the `some vc` arm and the VCPU clauses of `JStage3A`) is not witnessed.

Named premises: [P] `OpaqueWA`. New module.
-/
import Fl4ProofsA64.P3.A64Wit3RunA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64

noncomputable section

/-- The root TCB's state is one activation accepts (`running`). -/
theorem wit_ctAct {mt sl : U64} {uw : U64 → U64} :
    ∀ x, (witSA wNow mt sl uw).kheap (witSA wNow mt sl uw).curThread = some (.tcb x) →
      ActivateStateOKA x.tcbState := by
  intro x hx
  have hk : (witSA wNow mt sl uw).kheap (witSA wNow mt sl uw).curThread = some (.tcb (witTcbA WitMsg.copy)) :=
    Function.update_self _ _ _
  rw [hk] at hx
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
  exact Or.inl rfl

/-- The root TCB is `running` (so `runningVM` with a run link does not arise). -/
theorem wit_ctRun {mt sl : U64} {uw : U64 → U64} :
    ∀ x, (witSA wNow mt sl uw).kheap (witSA wNow mt sl uw).curThread = some (.tcb x) →
      x.tcbState = .running ∨ x.tcbState = .restart ∨ (x.tcbState = .ext .runningVM ∧ x.tcbExt.tcbRunVcpu ≠ none) := by
  intro x hx
  have hk : (witSA wNow mt sl uw).kheap (witSA wNow mt sl uw).curThread = some (.tcb (witTcbA WitMsg.copy)) :=
    Function.update_self _ _ _
  rw [hk] at hx
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
  exact Or.inl rfl

/-- **The premises of `kernelEntry_runExitA` at the witness** (`ExitEntryHyps`'s type). -/
abbrev WExitHyps (r mt sl : U64) (uw : U64 → U64) (a : Wit2.WA) (stop : U64) (stopSpec : RunStop)
    (w1 w2 w3 : U64) : Type :=
  ExitEntryHyps bst Wit2.AR1 (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U
    (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val
    ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1) Wit3.WClock'
    (witS r wNow mt sl uw) a (witSA wNow mt sl uw) witZA.Cs Wit2.witTm
    (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witS r wNow mt sl uw) a (kRunExitE stop w1 w2 w3 stopSpec)))
    stop stopSpec w1 w2 w3

/-- **The premises of `kernelEntry_runVppiA` at the witness** (`VppiEntryHyps`'s type). -/
abbrev WVppiHyps (r mt sl : U64) (uw : U64 → U64) (a : Wit2.WA) (irq : U64) : Type :=
  VppiEntryHyps bst Wit2.AR1 (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U
    (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val
    ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1) Wit3.WClock'
    (witS r wNow mt sl uw) a (witSA wNow mt sl uw) witZA.Cs Wit2.witTm
    (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witS r wNow mt sl uw) a (kRunVppiE irq))) irq

/-- **`kernelEntry_runExitA`'s premises at the witness** (module docstring). -/
def wit_exitHyps (O : Wit2.OpaqueWA) {r mt sl : U64} {uw : U64 → U64} (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : Wit2.WA)
    (ha : Wit2.WClock a (witSA wNow mt sl uw).machineState) {stop : U64} {stopSpec : RunStop}
    (hstop : stop.bv = stopSpec.word) (hne : stopSpec ≠ .vppi) (w1 w2 w3 : U64) :
    WExitHyps r mt sl uw a stop stopSpec w1 w2 w3 :=
  let Ew := wit_entryIn O hsl hr a ha
  { hA := Wit2.ar1_total
    hPl := Wit2.ar1_plat
    arch := Wit2.witArchSwOf
    hCs := wit_hCs O
    P := Wit2.ar1_finPlat O
    J := Ew.J.toJStage3EntryA.toJStage3A
    I := VcpuExitInA.ofWit O Ew wit_ctAct wit_ctRun
    hZ := rfl
    hstop := hstop
    hne := hne
    hGap := Wit2.wit2b_hGapA O Wit2.witArchSwOf (wit_hCs O) _ a _ (kRunExitE stop w1 w2 w3 stopSpec)
    hNat := hNat_of_noVmA fun _ _ _ _ op _ => wit_exit_noVm O hsl hne w1 w2 w3 op }

/-- **`kernelEntry_runVppiA`'s premises at the witness** (module docstring). -/
def wit_vppiHyps (O : Wit2.OpaqueWA) {r mt sl : U64} {uw : U64 → U64} (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : Wit2.WA)
    (ha : Wit2.WClock a (witSA wNow mt sl uw).machineState) (irq : U64) :
    WVppiHyps r mt sl uw a irq :=
  let Ew := wit_entryIn O hsl hr a ha
  { hA := Wit2.ar1_total
    hPl := Wit2.ar1_plat
    arch := Wit2.witArchSwOf
    hCs := wit_hCs O
    P := Wit2.ar1_finPlat O
    J := Ew.J.toJStage3EntryA.toJStage3A
    I := VcpuExitInA.ofWit O Ew wit_ctAct wit_ctRun
    hZ := rfl
    hClMask := Wit3.ar1_clMask
    hGap := Wit2.wit2b_hGapA O Wit2.witArchSwOf (wit_hCs O) _ a _ (kRunVppiE irq)
    hNat := hNat_of_noVmA fun _ _ _ _ op _ => wit_vppi_noVm O hsl irq op }

set_option maxHeartbeats 1000000 in
/-- **Non-vacuity of `kernelEntry_runExitA`**: with `OpaqueWA` the only hypothesis, every witness-side parameter is
existential and instantiated by a concrete value. -/
theorem wit_runexit_nonvacuous (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : Wit2.WA) (stop : U64) (stopSpec : RunStop) (w1 w2 w3 : U64),
      Nonempty (WExitHyps r mt sl uw a stop stopSpec w1 w2 w3) := by
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨uw, -⟩ := witUw_ex
  exact ⟨r, 0#u64, ⟨Fl4SpecA64.MIN_BUDGET⟩, uw,
    witA0 (witSA wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ uw).machineState, ⟨RunStop.vmFault.word⟩, .vmFault, 0#u64, 0#u64, 0#u64,
    ⟨wit_exitHyps O (BitVec.le_refl _) hr (witA0 (witSA wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ uw).machineState) rfl
      (stop := ⟨RunStop.vmFault.word⟩) (stopSpec := .vmFault) rfl (by decide) 0#u64 0#u64 0#u64⟩⟩

set_option maxHeartbeats 1000000 in
/-- **Non-vacuity of `kernelEntry_runVppiA`.** -/
theorem wit_runvppi_nonvacuous (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : Wit2.WA) (irq : U64), Nonempty (WVppiHyps r mt sl uw a irq) := by
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨uw, -⟩ := witUw_ex
  exact ⟨r, 0#u64, ⟨Fl4SpecA64.MIN_BUDGET⟩, uw,
    witA0 (witSA wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ uw).machineState, 27#u64,
    ⟨wit_vppiHyps O (BitVec.le_refl _) hr (witA0 (witSA wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ uw).machineState) rfl
      27#u64⟩⟩

end

end Fl4ProofsA64.P3.Wit
