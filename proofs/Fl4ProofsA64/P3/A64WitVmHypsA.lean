/-
P3 (aarch64, A64 P6 guest-A E4, A1w, part 3): **the run-link exit entry hypotheses at a `runningVM` current thread, modulo `J`.**

`VcpuExitInA.ofVmExit`, `ExitEntryHyps.ofVmExit`, `VppiEntryHyps.ofVmExit`: from a record `J` (`JStage3A`, whose current thread is
`runningVM` with a run link: the guest-resume exit `KExitVmAt`), the guest entry facts `VcpuEntryA` (`KExitVmAt.toVcpuEntryA`)
and four facts about the arch clock at the state, every other premise of the two VM-exit tops is inhabited at the model arch
(`A64Wit2ArchA`, `A64Wit3ClockA`): `hPl`, `arch`, `P`, `hGap` (`wit2b_hGapA`, at any record state), the [P] clock and VCPU
premises of `VcpuExitInA`. `hCs` and `hNat` (the ratified [S4] premise `hNative`, to be dropped by A1e) are arguments.

`ExitEntryHyps` / `VppiEntryHyps` take the `J` of their binder list as a field: here `J` is the argument, so the
whole-record satisfiability at a live-VCPU state is *not* shown (queued: Wave-3 rich world). What this module shows: with `J`
given at a `runningVM` current thread, none of the other premises is unsatisfiable or in the wrong shape.

Named premises: [P] `OpaqueWA`. New module.
-/
import Fl4ProofsA64.P3.A64Wit3TopA
import Fl4ProofsA64.P3.Stage3KEntryVmExitA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64

noncomputable section

section
variable {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {m : McState} {s : BS}
  {a : Wit2.WA} {σ : State Unit}

/-- **`VcpuExitInA` at the model arch, from the guest entry facts** (module docstring). -/
theorem VcpuExitInA.ofVmExit (O : Wit2.OpaqueWA) (en : VcpuEntryA σ m)
    (hCl : Wit3.WClock' a σ.machineState) (hV : ValidMachineTimeA σ) (hCS : CounterStepA σ)
    (hNowEq : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState) :
    VcpuExitInA bst Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ Wit2.ar1_plat.ipa m
      Wit3.WClock' s a σ where
  en := en
  hNow := Wit3.ar1_now'
  hNowAR := fun _ _ _ => (WP.spec_ok _).2 trivial
  hClock := hCl
  hClVm := fun s' a' ms u h => Wit3.ar1_clVm s' a' ms u h
  hClFlushState := Wit3.ar1_clFlushState
  hClFr := Wit3.wclock'_fr
  hnd := O.nd
  hVMT := hV
  hCS := hCS
  hNowEq := hNowEq
  hP := Wit3.ar1_vcpuPlat O
  hAK := Wit3.ar1_vcpuKeeps
  hVR := Wit3.ar1_vcpuVmRoot
  hMin := O.hag
  hLim := O.hlimit
  hmb := Wit2.ar1_fl4MinBudget O
  hLimit := Wit2.ar1_limit O
  hconv := O.hconv

/-- **`kernelEntry_runExitA`'s premises at a `runningVM` current thread, modulo `J`** (module docstring). -/
def ExitEntryHyps.ofVmExit (O : Wit2.OpaqueWA)
    (J : JStage3A bst (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A bst)
      (J7A bst (J7R2A bst Wit2.AR1 Wit2.ar1_plat.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (en : VcpuEntryA σ m)
    (hCl : Wit3.WClock' a σ.machineState) (hV : ValidMachineTimeA σ) (hCS : CounterStepA σ)
    (hNowEq : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (hne : stopSpec ≠ .vppi) (w1 w2 w3 : U64)
    (hNat : ∀ s' a' τ, kBodyA bst Wit2.AR1 s a (kRunExitE stop w1 w2 w3 stopSpec) = ok (s', a') →
      ((), τ) ∈ (kOpA (kRunExitE stop w1 w2 w3 stopSpec) σ).1 →
      A64RelS3 bst (fun _ _ => True) Wit2.AR1 Wit2.ar1_plat.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 s a (kRunExitE stop w1 w2 w3 stopSpec))) τ).1 →
      ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    ExitEntryHyps bst Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Wit3.WClock' s a σ Z.Cs
      Wit2.witTm (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 s a (kRunExitE stop w1 w2 w3 stopSpec)))
      stop stopSpec w1 w2 w3 :=
  { hA := Wit2.ar1_total
    hPl := Wit2.ar1_plat
    arch := Wit2.witArchSwOf
    hCs := hCs
    P := Wit2.ar1_finPlat O
    J := J
    I := VcpuExitInA.ofVmExit O en hCl hV hCS hNowEq
    hZ := rfl
    hstop := hstop
    hne := hne
    hGap := Wit2.wit2b_hGapA O Wit2.witArchSwOf hCs _ a _ (kRunExitE stop w1 w2 w3 stopSpec)
    hNat := hNat }

/-- **`kernelEntry_runVppiA`'s premises at a `runningVM` current thread, modulo `J`.** -/
def VppiEntryHyps.ofVmExit (O : Wit2.OpaqueWA)
    (J : JStage3A bst (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A bst)
      (J7A bst (J7R2A bst Wit2.AR1 Wit2.ar1_plat.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (en : VcpuEntryA σ m)
    (hCl : Wit3.WClock' a σ.machineState) (hV : ValidMachineTimeA σ) (hCS : CounterStepA σ)
    (hNowEq : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState) (irq : U64)
    (hNat : ∀ s' a' τ, kBodyA bst Wit2.AR1 s a (kRunVppiE irq) = ok (s', a') →
      ((), τ) ∈ (kOpA (kRunVppiE irq) σ).1 →
      A64RelS3 bst (fun _ _ => True) Wit2.AR1 Wit2.ar1_plat.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 s a (kRunVppiE irq))) τ).1 →
      ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    VppiEntryHyps bst Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Wit3.WClock' s a σ Z.Cs
      Wit2.witTm (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 s a (kRunVppiE irq))) irq :=
  { hA := Wit2.ar1_total
    hPl := Wit2.ar1_plat
    arch := Wit2.witArchSwOf
    hCs := hCs
    P := Wit2.ar1_finPlat O
    J := J
    I := VcpuExitInA.ofVmExit O en hCl hV hCS hNowEq
    hZ := rfl
    hClMask := Wit3.ar1_clMask
    hGap := Wit2.wit2b_hGapA O Wit2.witArchSwOf hCs _ a _ (kRunVppiE irq)
    hNat := hNat }

end

end

end Fl4ProofsA64.P3.Wit
