/-
P3 (aarch64, A64 P6 guest-A E4, A1w, part 5): **the guest-B entry hypotheses at a `running` bound-VCPU thread, modulo the record.**

`VcpuFaultEntryHyps.ofJ`, `VgicEntryHyps.ofJ`, `VppiBoundEntryHyps.ofJ`: from the fault-entry record `I : KEntryFaultInA` (whose `J`
is the `JSyscallA`, current thread `running`: B1, `KEntryFaultInA.curNotVm`'s converse side) and the three record-level [J]
premises of each entry (`hCharge` / `hChargeG`, `hcase` / `hscope`, `hFin`), every other binder is inhabited at the model arch
(`A64Wit2ArchA`): `hPl`, `Env` (`ar1_faultEnv`), `arch`, `P`, and the scope guards (`hsr₃₂ ≠ 0x2000000`, `eisr ≠ 0`, `irq < 2^irqLen`)
at concrete values (`hsr0_ok`, `eisr1_ok`, `irq27_ok`: the guards are satisfiable, with the ESR word below 2^32).

Not shown: the record `I` at a concrete bound-VCPU state, nor the [J] premises `hCharge`, `hcase`, `hFin` (they quantify over the
record's post-states). The bound-VCPU slice world is `A64WitVmWorldBA`.

Named premises: [P] `OpaqueWA`. New module.
-/
import Fl4ProofsA64.P3.A64Wit3TopA
import Fl4ProofsA64.P3.A64WitVmShapeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
  Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64

noncomputable section

/-- The scope guard of `vcpuFault` holds at `hsr = 0`, and the ESR word has no bit above 31. -/
theorem hsr0_ok : (ucast 32 (0#u64).bv : Word32) ≠ 0x2000000 ∧ ucast 64 (ucast 32 (0#u64).bv : Word32) = (0#u64).bv := by
  constructor <;> decide

/-- The VGIC maintenance scope condition `eisr ≠ 0` holds at `eisr = 1`. -/
theorem eisr1_ok : (1#u64 : U64) ≠ 0#u64 := by decide

/-- A virtual PPI line below `2^irqLen`. -/
theorem irq27_ok : (27#u64 : U64).val < 2 ^ irqLen := by
  have : (27#u64 : U64).val = 27 := rfl
  rw [this]; unfold irqLen irqBits; decide

section
variable {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {m : McState}
  {Clock : Wit2.WA → MachineState → Prop} {s : BS} {a : Wit2.WA} {σ : State Unit}
  {tm : Wit2.WA → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}

/-- **`kernelEntry_vcpuFaultA`'s premises at the model arch, modulo the record** (module docstring). -/
def VcpuFaultEntryHyps.ofJ (O : Wit2.OpaqueWA) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (I : KEntryFaultInA bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      Wit2.ar1_plat.ipa m Clock s a σ)
    (hCharge : KEntryChargeA bst Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      Wit2.ar1_plat.ipa m Clock s a σ (sched.check_budget_restart bst Wit2.AR1) fl4CheckBudgetRestart)
    (hcase : VcpuFaultScopeA bst Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      Wit2.ar1_plat.ipa m s a σ 0#u64)
    (hFin : ∀ s' a' τ, kGuestBodyA bst Wit2.AR1 s a (.vcpuFault 0#u64) = ok (s', a') →
      ((), τ) ∈ (fl4BudgetVcpuFault (Z := Unit) (.archFault (.vcpuFault (0#u64).bv)) σ).1 → Sched.BodyOKA τ m →
      FinishAtA bst Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view Wit2.ar1_plat s' a' τ) :
    VcpuFaultEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m
      Clock s a σ tm view 0#u64 :=
  { hPl := Wit2.ar1_plat
    Env := Wit2.ar1_faultEnv O Z hCs
    hg := hsr0_ok.1
    hw32 := hsr0_ok.2
    I := I
    hCharge := hCharge
    hcase := hcase
    arch := Wit2.witArchSwOf
    P := Wit2.ar1_finPlat O
    hFin := hFin }

/-- **`kernelEntry_vgicA`'s premises at the model arch, modulo the record.** -/
def VgicEntryHyps.ofJ (O : Wit2.OpaqueWA) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (I : KEntryFaultInA bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      Wit2.ar1_plat.ipa m Clock s a σ)
    (hChargeG : ChargeGuardPremA bst Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      Wit2.ar1_plat.ipa m Clock s a σ)
    (hscope : VgicScopeA bst Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      Wit2.ar1_plat.ipa m s a σ 1#u64)
    (hFin : ∀ s' a' τ, kGuestBodyA bst Wit2.AR1 s a (.vgic 1#u64) = ok (s', a') →
      ((), τ) ∈ (fl4VgicEntryBody (Z := Unit) (1#u64).bv σ).1 → Sched.BodyOKA τ m →
      FinishAtA bst Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view Wit2.ar1_plat s' a' τ) :
    VgicEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m
      Clock s a σ tm view 1#u64 :=
  { hPl := Wit2.ar1_plat
    Env := Wit2.ar1_faultEnv O Z hCs
    heisr := eisr1_ok
    I := I
    hChargeG := hChargeG
    hscope := hscope
    arch := Wit2.witArchSwOf
    P := Wit2.ar1_finPlat O
    hFin := hFin }

/-- **`kernelEntry_vppiA`'s premises at the model arch, modulo the record.** -/
def VppiBoundEntryHyps.ofJ (O : Wit2.OpaqueWA) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (I : KEntryFaultInA bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      Wit2.ar1_plat.ipa m Clock s a σ)
    (hChargeG : ChargeGuardPremA bst Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      Wit2.ar1_plat.ipa m Clock s a σ)
    (hscope : VppiScopeA bst Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      Wit2.ar1_plat.ipa m s a σ 27#u64)
    (hFin : ∀ s' a' τ, kGuestBodyA bst Wit2.AR1 s a (.vppi 27#u64) = ok (s', a') →
      ((), τ) ∈ (fl4VppiEntryBody (Z := Unit) (27#u64).bv σ).1 → Sched.BodyOKA τ m →
      FinishAtA bst Wit2.AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view Wit2.ar1_plat s' a' τ) :
    VppiBoundEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m
      Clock s a σ tm view 27#u64 :=
  { hPl := Wit2.ar1_plat
    Env := Wit2.ar1_faultEnv O Z hCs
    hAK := Wit3.ar1_vcpuKeeps
    hirq := irq27_ok
    I := I
    hChargeG := hChargeG
    hscope := hscope
    arch := Wit2.witArchSwOf
    P := Wit2.ar1_finPlat O
    hFin := hFin }

end

end

end Fl4ProofsA64.P3.Wit
