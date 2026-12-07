/-
P4 (DESIGN.md §9), E3, AArch64: **`kernelEntry_vgic_integrityA` / `kernelEntry_vppi_integrityA` at the P3 guest world
`w1r`** (`wit_vgic_integrityA`, `wit_vppi_integrityA`): every other binder is a field of P3's `rich_vgicHyps_full` /
`rich_vppiHyps_full`, the policy is `wsAag`. **Not closed yet**: `hV` ([J], `FinVm` at the body's outcomes) is a parameter
until AcVcpuFinish's line proves it. Named premises besides: `OpaqueWA` [P], the witness parameters. New module.
-/
import Fl4ProofsA64.P4.AcWitPolS3b
import Fl4ProofsA64.P4.AcEntryVgicS3b
import Fl4ProofsA64.P3.A64WitRichE10bA

set_option maxHeartbeats 4000000
set_option quotPrecheck false

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Wit.RE Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
  Fl4ProofsA64.P3.OuterEntry Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

variable {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64}
local notation "S2" => richWS c0 1 r wNow mt sl uw
local notation "σ2" => richWSA c0 KB IB 1 wNow mt sl uw
local notation "P2" => wsAag σ2 (σ2).curThread

/-- **`kernelEntry_vgic_integrityA` at `w1r`** (module docstring). -/
theorem wit_vgic_integrityA (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState)
    (hV : ∀ s' a' τp, kGuestBodyA bst AR1 S2 a (.vgic 1#u64) = ok (s', a') →
      ((), τp) ∈ (fl4VgicEntryBody (Z := Unit) (1#u64).bv σ2).1 →
      FinVm kLimitA (gapViewA bst AR1 (kGuestBodyA bst AR1 S2 a (.vgic 1#u64))) τp) :
    (P2).PolicyWf ∧ PasRefined (P2) σ2 ∧ ((P2).subject, Auth.control, true) ∉ (P2).policy ∧
    kCodeA bst AR1 S2 a (.guest (.vgic 1#u64) (fl4VgicEntryBody (1#u64).bv)) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (richMA IB 1) s' a' τ ∧
          Integrity (P2) σ2 τ ∧ PasRefined (P2) τ)
        (kOpA (.guest (.vgic 1#u64) (fl4VgicEntryBody (1#u64).bv)) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst AR1 (kGuestBodyA bst AR1 S2 a (.vgic 1#u64)))) σ2 out ⦄ := by
  have H := rich_vgicHyps_full (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  exact kernelEntry_vgic_integrityA H.hPl H.Env 1#u64 H.heisr H.I H.hChargeG H.hscope H.arch H.P H.hFin
    (P2) trivial trivial trivial O.maxIRQ (wsAag_refined _ _) (wsAag_own _ _) hV

/-- **`kernelEntry_vppi_integrityA` at `w1r`** (module docstring). -/
theorem wit_vppi_integrityA (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState)
    (hV : ∀ s' a' τp, kGuestBodyA bst AR1 S2 a (.vppi 27#u64) = ok (s', a') →
      ((), τp) ∈ (fl4VppiEntryBody (Z := Unit) (27#u64).bv σ2).1 →
      FinVm kLimitA (gapViewA bst AR1 (kGuestBodyA bst AR1 S2 a (.vppi 27#u64))) τp) :
    (P2).PolicyWf ∧ PasRefined (P2) σ2 ∧ ((P2).subject, Auth.control, true) ∉ (P2).policy ∧
    kCodeA bst AR1 S2 a (.guest (.vppi 27#u64) (fl4VppiEntryBody (27#u64).bv)) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (richMA IB 1) s' a' τ ∧
          Integrity (P2) σ2 τ ∧ PasRefined (P2) τ)
        (kOpA (.guest (.vppi 27#u64) (fl4VppiEntryBody (27#u64).bv)) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst AR1 (kGuestBodyA bst AR1 S2 a (.vppi 27#u64)))) σ2 out ⦄ := by
  have H := rich_vppiHyps_full (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  exact kernelEntry_vppi_integrityA H.hPl H.Env H.hAK 27#u64 H.hirq H.I H.hChargeG H.hscope H.arch H.P H.hFin
    (P2) trivial trivial trivial O.maxIRQ (wsAag_refined _ _) (wsAag_own _ _) hV

end

end Fl4ProofsA64.P4
