/- P4 (DESIGN.md §9), E3, AArch64: **`kernelEntry_runExit_integrityA` / `kernelEntry_runVppi_integrityA` at `w1r`**, the world
with a second thread running a guest (the current root thread runs none). Premises: [P] `OpaqueWA`, `hLR`. New module. -/
import Fl4ProofsA64.P4.AcWitVgicS3b
import Fl4ProofsA64.P4.AcEntryRunExitS3b
import Fl4ProofsA64.P3.A64Wit3TopA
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
local notation "Ok2" e:max => ∀ τp : State Unit, ((), τp) ∈ (kOpA e σ2).1 → τp.archState.armGicvcpuNumlistregs ≤ 64
local notation "Concl2" a:max e:max => (P2).PolicyWf ∧ PasRefined (P2) σ2 ∧ ((P2).subject, Auth.control, true) ∉ (P2).policy ∧
  kCodeA bst AR1 S2 a e ⦃ out => StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (richMA IB 1) s' a' τ ∧
    Integrity (P2) σ2 τ ∧ PasRefined (P2) τ) (kOpA e >>= fun _ => fl4Finish kLimitA (gapViewA bst AR1 (kBodyA bst AR1 S2 a e))) σ2 out ⦄

theorem rich_ctRoot : ∀ x, (σ2).kheap (σ2).curThread = some (.tcb x) → x.tcbState = .running := by
  intro x hx
  have hk : (σ2).kheap (σ2).curThread = some (.tcb (witTcbRA c0)) := Function.update_self _ _ _
  rw [hk] at hx
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
  rfl

theorem wit_runExit_rich (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word)
    (hne : stopSpec ≠ .vppi) (w1 w2 w3 : U64) (hLR : Ok2 (kRunExitE stop w1 w2 w3 stopSpec)) :
    Concl2 a (kRunExitE stop w1 w2 w3 stopSpec) := by
  have H := rich_vgicHyps_full (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha
  have I := VcpuExitInA.ofWit O H.I (fun x hx => Or.inl (rich_ctRoot x hx)) (fun x hx => Or.inl (rich_ctRoot x hx))
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  exact kernelEntry_runExit_integrityA Wit2.ar1_total Wit2.ar1_plat Wit2.witArchSwOf (rich_hCs O) (Wit2.ar1_finPlat O)
    H.I.J.toJStage3EntryA.toJStage3A I rfl hstop hne w1 w2 w3 (Wit2.wit2b_hGapA O Wit2.witArchSwOf (rich_hCs O) _ a _ _)
    (P2) trivial trivial trivial O.maxIRQ (wsAag_refined _ _) (wsAag_own _ _) (fun _ _ τp _ op _ => hLR τp op)

theorem wit_runVppi_rich (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) (irq : U64) (hLR : Ok2 (kRunVppiE irq)) : Concl2 a (kRunVppiE irq) := by
  have H := rich_vgicHyps_full (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha
  have I := VcpuExitInA.ofWit O H.I (fun x hx => Or.inl (rich_ctRoot x hx)) (fun x hx => Or.inl (rich_ctRoot x hx))
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  exact kernelEntry_runVppi_integrityA Wit2.ar1_total Wit2.ar1_plat Wit2.witArchSwOf (rich_hCs O) (Wit2.ar1_finPlat O)
    H.I.J.toJStage3EntryA.toJStage3A I rfl Wit3.ar1_clMask irq (Wit2.wit2b_hGapA O Wit2.witArchSwOf (rich_hCs O) _ a _ _)
    (P2) trivial trivial trivial O.maxIRQ (wsAag_refined _ _) (wsAag_own _ _) (fun _ _ τp _ op _ => hLR τp op)

end
end Fl4ProofsA64.P4
