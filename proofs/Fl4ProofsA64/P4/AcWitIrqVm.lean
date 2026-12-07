/-
P4 (DESIGN.md §9), A3, AArch64: **`kernelEntryIrqVm_integrityA` is not vacuous** (`wit_irqVm_integrityA`): at the interrupt
witness of the P3 top (`wit_top_irq` / `wit_top_irqVm`: the `w1` boot state with a running root thread and line 5
unmasked), for the two-label policy `witAag` (`P4/AcWitness`).

**Coverage.** The premises are satisfied, but **no guest runs**: the current thread is `running`, not `runningVM`, so this
exercises neither the interrupt-during-guest case nor the guest-resume branch of the finish step. A world whose current
thread runs a guest does not exist yet. Reserved-IRQ path only, as `wit_irq_integrityA`.

Named premises: those of `wit_top_irq` (`OpaqueWA` [P], the oracle's line). No [W]. New module.
-/
import Fl4ProofsA64.P4.AcIrqVmBridge
import Fl4ProofsA64.P4.AcWitness

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

variable {mt sl : U64} {uw : U64 → U64}

/-- **`kernelEntryIrqVm_integrityA` at the interrupt witness** (module docstring: no guest runs). -/
theorem wit_irqVm_integrityA {r : U64} (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) (O : OpaqueWA)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witISA mt sl uw).machineState) :
    witAag.PolicyWf ∧ PasRefined witAag (witISA mt sl uw) ∧
      (witAag.subject, Auth.control, true) ∉ witAag.policy ∧
      kCodeA bst AR1 (witS r wNow mt sl uw) a (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)) ⦃ out =>
        StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ ∧
            PasRefined witAag τ ∧ Integrity witAag (witISA mt sl uw) τ)
          (fl4CallKernel kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a
              (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)))) false .interrupt)
          (witISA mt sl uw) out ⦄ := by
  refine ⟨witAag_wf, witAag_refined _, witAag_nontrivial, ?_⟩
  obtain ⟨h, -⟩ := wit_top_irq hL O hsl hr a ha (uw := uw) (mt := mt) (r := r)
  have X := (wit_irqJ O hsl hr a (uw := uw) (mt := mt) (r := r)).toJStage3EntryA
  refine kernelEntryIrqVm_integrityA h.hA h.hPl h.IE h.h1 h.hCs h.hZ h.hmbA h.hag h.hmax h.htu h.v2 wIrq X
    h.noSwitch h.hvp h.P h.hClock h.hnd h.V h.C h.CI h.R h.Act h.hNow h.hAr h.hEnt.toVm h.hni h.hct h.hsch
    (fun s1 a1 σ1 _ e _ _ _ _ _ _ _ suf => by
      rw [wit_hsufI O hsl e] at suf
      exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide))
    h.line h.hres h.orc h.arch h.PF h.hGap witAag trivial trivial trivial trivial (witAag_refined _)
    (by show (20 : Nat) ≤ 64; decide) (fun y hy => ?_)
  have eX := Sched.fl4UpdateTimestamp_eqA (witISA mt sl uw)
  rw [eX] at hy
  have e := Set.mem_singleton_iff.1 hy
  subst e
  refine fun z hz => ?_
  rw [wit_hsufI O hsl eX] at hz
  have e := Set.mem_singleton_iff.1 hz
  rw [e]

end

end Fl4ProofsA64.P4
