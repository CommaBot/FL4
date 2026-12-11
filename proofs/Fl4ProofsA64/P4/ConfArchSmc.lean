/-
P4 (DESIGN.md §9), confidentiality **C8-A3, stage S2a: the SMC invocation** (l4v `perform_smc_invocation_reads_respects`).

**Hardware premise [P] `SmcAgree`.** The secure monitor's result `doSMC_mopVal` is an opaque function of the whole machine state (including
what the caller cannot read), and it reaches the caller's message registers. It cannot follow from the equivalences: `SmcAgree` assumes the
two runs get the same result (as `SyndromeAgree` does for the fault syndrome). The monitor changing only `machine_state_rest` is the
specification's own assumption. No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedArch
import Fl4ProofsA64.P4.AcUtMach

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- **[P] `SmcAgree`**: at these two states, the secure monitor call with these arguments returns the same words in both runs. -/
def SmcAgree (u v : State DetExt) (args : EightTuple Word) : Prop :=
  ∀ x ∈ ((doMachineOp (doSMC_mop args) : SMonad DetExt (EightTuple Word)) u).1,
    ∀ y ∈ ((doMachineOp (doSMC_mop args) : SMonad DetExt (EightTuple Word)) v).1, x.1 = y.1

/-- The monitor call changes only the opaque rest. -/
theorem doSMC_rest {args : EightTuple Word} {σ : State DetExt} {x : EightTuple Word × State DetExt}
    (h : x ∈ ((doMachineOp (doSMC_mop args) : SMonad DetExt (EightTuple Word)) σ).1) : ∃ mr, x.2 = restSet σ mr := by
  obtain ⟨ms, hs, hz⟩ := doMachineOp_mem h
  unfold doSMC_mop at hz
  obtain ⟨y, hy, h2⟩ := nbind_mem hz
  obtain ⟨mr, er⟩ := machineOpLift_rest _ hy
  have e : ms = y.2 := congrArg Prod.snd (show (x.1, ms) = (doSMC_mopVal args y.2, y.2) from h2)
  exact ⟨mr, by rw [hs, e, er]; rfl⟩

/-- **`performSmcInvocation`** respects the equivalences, under [P] `SmcAgree`: same returned words, equivalent states. -/
theorem performSmcInvocation_rr (aag : PASA L) (l : L) (args : EightTuple Word) {s t : State DetExt} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hS : SmcAgree s t args) {x y : List Word × State DetExt}
    (hx : x ∈ ((performSmcInvocation (.smcCall args) : SMonad DetExt (List Word)) s).1)
    (hy : y ∈ ((performSmcInvocation (.smcCall args) : SMonad DetExt (List Word)) t).1) :
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold performSmcInvocation at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  have er : z1.1 = y1.1 := (hS y1 hy1 z1 hz1).symm
  rw [er] at g1
  obtain ⟨a, ea⟩ := doSMC_rest hy1
  obtain ⟨b, eb⟩ := doSMC_rest hz1
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7⟩, s1⟩ := y1
  have ex : x = ([r0, r1, r2, r3, r4, r5, r6, r7], s1) := h1
  have ey : y = ([r0, r1, r2, r3, r4, r5, r6, r7], z1.2) := g1
  dsimp only at ea
  rw [ex, ey]
  dsimp only
  rw [ea, eb]
  exact ⟨rfl, hI.restSet a b, hA.restSet a b⟩

end

end Fl4ProofsA64.P4
