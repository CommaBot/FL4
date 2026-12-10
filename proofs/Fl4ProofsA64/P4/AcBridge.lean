/-
P4 (DESIGN.md §9), S0, AArch64: **the Rust-level bridge.** `kernelEntry_integrityA` composes the P3 refinement top
`kernelEntry_recGA` (`P3/Stage3SysTopA`) with spec-level `Integrity` (`P4/AcIntegrity`) by `WP.spec_mono`: every Rust
result that `kernelEntry_recGA` relates to a spec outcome `τ` of the extended entry `kOpA e >>= fl4Finish` carries
`Integrity aag σ τ` for that same `τ`. This is sound because P3 is a forward simulation with an existential spec outcome
(`StepPostA`) and integrity is a safety property over all spec outcomes.

The one new premise is **`EntryIntegrity`** [W]: the spec-level integrity theorem of the extended entry, which S1–S5
prove (per event, from `pas_refined` and the spec invariants at `σ`). S0 states it and proves the composition; it does
not prove it. Every other premise is `kernelEntry_recGA`'s, unchanged, so the bridge adds no hypotheses about Rust.
Coverage: `kernelEntry_recGA` itself; the six sibling tops (`…Irq…`, `…Recv…`, `…Send…`, `…Comb…`, `runExitA`,
`runVppiA`) compose the same way and are added with the stage that proves their `EntryIntegrity`.
-/
import Fl4ProofsA64.P3.Stage3SysTopA
import Fl4ProofsA64.P4.AcTrans
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3 Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [LS : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {Lb : Type}

/-- **[W] spec-level integrity of the extended kernel entry** at `σ`: every outcome of the entry the P3 top relates
the Rust result to is integrity-related to `σ`. S1–S5 prove it from `PasRefined` and the spec invariants. -/
def EntryIntegrity (aag : PASA Lb) (e : KEventA) (view : Fl4SpecA64.State Unit → Fl4TimerView)
    (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ τ, ((), τ) ∈ ((kOpA e >>= fun _ => fl4Finish kLimitA view) σ).1 → Integrity aag σ τ

section
variable {AR' : A → HwRootA → Prop} {m : McState} {Cs : Set U64} {tm : A → Nat → DeadlineViewA}
  {view : Fl4SpecA64.State Unit → Fl4TimerView}

/-- **Rust-level integrity of the syscall entry**: `kernelEntry_recGA` with `Integrity aag σ τ` at the related spec
outcome `τ`. -/
theorem kernelEntry_integrityA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR')
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (e : KEventA) (run : kRuns st s e)
    (hbody : kBodyA st ar s a e ⦃ r => StepPostA (fun s' a' τ =>
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m) (kOpA e) σ r ⦄)
    (hGap : ∀ s' a' τ, kBodyA st ar s a e = ok (s', a') → ((), τ) ∈ (kOpA e σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' →
        SchedGapFreeA st m' s' a' τ ar tm view)
    (aag : PASA Lb) (hI : EntryIntegrity aag e view σ) :
    kCodeA st ar s a e ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ)
        (kOpA e >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  WP.spec_mono (kernelEntry_recGA hA hPl arch hCs P s a σ e run hbody hGap) fun _ ⟨τ, hm, hk⟩ =>
    ⟨τ, hm, hk, hI τ hm⟩

end

end

end Fl4ProofsA64.P4
