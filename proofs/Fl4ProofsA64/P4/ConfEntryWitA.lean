/-
P4 (DESIGN.md §9), confidentiality **W10-S2, AArch64: the Rust-level two-run witness pair** (`ConfEntryBridgeA` at the interrupt witness).

The pair differs in the idle scheduling context's budget `mt` (`idleScObjA now mt`; the Rust word `scW IB 0 now mt 104` at `IB + 4200`), an object
of the bystander label under the policy `wsAag σ₁ c`: `witS` and `witS'` are **different Rust stores**, `witISA mt` and `witISA mt'` different
spec states, equal on everything the subject can read.

* `witPair_rust_ne`: `witS … mt … ≠ witS … mt' …` for `mt ≠ mt'`.
* `witISA_kheap`: the two spec heaps differ at `idleScPtr` only.
* the bystander fact (`¬ WitC`) and `PasRefined` at both states, `ReadsEquiv` / `AffectsEquiv` at the entry, and `conf2_spec` at the pair.

Named premises: `OpaqueWA` [P] (as `wit_top_irq`), and in `witPair_conf` the spec-level two-run relation `hEV` and `DetEmb` (S3a). New module.
-/
import Fl4ProofsA64.P4.ConfEntryBridgeA
import Fl4ProofsA64.P4.AcWitPolS3b
import Fl4ProofsA64.P4.AcScBase
import Fl4ProofsA64.P3.A64WitIrqA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical

noncomputable section

variable {r mt mt' sl : U64} {uw : U64 → U64}

/-! ### The Rust stores differ -/

/-- The word of the idle SC that holds `mt` (`IB + 4096 + 104`). -/
theorem witBud_ex : ∃ b : U64, b.val = IBn + 4200 :=
  ⟨⟨BitVec.ofNat 64 (IBn + 4200)⟩, by
    show (BitVec.ofNat 64 (IBn + 4200)).toNat = IBn + 4200
    rw [BitVec.toNat_ofNat]⟩

theorem witS_bud {b : U64} (hb : b.val = IBn + 4200) (mt : U64) : (witS r wNow mt sl uw).m b = mt := by
  have hi := ibv
  have hk := kbv
  have hW : ¬ WitW b := by unfold WitW; omega
  have e : (witS r wNow mt sl uw).m b = w1M KB IB 1 r wNow mt sl uw b :=
    witM_keep (c0 := WitMsg.copy) (mem := w1M KB IB 1 r wNow mt sl uw) (b := b) hW
  have h1 : w1M KB IB 1 r wNow mt sl uw b = bootM KB IB 1 r wNow mt b :=
    w1M_idle (P := lay1) (by omega) (by omega) (by omega)
  have h2 : (b.val - (IB : U64).val) % 8192 = 4200 := by omega
  rw [e, h1]
  unfold bootM
  rw [if_neg (by omega), if_pos (by omega), h2, if_neg (by omega), if_pos (by omega)]
  unfold scW
  simp

/-- **The Rust stores differ** when the budgets do. -/
theorem witPair_rust_ne (h : mt ≠ mt') : witS r wNow mt sl uw ≠ witS r wNow mt' sl uw := fun e => by
  obtain ⟨b, hb⟩ := witBud_ex
  have := congrArg (fun s : BS => s.m b) e
  simp only [witS_bud hb] at this
  exact h this

/-! ### The pair at the interrupt entry -/

section
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

/-- The timer view of the run from `witS` with budget `m` (the P3 witness's own). -/
abbrev wiView (r m sl : U64) (uw : U64 → U64) (a : WA) : State Unit → Fl4TimerView :=
  gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow m sl uw) a (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)))

/-- The spec entry the P3 top refines (`Unit`) and its deterministic counterpart (`DetExt`, the view through `trunc`). -/
abbrev wiOpU (r m sl : U64) (uw : U64 → U64) (a : WA) : NonDet (State Unit) Unit :=
  fl4CallKernel (Z := Unit) kLimitA (wiView r m sl uw a) false .interrupt

abbrev wiOpD (r m sl : U64) (uw : U64 → U64) (a : WA) : NonDet (State DetExt) Unit :=
  fl4CallKernel (Z := DetExt) kLimitA (fun s => wiView r m sl uw a (trunc s)) false .interrupt

/-- **The Rust-level two-run non-interference witness pair at the interrupt entry** (module docstring). The Rust stores differ in the idle SC's
budget word; both runs end in P3's `KExitA` record at `Unit` outcomes that are `ReadsEquiv` and `AffectsEquiv`. Named premises: `OpaqueWA` [P],
and (S3a) `d₁` / `d₂` (`DetEmb`) and `hEV` (the `DetExt` two-run relation of the entry), each outcome-guarded. -/
theorem witPair_conf {L : Type} (aag : PASA L) (l : L)
    (hR₁ : PasRefined aag (witISA mt sl uw)) (hR₂ : PasRefined aag (witISA mt' sl uw))
    (hRE : ReadsEquiv aag (witISA mt sl uw) (witISA mt' sl uw)) (hAE : AffectsEquiv aag l (witISA mt sl uw) (witISA mt' sl uw))
    (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (h : mt ≠ mt') (a a' : WA)
    (ha : WClock a (witISA mt sl uw).machineState) (ha' : WClock a' (witISA mt' sl uw).machineState)
    (d₁ : DetEmb (wiOpU r mt sl uw a) (wiOpD r mt sl uw a) (witISA mt sl uw) (fun _ => True))
    (d₂ : DetEmb (wiOpU r mt' sl uw a') (wiOpD r mt' sl uw a') (witISA mt' sl uw) (fun _ => True))
    (hEV : ∀ x ∈ (wiOpD r mt sl uw a (emb (witISA mt sl uw))).1, ∀ y ∈ (wiOpD r mt' sl uw a' (emb (witISA mt' sl uw))).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aag (witISA mt sl uw) ∧ PasRefined aag (witISA mt' sl uw) ∧
      ReadsEquiv aag (witISA mt sl uw) (witISA mt' sl uw) ∧ AffectsEquiv aag l (witISA mt sl uw) (witISA mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false))) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false))) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ (wiOpU r mt sl uw a (witISA mt sl uw)).1 ∧ ((), τ₂) ∈ (wiOpU r mt' sl uw a' (witISA mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aag τ₁ τ₂ ∧ AffectsEquiv aag l τ₁ τ₂ := by
  obtain ⟨-, h₁⟩ := wit_top_irq hL O hsl hr a ha (uw := uw) (mt := mt) (r := r)
  obtain ⟨-, h₂⟩ := wit_top_irq hL O hsl hr a' ha' (uw := uw) (mt := mt') (r := r)
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  exact conf2_spec aag l h₁ h₂ (fun _ _ _ => trivial) (fun _ _ _ => trivial) d₁ d₂ hEV

end

end

end Fl4ProofsA64.P4
