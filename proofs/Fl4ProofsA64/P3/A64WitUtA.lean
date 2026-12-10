/-
P3 (aarch64, A64-P3 Stage 4, line ut): **the premise-level witness of the Untyped Retype-with-reset arm** (`UtScopeA.retypeRst`).

At the A64 witness world (`P3/A64Wit2*`; `resetChunkBits = 16` in `P3/A64Wit2PlatA`) the new [S]/[P] premises and the
state-level fields of the arm are satisfiable:

* `wit_ut_cap`: the root CNode slot `53` of the Send witness state `witS` holds the RAM untyped `Untyped (UTb) 20 0 false` (free
  index 0), so the `fi = 0` reset (`hS`) applies and no chunk is cleared;
* `wit_ut_nochild`: the spec CDT of the witness has no child of that slot (`hnochild`);
* `wit_ut_prems`: `n = numNodes ≤ numNodes`, `numNodes = 1`, `hCs`, `hIpa` (`S2IpaE`), `hchunk`, and `hS`; `hPost` is
  vacuous (`fi = 0`).

Not instantiated here (post-Stage-4 backlog, needs its own `witSuN mn mu` world with an UntypedRetype message): the message-dependent
fields (`hlbl`, `hargs`, `hex`, `hdecS`, `hpin`).

`wit_utChunk_prems` does the same for the chunk-loop arms' platform premises. Not instantiated for them: a used untyped
(`fi ≠ 0`), the reset run (`hres`), `DelPlatA`, the entry clock and the post-reset barriers (`hPost`, a statement about
the opaque barrier operations): the run witness is the witness line's backlog.

Named premises: `OpaqueWA` [P]. New module.
-/
import Fl4ProofsA64.P3.A64Wit2TierA
import Fl4ProofsA64.P3.A64WitCopyA
import Fl4ProofsA64.P3.Stage3UtArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

/-- **The RAM untyped of the witness state**: root CNode slot `53`, free index `0`. -/
theorem wit_ut_cap {r now mt sl : U64} {uw : U64 → U64} :
    capA bst (witS r now mt sl uw) (rs 53) = .Untyped (bwv UTb) 20#u64 0#u64 false := by
  rw [capS2_rs (c0 := WitMsg.copy) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (i := 53) (by norm_num)
    (by unfold rs; rw [bwv_val (by norm_num)])]
  rfl

/-- **No CDT child of the untyped** at the witness (the spec CDT is `w1CdtA`). -/
theorem wit_ut_nochild : ¬ ∃ x, w1CdtA x = some (w1RrSlotA 53) := by
  rintro ⟨x, h⟩
  unfold w1CdtA at h
  split_ifs at h <;> first | cases h | (obtain h' := Option.some.inj h; simp [w1RrSlotA, bitsOfA] at h')

/-- **The Untyped reset arm's new premises hold at the witness world.** -/
theorem wit_ut_prems (O : OpaqueWA) (a : WA) :
    Fl4SpecA64.fl4A64Platform.numNodes ≤ Fl4SpecA64.fl4A64Platform.numNodes ∧ Fl4SpecA64.fl4A64Platform.numNodes = 1 ∧
      (∀ c ∈ witZA.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) ∧ S2IpaE AR1 a ∧
      Fl4SpecA64.resetChunkBits = 16 ∧
      (∀ {r now mt sl : U64} {uw : U64 → U64} (p sb fi : U64),
        capA bst (witS r now mt sl uw) (rs 53) = .Untyped p sb fi false → sb.val < 16 ∨ fi = 0#u64) := by
  refine ⟨le_refl _, O.nodes, wit_hCs O, ⟨40#u64, rfl, by rw [O.ipaBits]; rfl⟩, O.chunk, ?_⟩
  intro r now mt sl uw p sb fi h
  rw [wit_ut_cap] at h
  obtain ⟨-, -, rfl, -⟩ := capability.Cap.Untyped.inj h
  exact Or.inr rfl

/-- **Platform and state premises of the chunk-loop arms** (`UtPreScopeA.retypeRstPre`, `UtScopeA.retypeRstBig`) at the
witness world: one core, the chunk size, the entry `CounterStepA`, and the untyped of slot `53` is at least a chunk. -/
theorem wit_utChunk_prems (O : OpaqueWA) {c0 : WitMsg} {mt sl : U64} {uw : U64 → U64} :
    Fl4SpecA64.fl4A64Platform.numNodes ≤ Fl4SpecA64.fl4A64Platform.numNodes ∧
      (∀ c ∈ witZA.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) ∧ Fl4SpecA64.resetChunkBits = 16 ∧
      Sched.CounterStepA (witSAc c0 wNow mt sl uw) ∧
      (∀ {r now mt sl : U64} {uw : U64 → U64} (p sb fi : U64),
        capA bst (witS r now mt sl uw) (rs 53) = .Untyped p sb fi false → 16 ≤ sb.val) := by
  refine ⟨le_refl _, wit_hCs O, O.chunk, wit_counterStep, ?_⟩
  intro r now mt sl uw p sb fi h
  rw [wit_ut_cap] at h
  obtain ⟨-, rfl, -, -⟩ := capability.Cap.Untyped.inj h
  decide

end

end Fl4ProofsA64.P3.Wit
