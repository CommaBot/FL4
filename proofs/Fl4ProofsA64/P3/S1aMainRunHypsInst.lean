import Fl4ProofsA64.P3.S1aMainRun7Closed

/-!
P3 (aarch64, W36 slot 1): **the premise group of the closed main-line combos is jointly inhabited**.

* **`main_hyps_inst`**: parameters and an arch state satisfy the four parameter premises together (`UtUw uw`,
  `MIN_BUDGET ≤ sl`, `specPtr r = armGlobalPtPtr`, `WClock a …`). No premise.
* **`opaque_kernelConfig_ex`**: one `KernelConfig` value has every `kernelConfig` field that `OpaqueWA` and
  `OpaqueUtWA` constrain (`retypeFanOutLimit = 256` with the four of `kernelConfig_ex`).
* **`main_run_3_inst`** / **`main_run_5_inst`**: `main_run_3` / `main_run_5` applied at such parameters, under `O` and
  `OU` only.
* **`main_run_7_inst`**: the end state of the seven-step main line, with its conjuncts written out: the new thread is current
  and `Running`; the root thread is `Running`, queued and alone in the priority-255 ready queue. Under `O` and `OU`
  only.

`OpaqueWA` ([P]) and `OpaqueUtWA` ([W]) are premises about `opaque` constants: no Lean term proves or refutes them, and the
model values (`P3/A64Wit2PlatA`, `opaque_kernelConfig_ex`, `fl4A64Virt := false`) only show that the constants' types have
such values. **Non-vacuity witnesses.** The five theorems `main_hyps_inst`, `opaque_kernelConfig_ex`, `main_run_3_inst`,
`main_run_5_inst` and `main_run_7_inst` are non-vacuity witnesses: their existentials are unpinned by design, they show
that the premise group is inhabited. The theorem to cite for the main line is `main_run_k` (`main_run_3`, `main_run_5`,
`main_run_7`), not the `_inst`.
New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

/-- **The parameter premises hold together** (module docstring).
Non-vacuity witness: its existentials are unpinned by design, it shows the premise group is
inhabited. Cite `main_run_k` for the main line, not this theorem. -/
theorem main_hyps_inst : ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA), UtUw uw ∧ Fl4SpecA64.MIN_BUDGET ≤ sl.bv ∧
    specPtr r = Fl4SpecA64.armGlobalPtPtr ∧
    Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState := by
  obtain ⟨uw, U⟩ := utUw_ex
  obtain ⟨sl, -, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow 0#u64 sl uw).machineState
  exact ⟨r, 0#u64, sl, uw, a, U, hsl, hr, ha⟩

/-- **One `KernelConfig` value for both `opaque` premises** (module docstring).
Non-vacuity witness: its existential is unpinned by design, it shows the premise group is
inhabited. Cite `main_run_k` for the main line, not this theorem. -/
theorem opaque_kernelConfig_ex : ∃ kc : Fl4SpecA64.KernelConfig, kc.numDomains = 1 ∧ kc.maxIRQ = 5375 ∧
    kc.configArmGicV3 = false ∧ kc.resetChunkBits = 16 ∧ kc.retypeFanOutLimit = 256#64 :=
  ⟨{ numDomains := 1, numDomains_not_zero := by decide, numDomains_fits_domainBits := by decide,
     resetChunkBits := 16, retypeFanOutLimit := 256, maxIRQ := 5375, maxIRQ_less_2p_irqBits := by decide,
     irqVTimerEvent_le_maxIRQ := by decide, physBase := 0x40000000, configArmGicV3 := false,
     configDisableWfiWfeTraps := false, l1CacheLineSizeBits := 6, cacheLineBits_sanity := by decide },
    rfl, rfl, rfl, rfl, rfl⟩

/-- **`main_run_3` has a run under the two `opaque` premises alone** (module docstring).
Non-vacuity witness: its existentials are unpinned by design, it shows the premise group is
inhabited. Cite `main_run_3` for the main line, not this theorem. -/
theorem main_run_3_inst (O : OpaqueWA) (OU : OpaqueUtWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS)
      (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS) (a' a1 a2 : WA) (y2 : BS) (a4 : WA) (g3 : S1aG BS)
      (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA),
      MainRun3Post r mt sl uw (fun _ => 0) (fun _ => 0) Wit2.ar1_plat.ipa a Pp H' OS1 q aligned nt us win g' res s' a' a1
        a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 := by
  obtain ⟨r, mt, sl, uw, a, U, hsl, hr, ha⟩ := main_hyps_inst
  exact ⟨r, mt, sl, uw, a, main_run_3 O OU U hsl hr _ _ _ a ha⟩

/-- **`main_run_5` has a run under the two `opaque` premises alone** (module docstring).
Non-vacuity witness: its existentials are unpinned by design, it shows the premise group is
inhabited. Cite `main_run_5` for the main line, not this theorem. -/
theorem main_run_5_inst (O : OpaqueWA) (OU : OpaqueUtWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS)
      (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS) (a' a1 a2 : WA) (y2 : BS) (a4 : WA) (g3 : S1aG BS)
      (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 y5 : BS),
      MainRun5Post r mt sl uw (fun _ => 0) (fun _ => 0) a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3
        a5 q3 H3 a6 a7 y4 y5 := by
  obtain ⟨r, mt, sl, uw, a, U, hsl, hr, ha⟩ := main_hyps_inst
  exact ⟨r, mt, sl, uw, a, main_run_5 O OU U hsl hr _ _ a ha⟩

/-- **The end of the seven-step main line** (module docstring).
Non-vacuity witness: its existentials but `Pp` are unpinned by design, it shows the premise group is
inhabited. Cite `main_run_7` for the main line, not this theorem. -/
theorem main_run_7_inst (O : OpaqueWA) (OU : OpaqueUtWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (Pp : Set U64) (g3 : S1aG BS) (y : BS),
      S1aRunG bst AR1 {bwv KTb} (fun _ => 0) (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw (fun _ => 0) (fun _ => 0) Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g3 y ∧
      -- the new thread is current and `Running`
      bL.curW y = bwv (UTb + 4096) ∧ bL.mem y (stA (bwv (UTb + 4096))) = sched.TS_RUNNING ∧
      -- the root thread is `Running`, queued, alone in the priority-255 ready queue
      bL.mem y (stA (bwv RTb)) = sched.TS_RUNNING ∧ bL.mem y (inqA (bwv RTb)) = sched.Q_QUEUED ∧
      Q255Words (st := bst) y (bL.cpu y) (bwv RTb) ∧ Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw) := by
  obtain ⟨r, mt, sl, uw, a, U, hsl, hr, ha⟩ := main_hyps_inst
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5,
    z, y, M⟩ := main_run_7 O OU U hsl hr (fun _ => 0) (fun _ => 0) a ha
  have hPp := M.1.1.1.1.1.1
  unfold CfgTwoPost at hPp
  repeat replace hPp := hPp.2
  obtain ⟨-, run7, -, -, hend, -, hst, hinq, hq, -, -⟩ := M
  exact ⟨r, mt, sl, uw, Pp, g3, y, run7, hend.1, hend.2, hst, hinq, hq, hPp⟩

end

end Fl4ProofsA64.P3.Wit
