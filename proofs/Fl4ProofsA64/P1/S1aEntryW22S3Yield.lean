/-
P1 (aarch64, A64-P1 Wave-22 slot 3): **the `Yield` witness of the entry theorem** (prefix `s2yield_`).

`syscall.syscall.yield.entK` (`S1aKsbGen`) at the concrete root-current state `S2 = witS r wNow mt sl uw` (A64-P3: the root TCB current), over the concrete
arch `AR1`. Every premise is discharged:
* the prefix (`NEXT_IP` / `FAULT_IP` / `TRAP_SYSCALLS` / `update_timestamp` with `BudgetSuff`), `D`, `Pz`, `hU` are W20's (`s2_prefix`, `s2_chainAR1`,
  `s2_sysPlace`, `s2_decPre.user`);
* the current-SC facts are read off `S2` (`cscW2`, `actW2`, the root TCB's SC `SCb`), `CanBlock` is `s2_canBlock`, `RunVcpuInv` holds because every
  `RUN_VCPU` word is 0 (`s2_runVcpu_zero`);
* **`RunVcpuInv` after `handle_yield`**: `handle_yield` is not run concretely. `handle_yield.sw` (`S1aEntrySysYieldA`) posts `VKeep`, whose `run` field
  keeps every TCB's `RUN_VCPU` word, so they are all still 0.

Results: **`s2_yield_entK`** (the entry at `S2`, parameter premises as W20's), **`s2_yield_entK_closed`** (parameters and arch state existential; premise
`[P] Wit2.OpaqueWA` only). No [J]/[W]/[S], no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW21S2Flt
import Fl4ProofsA64.P1.S1aEntryW20S2Top

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r now mt sl uw
local notation "H1" => w1H KB IB 1

/-- **`syscall.syscall.yield.entK` at the root-current state `S2`** (module docstring). -/
theorem s2_yield_entK (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := WitMsg.copy) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine syscall.syscall.yield.entK Wit2.ar1_total a D s2_sysPlace (hp _ ?_) s2_decPre.user
  have hcsc : bL.mem (witS r wNow mt sl uw) (scA (bL.curW (witS r wNow mt sl uw))) ≠ 0#u64 →
      bL.cscW (witS r wNow mt sl uw) = bL.mem (witS r wNow mt sl uw) (scA (bL.curW (witS r wNow mt sl uw))) := by
    intro _
    rw [curW2, scA2 w1_rtT, rt_scA1, cscW2]
  have hna : bL.actionW (witS r wNow mt sl uw) ≠ bL.curW (witS r wNow mt sl uw) := by
    rw [actW2, curW2]
    intro e
    have := congrArg UScalar.val e
    rw [bwv_val (show RTb < 2 ^ 64 by norm_num)] at this
    simp at this
  have hcA : bL.cscW (witS r wNow mt sl uw) ∈ (H1).scs := by rw [cscW2]; exact w1_rsc
  have hcb : CanBlock bst (H1).tcbs (H1).scs (witS r wNow mt sl uw) (bL.curW (witS r wNow mt sl uw)) := by
    rw [curW2]; exact s2_canBlock
  have hRV : RunVcpuInv bst (H1).tcbs (witS r wNow mt sl uw) := fun t ht h =>
    absurd (s2_runVcpu_zero ht) h
  refine ⟨s2_sysPlace, hcsc, hna, hcA, hcb, hRV, ?_⟩
  refine WP.spec_mono (syscall.handle_yield.sw Wit2.ar1_total a1 D.I D.ch.sys D.ch.sym D.ch.blk s2_sysPlace D.ch.hks
    hcsc hna hcA hcb hRV) fun res W => ?_
  obtain ⟨s3, a3⟩ := res
  simp only [WP.uncurry'_pair] at W ⊢
  intro t ht h
  exact absurd (by rw [W.2.2.run t ht, s2_runVcpu_zero ht]) h

/-- **The closed entry witness for `SysYield`**: parameters and an arch state exist for which `yield.entK`'s conclusion holds; only `[P] OpaqueWA`. -/
theorem s2_yield_entK_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
        S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  exact ⟨r, 0#u64, sl, uw, a, s2_yield_entK O hsl hr a ha⟩

end

end Fl4ProofsA64.P3.Wit
