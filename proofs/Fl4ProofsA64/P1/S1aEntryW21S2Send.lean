/-
P1 (aarch64, A64-P1 Wave-21 slot 2, part 3): **the blocking `Send` witness of the entry theorem** (prefix `s2send_`).

`syscall.syscall.sendC.entK` (`S1aKsbGen`) at the concrete root-current state `S2 = witS r wNow mt sl uw` (A64-P3: the root TCB current, `WitMsg.copy`, a CNode Copy of the root CNode cap's slot 2,
in its registers), over the concrete arch `AR1`, for **`SysSend` (`blk = true`)**, the companion of W20-S2's `s2_sendC_nb_entK` (`SysNBSend`). The entry's `hnum` is `Or.inl ⟨rfl, rfl⟩`. Every premise is discharged:
* the prefix, `D`, `Pz`, `hU`, `SnDecC` are W20's (`s2_prefix`, `s2_chainAR1`, `s2_sysPlace`, `s2_decPre.user`, `s2_snDecC`);
* **`SnFlt`** (the one premise `blk = true` adds) is `s2_snFlt` (`S1aEntryW21S2Flt`);
* **`SnRun`** is `s2_snRunB … true` (`S1aEntryW21S2RunG`).

Results: **`s2_send_entK`** (the entry at `S2`, parameter premises as W20's), **`s2_send_entK_ex`** (parameters exist), **`s2_send_entK_closed`** (the arch state also existential; premise `[P] Wit2.OpaqueWA` only).

Remaining premises: [P] `Wit2.OpaqueWA` (as W20-S2: P3's bundle of facts about the `opaque` constants); [W] `WitUw uw`, inhabited by `witUw_ex`. No `[J]`, no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW21S2Flt
import Fl4ProofsA64.P1.S1aEntryW21S2RunG
import Fl4ProofsA64.P1.S1aEntryW20S2Top

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "SL2" => (bwv (RRb + 64))

/-- **`SnQC` at `(S2, a)` for `blk = true`**: the `CAP` register reads 2, then `s2_snDecC`, `s2_snFlt` and `s2_snRunB`. -/
theorem s2_snQC_blk (U : WitUw uw) (a : WA) :
    SnQC bst AR1 H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs witExtra SL2 true S2 a := by
  intro cptr hc
  have h2 : cptr = 2#u64 := by
    rw [tcb_reg_eqA, curW2, wit_capWord] at hc
    exact (ok_inj_ff hc).symm
  subst h2
  exact ⟨s2_snDecC U, fun _ => s2_snFlt, s2_snRunB U a true⟩

/-- **The assembled entry for `SysSend`**, with the prefix shell (`SnPreC`) as a premise. -/
theorem s2_send_of_pre (a : WA)
    (hpre : SnPreC bst AR1 H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs witExtra SL2 true S2 a) :
    syscall.syscall bst AR1 S2 a fl4_abi.syscall.SysSend false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.copy) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  exact syscall.syscall.sendC.entK Wit2.ar1_total a (Or.inl ⟨rfl, rfl⟩) D s2_sysPlace hpre s2_decPre.user

/-- **`syscall.syscall.sendC.entK` for `SysSend` at the root-current state `S2`** (module docstring). -/
theorem s2_send_entK (O : Wit2.OpaqueWA) (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysSend false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := WitMsg.copy) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  refine s2_send_of_pre a ?_
  exact hp (fun s a2 => SnQC bst AR1 H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs witExtra SL2 true s a2)
    (s2_snQC_blk U a1)

/-- **The closed corollary**: witness parameters exist for which `s2_send_entK` holds for every arch state of the clock. -/
theorem s2_send_entK_ex (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64), WitUw uw ∧ Fl4SpecA64.MIN_BUDGET ≤ sl.bv ∧
      specPtr r = Fl4SpecA64.armGlobalPtPtr ∧
      ∀ a : WA, Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState →
        syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysSend false ⦃ _ s' _ =>
          S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨sl, uw, hsl, U⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  exact ⟨r, 0#u64, sl, uw, U, hsl, hr, fun a ha => s2_send_entK O U hsl hr a ha⟩

/-- **The closed entry witness for `SysSend`**: parameters and an arch state exist for which `sendC.entK`'s conclusion holds; only `[P] OpaqueWA`. -/
theorem s2_send_entK_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysSend false ⦃ _ s' _ =>
        S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨r, mt, sl, uw, -, -, -, h⟩ := s2_send_entK_ex O
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow mt sl uw).machineState
  exact ⟨r, mt, sl, uw, a, h a ha⟩

end

end Fl4ProofsA64.P3.Wit
