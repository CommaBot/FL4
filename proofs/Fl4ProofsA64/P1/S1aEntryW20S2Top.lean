/-
P1 (aarch64, A64-P1 Wave-20 integration, SKELETON): **`s2_sendC_nb_entK`** (prefix `s2top_`).
-/
import Fl4ProofsA64.P1.S1aEntryW20S2Dec
import Fl4ProofsA64.P1.S1aEntryW20S2Run
import Fl4ProofsA64.P1.S1aEntryW19S2Chain
import Fl4ProofsA64.P1.S1aKsbGen
import Fl4ProofsA64.P3.A64Wit2EntryA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "SL2" => (bwv (RRb + 64))

/-- **`SnQC` at `(S2, a)`** from `SnRun` (the interface `hP` of `s2_snRun`). -/
theorem s2_snQC (U : WitUw uw) (a : WA)
    (hP : syscall.handle_invocation bst AR1 S2 a false false false false 2#u64 ⦃ _ s1 _ =>
      SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s1 witExtra SL2 ∧
        ∀ t ∈ (H1).tcbs, bL.mem s1 (runVcpuA t) = bL.mem S2 (runVcpuA t) ⦄) :
    SnQC bst AR1 H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs witExtra SL2 false S2 a := by
  intro cptr hc
  have h2 : cptr = 2#u64 := by
    rw [tcb_reg_eqA, curW2, wit_capWord] at hc
    exact (ok_inj_ff hc).symm
  subst h2
  exact ⟨s2_snDecC U, fun h => absurd h (by simp), s2_snRun U a hP⟩

/-- **The assembled entry**, with the prefix shell (`SnPreC`) as a premise. -/
theorem s2_sendC_nb_of_pre (a : WA)
    (hpre : SnPreC bst AR1 H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs witExtra SL2 false S2 a)  :
    syscall.syscall bst AR1 S2 a fl4_abi.syscall.SysNBSend false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_s1aChainD (c0 := WitMsg.copy) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    Wit2.ar1_total Wit2.ar1_plat (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  exact syscall.syscall.sendC.entK Wit2.ar1_total a (Or.inr ⟨rfl, rfl⟩) D s2_sysPlace hpre s2_decPre.user

end

end Fl4ProofsA64.P3.Wit
