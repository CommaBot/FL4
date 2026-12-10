import Fl4ProofsA64.P1.S1aActCloseK
import Fl4ProofsA64.P1.QueueUtRetype

/-!
P1 (aarch64, Wave 30 slot 5): **`S1aRunK` is inhabited at the concrete state `S2`.**

`s2_run_exit` (S1aActCloseK) says every run from `S2` ends in an exit state; this file shows there is such a run: the first `Yield` entry
(`S1aStepAny.sys` with `S1aEntryOK.yield`, whose prefix is `s2_prefixB`) from `S2`, with `S2`'s own `SysPlace` (`s2_sysPlace`). So `s2_run_exit` is not
vacuous. **`s2_run_exists`**: `∃ s', S1aRunK … S2 s'` (witness parameters as `s2_yield_user_yield`'s; [P] `OpaqueWA`).

Premises: [P] `Wit2.OpaqueWA`; witness parameters `MIN_BUDGET ≤ sl.bv`, `specPtr r = armGlobalPtPtr`, `WClock a …`. No `[S]`/`[J]`/`[W]` in the theorem of this file (the run it exhibits is one `Yield` entry). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

/-- **A run exists from `S2`** (module docstring). -/
theorem s2_run_exists (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    ∃ s' : BS, S1aRunK bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
      (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
      (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) (witS r wNow mt sl uw) s' := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ :=
    s2_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have hpre := s2_prefixB (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  have hspec := syscall.syscall.yield.entD Wit2.ar1_total a D Pz hU hC ni hRV hpre
  obtain ⟨⟨x, s', a'⟩, e, -⟩ := spec_exists_u (P := fun _ => True) (WP.spec_mono hspec fun _ _ => trivial)
  exact ⟨s', S1aRunK.first Pz (S1aStepAny.sys (S1aEntryOK.yield hpre) e)⟩

end

end Fl4ProofsA64.P3.Wit
