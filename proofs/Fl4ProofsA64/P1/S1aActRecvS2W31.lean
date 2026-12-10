import Fl4ProofsA64.P1.S1aActRecvW31
import Fl4ProofsA64.P1.S1aEntryW30S5Ent
import Fl4ProofsA64.P1.S1aEntryW21S2Flt

/-!
P1 (aarch64, Wave 31 slot 3): **`recv.entDF`'s premise holds at the concrete state `S2`**, so the entry is not vacuous.

* **`s2_recv_closed`**: at the entry state `S2` (`s2_entryState`), the `Recv` syscall ends in an exit state. Its premise `S1aPre … True` is `Yield`'s prefix
  (`s2_prefixB`) and `stA cur = TS_RUNNING` (`s2_rt_running`). Which arm of `handle_recv` the run takes is not stated here.

Premises: [P] `Wit2.OpaqueWA`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

set_option maxHeartbeats 16000000 in
/-- **A `Recv` from `S2` ends in an exit state** (module docstring). -/
theorem s2_recv_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra (bwv (RRb + 64)) (witS r wNow mt sl uw) ∧
      syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysRecv false ⦃ _ s' _ =>
        S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
          (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
          S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine ⟨r, 0#u64, sl, uw, a, E, ?_⟩
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
  have nvm : bL.mem (witS r wNow 0#u64 sl uw) (stA (bL.curW (witS r wNow 0#u64 sl uw))) ≠ sched.TS_RUNNING_VM := by
    rw [curW2, s2_rt_running]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre : S1aPre bst AR1 (witS r wNow 0#u64 sl uw) a (fun _ _ => True) :=
    WP.spec_mono (s2_prefixB (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha) fun _ h1 =>
      WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => ⟨h3.1, WP.spec_mono h3.2 fun _ h4 => ⟨h4, trivial⟩⟩
  refine WP.spec_mono (syscall.syscall.recv.entDF Wit2.ar1_total a (blk := true) (rep := true)
    (Or.inl ⟨rfl, rfl, rfl⟩) D Pz hU hC ni nvm hRV hpre) fun res h => ?_
  obtain ⟨x, y, z⟩ := res
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨hSE, hsa, hcr, hrv⟩, Ac', Ub', -, c⟩ := h
  exact ⟨⟨Ac', Ub', c⟩, hSE, hsa, hcr, hrv⟩

end

end Fl4ProofsA64.P3.Wit
