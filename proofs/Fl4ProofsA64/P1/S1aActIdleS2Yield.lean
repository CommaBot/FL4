import Fl4ProofsA64.P1.S1aActIdleYldChain
import Fl4ProofsA64.P1.S1aActIdleInvWit2
import Fl4ProofsA64.P1.S1aActRun2S2

/-!
P1 (aarch64, Wave 33 slot 2): **`IdleInv` at the exit of `S2`'s `Yield` entry** (`s2_yield_exit_idleInv`).

* **`s2_tmz`**, **`s2_noVm`**: at `S2` the current node's `TIMER_MIN` word is 0 (a boot node word past offset 88, kept by the witness and `w1_node`) and every TCB is idle (`TS_IDLE`)
  or the root (`TS_RUNNING`), so no thread is in `TS_RUNNING_VM`.
* **`s2_yield_exit_idleInv`**: for the `Yield` syscall from `S2` (`syscall bst AR1 (witS …) a SysYield false = ok (x, s', a')`, the entry of `s2_run_exists` / `s2_run2_suff`),
  `IdleInv bst s'` (and `NoVm`). No premise beyond the witness parameters of `s2_run_exists` ([P] `OpaqueWA`, `MIN_BUDGET ≤ sl.bv`, `specPtr r = armGlobalPtPtr`, `WClock a …`).
  No `[S]`, no `[V?]`.

Not covered: runs with a guest in `TS_RUNNING_VM` or a non-empty timer tree (`syscall.finish.idleInv`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

/-- **At `S2` no thread is in `TS_RUNNING_VM`** (module docstring). -/
theorem s2_noVm : NoVm bst (w1H KB IB 1).tcbs (witS r wNow mt sl uw) := by
  intro t ht
  rw [stA2 ht]
  rcases m1_st (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 ht with ⟨-, e⟩ | ⟨-, e⟩ <;>
    rw [e] <;> (unfold sched.TS_RUNNING_VM; decide)

/-- **At `S2` the current node's timer tree is empty** (module docstring). -/
theorem s2_tmz : TmZ bst (witS r wNow mt sl uw) := by
  have hk := node_keep (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64) (o := layout.node.TIMER_MIN)
    (by simp) (by simp [layout.node.TIMER_MIN]) (fun _ => by simp [layout.node.TIMER_MIN])
  have h1 := w1_node lay1 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64) (K := layout.node.TIMER_MIN)
    (by simp) (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
  have h0 := nz (r := r) (now := wNow) (mt := mt) lay1.w0 (zero_cs lay1.w0) (K := layout.node.TIMER_MIN) (k := 112)
    (by simp [layout.node.TIMER_MIN]) (by omega) (NZ.ge (by omega))
  show bL.mem (witS r wNow mt sl uw) (bL.nodeAt (witS r wNow mt sl uw) 0#u64 layout.node.TIMER_MIN) = 0#u64
  rw [nodeAt21 (c0 := WitMsg.copy), hk, h1, h0]

/-- **`IdleInv` at the exit of `S2`'s `Yield` entry** (module docstring). -/
theorem s2_yield_exit_idleInv (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) {x : Bool} {s' : BS} {a' : WA}
    (e : syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysYield false = ok (x, s', a')) :
    IdleInv bst s' ∧ NoVm bst (w1H KB IB 1).tcbs s' := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ :=
    s2_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have hpre := s2_prefixB (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  have hspec := syscall.syscall.yield.idleInvD Wit2.ar1_total a D Pz hU hC ni hRV hpre s2_idleInv ⟨s2_tmz, s2_noVm⟩
  rw [e] at hspec
  simpa only [WP.spec_ok, WP.uncurry'_pair] using hspec

end

end Fl4ProofsA64.P3.Wit
