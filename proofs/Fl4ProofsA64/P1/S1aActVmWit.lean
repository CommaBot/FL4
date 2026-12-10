/-
P1 (aarch64, A64-P1 Wave-31 slot 4): **the `SysVMEnter` entry premise is satisfiable at the concrete state `S2`**.

* **`s2_unkPreV`**: `UnkPreV` at `(S2, a)` for any SC set `Ac` with the root TCB's SC in it. The facts are those of `s2_unkPre`
  (`S1aEntryW22S4Unk`), for whatever `virtualization` and `vcpu.bound` answer.
* **`s2_unkVm`**: the constructor `S1aEntryOK.unkVm` holds at `S2`, with its `∀ Ac Ub` (`BoundInv.sact` of the chain puts the root SC in `Ac`).

Named premises: [P] `Wit2.OpaqueWA`. Witness-parameter conditions (not [P]) as in `s2_prefix`. No [J]/[S]/[W], no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW22S4Unk
import Fl4ProofsA64.P1.S1aActClose

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r wNow mt sl uw
local notation "H1" => w1H KB IB 1
local notation "SL2" => (bwv (RRb + 64))

/-- **`UnkPreV` at `(S2, a)`** (module docstring). -/
theorem s2_unkPreV (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) (number : Std.I64) (Ac : Set U64)
    (hac : bL.mem (witS r wNow mt sl uw) (scA (bwv RTb)) ≠ 0#u64 → bL.mem (witS r wNow mt sl uw) (scA (bwv RTb)) ∈ Ac) :
    UnkPreV bst AR1 (w1H KB IB 1) Ac (bootCs 1) (w1OS KB IB 1) witExtra SL2 number (witS r wNow mt sl uw) a := by
  obtain ⟨a1, hb, hup⟩ := wit_budget_id (c0 := WitMsg.copy) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  have bs : BudgetSuff bst AR1 S2 a1 := by
    unfold syscall.budget_ok at hb
    rw [hup] at hb
    simp only [bind_ok] at hb
    exact budgetSuff_of_restart hb
  have rv : RunVcpuInv bst (H1).tcbs S2 := fun y hy h0 => absurd (s2_runVcpu_zero hy) h0
  have cb0 := s2_canBlock (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have cb : CanBlock bst (H1).tcbs Ac S2 (bwv RTb) :=
    { mem := cb0.mem, nb := cb0.nb, nrp := cb0.nrp, nq := cb0.nq, nr := cb0.nr, na := cb0.na, ni := cb0.ni, ac := hac }
  have hf : UnkFaultFact bst AR1 (w1H KB IB 1) Ac (bootCs 1) (w1OS KB IB 1) witExtra SL2 number S2 a := by
    unfold UnkFaultFact
    rw [hup]
    refine (WP.spec_ok _).2 ⟨bs, s2_sysPlace, ?_, ?_, rv, ?_⟩
    · rw [curW2]; exact cb
    · rw [curW2, s2_rt_running]
      simp [sched.TS_RUNNING, sched.TS_INACTIVE]
    · rw [curW2]
      exact s2_fault_rv _ _
  have hbud : sched.update_timestamp bst AR1 S2 a ⦃ s2 a2 => BudgetSuff bst AR1 s2 a2 ∧ RunVcpuInv bst (H1).tcbs s2 ⦄ := by
    rw [hup]
    exact (WP.spec_ok _).2 ⟨bs, rv⟩
  unfold UnkPreV
  refine WP.spec_mono (Wit2.ar1_total.virtualization a) fun i _ => ⟨fun _ => ?_, fun _ => hf⟩
  exact WP.spec_mono (vcpu.bound.spec _ _) fun _ _ => ⟨fun _ => hbud, fun _ => hf⟩

/-- **`S1aEntryOK.unkVm` at `S2`** (module docstring). -/
theorem s2_unkVm (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState)
    (Vc Uq Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop)
    (Ty : BS → Prop) :
    S1aEntryOK bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty witExtra SL2
      (witS r wNow mt sl uw) a fl4_abi.syscall.SysVMEnter := by
  obtain ⟨hcur, hact, -⟩ := s2_root_current (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have cb0 := s2_canBlock (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  refine S1aEntryOK.unkVm ?_ fun Ac Ub D => ?_
  · rw [curW2, s2_rt_running]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  · exact s2_pfx (fun s => UnkPreV bst AR1 H1 Ac (bootCs 1) (w1OS KB IB 1) witExtra SL2 fl4_abi.syscall.SysVMEnter s a)
      (s2_unkPreV O hsl hr a ha _ Ac fun h0 =>
        D.ch.blk.2.1.sact _ cb0.mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hact, hcur⟩))))) h0)

end

end Fl4ProofsA64.P3.Wit
