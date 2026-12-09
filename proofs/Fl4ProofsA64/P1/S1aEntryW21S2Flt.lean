/-
P1 (aarch64, A64-P1 Wave-21 slot 2, part 1): **`SnFlt` at the root-current state `S2`** (prefix `s2flt_`).

`SnFlt` (`S1aCSendVC`) is the fault-walk fact of the blocking `Send` entry: the placement `SysPlace`, `CanBlock` of the current thread, its state not `TS_INACTIVE`,
and `RunVcpuInv`. At `S2 = witS …` (A64-P3: `w1` with the root TCB current, a CNode Copy message in its registers):
* `s2_rt_running`: the root TCB's `STATE` word is `TS_RUNNING` at `S2` (`rt_stA1`);
* `s2_canBlock`: `CanBlock` of the root TCB: not blocked, not queued (`m1_inq`), not the switch-to candidate (`actW2 = 0`), not the idle thread, its SC (`SCb`) active;
* **`s2_snFlt`**: `SnFlt` with `witExtra`, `SL2` (`s2_sysPlace`), `s2_canBlock`, `RunVcpuInv` from `s2_runVcpu_zero` (every `RUN_VCPU` word is 0).

Named premises: none (`now`, `r`, `mt`, `sl`, `uw` arbitrary). New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW20S2Run
import Fl4ProofsA64.P1.S1aEntryW20S2Dec
import Fl4ProofsA64.P1.S1aCSendVC

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r now mt sl uw
local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "SL2" => (bwv (RRb + 64))

/-- The root TCB's `STATE` word is `TS_RUNNING` at `S2`. -/
theorem s2_rt_running : bL.mem S2 (stA (bwv RTb)) = sched.TS_RUNNING := by
  rw [stA2 w1_rtT, rt_stA1]
  unfold sched.TS_RUNNING
  rfl

/-- **`CanBlock` of the root TCB at `S2`** (module docstring). -/
theorem s2_canBlock : CanBlock bst (H1).tcbs (H1).scs S2 (bwv RTb) := by
  have hq : bL.mem S2 (inqA (bwv RTb)) = 0#u64 := by
    rw [inqA2 w1_rtT]
    exact m1_inq (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 w1_rtT
  have hrt : (bwv RTb).val = RTb := bwv_val (by norm_num)
  refine
    { mem := w1_rtT
      nb := by rw [s2_rt_running]; exact not_blocked_running
      nrp := by rw [s2_rt_running]; exact running_ne.1
      nq := by rw [hq]; simp
      nr := by rw [hq]; simp
      na := fun e => by
        rw [actW2] at e
        have := congrArg UScalar.val e
        rw [hrt] at this
        simp at this
      ni := fun e => by
        rw [idleW2] at e
        have h := w1_idleV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1
        have := congrArg UScalar.val e
        rw [h, hrt, ibv] at this
        omega
      ac := fun _ => by
        rw [scA2 w1_rtT, rt_scA1]
        exact w1_rsc }

/-- **`SnFlt` at the root-current state `S2`** (module docstring). -/
theorem s2_snFlt : SnFlt bst (H1) (bootCs 1) (w1OS KB IB 1) (H1).scs S2 := by
  refine ⟨witExtra, SL2, s2_sysPlace, ?_, ?_, ?_⟩
  · rw [curW2]; exact s2_canBlock
  · rw [curW2, s2_rt_running]
    unfold sched.TS_RUNNING sched.TS_INACTIVE
    decide
  · intro t ht h
    exact absurd (s2_runVcpu_zero ht) h

end

end Fl4ProofsA64.P3.Wit
