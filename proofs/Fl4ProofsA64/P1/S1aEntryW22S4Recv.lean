/-
P1 (aarch64, Wave 22 slot 4, part 3): **the cap-fault `NBRecv` witness of `syscall.syscall.recv.entK`** (prefix `s3recv_`).

`syscall.syscall.recv.entK` (`S1aKsbRecv`) at the concrete root-current state `S3 = witSc cFail r wNow mt sl uw` (A64-P3's receive witness, `P3/A64WitRcA`: the root TCB's `CAP` register is `8192`, outside the root CNode's 13-bit
window) over `AR1`, for `SysNBRecv` (`blk = false`, `rep = true`). `handle_recv` takes the **cap-fault arm**: `lookup_cap` fails with `GuardMismatch 0 64 51` (`wit_lookupCap_fail`), `cap_fault_recv` calls `handle_fault`
with the root thread, whose handler slot is `Null` (`wit_faultCap`); `handle_fault.nullRv` keeps `RunVcpuInv` (every `RUN_VCPU` word is 0: `s2c_runVcpu_zero`). The remaining premises of `hpre`:
* the prefix is the identity at `S3` (`wit_faultIP_id`, `s2_flags0`, any message `c0`); `update_timestamp` returns `(S3, a1)` with a sufficient budget (`wit_budget_id`, `budgetSuff_of_restart`);
* `SysPlace` (`s2c_sysPlace`), `CanBlock` and `STATE = TS_RUNNING` (the `S2` proofs of `S1aEntryW21S2Flt` with `c0 = cFail`), no notification in `w1H` (`w1H_kinds`: `epState ≠ 3` is vacuous), `STATE ≠ TS_RUNNING_VM`.
Only the cap-fault arm is exercised (`w1` has no endpoint or notification object).

Named premises: [P] `Wit2.OpaqueWA`. Witness-parameter conditions (not [P]) as in `s2_prefix`. No [J]/[S]/[W], no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW22S4Unk
import Fl4ProofsA64.P1.S1aKsbRecv
import Fl4ProofsA64.P3.A64WitRcA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "S3" => witSc cFail r wNow mt sl uw
local notation "H1" => w1H KB IB 1
local notation "SL2" => (bwv (RRb + 64))

/-- The root TCB's `STATE` word is `TS_RUNNING` at `S3`. -/
theorem s3_rt_running : bL.mem S3 (stA (bwv RTb)) = sched.TS_RUNNING := by
  rw [stA2 w1_rtT, rt_stA1]
  unfold sched.TS_RUNNING
  rfl

/-- **`CanBlock` of the root TCB at `S3`** (the proof of `s2_canBlock` at `c0 = cFail`). -/
theorem s3_canBlock : CanBlock bst (H1).tcbs (H1).scs S3 (bwv RTb) := by
  have hq : bL.mem S3 (inqA (bwv RTb)) = 0#u64 := by
    rw [inqA2 w1_rtT]
    exact m1_inq (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 w1_rtT
  have hrt : (bwv RTb).val = RTb := bwv_val (by norm_num)
  refine
    { mem := w1_rtT
      nb := by rw [s3_rt_running]; exact not_blocked_running
      nrp := by rw [s3_rt_running]; exact running_ne.1
      nq := by rw [hq]; simp
      nr := by rw [hq]; simp
      na := fun e => by
        rw [actW2] at e
        have := congrArg UScalar.val e
        rw [hrt] at this
        simp at this
      ni := fun e => by
        rw [idleW2] at e
        have h := w1_idleV (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1
        have := congrArg UScalar.val e
        rw [h, hrt, ibv] at this
        omega
      ac := fun _ => by
        rw [scA2 w1_rtT, rt_scA1]
        exact w1_rsc }

/-- **At `S3`, `handle_fault` of the root thread keeps `RunVcpuInv`, for every fault** (`s2_fault_rv` at `c0 = cFail`). -/
theorem s3_fault_rv (a : WA) (f : error.Fault) :
    faults.handle_fault bst AR1 S3 a (bwv RTb) f ⦃ s' _ => RunVcpuInv bst (H1).tcbs s' ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := cFail) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have hz : ∀ y ∈ (H1).tcbs, bL.mem S3 (runVcpuA y) = 0#u64 := fun y hy => s2c_runVcpu_zero hy
  have ht : bwv RTb ∈ (H1).tcbs := (s3_canBlock (r := r) (mt := mt) (sl := sl) (uw := uw)).mem
  refine faults.handle_fault.nullRv a _ f D.ch.blk ht (fun y hy h0 => absurd (hz y hy) h0) ?_ (hz _ ht)
  have := wit_faultCap (c0 := cFail) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rwa [curW2] at this

/-- **`handle_recv` at `S3` (any arch state, `NBRecv`-shaped flags) takes the cap-fault arm and keeps `RunVcpuInv`.** -/
theorem s3_recv_rv (a : WA) (blk rep : Bool) :
    syscall.handle_recv bst AR1 S3 a blk rep ⦃ s' _ => RunVcpuInv bst (H1).tcbs s' ⦄ := by
  unfold syscall.handle_recv
  rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok, wit_lookupCap_fail (c0 := cFail) rfl]
  simp only [bind_ok]
  unfold syscall.cap_fault_recv
  rw [cur_thread_ok, bind_ok, curW2]
  exact s3_fault_rv a _

/-- **`SysPlace` at `S3`** for `witExtra`, `SL2`. -/
theorem s3_sysPlace :
    SysPlace bst (H1) (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) S3 witExtra SL2 := by
  have hext : ∀ x ∈ witExtra.val, x ≠ 0#u64 → x ∈ w1OS KB IB 1 := by
    intro x hx hne
    change x ∈ ([SL2, 0#u64, 0#u64] : List U64) at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; exact sl2_mem
    · exact absurd h hne
    · exact absurd h hne
  exact s2c_sysPlace (c0 := cFail) hext sl2_mem (rr_capSlotW lay1 (i := 2) (by norm_num) sl2v)

/-- **`syscall.syscall.recv.entK` at `S3`** for `SysNBRecv` (module docstring). -/
theorem s3_recv_entK (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc cFail wNow mt sl uw).machineState) :
    syscall.syscall bst AR1 (witSc cFail r wNow mt sl uw) a fl4_abi.syscall.SysNBRecv false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := cFail) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  obtain ⟨a1, hb, hup⟩ := wit_budget_id (c0 := cFail) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  have bs : BudgetSuff bst AR1 S3 a1 := by
    unfold syscall.budget_ok at hb
    rw [hup] at hb
    simp only [bind_ok] at hb
    exact budgetSuff_of_restart hb
  refine syscall.syscall.recv.entK Wit2.ar1_total a (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) D s3_sysPlace ?_
    ((Fl4ProofsA64.P2.BootEpB.w1_userOK (kb := KB) (ib := IB) (nc := 1) (r := r) (now := wNow) (mt := mt)
      (sl := sl) (uw := uw) lay1).ksb rfl)
  rw [tcb_reg_eqA]
  refine (WP.spec_ok _).2 ?_
  rw [ut_set_regA]
  refine (WP.spec_ok _).2 ?_
  have fid := wit_faultIP_id (c0 := cFail) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rw [fid, flags_ok, curW2]
  refine (WP.spec_ok _).2 ⟨?_, ?_⟩
  · rw [s2_flags0 (c0 := cFail) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)]
    first | simp | (apply UScalar.eq_of_val_eq; simp)
  · rw [hup]
    refine (WP.spec_ok _).2 ⟨bs, s3_sysPlace, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [curW2]; exact s3_canBlock
    · rw [curW2, s3_rt_running]
      first | decide | simp [sched.TS_RUNNING, sched.TS_INACTIVE]
    · intro n hn
      exact absurd rfl (w1H_kinds (k := .ntfn) hn).2.1
    · exact fun y hy h0 => absurd (s2c_runVcpu_zero hy) h0
    · rw [curW2, s3_rt_running]
      first | decide | simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
    · exact s3_recv_rv _ _ _

/-- **The closed corollary**: witness parameters exist for which `s3_recv_entK` holds for every arch state of the clock; only `[P] OpaqueWA`. -/
theorem s3_recv_entK_ex (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64), Fl4SpecA64.MIN_BUDGET ≤ sl.bv ∧ specPtr r = Fl4SpecA64.armGlobalPtPtr ∧
      ∀ a : WA, Wit2.WClock a (witSAc cFail wNow mt sl uw).machineState →
        syscall.syscall bst AR1 (witSc cFail r wNow mt sl uw) a fl4_abi.syscall.SysNBRecv false ⦃ _ s' _ =>
          S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  exact ⟨r, 0#u64, sl, uw, hsl, hr, fun a ha => s3_recv_entK O hsl hr a ha⟩

end

end Fl4ProofsA64.P3.Wit
