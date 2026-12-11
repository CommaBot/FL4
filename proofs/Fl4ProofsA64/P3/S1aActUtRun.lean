import Fl4ProofsA64.P3.S1aActUtPlaceWit
import Fl4ProofsA64.P1.S1aActSendEEnt

/-!
P3 (aarch64, Wave 33 slot 4, W34 `untyped.run`): **`handle_invocation` of the witness's Retype, in the `Send` shape** (`ut_invoke_run`).

At the Retype state over `AR1`, `handle_invocation` (cptr `53`, `is_call = false`, either `blocking`) returns **`Ok`**, and over a grown heap `H'` that has the new Endpoint at `UTb`, `SysPlace` and [J] `RunVcpuInv` hold at its end state.
These are the per-run facts `SnRun` carries on the other arms, here over the grown heap.

**Closed** (one concrete run). Not covered: the `Call` shape (`is_call = true` also writes the reply registers), the syscall entry around it, and any step of the run relation.
`RunVcpuInv` holds because the witness has no VCPU (`Vc = ∅`, so every `RUN_VCPU` word is `0`).

Premises (those of `ut_retype_closed`): [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`. No [S], no [V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}

set_option maxHeartbeats 16000000 in
/-- **Closed**: the witness's Retype through `handle_invocation` returns `Ok` and keeps `SysPlace` / `RunVcpuInv` over the grown heap (module docstring). -/
theorem ut_invoke_run (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (blk : Bool) :
    ∃ (H' : Heap) (OS' : Set U64), H' (bwv UTb) = some .ep ∧
      syscall.handle_invocation bst AR1 (witSu r wNow mt sl uw) a false blk false false 53#u64 ⦃ res s' _ =>
        res = core.result.Result.Ok () ∧
        SysPlace bst H' (bootCs 1) H'.frame H'.replies H'.ntfns OS' s' witExtra (bwv (RRb + 32 * 53)) ∧
        RunVcpuInv bst H'.tcbs s' ⦄ := by
  -- the decode's run and its creation record
  obtain ⟨q, a', _, _, _, _, _, _, hdec, _, _, null1000, ⟨badge, x, y, z, w, cap⟩, _, _⟩ :=
    ut_retype_closed O OU U hsl hr (fun _ => 0) (fun _ => 0) 0#u64 a
  obtain ⟨_, _, _, g⟩ := ut_growChainK (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64 a
    1#u64 6#u64 (bwv IPb)
  rw [hdec, WP.spec_ok] at g
  obtain ⟨H', OS', g⟩ := g
  rcases g with ⟨H1', OS1, s1, lo, hi, aligned, nt, us, dest, off, win, rt, rfl, chain⟩ | ⟨-, -, same⟩
  swap
  · rw [show q = witSu r wNow mt sl uw from same, null1000] at cap
    cases cap
  have fresh : H1' = HK := rt.heap1_fresh rfl rfl
  have X := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have v1000 : (bwv (RRb + 32 * 1000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have mem1000 : bwv (RRb + 32 * 1000) ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, v1000⟩
  have vRR' : (bwv RRb).val = RRb := vRR
  have offHole : (bwv (RRb + 32 * 1000)).val + 32 ≤ lo ∨ hi ≤ (bwv (RRb + 32 * 1000)).val := by
    have h := rt.creation.hole (bwv RRb) (.other 18) (by rw [fresh]; exact X.hg _ _ (w1H_cn vRR'))
    rw [vRR', p18] at h
    rw [v1000]
    omega
  obtain ⟨two, ep⟩ := rt.endpointOf rfl mem1000 offHole null1000 cap
  obtain ⟨_, _, D'⟩ := chain (Or.inl two) fresh
  obtain ⟨_, _, _, D0⟩ := ut_chainK (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  have P1 := rt.sysPlace_ep two fresh rfl D0.ch.col.«case».slot D'.ch.sys
  -- no VCPU, so every RUN_VCPU word is zero
  have runZero : ∀ t ∈ H'.tcbs, bL.mem q (runVcpuA t) = 0#u64 := fun t ht =>
    (D'.I.vty.run t ht).resolve_right id
  have hRV : RunVcpuInv bst H'.tcbs q := fun t ht h => absurd (runZero t ht) h
  have hct : bL.curW (witSu r wNow mt sl uw) ∈ H'.tcbs := by
    rw [rt.tcbs_en (Or.inl two) fresh, X.addOKP.tcbs_eq (by simp), curW2]
    exact rtMem1
  refine ⟨H', s1aRtSlots OS1 false nt us aligned win, ep, ?_⟩
  -- the lookups of `handle_invocation`
  have einfo : msg.msg_info bst (witSu r wNow mt sl uw) (bL.curW (witSu r wNow mt sl uw)) = ok witInfoU := by
    rw [curW2]; exact wit_msgInfoU
  have ebuf : msg.lookup_ipc_buffer bst (witSu r wNow mt sl uw) false (bL.curW (witSu r wNow mt sl uw)) =
      ok (bwv IPb) := by rw [curW2]; exact wit_ipcBuffer (c0 := WitMsg.retype)
  have elr : cspace.lookup_slot bst (witSu r wNow mt sl uw) (bL.curW (witSu r wNow mt sl uw)) 53#u64 =
      ok (.Ok { slot := bwv (RRb + 32 * 53), bits_left := 0#u64 }) := by
    rw [curW2]; exact wit_slotU
  have ecap : obj.Slot.cap bst (bwv (RRb + 32 * 53)) (witSu r wNow mt sl uw) =
      ok (.Untyped (bwv UTb) 20#u64 0#u64 false) := by rw [capA_eq, wit_capU]
  have eex : ipc.lookup_extra_caps bst (witSu r wNow mt sl uw) (bL.curW (witSu r wNow mt sl uw)) (bwv IPb)
      witInfoU = ok (.Ok witExtra) := by
    rw [curW2]; exact wit_extraCapsU U
  have elen : (if witInfoU.length > msg.N_MSG_REGISTERS then
      if bwv IPb = 0#u64 then ok msg.N_MSG_REGISTERS else ok witInfoU.length
      else ok witInfoU.length) = ok 6#u64 := by
    have ne : bwv IPb ≠ 0#u64 := fun h => by
      have := congrArg UScalar.val h
      rw [bwv_val (n := IPb) (by norm_num)] at this
      revert this
      norm_num
    have long : witInfoU.length > msg.N_MSG_REGISTERS := by
      show (6#u64 : U64) > msg.N_MSG_REGISTERS
      simp [msg.N_MSG_REGISTERS]
    rw [ite_eq_left long, ite_eq_right ne]
    rfl
  have edec : syscall.decode_invocation bst AR1 (witSu r wNow mt sl uw) a witInfoU.label 6#u64
      (bwv (RRb + 32 * 53)) (.Untyped (bwv UTb) 20#u64 0#u64 false) blk false false false (bwv IPb) witExtra =
      ok (.Ok (), q, a') := by
    unfold syscall.decode_invocation
    rw [cur_thread_ok, bind_ok]
    exact hdec
  unfold syscall.handle_invocation
  rw [cur_thread_ok, bind_ok, einfo, bind_ok, elr, bind_ok]
  dsimp only
  rw [ecap, bind_ok, ebuf, bind_ok, eex, bind_ok]
  dsimp only
  rw [elen, bind_ok, edec, bind_ok]
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  by_cases hrs : i = sched.TS_RESTART
  · rw [ite_eq_left hrs]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    obtain ⟨⟨Q, Rq, sq⟩, -, hX, -, hSg⟩ := D'.ch.blk
    refine WP.spec_bind (WP.spec_and (sched.set_thread_state.sysPlace sq P1 hct sched.TS_RUNNING)
      (sched.set_thread_state.rvi q _ _ Q Rq sq hct hX.1 hSg.sub hRV (Or.inr (runZero _ hct)))) fun s3 h3 => ?_
    exact (WP.spec_ok _).2 ⟨rfl, h3.1, h3.2.2⟩
  · rw [ite_eq_right hrs]
    exact (WP.spec_ok _).2 ⟨rfl, P1, hRV⟩

end

end Fl4ProofsA64.P3.Wit
