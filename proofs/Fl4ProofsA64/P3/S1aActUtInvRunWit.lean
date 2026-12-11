import Fl4ProofsA64.P3.S1aActUtClosedF
import Fl4ProofsA64.P1.S1aActUtInvRun

/-!
P3 (aarch64, Wave 34 slot 4): **the premises of `handle_invocation.untyped.run` hold together at the Retype state over `AR1`** (`ut_invRunG`).

At the witness's `Untyped_Retype` (cptr `53`, `is_call = false`, either `blocking`) the general theorem applies: `handle_invocation` returns **`Ok`** (the success path), over a grown heap `H'` that has the new Endpoint at `UTb` and agrees with the start heap elsewhere, with `SysPlace` and [J] `RunVcpuInv` at its end;
and `S1aStepEnt` (`S1aRtEnd.stepEnt`) holds over `H'` at the decode's end state `q` (the state `untyped::decode` returns).

[J] `RunVcpuInv` at the start holds here because the witness has no VCPU; the general theorem takes it as a premise and does not use that.

Premises (those of `ut_retype_closed`): [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`. No [S], no [V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "H1" => w1H KB IB 1
local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}

set_option maxHeartbeats 16000000 in
/-- **Closed** (success path): the general `handle_invocation.untyped.run` and `stepEnt` at the witness's Retype (module docstring). -/
theorem ut_invRunG (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (blk : Bool) :
    ∃ (H' : Heap) (OS' Uw' : Set U64) (q : BS) (a' : WA),
      untyped.decode bst AR1 (witSu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a') ∧
      H' (bwv UTb) = some .ep ∧ (∀ x, x ≠ bwv UTb → H' x = HK x) ∧
      S1aStepEnt bst H' (bootCs 1) OS' Uw' (IB : U64).val ((IB : U64).val + 1 * 8192) q ∧
      syscall.handle_invocation bst AR1 (witSu r wNow mt sl uw) a false blk false false 53#u64 ⦃ res s' _ =>
        res = core.result.Result.Ok () ∧
        SysPlace bst H' (bootCs 1) H'.frame H'.replies H'.ntfns OS' s' witExtra (bwv (RRb + 32 * 53)) ∧
        RunVcpuInv bst H'.tcbs s' ⦄ := by
  obtain ⟨q, a', -, -, -, -, -, -, run, -, -, null1000, ⟨badge, x, y, z, w, cap⟩, -, -⟩ :=
    ut_retype_closed O OU U hsl hr (fun _ => 0) (fun _ => 0) 0#u64 a
  obtain ⟨_, Ub', hUb, D0⟩ := ut_chainK (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  have X := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have source : obj.Slot.cap bst (bwv (RRb + 32 * 53)) (witSu r wNow mt sl uw) =
      ok (.Untyped (bwv UTb) 20#u64 0#u64 false) := (capA_eq _ _).trans (congrArg ok wit_capU)
  have hfresh : false = false →
      cdt.ensure_no_children bst (witSu r wNow mt sl uw) (bwv (RRb + 32 * 53)) = ok (.Ok ()) →
        (0#u64 : U64) = 0#u64 := fun _ _ => rfl
  have hal : ∀ b ∈ Ub', Aligned b := fun b hb => (hUb hb).1
  have v1000 : (bwv (RRb + 32 * 1000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have mem1000 : bwv (RRb + 32 * 1000) ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, v1000⟩
  rcases S1aRtEnd.ofExec Wit2.ar1_total (w1Ar_ktab Wit2.witArA) D0 ut_decPreK ut_sysPlaceK source rfl ut_poolNamed
    hal hfresh run with ⟨H', OS1, Ac', s1, lo, hi, aligned, nt, us, dest, off, win, E⟩ | same
  swap
  · rw [same, null1000] at cap
    cases cap
  have vRR' : (bwv RRb).val = RRb := vRR
  have rootObj : HK (bwv RRb) = some (.other 18) := X.hg _ _ (w1H_cn vRR')
  have offHole : (bwv (RRb + 32 * 1000)).val + 32 ≤ lo ∨ hi ≤ (bwv (RRb + 32 * 1000)).val := by
    have h := E.rt.creation.hole _ _ rootObj
    rw [vRR', p18] at h
    rw [v1000]
    omega
  obtain ⟨two, ep⟩ := E.rt.endpointOf rfl mem1000 offHole null1000 cap
  have hsp := D0.ch.col.«case».slot
  have C := E.chainD Wit2.ar1_total (w1Ar_ktab Wit2.witArA) D0 rfl hsp hfresh run (Or.inl two)
  have ent := E.stepEnt ut_decPreK.user C.ch E.rt.ksb
  have hRV : RunVcpuInv bst (HK).tcbs (witSu r wNow mt sl uw) := fun t ht h =>
    absurd ((D0.I.vty.run t ht).resolve_right id) h
  -- the lookups of `handle_invocation`
  have einfo : msg.msg_info bst (witSu r wNow mt sl uw) (bL.curW (witSu r wNow mt sl uw)) = ok witInfoU := by
    rw [curW2]; exact wit_msgInfoU
  have ebuf : msg.lookup_ipc_buffer bst (witSu r wNow mt sl uw) false (bL.curW (witSu r wNow mt sl uw)) =
      ok (bwv IPb) := by rw [curW2]; exact wit_ipcBuffer (c0 := WitMsg.retype)
  have elr : cspace.lookup_slot bst (witSu r wNow mt sl uw) (bL.curW (witSu r wNow mt sl uw)) 53#u64 =
      ok (.Ok { slot := bwv (RRb + 32 * 53), bits_left := 0#u64 }) := by
    rw [curW2]; exact wit_slotU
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
    rw [syscall.decode_invocation.untyped_eq]
    exact run
  have heap := ut_rtEnd_heap O OU U hsl hr a run E two
  exact ⟨H', _, _, q, a', run, ep, heap, ent, syscall.handle_invocation.untyped.run
    (r1 := { slot := bwv (RRb + 32 * 53), bits_left := 0#u64 }) E D0 two hRV elr source einfo ebuf eex elen edec⟩

end

end Fl4ProofsA64.P3.Wit
