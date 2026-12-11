import Fl4ProofsA64.P3.S1aActUtRunN
import Fl4ProofsA64.P3.S1aActUtScPin
import Fl4ProofsA64.P3.S1aActUtWin

/-!
P3 (aarch64, Wave 36 slot 1): **the closed witness of a Retype of a Scheduling Context** (`utRetype_run_sc`).

`utRetype_runN` at `ut_pin_sc` and the SC branch of `RtFam`: one step of `S1aRunG` from the Retype witness `witSuN 5 7` (the root task's `Untyped_Retype` of the RAM Untyped in root slot `53`, a Scheduling Context of size `7` into root slot `1000`; `Send`, `NBSend` or `Call`), with:

* the new SC is at `p = UTb`: `H' p = some (.sc 7)`, so `p ∈ H'.scs` and `H'.scBits p = 7`; before, no object at `UTb`; away from `UTb` the heap is unchanged;
* root slot `1000` holds `.SchedContext UTb 7`, and is one of the end slots (`g'.OS`);
* every word of the new SC is zero at the end state (so `REFILL_MAX`, the TCB link, the notification, the core and the refill ring are `0`: the SC is inactive and bound to nothing; with `SCsOK.act` of the chain it is not in the active set);
* the run, the syscall's result, the decode, the chain and the exit state (`S1aRunG`, `S1aExitState`) as `utRetype_runN`.

Premises: those of `utRetype_run`: [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`. No [S], no [V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw
local notation "SLU" => (bwv (RRb + 32 * 53))

/-- **The Untyped of the SC witness lies in the kernel window**, so `RtFam` holds at type `5`. -/
theorem rtFam_sc {mt : U64} {uw : U64 → U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) :
    RtFam0 5#u64 (bwv UTb) 20#u64 := by
  have v : (bwv (RRb + 32 * 53)).val = RRb + 32 * 53 := bwv_val (by omega)
  have mem : bwv (RRb + 32 * 53) ∈ w1OS KB IB 1 := Or.inr ⟨53, by norm_num, v⟩
  exact Or.inr ⟨rfl, rtWin_of_utWinCapA ((wit_JU (mn := 5#u64) (mu := 7#u64) (mt := mt) (uw := uw) O hsl hr a).utWin)
    mem wit_capU⟩

set_option maxHeartbeats 16000000 in
/-- **Closed** (success path): a run whose one step retypes an Untyped into a Scheduling Context (module docstring). -/
theorem utRetype_run_sc_pp (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) (number : Std.I64)
    (hn : number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysCall) :
    ∃ (Pp : Set U64), Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw) ∧
    ∃ (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : _) (s' : BS)
      (a' a1 a2 : WA),
      nt.val = 5 ∧ us.val = 7 ∧ aligned = bwv UTb ∧ win.val = 1 ∧
      (utG r mt sl uw Re bits Pp).H (bwv UTb) = none ∧ g'.H (bwv UTb) = some (.sc 7) ∧
      bwv UTb ∈ g'.H.scs ∧ g'.H.scBits (bwv UTb) = 7 ∧
      (∀ x, x ≠ bwv UTb → g'.H x = (utG r mt sl uw Re bits Pp).H x) ∧
      g' = { utG r mt sl uw Re bits Pp with
        H := H', OS := s1aRtSlots OS1 false nt us aligned win,
        Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
        U := rtUserSet w1U aligned nt us win } ∧
      untyped.decode bst AR1 SU a1 1#u64 6#u64 SLU (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra =
        ok (.Ok (), q, a2) ∧
      capA bst q (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64 ∧ bwv (RRb + 32 * 1000) ∈ g'.OS ∧
      (∀ b : U64, Aligned b → (bwv UTb).val ≤ b.val → b.val < (bwv UTb).val + 2 ^ 7 → bL.mem q b = 0#u64) ∧
      syscall.budget_ok bst AR1 SU a = ok (true, SU, a1) ∧
      syscall.syscall bst AR1 SU a number false = ok (res, s', a') ∧
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw Re bits Pp) SU g' s' ∧
      S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.U g'.Lv Re g'.bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g'.Ty s' ∧
      (number = fl4_abi.syscall.SysSend →
        SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS s' witExtra (bwv (RRb + 32 * 53))) ∧
      g'.OS = w1OS KB IB 1 ∧
      g'.H.tcbs = (utG r mt sl uw Re bits Pp).H.tcbs := by
  obtain ⟨Pp, hPp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, five, hus, absent, ep, ne, frame, hg, hrun, facts, hbud, e,
    run, exit, place, osEq⟩ := utRetype_runN_pp ut_pin_sc (rtFam_sc (mt := mt) (uw := uw) O hsl hr a) O OU U hsl hr Re bits n a ha number hn
  have five' : nt.val = 5 := by simpa using five
  have us7 : us.val = 7 := by simpa using hus (Or.inr five')
  obtain ⟨hA, hw, hcap, hmem, hzero⟩ := facts
  have hker : g'.H (bwv UTb) = some (.sc 7) := by
    obtain ⟨k, hk0, hk⟩ := ep
    have hk1 : k = .sc us.val := by simp [newKind, five'] at hk0; exact hk0.symm
    rw [hk1, us7] at hk
    exact hk
  have hz : (zA nt.val us).val = 7 := by
    have : zA nt.val us = us := by simp [zA, five']
    rw [this, us7]
  have usE : us = 7#u64 := UScalar.eq_of_val_eq (by simpa using us7)
  refine ⟨Pp, hPp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, five', us7, hA, hw, absent, hker, ⟨7, hker⟩,
    by rw [Heap.scBits_eq hker], frame, hg, hrun, ?_, ?_, ?_, hbud, e, run, exit, place, ?_, ?_⟩
  · rw [hcap, five', usE]
    simp [newCapA]
  · rw [hg]
    exact hmem
  · intro b hb h1 h2
    exact hzero (by simp [WKA, five']) b hb h1 (by rw [hz]; exact h2)
  · rw [hg]
    exact osEq five'
  · ext t
    show g'.H t = some .tcb ↔ (utG r mt sl uw Re bits Pp).H t = some .tcb
    by_cases ht : t = bwv UTb
    · subst ht
      rw [hker, absent]
      simp
    · rw [frame t ht]

/-- `utRetype_run_sc_pp` without the value of the pool pages. -/
theorem utRetype_run_sc (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) (number : Std.I64)
    (hn : number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysCall) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : _) (s' : BS)
      (a' a1 a2 : WA),
      nt.val = 5 ∧ us.val = 7 ∧ aligned = bwv UTb ∧ win.val = 1 ∧
      (utG r mt sl uw Re bits Pp).H (bwv UTb) = none ∧ g'.H (bwv UTb) = some (.sc 7) ∧
      bwv UTb ∈ g'.H.scs ∧ g'.H.scBits (bwv UTb) = 7 ∧
      (∀ x, x ≠ bwv UTb → g'.H x = (utG r mt sl uw Re bits Pp).H x) ∧
      g' = { utG r mt sl uw Re bits Pp with
        H := H', OS := s1aRtSlots OS1 false nt us aligned win,
        Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
        U := rtUserSet w1U aligned nt us win } ∧
      untyped.decode bst AR1 SU a1 1#u64 6#u64 SLU (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra =
        ok (.Ok (), q, a2) ∧
      capA bst q (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64 ∧ bwv (RRb + 32 * 1000) ∈ g'.OS ∧
      (∀ b : U64, Aligned b → (bwv UTb).val ≤ b.val → b.val < (bwv UTb).val + 2 ^ 7 → bL.mem q b = 0#u64) ∧
      syscall.budget_ok bst AR1 SU a = ok (true, SU, a1) ∧
      syscall.syscall bst AR1 SU a number false = ok (res, s', a') ∧
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw Re bits Pp) SU g' s' ∧
      S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.U g'.Lv Re g'.bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g'.Ty s' ∧
      (number = fl4_abi.syscall.SysSend →
        SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS s' witExtra (bwv (RRb + 32 * 53))) ∧
      g'.OS = w1OS KB IB 1 ∧
      g'.H.tcbs = (utG r mt sl uw Re bits Pp).H.tcbs := by
  obtain ⟨Pp, -, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, h⟩ := utRetype_run_sc_pp (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits n a ha number hn
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, h⟩

end

end Fl4ProofsA64.P3.Wit
