import Fl4ProofsA64.P3.S1aActUtEp3
import Fl4ProofsA64.P1.S1aActUtSched

/-!
P3 (aarch64, Wave 34 slot 4): **`ut_exit` with its [S] `hsa` discharged** (`ut_exit_closed`), from `untyped.decode.saKeep` (Wave 34 slot 2, `S1aActUtSched`).

The witness's `Untyped_Retype` `Send` through the whole `syscall` (the success path) ends in a state where the root thread is current and `TS_RUNNING` with flags word `0`,
root slot `1000` holds the new Endpoint cap with the endpoint idle, and cptr `1000` finds that slot (also: the root TCB's CNode cap, and the state-block address and core unchanged). The second syscall, on the new endpoint, is `ut_retype_then_send`. The conclusion also carries `ut_exit`'s W35 facts at `y` (`TIMER_MIN`, `RELEASE_HEAD`, yield word, `SC` field, `SCHED_ACTION`) and its facts at `X` (`X` against the decode's end state `q`).

Premises: those of `ut_retype_closed` ([P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`) and the witness arch clock `WClock`. No [S], no [V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

/-- **Closed** (success path): the Retype syscall's exit state at the witness (module docstring). -/
theorem ut_exit_closed (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState) :
    ∃ (a1 a2 a' : WA) (X y : BS),
      syscall.budget_ok bst AR1 (witSu r wNow mt sl uw) a = ok (true, witSu r wNow mt sl uw, a1) ∧
      syscall.dispatch_syscall bst AR1 (witSu r wNow mt sl uw) a1 fl4_abi.syscall.SysSend = ok (X, a2) ∧
      syscall.finish bst AR1 X a2 = ok (y, a') ∧
      syscall.syscall bst AR1 (witSu r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      bL.curW y = bwv RTb ∧ bL.mem y (stA (bwv RTb)) = sched.TS_RUNNING ∧
      bL.mem y (core.num.U64.wrapping_add (bwv RTb) 3456#u64) = 0#u64 ∧
      FreshEp bst (bwv (RRb + 32 * 1000)) (bwv UTb) y ∧
      cspace.lookup_slot bst y (bwv RTb) 1000#u64 = ok (.Ok { slot := bwv (RRb + 32 * 1000), bits_left := 0#u64 }) ∧
      capA bst y (slotIdx (bwv RTb) 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 ∧
      bL.ksb y = bL.ksb (witSu r wNow mt sl uw) ∧ bL.cpu y = bL.cpu (witSu r wNow mt sl uw) ∧
      (bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.TIMER_MIN) = 0#u64 ∧
        bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.RELEASE_HEAD) = 0#u64 ∧
        bL.mem y (core.num.U64.wrapping_add (bwv RTb) 3472#u64) = 0#u64 ∧
        bL.mem y (core.num.U64.wrapping_add (bwv RTb) 3464#u64) = bwv SCb ∧
        bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.SCHED_ACTION) = sched.ACTION_RESUME_CURRENT ∧
        ∃ (q : BS) (ad : WA),
          untyped.decode bst AR1 (witSu r wNow mt sl uw) a1 1#u64 6#u64 (bwv (RRb + 32 * 53))
            (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, ad) ∧
          WritesIn bst q X (fun b => b = stA (bwv RTb)) ∧ bL.curW X = bwv RTb ∧ bL.actionW X = 0#u64 ∧
          bL.mem X (stA (bwv RTb)) = sched.TS_RUNNING ∧
          bL.mem X (core.num.U64.wrapping_add (bwv RTb) 3472#u64) = 0#u64 ∧
          bL.mem X (core.num.U64.wrapping_add (bwv RTb) 3464#u64) = bwv SCb ∧
          bL.mem X (core.num.U64.wrapping_add (bwv RTb) 3592#u64) = 0#u64) := by
  obtain ⟨_, _, _, D0⟩ := ut_chainK (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  refine ut_exit O OU U hsl hr a ha (fun a1 I h0 restart keep => ?_)
  exact untyped.decode.saKeep Wit2.ar1_total ut_decPreK ut_sysPlaceK D0.ch.sys
    ((capA_eq _ _).trans (congrArg ok wit_capU)) rfl (fun _ _ => rfl) (W := I)
    (fun w _ wr av => keep _ _ _ w wr av) (fun s2 e => restart s2 (by rwa [curW2] at e)) h0 a1 1#u64 6#u64 (bwv IPb)

end

end Fl4ProofsA64.P3.Wit
