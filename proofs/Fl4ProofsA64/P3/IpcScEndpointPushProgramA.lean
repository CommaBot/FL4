/-
P3 (AArch64): select the reply-push arm on each endpoint path.
-/
import Fl4ProofsA64.P3.IpcScEndpointPushSpecA
import Fl4ProofsA64.P3.IpcScEndpointFrameA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

noncomputable section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The concrete receiver wakeup that follows a call's reply push. -/
def wakeAfterReplyPushA (s4 : S) (a : A) (d : U64) : Result (S × A) := do
  let s5 ← sched.set_thread_state st s4 d sched.TS_RUNNING
  let s6 ← endpoint.unblock_sporadic st s5 d
  let s7 ← sched.possible_switch_to st s6 d
  ok (s7, a)

theorem sendRecvSelectedPushA (s : S) (a : A) (t d r : U64) (call g gr cd : Bool)
    (hr : r ≠ 0#u64) (hg : g = true ∨ gr = true)
    (hcf : call = true ∨ L.mem s (tFaultA t) ≠ fl4_abi.consts.fault.NullFault) :
    sendRecvAfterUnlinkA (st := st) (ar := ar) s a t d r call g gr cd =
      (do
        let (s4, a1) ← ipc.reply_push st ar s a t d r cd
        wakeAfterReplyPushA (st := st) s4 a1 d) := by
  have hr' : (r != 0#u64) = true := bne_iff_ne.mpr hr
  unfold sendRecvAfterUnlinkA
  by_cases hcall : call = true
  · rw [if_pos hcall, if_pos hr']
    rcases hg with hg | hgr
    · rw [if_pos hg] <;> rfl
    · by_cases h : g = true
      · rw [if_pos h] <;> rfl
      · rw [if_neg h, if_pos hgr] <;> rfl
  · have hFault : (L.mem s (tFaultA t) != fl4_abi.consts.fault.NullFault) = true :=
      bne_iff_ne.mpr (hcf.resolve_left hcall)
    rw [if_neg hcall, eq_of_spec_fd (obj.Tcb.fault_type.spec (L := L) s t), bind_ok, if_pos hFault, if_pos hr']
    rcases hg with hg | hgr
    · rw [if_pos hg] <;> rfl
    · by_cases h : g = true
      · rw [if_pos h] <;> rfl
      · rw [if_neg h, if_pos hgr] <;> rfl

theorem recvSendSelectedDonateA (s : S) (a : A) (t f r : U64) (dd : SenderPayload)
    (hr : r ≠ 0#u64) (hg : dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true)
    (hcf : dd.senderIsCall = true ∨ L.mem s (tFaultA f) ≠ fl4_abi.consts.fault.NullFault)
    (hsc : L.mem s (scA f) ≠ 0#u64)
    (hft : L.mem s (tFaultA f) ≠ fl4_abi.consts.fault.Timeout) :
    recvSendAfterCheckA (st := st) (ar := ar) s a t f r dd =
      ipc.reply_push st ar s a f t r true := by
  have hr' : (r != 0#u64) = true := bne_iff_ne.mpr hr
  have hsc' : (L.mem s (scA f) != 0#u64) = true := bne_iff_ne.mpr hsc
  have hft' : (L.mem s (tFaultA f) != fl4_abi.consts.fault.Timeout) = true := bne_iff_ne.mpr hft
  unfold recvSendAfterCheckA
  rw [eq_of_spec_fd (obj.Tcb.fault_type.spec (L := L) s f), bind_ok]
  by_cases hcall : dd.senderIsCall = true
  all_goals
    first
    | rw [if_pos hcall]
    | have hFault : (L.mem s (tFaultA f) != fl4_abi.consts.fault.NullFault) = true :=
        bne_iff_ne.mpr (hcf.resolve_left hcall)
      rw [if_neg hcall, if_pos hFault]
    by_cases h : dd.senderCanGrant = true
    · rw [if_pos h, if_pos hr', eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s f), bind_ok, if_pos hsc', hft', bind_ok]
    · rw [if_neg h, if_pos (hg.resolve_left h), if_pos hr',
        eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s f), bind_ok, if_pos hsc', hft', bind_ok]

end
end Fl4ProofsA64.P3.Endp
