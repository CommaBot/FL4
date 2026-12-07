/-
P4 (DESIGN.md §9), confidentiality **C3b, a Call without Grant or GrantReply to a waiting receiver** (l4v `send_ipc`, the arm
`set_thread_state thread Inactive` of `if (can_grant ∨ can_grant_reply) ∧ reply ≠ None`): the sender is made inactive instead of
pushing onto the Reply stack, then the receiver runs. Two receivers:

* `sendIpc_nogrant_plain_reads_respects`: the receiver has no Reply object (`RecvHead … none`);
* `sendIpc_nogrant_linked_reads_respects`: its Reply object `r` links it (`CallHead`), unlinked first.

This removes the `hg : call = true → cg ∨ cgr` premise of `ConfSendTop`. No donation, register transfer only, as in `ConfSendPartner`.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSendPartner

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- The sender goes inactive, then the receiver runs. -/
def inactStep (σ : State Unit) (p d : ObjRef) : State Unit := runStep (blockStep σ p (tcbAt σ p) .inactive) d

theorem inactStep_equiv {aag : PASA L} {l : L} {s t : State Unit} {p d : ObjRef} (pd : p ≠ d) (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hps : ∃ x, s.kheap p = some (.tcb x)) (hpt : ∃ x, t.kheap p = some (.tcb x))
    (hds : ∃ x, s.kheap d = some (.tcb x)) (hdt : ∃ x, t.kheap d = some (.tcb x)) :
    ReadsEquiv aag (inactStep s p d) (inactStep t p d) ∧ AffectsEquiv aag l (inactStep s p d) (inactStep t p d) := by
  obtain ⟨x, hx⟩ := hps
  obtain ⟨y, hy⟩ := hpt
  obtain ⟨u, hu⟩ := hds
  obtain ⟨v, hv⟩ := hdt
  have e1 : tcbAt s p = x := by simp only [tcbAt, hx]
  have e2 : tcbAt t p = y := by simp only [tcbAt, hy]
  have w := blockStep_equiv hI hA .inactive hx hy
  unfold inactStep
  rw [e1, e2]
  refine runStep_equiv w.1 w.2 ⟨u, ?_⟩ ⟨v, ?_⟩
  · rw [blockStep_kheap, Function.update_of_ne pd.symm, hu]
  · rw [blockStep_kheap, Function.update_of_ne pd.symm, hv]

/-- The tail of the no-grant arm, from a state `σ1` where the sender `p` (no fault) and receiver `d` (no scheduling context) are TCBs. -/
theorem inact_tail {σ1 : State Unit} {p d : ObjRef} (pd : p ≠ d) {yp xd : Tcb} (hyp : σ1.kheap p = some (.tcb yp))
    (hxd : σ1.kheap d = some (.tcb xd)) (hsc : xd.tcbSchedContext = none) :
    ((setThreadState (Z := Unit) p .inactive >>= fun _ => setThreadState (Z := Unit) d .running >>= fun _ =>
      getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d >>= fun destSc => ifSporadicCurScTestRefillUnblockCheck destSc >>= fun _ =>
      possibleSwitchTo d : SMonad Unit Unit) σ1) = ({((), inactStep σ1 p d)}, False) := by
  have e1 : tcbAt σ1 p = yp := by simp only [tcbAt, hyp]
  have inact := setThreadState_unsched_eq (ts := .inactive) hyp (Or.inl rfl)
  have hd2 : (blockStep σ1 p yp .inactive).kheap d = some (.tcb xd) := by
    rw [blockStep_kheap, Function.update_of_ne pd.symm, hxd]
  have et : tcbAt (blockStep σ1 p yp .inactive) d = xd := by simp only [tcbAt, hd2]
  have run : setThreadState (Z := Unit) d .running (blockStep σ1 p yp .inactive) =
      ({((), inactStep σ1 p d)}, False) := by
    unfold inactStep runStep; rw [e1, et]; exact setThreadState_unsched_eq hd2 (Or.inr hsc)
  have kd : (inactStep σ1 p d).kheap d = some (.tcb { xd with tcbState := .running }) := by
    unfold inactStep runStep; rw [e1, et, blockStep_kheap, Function.update_self]
  have sc2 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (inactStep σ1 p d) = ({(none, inactStep σ1 p d)}, False) := by
    rw [← hsc]; exact threadGet_eq (x := { xd with tcbState := .running }) _ kd
  have sw : possibleSwitchTo (Z := Unit) d (inactStep σ1 p d) = ({((), inactStep σ1 p d)}, False) := by
    unfold possibleSwitchTo
    rw [nd_bind_one sc2, nd_gets_bind]
    unfold NonDet.when
    rw [if_neg (fun c => c.1 rfl)]
    rfl
  rw [nd_bind_one inact, e1 ▸ nd_bind_one run, nd_bind_one sc2]
  refine (nd_pure_bind' () _ _).trans ?_
  exact sw

end

end Fl4ProofsA64.P4
