/-
P4 (DESIGN.md §9), confidentiality **C6-4d: `receiveSignal` of an active notification** (l4v `receive_signal`, the `ActiveNtfn` arm), the last declared limit of `ConfTopRecv`.

`ActPre th n`: `th` is a TCB without a scheduling context and `n` an active notification without one (so `maybeDonateSc` and the refill check are no-ops, as for `completeSignal`, `ConfNtfnComplete`).
The step is `bStep th n` (the badge into the receiver's badge register, the notification idle); the notification is observed (`hn : canRead n`), so the badge and the new notification are the same in both runs.
No new kind of premise: `ActPre` is the single-state shape, an alternative to `BlockPre` / `PollPre` in `NtfnArm`.
-/
import Fl4ProofsA64.P4.ConfNtfnComplete
import Fl4ProofsA64.P4.ConfWaitBlock

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- The active-notification receive: `th` has no scheduling context, `n` is active and has none. -/
def ActPre (th n : ObjRef) (σ : State Z) : Prop :=
  (∃ x, σ.kheap th = some (.tcb x) ∧ x.tcbSchedContext = none) ∧
    ∃ nt b, σ.kheap n = some (.notification nt) ∧ nt.ntfnObj = .activeNtfn b ∧ nt.ntfnSc = none

theorem receiveSignal_act_out {σ : State Z} {th n : ObjRef} (badge : Badge) (R : CapRights) (blk : Bool) (h : ActPre th n σ) :
    ∃ x nt b, σ.kheap th = some (.tcb x) ∧ σ.kheap n = some (.notification nt) ∧ nt.ntfnObj = .activeNtfn b ∧
      receiveSignal (Z := Z) th (.notificationCap n badge R) blk σ = ({((), csStep σ n th b nt x)}, False) := by
  obtain ⟨⟨x, hx, hsc⟩, nt, b, hn, hact, hns⟩ := h
  refine ⟨x, nt, b, hx, hn, hact, ?_⟩
  have hnp : n ≠ th := fun c => by rw [c, hx] at hn; cases hn
  have hk1 : (updK σ th (.tcb (setReg x badge_register b))).kheap n = some (.notification nt) := by
    simp [updK_kheap, Function.update_of_ne hnp, hn]
  have hx2 : (csStep σ n th b nt x).kheap th = some (.tcb (setReg x badge_register b)) := by
    unfold csStep; simp [updK_kheap, Function.update_of_ne hnp.symm]
  have hn2 : (csStep σ n th b nt x).kheap n = some (.notification (ntfnObjUpdate (fun _ => .idleNtfn) nt)) := by
    unfold csStep; simp [updK_kheap]
  have sc2 : getTcbObjRef (Z := Z) Tcb.tcbSchedContext th (csStep σ n th b nt x) = ({(none, csStep σ n th b nt x)}, False) := by
    rw [← (show (setReg x badge_register b).tcbSchedContext = none by simpa [setReg] using hsc)]; exact threadGet_eq _ hx2
  have md : maybeDonateSc (Z := Z) th n (csStep σ n th b nt x) = ({((), csStep σ n th b nt x)}, False) := by
    unfold maybeDonateSc
    rw [nd_bind_one sc2]
    simp only [NonDet.when, if_true]
    refine (nd_bind_one (getNtfnObjRef_eqC hn2 Notification.ntfnSc) _).trans ?_
    have : Notification.ntfnSc (ntfnObjUpdate (fun _ => .idleNtfn) nt) = none := hns
    rw [this]
    rfl
  simp only [csStep] at md sc2
  unfold receiveSignal
  simp only [nd_pure_bind']
  rw [nd_bind_one (getNotification_eq hn)]
  simp only [hact]
  rw [nd_bind_one (asUser_setRegister_eq _ _ hx), nd_bind_one (setNotification_eq _ hk1)]
  rw [nd_bind_one md, nd_bind_one sc2]
  rfl

/-- **An active notification received (`receiveSignal`): respects reads**, the notification being observed. -/
theorem receiveSignal_act_reads_respects (aag : PASA L) (l : L) (th n : ObjRef) (hn : aag.canRead n) (badge : Badge) (R : CapRights) (blk : Bool) :
    ReadsRespects aag l (ActPre th n) (receiveSignal (Z := Z) th (.notificationCap n badge R) blk : SMonad Z Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (bStep th n) (fun σ h => ?_) (fun s t hI hA _ _ => bStep_equiv th n hn s t hI hA)
  obtain ⟨x, nt, b, hx, hn', hact, hout⟩ := receiveSignal_act_out badge R blk h
  rw [hout, csStep_eq hx hn' hact]

/-- An active notification in `s` is not a poll / block shape in `t` when the notification cell is the same. -/
theorem act_not_normal {th n : ObjRef} {s t : State Z} (b : Bool) (hk : s.kheap n = t.kheap n) (ha : ActPre th n s)
    (hb : (b = true → BlockPre th n t) ∧ (b = false → PollPre th n t)) : False := by
  obtain ⟨-, nt, bd, hn, hact, -⟩ := ha
  cases b
  · obtain ⟨-, nt', hn', hne⟩ := hb.2 rfl
    rw [← hk, hn] at hn'
    cases hn'
    exact hne bd hact
  · obtain ⟨x, -, hn', -, hne, -⟩ := hb.1 rfl
    rw [← hk, hn] at hn'
    cases hn'
    exact hne bd hact

end

end Fl4ProofsA64.P4
