/-
P4 (DESIGN.md §9), confidentiality **C3c/C3f, `receiveIpc` of a thread with an active bound notification** (l4v `receive_ipc`,
the arm `complete_signal`): the badge goes to the receiver's badge register, the notification becomes idle, and `receiveIpc`
returns without touching the endpoint or the Reply object.

`BoundActive p e n`: `p` is a TCB with bound notification `n` and no scheduling context, `n` is an active notification without a
scheduling context, `e` is an endpoint. No scheduling context on either side means `maybeDonateSc` and the refill check are
no-ops: they are the donation line (C3d). The notification is read through the bound edge (`ntfnBind`): `hn : canRead n`.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWait
import Fl4ProofsA64.P4.ConfIpcNoPartner

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

theorem getNtfnObjRef_eqC {σ : State Unit} {np : ObjRef} {y : Notification} (hk : σ.kheap np = some (.notification y))
    (f : Notification → Option ObjRef) : getNtfnObjRef (Z := Unit) f np σ = ({(f y, σ)}, False) := by
  unfold getNtfnObjRef getSkObjRef
  show (getNotification np >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  rfl

/-- The state after `complete_signal n p` on an active notification with badge `b`. -/
def csStep (σ : State Unit) (n p : ObjRef) (b : Badge) (nt : Notification) (x : Tcb) : State Unit :=
  updK (updK σ p (.tcb (setReg x badge_register b))) n (.notification (ntfnObjUpdate (fun _ => .idleNtfn) nt))

theorem completeSignal_out {σ : State Unit} {n p : ObjRef} {x : Tcb} {nt : Notification} {b : Badge}
    (hx : σ.kheap p = some (.tcb x)) (hsc : x.tcbSchedContext = none) (hn : σ.kheap n = some (.notification nt))
    (hact : nt.ntfnObj = .activeNtfn b) (hns : nt.ntfnSc = none) :
    completeSignal (Z := Unit) n p σ = ({((), csStep σ n p b nt x)}, False) := by
  have hnp : n ≠ p := fun c => by rw [c, hx] at hn; cases hn
  have hk1 : (updK σ p (.tcb (setReg x badge_register b))).kheap n = some (.notification nt) := by
    simp [updK_kheap, Function.update_of_ne hnp, hn]
  have hx2 : (csStep σ n p b nt x).kheap p = some (.tcb (setReg x badge_register b)) := by
    unfold csStep; simp [updK_kheap, Function.update_of_ne hnp.symm]
  have hn2 : (csStep σ n p b nt x).kheap n = some (.notification (ntfnObjUpdate (fun _ => .idleNtfn) nt)) := by
    unfold csStep; simp [updK_kheap]
  have hsc2 : (setReg x badge_register b).tcbSchedContext = none := by simpa [setReg] using hsc
  have sc2 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext p (csStep σ n p b nt x) =
      ({(none, csStep σ n p b nt x)}, False) := by
    rw [← hsc2]; exact threadGet_eq _ hx2
  have md : maybeDonateSc (Z := Unit) p n (csStep σ n p b nt x) = ({((), csStep σ n p b nt x)}, False) := by
    unfold maybeDonateSc
    rw [nd_bind_one sc2]
    simp only [NonDet.when, if_true]
    refine (nd_bind_one (getNtfnObjRef_eqC hn2 Notification.ntfnSc) _).trans ?_
    have : Notification.ntfnSc (ntfnObjUpdate (fun _ => .idleNtfn) nt) = none := hns
    rw [this]
    rfl
  simp only [csStep] at md sc2
  unfold completeSignal
  rw [nd_bind_one (getNotification_eq hn)]
  simp only [hact]
  rw [nd_bind_one (asUser_setRegister_eq _ _ hx), nd_bind_one (setNotification_eq _ hk1)]
  rw [nd_bind_one md, nd_bind_one sc2]
  rfl

/-- The bound-active branch of `receiveIpc`: `p` is a TCB bound to `n` with no scheduling context, `n` an active notification
without one, `e` an endpoint. -/
structure BoundActive (p e n : ObjRef) (σ : State Unit) : Prop where
  thread : ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbBoundNotification = some n ∧ x.tcbSchedContext = none
  ep : ∃ q, σ.kheap e = some (.endpoint q)
  ntfn : ∃ nt b, σ.kheap n = some (.notification nt) ∧ nt.ntfnObj = .activeNtfn b ∧ nt.ntfnSc = none

theorem receiveIpc_bound_out {p e n : ObjRef} {σ : State Unit} (h : BoundActive p e n σ) (badge : Badge) (R : CapRights)
    (block : Bool) :
    ∃ x nt b, σ.kheap p = some (.tcb x) ∧ σ.kheap n = some (.notification nt) ∧ nt.ntfnObj = .activeNtfn b ∧
      receiveIpc (Z := Unit) p (.endpointCap e badge R) block .nullCap σ = ({((), csStep σ n p b nt x)}, False) := by
  obtain ⟨x, hx, hb, hsc⟩ := h.thread
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨nt, b, hn, hact, hns⟩ := h.ntfn
  refine ⟨x, nt, b, hx, hn, hact, ?_⟩
  have bn : getTcbObjRef (Z := Unit) Tcb.tcbBoundNotification p σ = ({(some n, σ)}, False) := by
    rw [← hb]; exact threadGet_eq _ hx
  unfold receiveIpc
  simp only [nd_pure_bind']
  rw [nd_bind_one (getEndpoint_eq hq), nd_bind_one bn]
  simp only [nd_pure_bind']
  rw [nd_bind_one (getNotification_eq hn)]
  rw [if_pos ⟨by simp, by simp [isActive, hact]⟩]
  exact completeSignal_out hx hsc hn hact hns

/-- The badge of the notification at `n`, read from the state. -/
def ntfnOf (σ : State Unit) (n : ObjRef) : Notification :=
  match σ.kheap n with
  | some (.notification y) => y
  | _ => defaultNotification

def badgeOf (σ : State Unit) (n : ObjRef) : Badge :=
  match (ntfnOf σ n).ntfnObj with
  | .activeNtfn b => b
  | _ => 0

/-- **A thread with an active bound notification receives it: respects reads.** The notification is observed (`hn`, from the bound
edge), so the badge and the new notification are the same in both runs. -/
theorem receiveIpc_bound_reads_respects (aag : PASA L) (l : L) (p e n : ObjRef) (hn : aag.canRead n) (badge : Badge)
    (R : CapRights) (block : Bool) :
    ReadsRespects aag l (BoundActive p e n)
      (receiveIpc p (.endpointCap e badge R) block .nullCap : SMonad Unit Unit) := by
  let obj1 : State Unit → KernelObject := fun σ => .tcb (setReg (tcbAt σ p) badge_register (badgeOf σ n))
  let obj2 : State Unit → KernelObject := fun σ => .notification (ntfnObjUpdate (fun _ => .idleNtfn) (ntfnOf σ n))
  refine ReadsRespects.of_outcome_unit aag l (fun σ => updK (updK σ p (obj1 σ)) n (obj2 (updK σ p (obj1 σ))))
    (fun σ h => ?_) (fun s t hI hA hs ht => ?_)
  · obtain ⟨x, nt, b, hx, hn', hact, hout⟩ := receiveIpc_bound_out h badge R block
    have hnp : n ≠ p := fun c => by rw [c, hx] at hn'; cases hn'
    have e1 : tcbAt σ p = x := by simp only [tcbAt, hx]
    have e2 : ntfnOf σ n = nt := by simp only [ntfnOf, hn']
    have e3 : badgeOf σ n = b := by simp only [badgeOf, e2, hact]
    have e4 : ntfnOf (updK σ p (obj1 σ)) n = nt := by
      simp only [ntfnOf, updK_kheap, Function.update_of_ne hnp, hn']
    have key : csStep σ n p b nt x = updK (updK σ p (obj1 σ)) n (obj2 (updK σ p (obj1 σ))) := by
      have e5 : ntfnOf (updK σ p (.tcb (setReg x badge_register b))) n = nt := by
        simp only [ntfnOf, updK_kheap, Function.update_of_ne hnp, hn']
      unfold csStep
      simp only [obj1, obj2, e1, e3, e5]
    rw [hout, key]
  · have w1 := writeStep_equiv aag l p obj1 (fun _ => NonArch.tcb _) (fun s t hI hA h => by
      have k1 := kheap_eq_of_obs hI hA h
      have k2 := kheap_eq_of_obs hI hA (Or.inl hn)
      simp only [obj1, tcbAt, badgeOf, ntfnOf, k1, k2]) s t hI hA
    exact writeStep_equiv aag l n obj2 (fun _ => NonArch.notification _) (fun s t hI hA h => by
      have k := kheap_eq_of_obs hI hA h
      simp only [obj2, ntfnOf, k]) _ _ w1.1 w1.2

end

end Fl4ProofsA64.P4
