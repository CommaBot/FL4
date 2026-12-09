/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I5: delivering a pending signal** (l4v `complete_signal_reads_respects`,
`receive_signal_reads_respects` active branch): `xnx_completeSignal_rr` and `xnx_receiveSignal_active_rr`. The badge goes to the
thread, the notification becomes idle. **[S]** (scope): neither the thread nor the notification has a scheduling context, so
`maybe_donate_sc` and the refill test do nothing (the donating tail is X-C3). The subject reads the notification. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcRecvBoundX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `p` is a thread and `n` an active notification, neither with a scheduling context. -/
structure XnxPre (p n : ObjRef) (σ : State DetExt) : Prop where
  thread : ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbSchedContext = none
  ntfn : ∃ nt b, σ.kheap n = some (.notification nt) ∧ nt.ntfnObj = .activeNtfn b ∧ nt.ntfnSc = none

theorem xnx_completeSignal_rr (aag : PASX L) (l : L) (p n : ObjRef) (hn : aag.canRead n) :
    ReadsRespectsX aag l (XnxPre p n) (completeSignal n p : SMonad DetExt Unit) := by
  refine xix_rr_of_step (xncB p n) (fun σ h => ?_) (fun s t hI hA _ _ => xnc_step_equiv p n hn s t hI hA)
  obtain ⟨x, hx, hsc⟩ := h.thread
  obtain ⟨nt, b, hk, hact, hns⟩ := h.ntfn
  rw [xnc_completeSignal_out hx hsc hk hact hns, xnc_csStep_eq hx hk hact]

theorem xnx_receiveSignal_out {p n : ObjRef} {σ : State DetExt} (h : XnxPre p n σ) (b : Badge) (r : CapRights) :
    receiveSignal (Z := DetExt) p (.notificationCap n b r) true σ = ({((), xncB p n σ)}, False) ∧
    receiveSignal (Z := DetExt) p (.notificationCap n b r) false σ = ({((), xncB p n σ)}, False) := by
  obtain ⟨x, hx, hsc⟩ := h.thread
  obtain ⟨nt, v, hk, hact, hns⟩ := h.ntfn
  have np : n ≠ p := fun c => by rw [c, hx] at hk; cases hk
  have k1 : (updK σ p (.tcb (setReg x badge_register v))).kheap n = some (.notification nt) := by
    rw [updK_kheap, Function.update_of_ne np]; exact hk
  have x2 : (xncStep σ n p v nt x).kheap p = some (.tcb (setReg x badge_register v)) := by
    unfold xncStep; rw [updK_kheap, Function.update_of_ne np.symm, updK_kheap, Function.update_self]
  have n2 : (xncStep σ n p v nt x).kheap n = some (.notification (ntfnObjUpdate (fun _ => .idleNtfn) nt)) := by
    unfold xncStep; rw [updK_kheap, Function.update_self]
  have sc : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext p (xncStep σ n p v nt x) = ({(none, xncStep σ n p v nt x)}, False) := by
    rw [← show (setReg x badge_register v).tcbSchedContext = none from hsc]; exact threadGet_eq _ x2
  have md : maybeDonateSc (Z := DetExt) p n (xncStep σ n p v nt x) = ({((), xncStep σ n p v nt x)}, False) := by
    unfold maybeDonateSc
    rw [nd_bind_one sc]
    unfold NonDet.when
    rw [if_pos rfl]
    show (getNtfnObjRef Notification.ntfnSc n >>= _) _ = _
    rw [nd_bind_one (xrc_getNtfnObjRef n2 _), show (ntfnObjUpdate (fun _ => .idleNtfn) nt).ntfnSc = none from hns]
    rfl
  have run : ∀ blk, receiveSignal (Z := DetExt) p (.notificationCap n b r) blk σ = ({((), xncB p n σ)}, False) := by
    intro blk
    rw [← xnc_csStep_eq hx hk hact]
    unfold receiveSignal
    show ((pure n : NonDet (State DetExt) ObjRef) >>= _) σ = _
    rw [nd_pure_bind']
    show (getNotification n >>= _) σ = _
    rw [nd_bind_one (getNotification_eq hk)]
    simp only [hact]
    rw [nd_bind_one (asUser_setRegister_eq _ _ hx), nd_bind_one (setNotification_eq _ k1)]
    show (maybeDonateSc p n >>= _) (xncStep σ n p v nt x) = _
    rw [nd_bind_one md, nd_bind_one sc]
    rfl
  exact ⟨run true, run false⟩

/-- **A Wait or Poll on an active notification respects reads.** -/
theorem xnx_receiveSignal_active_rr (aag : PASX L) (l : L) (p n : ObjRef) (hn : aag.canRead n) (b : Badge) (r : CapRights)
    (blk : Bool) : ReadsRespectsX aag l (XnxPre p n) (receiveSignal p (.notificationCap n b r) blk : SMonad DetExt Unit) := by
  refine xix_rr_of_step (xncB p n) (fun σ h => ?_) (fun s t hI hA _ _ => xnc_step_equiv p n hn s t hI hA)
  cases blk
  · exact congrArg Prod.fst (xnx_receiveSignal_out h b r).2
  · exact congrArg Prod.fst (xnx_receiveSignal_out h b r).1

end

end Fl4Proofs.P4
