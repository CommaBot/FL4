/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: `receiveIpc` of a thread with an active bound notification** (port of the
A64 `ConfNtfnComplete`; the `complete_signal` arm with no scheduling context on either side): the badge goes to the receiver, the
notification becomes idle (`xnc_receiveIpc_bound_rr`, `_reply_rr`). The arm with scheduling contexts is not covered here. Also the
stitching lemmas that separate the quiet and bound-active runs. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcRecvCoreX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The state after `complete_signal n p` on an active notification with badge `b`. -/
def xncStep (σ : State DetExt) (n p : ObjRef) (b : Badge) (nt : Notification) (x : Tcb) : State DetExt :=
  updK (updK σ p (.tcb (setReg x badge_register b))) n (.notification (ntfnObjUpdate (fun _ => .idleNtfn) nt))

theorem xnc_completeSignal_out {σ : State DetExt} {n p : ObjRef} {x : Tcb} {nt : Notification} {b : Badge}
    (hx : σ.kheap p = some (.tcb x)) (hsc : x.tcbSchedContext = none) (hn : σ.kheap n = some (.notification nt))
    (hact : nt.ntfnObj = .activeNtfn b) (hns : nt.ntfnSc = none) :
    completeSignal (Z := DetExt) n p σ = ({((), xncStep σ n p b nt x)}, False) := by
  have hnp : n ≠ p := fun c => by rw [c, hx] at hn; cases hn
  have hk1 : (updK σ p (.tcb (setReg x badge_register b))).kheap n = some (.notification nt) := by
    simp [updK_kheap, Function.update_of_ne hnp, hn]
  have hx2 : (xncStep σ n p b nt x).kheap p = some (.tcb (setReg x badge_register b)) := by
    unfold xncStep; simp [updK_kheap, Function.update_of_ne hnp.symm]
  have hn2 : (xncStep σ n p b nt x).kheap n = some (.notification (ntfnObjUpdate (fun _ => .idleNtfn) nt)) := by
    unfold xncStep; simp [updK_kheap]
  have hsc2 : (setReg x badge_register b).tcbSchedContext = none := by simpa [setReg] using hsc
  have sc2 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext p (xncStep σ n p b nt x) =
      ({(none, xncStep σ n p b nt x)}, False) := by
    rw [← hsc2]; exact threadGet_eq _ hx2
  have md : maybeDonateSc (Z := DetExt) p n (xncStep σ n p b nt x) = ({((), xncStep σ n p b nt x)}, False) := by
    unfold maybeDonateSc
    rw [nd_bind_one sc2]
    simp only [NonDet.when, if_true]
    refine (nd_bind_one (xrc_getNtfnObjRef hn2 Notification.ntfnSc) _).trans ?_
    have : Notification.ntfnSc (ntfnObjUpdate (fun _ => .idleNtfn) nt) = none := hns
    rw [this]
    rfl
  simp only [xncStep] at md sc2
  unfold completeSignal
  rw [nd_bind_one (getNotification_eq hn)]
  simp only [hact]
  rw [nd_bind_one (asUser_setRegister_eq _ _ hx), nd_bind_one (setNotification_eq _ hk1)]
  rw [nd_bind_one md, nd_bind_one sc2]
  rfl

/-- The bound-active branch of `receiveIpc`: `p` is a TCB bound to `n` with no scheduling context, `n` an active notification
without one, `e` an endpoint. -/
structure XncActive (p e n : ObjRef) (σ : State DetExt) : Prop where
  thread : ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbBoundNotification = some n ∧ x.tcbSchedContext = none
  ep : ∃ q, σ.kheap e = some (.endpoint q)
  ntfn : ∃ nt b, σ.kheap n = some (.notification nt) ∧ nt.ntfnObj = .activeNtfn b ∧ nt.ntfnSc = none

theorem xnc_bound_out {p e n : ObjRef} {σ : State DetExt} (h : XncActive p e n σ) (badge : Badge) (R : CapRights)
    (block : Bool) :
    ∃ x nt b, σ.kheap p = some (.tcb x) ∧ σ.kheap n = some (.notification nt) ∧ nt.ntfnObj = .activeNtfn b ∧
      receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap σ = ({((), xncStep σ n p b nt x)}, False) := by
  obtain ⟨x, hx, hb, hsc⟩ := h.thread
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨nt, b, hn, hact, hns⟩ := h.ntfn
  refine ⟨x, nt, b, hx, hn, hact, ?_⟩
  have bn : getTcbObjRef (Z := DetExt) Tcb.tcbBoundNotification p σ = ({(some n, σ)}, False) := by
    rw [← hb]; exact threadGet_eq _ hx
  unfold receiveIpc
  simp only [nd_pure_bind']
  rw [nd_bind_one (getEndpoint_eq hq), nd_bind_one bn]
  simp only [nd_pure_bind']
  rw [nd_bind_one (getNotification_eq hn)]
  rw [if_pos ⟨by simp, by simp [isActive, hact]⟩]
  exact xnc_completeSignal_out hx hsc hn hact hns

/-- The notification at `n`, read from the state. -/
def xncNtfn (σ : State DetExt) (n : ObjRef) : Notification :=
  match σ.kheap n with
  | some (.notification y) => y
  | _ => defaultNotification

def xncBadge (σ : State DetExt) (n : ObjRef) : Badge :=
  match (xncNtfn σ n).ntfnObj with
  | .activeNtfn b => b
  | _ => 0

/-- The two writes of `complete_signal`, as functions of the state. -/
def xncObj1 (p n : ObjRef) (σ : State DetExt) : KernelObject := .tcb (setReg (xix_tcbD σ p) badge_register (xncBadge σ n))
def xncObj2 (n : ObjRef) (σ : State DetExt) : KernelObject := .notification (ntfnObjUpdate (fun _ => .idleNtfn) (xncNtfn σ n))
def xncB (p n : ObjRef) (σ : State DetExt) : State DetExt := updK (updK σ p (xncObj1 p n σ)) n (xncObj2 n (updK σ p (xncObj1 p n σ)))

theorem xnc_csStep_eq {σ : State DetExt} {n p : ObjRef} {x : Tcb} {nt : Notification} {b : Badge}
    (hx : σ.kheap p = some (.tcb x)) (hn : σ.kheap n = some (.notification nt)) (hact : nt.ntfnObj = .activeNtfn b) :
    xncStep σ n p b nt x = xncB p n σ := by
  have hnp : n ≠ p := fun c => by rw [c, hx] at hn; cases hn
  have e1 : xix_tcbD σ p = x := xix_tcbD_eq hx
  have e2 : xncNtfn σ n = nt := by simp only [xncNtfn, hn]
  have e3 : xncBadge σ n = b := by simp only [xncBadge, e2, hact]
  have e5 : xncNtfn (updK σ p (.tcb (setReg x badge_register b))) n = nt := by
    simp only [xncNtfn, updK_kheap, Function.update_of_ne hnp, hn]
  unfold xncStep xncB
  simp only [xncObj1, xncObj2, e1, e3, e5]

/-- The step of the bound-active receive keeps both equivalences, when the notification is observed. -/
theorem xnc_step_equiv {aag : PASX L} {l : L} (p n : ObjRef) (hn : aag.canRead n) (s t : State DetExt)
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) :
    ReadsEquivX aag (xncB p n s) (xncB p n t) ∧ AffectsEquivX aag l (xncB p n s) (xncB p n t) := by
  have w1 := xix_write_step (p := p) (xncObj1 p n) hI hA trivial trivial fun h => by
    have k1 := xix_kheap_eq hI hA h
    have k2 := xix_kheap_eq hI hA (Or.inl hn)
    simp only [xncObj1, xix_tcbD, xix_tcbD, tcbOf, xncBadge, xncNtfn, k1, k2]
  exact xix_write_step (p := n) (xncObj2 n) w1.1 w1.2 trivial trivial fun h => by
    have k := xix_kheap_eq w1.1 w1.2 h
    simp only [xncObj2, xncNtfn, k]

/-- **A thread with an active bound notification receives it: respects reads.** The notification is observed (`hn`, from the bound
edge), so the badge and the new notification are the same in both runs. -/
theorem xnc_receiveIpc_bound_rr (aag : PASX L) (l : L) (p e n : ObjRef) (hn : aag.canRead n) (badge : Badge)
    (R : CapRights) (block : Bool) :
    ReadsRespectsX aag l (XncActive p e n)
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) := by
  refine xix_rr_of_step (xncB p n) (fun σ h => ?_) (fun s t hI hA _ _ => xnc_step_equiv p n hn s t hI hA)
  obtain ⟨x, nt, b, hx, hn', hact, hout⟩ := xnc_bound_out h badge R block
  rw [hout, xnc_csStep_eq hx hn' hact]

/-- **With a Reply cap passed** (the Reply object `r` free): the same outcome, after the Reply prelude. -/
theorem xnc_bound_reply_out {p e n r : ObjRef} {σ : State DetExt} (h : XncActive p e n σ)
    (hr : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none) (badge : Badge) (R m : CapRights) (block : Bool) :
    ∃ x nt b, σ.kheap p = some (.tcb x) ∧ σ.kheap n = some (.notification nt) ∧ nt.ntfnObj = .activeNtfn b ∧
      receiveIpc (Z := DetExt) p (.endpointCap e badge R) block (.replyCap r m) σ = ({((), xncStep σ n p b nt x)}, False) := by
  obtain ⟨x, hx, hb, hsc⟩ := h.thread
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨nt, b, hn, hact, hns⟩ := h.ntfn
  obtain ⟨y, hy, hfree⟩ := hr
  refine ⟨x, nt, b, hx, hn, hact, ?_⟩
  have bn : getTcbObjRef (Z := DetExt) Tcb.tcbBoundNotification p σ = ({(some n, σ)}, False) := by
    rw [← hb]; exact threadGet_eq _ hx
  have rt : getReplyTcb (Z := DetExt) r σ = ({(none, σ)}, False) := by rw [← hfree]; exact getReplyTcb_eq hy
  unfold receiveIpc
  simp only [nd_pure_bind']
  rw [nd_bind_one rt]
  simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, if_false, NonDet.when]
  refine (nd_pure_bind' () _ σ).trans ?_
  simp only [nd_pure_bind']
  rw [nd_bind_one (getEndpoint_eq hq), nd_bind_one bn]
  simp only [nd_pure_bind']
  rw [nd_bind_one (getNotification_eq hn)]
  rw [if_pos ⟨by simp, by simp [isActive, hact]⟩]
  exact xnc_completeSignal_out hx hsc hn hact hns

theorem xnc_receiveIpc_bound_reply_rr (aag : PASX L) (l : L) (p e n r : ObjRef) (hn : aag.canRead n) (badge : Badge)
    (R m : CapRights) (block : Bool) :
    ReadsRespectsX aag l (fun σ => XncActive p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none)
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block (.replyCap r m) : SMonad DetExt Unit) := by
  refine xix_rr_of_step (xncB p n) (fun σ h => ?_) (fun s t hI hA _ _ => xnc_step_equiv p n hn s t hI hA)
  obtain ⟨x, nt, b, hx, hn', hact, hout⟩ := xnc_bound_reply_out h.1 h.2 badge R m block
  rw [hout, xnc_csStep_eq hx hn' hact]

/-! ### Stitching helpers -/

/-- `p` has a bound notification edge to `n` in the policy (`PasRefined` gives it from the binding). -/
def XncEdge (aag : PASX L) (p n : ObjRef) : Prop := (aag.objAbs p, Auth.receive, aag.objAbs n) ∈ aag.policy

/-- The bound-active branch with its policy edge. -/
def XncPre (aag : PASX L) (p e n : ObjRef) (σ : State DetExt) : Prop := XncActive p e n σ ∧ XncEdge aag p n

theorem XncEdge.canRead {aag : PASX L} {p n : ObjRef} (h : XncEdge aag p n) (hown : aag.objAbs p = aag.subject) :
    aag.canRead n := by
  unfold XncEdge at h
  rw [hown] at h
  exact .ep h (Or.inr rfl)

theorem xnc_canRead_subject {aag : PASX L} {p : ObjRef} (hown : aag.objAbs p = aag.subject) : aag.canRead p := by
  show SubjectReads aag.policy aag.subject (aag.objAbs p)
  rw [hown]; exact .lrefl

/-- The thread is a TCB, quiet: no bound notification, or bound to one that is not active, with no scheduling context either side. -/
def XncQuietTcb (p : ObjRef) (σ : State DetExt) : Prop := (∃ x, σ.kheap p = some (.tcb x)) ∧ XrcQuiet p σ

/-- A quiet run and a bound-active run of the same thread cannot be related: the bound notification is read, so it is the same. -/
theorem xnc_quiet_not_bound {aag : PASX L} {l : L} {p e n : ObjRef} (hown : aag.objAbs p = aag.subject) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : XncQuietTcb p s) (ht : XncPre aag p e n t) : False := by
  obtain ⟨⟨x, hx⟩, hq⟩ := hs
  obtain ⟨hbd, hed⟩ := ht
  obtain ⟨y, hy, hb, -⟩ := hbd.thread
  obtain ⟨nt, b, hn, hact, -⟩ := hbd.ntfn
  have e1 := xix_kheap_eq hI hA (Or.inl (xnc_canRead_subject hown))
  rw [hx, hy] at e1
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at e1
  have hq' := hq x hx
  subst e1
  rcases hq' with h0 | ⟨n0, nt0, h1, -, hk, hna, -⟩
  · rw [h0] at hb; cases hb
  · rw [h1] at hb
    have : n0 = n := Option.some.inj hb
    subst this
    have e2 := xix_kheap_eq hI hA (Or.inl (hed.canRead hown))
    rw [hk, hn] at e2
    simp only [Option.some.injEq, KernelObject.notification.injEq] at e2
    subst e2
    exact hna b hact

theorem xnc_bound_not_quiet {aag : PASX L} {l : L} {p e n : ObjRef} (hown : aag.objAbs p = aag.subject) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : XncPre aag p e n s) (ht : XncQuietTcb p t) : False := by
  obtain ⟨⟨x, hx⟩, hq⟩ := ht
  obtain ⟨hbd, hed⟩ := hs
  obtain ⟨y, hy, hb, -⟩ := hbd.thread
  obtain ⟨nt, b, hn, hact, -⟩ := hbd.ntfn
  have e1 := xix_kheap_eq hI hA (Or.inl (xnc_canRead_subject hown))
  rw [hx, hy] at e1
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at e1
  have hq' := hq x hx
  subst e1
  rcases hq' with h0 | ⟨n0, nt0, h1, -, hk, hna, -⟩
  · rw [h0] at hb; cases hb
  · rw [h1] at hb
    have : n0 = n := Option.some.inj hb
    subst this
    have e2 := xix_kheap_eq hI hA (Or.inl (hed.canRead hown))
    rw [hk, hn] at e2
    simp only [Option.some.injEq, KernelObject.notification.injEq] at e2
    subst e2
    exact hna b hact

/-- The notification a thread is bound to is the same in both runs. -/
theorem xnc_bound_unique {aag : PASX L} {l : L} {p e n n' : ObjRef} (hp : aag.canRead p) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : XncActive p e n s) (ht : XncActive p e n' t) : n = n' := by
  obtain ⟨x, hx, hb, -⟩ := hs.thread
  obtain ⟨y, hy, hb', -⟩ := ht.thread
  have := xix_kheap_eq hI hA (Or.inl hp)
  rw [hx, hy] at this
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at this
  subst this
  rw [hb] at hb'
  exact Option.some.inj hb'

end

end Fl4Proofs.P4
