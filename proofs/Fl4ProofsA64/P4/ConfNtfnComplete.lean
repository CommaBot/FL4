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
import Fl4ProofsA64.P4.ConfRecvCore

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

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

/-- The notification at `n`, read from the state. -/
def ntfnOf (σ : State Unit) (n : ObjRef) : Notification :=
  match σ.kheap n with
  | some (.notification y) => y
  | _ => defaultNotification

def badgeOf (σ : State Unit) (n : ObjRef) : Badge :=
  match (ntfnOf σ n).ntfnObj with
  | .activeNtfn b => b
  | _ => 0

/-- The two writes of `complete_signal`, as functions of the state. -/
def objB1 (p n : ObjRef) (σ : State Unit) : KernelObject := .tcb (setReg (tcbAt σ p) badge_register (badgeOf σ n))
def objB2 (n : ObjRef) (σ : State Unit) : KernelObject := .notification (ntfnObjUpdate (fun _ => .idleNtfn) (ntfnOf σ n))
def bStep (p n : ObjRef) (σ : State Unit) : State Unit := updK (updK σ p (objB1 p n σ)) n (objB2 n (updK σ p (objB1 p n σ)))

theorem csStep_eq {σ : State Unit} {n p : ObjRef} {x : Tcb} {nt : Notification} {b : Badge}
    (hx : σ.kheap p = some (.tcb x)) (hn : σ.kheap n = some (.notification nt)) (hact : nt.ntfnObj = .activeNtfn b) :
    csStep σ n p b nt x = bStep p n σ := by
  have hnp : n ≠ p := fun c => by rw [c, hx] at hn; cases hn
  have e1 : tcbAt σ p = x := by simp only [tcbAt, hx]
  have e2 : ntfnOf σ n = nt := by simp only [ntfnOf, hn]
  have e3 : badgeOf σ n = b := by simp only [badgeOf, e2, hact]
  have e5 : ntfnOf (updK σ p (.tcb (setReg x badge_register b))) n = nt := by
    simp only [ntfnOf, updK_kheap, Function.update_of_ne hnp, hn]
  unfold csStep bStep
  simp only [objB1, objB2, e1, e3, e5]

/-- The step of the bound-active receive keeps both equivalences, when the notification is observed. -/
theorem bStep_equiv {aag : PASA L} {l : L} (p n : ObjRef) (hn : aag.canRead n) (s t : State Unit)
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) :
    ReadsEquiv aag (bStep p n s) (bStep p n t) ∧ AffectsEquiv aag l (bStep p n s) (bStep p n t) := by
  have w1 := writeStep_equiv aag l p (objB1 p n) (fun _ => NonArch.tcb _) (fun s t hI hA h => by
    have k1 := kheap_eq_of_obs hI hA h
    have k2 := kheap_eq_of_obs hI hA (Or.inl hn)
    simp only [objB1, tcbAt, badgeOf, ntfnOf, k1, k2]) s t hI hA
  exact writeStep_equiv aag l n (objB2 n) (fun _ => NonArch.notification _) (fun s t hI hA h => by
    have k := kheap_eq_of_obs hI hA h
    simp only [objB2, ntfnOf, k]) _ _ w1.1 w1.2

/-- **A thread with an active bound notification receives it: respects reads.** The notification is observed (`hn`, from the bound
edge), so the badge and the new notification are the same in both runs. -/
theorem receiveIpc_bound_reads_respects (aag : PASA L) (l : L) (p e n : ObjRef) (hn : aag.canRead n) (badge : Badge)
    (R : CapRights) (block : Bool) :
    ReadsRespects aag l (BoundActive p e n)
      (receiveIpc p (.endpointCap e badge R) block .nullCap : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (bStep p n) (fun σ h => ?_) (fun s t hI hA _ _ => bStep_equiv p n hn s t hI hA)
  obtain ⟨x, nt, b, hx, hn', hact, hout⟩ := receiveIpc_bound_out h badge R block
  rw [hout, csStep_eq hx hn' hact]

/-- **With a Reply cap passed** (the Reply object `r` free): the same outcome, after the Reply prelude. -/
theorem receiveIpc_bound_reply_out {p e n r : ObjRef} {σ : State Unit} (h : BoundActive p e n σ)
    (hr : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none) (badge : Badge) (R m : CapRights) (block : Bool) :
    ∃ x nt b, σ.kheap p = some (.tcb x) ∧ σ.kheap n = some (.notification nt) ∧ nt.ntfnObj = .activeNtfn b ∧
      receiveIpc (Z := Unit) p (.endpointCap e badge R) block (.replyCap r m) σ = ({((), csStep σ n p b nt x)}, False) := by
  obtain ⟨x, hx, hb, hsc⟩ := h.thread
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨nt, b, hn, hact, hns⟩ := h.ntfn
  obtain ⟨y, hy, hfree⟩ := hr
  refine ⟨x, nt, b, hx, hn, hact, ?_⟩
  have bn : getTcbObjRef (Z := Unit) Tcb.tcbBoundNotification p σ = ({(some n, σ)}, False) := by
    rw [← hb]; exact threadGet_eq _ hx
  have rt : getReplyTcb (Z := Unit) r σ = ({(none, σ)}, False) := by rw [← hfree]; exact getReplyTcb_eq hy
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
  exact completeSignal_out hx hsc hn hact hns

theorem receiveIpc_bound_reply_reads_respects (aag : PASA L) (l : L) (p e n r : ObjRef) (hn : aag.canRead n) (badge : Badge)
    (R m : CapRights) (block : Bool) :
    ReadsRespects aag l (fun σ => BoundActive p e n σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none)
      (receiveIpc p (.endpointCap e badge R) block (.replyCap r m) : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (bStep p n) (fun σ h => ?_) (fun s t hI hA _ _ => bStep_equiv p n hn s t hI hA)
  obtain ⟨x, nt, b, hx, hn', hact, hout⟩ := receiveIpc_bound_reply_out h.1 h.2 badge R m block
  rw [hout, csStep_eq hx hn' hact]

/-! ### Stitching helpers -/

/-- `p` has a bound notification edge to `n` in the policy (`PasRefined` gives it from the binding). -/
def BoundEdge (aag : PASA L) (p n : ObjRef) : Prop := (aag.objAbs p, Auth.receive, aag.objAbs n) ∈ aag.policy

/-- The bound-active branch with its policy edge. -/
def BoundPre (aag : PASA L) (p e n : ObjRef) (σ : State Unit) : Prop := BoundActive p e n σ ∧ BoundEdge aag p n

theorem BoundEdge.canRead {aag : PASA L} {p n : ObjRef} (h : BoundEdge aag p n) (hown : aag.objAbs p = aag.subject) :
    aag.canRead n := by
  unfold BoundEdge at h
  rw [hown] at h
  exact .ep h (Or.inr rfl)

theorem canRead_subject {aag : PASA L} {p : ObjRef} (hown : aag.objAbs p = aag.subject) : aag.canRead p := by
  show SubjectReads aag.policy aag.subject (aag.objAbs p)
  rw [hown]; exact .lrefl

/-- The thread is a TCB, quiet: no bound notification, or bound to one that is not active, with no scheduling context either side. -/
def QuietTcb (p : ObjRef) (σ : State Unit) : Prop := (∃ x, σ.kheap p = some (.tcb x)) ∧ NtfnQuiet p σ

/-- A quiet run and a bound-active run of the same thread cannot be related: the bound notification is read, so it is the same. -/
theorem quiet_not_bound {aag : PASA L} {l : L} {p e n : ObjRef} (hown : aag.objAbs p = aag.subject) {s t : State Unit}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : QuietTcb p s) (ht : BoundPre aag p e n t) : False := by
  obtain ⟨⟨x, hx⟩, hq⟩ := hs
  obtain ⟨hbd, hed⟩ := ht
  obtain ⟨y, hy, hb, -⟩ := hbd.thread
  obtain ⟨nt, b, hn, hact, -⟩ := hbd.ntfn
  have e1 := kheap_eq_of_obs hI hA (Or.inl (canRead_subject hown))
  rw [hx, hy] at e1
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at e1
  have hq' := hq x hx
  subst e1
  rcases hq' with h0 | ⟨n0, nt0, h1, -, hk, hna, -⟩
  · rw [h0] at hb; cases hb
  · rw [h1] at hb
    have : n0 = n := Option.some.inj hb
    subst this
    have e2 := kheap_eq_of_obs hI hA (Or.inl (hed.canRead hown))
    rw [hk, hn] at e2
    simp only [Option.some.injEq, KernelObject.notification.injEq] at e2
    subst e2
    exact hna b hact

theorem bound_not_quiet {aag : PASA L} {l : L} {p e n : ObjRef} (hown : aag.objAbs p = aag.subject) {s t : State Unit}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : BoundPre aag p e n s) (ht : QuietTcb p t) : False := by
  obtain ⟨⟨x, hx⟩, hq⟩ := ht
  obtain ⟨hbd, hed⟩ := hs
  obtain ⟨y, hy, hb, -⟩ := hbd.thread
  obtain ⟨nt, b, hn, hact, -⟩ := hbd.ntfn
  have e1 := kheap_eq_of_obs hI hA (Or.inl (canRead_subject hown))
  rw [hx, hy] at e1
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at e1
  have hq' := hq x hx
  subst e1
  rcases hq' with h0 | ⟨n0, nt0, h1, -, hk, hna, -⟩
  · rw [h0] at hb; cases hb
  · rw [h1] at hb
    have : n0 = n := Option.some.inj hb
    subst this
    have e2 := kheap_eq_of_obs hI hA (Or.inl (hed.canRead hown))
    rw [hk, hn] at e2
    simp only [Option.some.injEq, KernelObject.notification.injEq] at e2
    subst e2
    exact hna b hact

/-- The notification a thread is bound to is the same in both runs. -/
theorem bound_unique {aag : PASA L} {l : L} {p e n n' : ObjRef} (hp : aag.canRead p) {s t : State Unit}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : BoundActive p e n s) (ht : BoundActive p e n' t) : n = n' := by
  obtain ⟨x, hx, hb, -⟩ := hs.thread
  obtain ⟨y, hy, hb', -⟩ := ht.thread
  have := kheap_eq_of_obs hI hA (Or.inl hp)
  rw [hx, hy] at this
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at this
  subst this
  rw [hb] at hb'
  exact Option.some.inj hb'

end

end Fl4ProofsA64.P4
