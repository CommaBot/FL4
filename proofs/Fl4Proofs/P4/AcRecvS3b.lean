/-
P4 (DESIGN.md §9), S3b, AArch64: **`handleRecv`** of the subject's current thread (`handleRecv_kept`): the receive
syscalls and the second half of the combined calls: the cap lookups (read-only), then `receiveIpc` (S3a),
`receiveSignal` (S3a) or the fault.

No premises. New module.
-/
import Fl4Spec.Ext.Invocation
import Fl4Spec.Ext.Entry
import Fl4Proofs.P4.AcShellS3b
import Fl4Proofs.P4.AcIpcRecvDisp
import Fl4Proofs.P4.AcIpcSignal
import Fl4Proofs.P4.AcIpcEntry
import Fl4Proofs.P4.AcIpcXfer

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ : State Unit}

instance roeLookupCap (t : ObjRef) (c : CapRef) : IsROE (lookupCap t c : LFMonad Unit Cap) := by
  unfold lookupCap; roe

theorem asUser_getRegister_state {t : ObjRef} {r : Register} {s : State Unit} {v : Word} {s' : State Unit}
    (h : (v, s') ∈ ((asUser t (getRegister r) : SMonad Unit Word) s).1) : s' = s :=
  (asUser_getRegister_ro t r).ro s _ h

/-- A looked-up cap is held in a slot of the subject's objects. -/
theorem lookupCap_held (hp : PasRefined aag σ) {t : ObjRef} (hown : aag.objAbs t = aag.subject) {c : CapRef}
    {cap : Cap} {s' : State Unit} (h : (Except.ok cap, s') ∈ ((lookupCap t c : LFMonad Unit Cap) σ).1) :
    ∃ sl : CslotPtr, HeldAt aag σ sl cap := by
  unfold lookupCap at h
  rcases bindE_mem h with ⟨⟨sl, rm⟩, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨es, hs⟩ := lookupSlotForThread_owned hp hown h1
    rw [es] at h2
    obtain ⟨a, s2, g, e⟩ := liftE_mem h2
    have ec : cap = a := Except.ok.inj (Prod.mk.inj e).1
    exact ⟨sl, getCap_holderB g, hs, by rw [ec]; exact (getCap_memC g).1⟩
  · cases (Prod.mk.inj h2).1

instance roGetCapReg (r : Register) : IsRO (getCapReg r : SMonad Unit CapRef) := ⟨fun s x hx => by
  unfold getCapReg at hx
  obtain ⟨⟨ct, s1⟩, h1, h2⟩ := bind_mem hx
  have e1 : (ct, s1) = (s.curThread, s) := h1
  rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at h2
  unfold NonDet.liftM at h2
  obtain ⟨⟨v, s2⟩, h3, h4⟩ := bind_mem h2
  have e4 : x.2 = s2 := by
    have : x = (dataToCptr v, s2) := h4
    rw [this]
  rw [e4]
  exact asUser_getRegister_state h3⟩

instance roeLookupReply : IsROE (lookupReply : FMonad Unit Cap) := by
  unfold lookupReply; roe

/-- The Reply cap the receive uses. -/
theorem lookupReply_reply (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    {tc : Tcb} (htc : σ.kheap σ.curThread = some (.tcb tc)) {cap : Cap} {s' : State Unit}
    (h : (Except.ok cap, s') ∈ ((lookupReply : FMonad Unit Cap) σ).1) :
    s' = σ ∧ ∃ reply, RecvReplyA aag σ cap reply := by
  have es : s' = σ := (roeLookupReply).ro σ _ h
  refine ⟨es, ?_⟩
  unfold lookupReply at h
  rcases bindE_mem h with ⟨cref, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · cases (Prod.mk.inj h2).1
  have es1 : s1 = σ := by
    obtain ⟨a, s2, g, e⟩ := liftE_mem h1
    exact (Prod.mk.inj e).2.trans ((roGetCapReg replyRegister).ro σ _ g)
  rw [es1] at h2
  rcases bindE_mem h2 with ⟨ct, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
  swap
  · cases (Prod.mk.inj h4).1
  have e2 : ct = σ.curThread ∧ s2 = σ := by
    obtain ⟨a, s3, g, e⟩ := liftE_mem h3
    have e1 : (a, s3) = (σ.curThread, σ) := g
    exact ⟨(Except.ok.inj (Prod.mk.inj e).1).trans (Prod.mk.inj e1).1, (Prod.mk.inj e).2.trans (Prod.mk.inj e1).2⟩
  rw [e2.1, e2.2] at h4
  rcases bindE_mem h4 with ⟨c, s3, h5, h6⟩ | ⟨e, s3, h5, h6⟩
  swap
  · cases (Prod.mk.inj h6).1
  have es3 : s3 = σ := (roeCapFault _ true (lookupCap σ.curThread cref)).ro σ _ h5
  rw [es3] at h5 h6
  obtain ⟨sl, H⟩ := lookupCap_held hp hown (capFault_ok_mem h5)
  split at h6
  · rename_i hr
    have ec : cap = c := Except.ok.inj (Prod.mk.inj (returnOkE_mem h6)).1
    subst ec
    cases cap <;> try (simp [isReplyCap] at hr; done)
    rename_i r rr
    exact ⟨some r, Or.inr ⟨r, rr, sl, rfl, rfl, H.cap, H.holder, H.own⟩⟩
  · have : (Except.ok cap, s') = (Except.error _, σ) := h6
    cases (Prod.mk.inj this).1

/-- **`handleRecv`** by the subject's current thread. -/
theorem handleRecv_core (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcCoreA σ) {tc : Tcb} (htc : σ.kheap σ.curThread = some (.tcb tc))
    (hnq : ∀ u (y : Tcb), σ.kheap u = some (.tcb y) → ipcQueuedThreadState y.tcbState = true → σ.curThread ≠ u) (hv : VfhSpecA σ)
    (hown : aag.objAbs σ.curThread = aag.subject) (blocking canReply : Bool) {x : Unit × State Unit}
    (h : x ∈ ((handleRecv blocking canReply : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have hnr : ∀ ep r pl, tc.tcbState ≠ .blockedOnReceive ep r pl := fun ep r pl e =>
    hnq σ.curThread tc htc (by rw [e]; rfl) rfl
  have same : x.2 = σ → Integrity aag σ x.2 ∧ PasRefined aag x.2 := fun e => by
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩
  unfold handleRecv at h
  obtain ⟨⟨thread, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : (thread, s1) = (σ.curThread, σ) := h1
  rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at h2
  obtain ⟨⟨cptr, s2⟩, h3, h4⟩ := bind_mem h2
  have es2 : s2 = σ := by
    unfold NonDet.liftM at h3
    obtain ⟨⟨v, s3⟩, k1, k2⟩ := bind_mem h3
    have e2 : s2 = s3 := (Prod.mk.inj (show (cptr, s2) = (dataToCptr v, s3) from k2)).2
    rw [e2]; exact asUser_getRegister_state k1
  rw [es2] at h4
  unfold NonDetE.catch at h4
  obtain ⟨⟨res, s3⟩, g1, g2⟩ := bind_mem h4
  rcases bindE_mem g1 with ⟨epCap, s4, k1, k2⟩ | ⟨f, s4, k1, k2⟩
  swap
  · -- the cap lookup faulted
    have es4 : s4 = σ := (roeCapFault (ofBl cptr) true (lookupCap σ.curThread cptr)).ro σ _ k1
    have e2 : res = Except.error f ∧ s3 = σ :=
      ⟨(Prod.mk.inj k2).1, (Prod.mk.inj k2).2.trans es4⟩
    rw [e2.1, e2.2] at g2
    exact handleFault_cur_core hm hp I hv hown htc hnr g2
  have es4 : s4 = σ := (roeCapFault (ofBl cptr) true (lookupCap σ.curThread cptr)).ro σ _ k1
  rw [es4] at k1 k2
  obtain ⟨sl, H⟩ := lookupCap_held hp hown (capFault_ok_mem k1)
  -- the fault arm
  have flt : ∀ (e : Fault), (res, s3) ∈ ((NonDetE.throwError e : FMonad Unit Unit) σ).1 →
      Integrity aag σ x.2 ∧ PasRefined aag x.2 := fun e hf => by
    have e2 : (res, s3) = (Except.error e, σ) := hf
    rw [(Prod.mk.inj e2).1, (Prod.mk.inj e2).2] at g2
    exact handleFault_cur_core hm hp I hv hown htc hnr g2
  -- a completed lifted step
  have done : ∀ (m : SMonad Unit Unit), (res, s3) ∈ ((NonDetE.liftE m : FMonad Unit Unit) σ).1 →
      (∀ y ∈ (m σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2) →
      Integrity aag σ x.2 ∧ PasRefined aag x.2 := fun m hl step => by
    obtain ⟨a, s5, g, e⟩ := liftE_mem hl
    have er : res = Except.ok a := (Prod.mk.inj e).1
    have es : s3 = s5 := (Prod.mk.inj e).2
    rw [er] at g2
    have : x = (a, s3) := g2
    rw [this, es]
    exact step _ g
  cases epCap with
  | endpointCap ref badge rights =>
    dsimp only at k2
    split at k2
    swap
    · exact flt _ k2
    rename_i hr
    split at k2
    · rcases bindE_mem k2 with ⟨rcap, s5, m1, m2⟩ | ⟨f, s5, m1, m2⟩
      · obtain ⟨es5, reply, RR⟩ := lookupReply_reply hp hown htc m1
        rw [es5] at m2
        exact done _ m2 fun y hy => receiveIpc_inv_core hm hp I htc hnq H.holder H.cap H.own hown hr RR hy
      · have es5 : s5 = σ := (roeLookupReply).ro σ _ m1
        have e2 : res = Except.error f ∧ s3 = σ := ⟨(Prod.mk.inj m2).1, (Prod.mk.inj m2).2.trans es5⟩
        rw [e2.1, e2.2] at g2
        exact handleFault_cur_core hm hp I hv hown htc hnr g2
    · rcases bindE_mem k2 with ⟨rcap, s5, m1, m2⟩ | ⟨f, s5, m1, m2⟩
      · have e := returnOkE_mem m1
        have es5 : s5 = σ := (Prod.mk.inj e).2
        have RR : RecvReplyA aag σ rcap none := Or.inl ⟨Except.ok.inj (Prod.mk.inj e).1, rfl⟩
        rw [es5] at m2
        exact done _ m2 fun y hy => receiveIpc_inv_core hm hp I htc hnq H.holder H.cap H.own hown hr RR hy
      · cases (Prod.mk.inj (returnOkE_mem m1)).1
  | notificationCap ref badge rights =>
    dsimp only at k2
    split at k2
    swap
    · exact flt _ k2
    rename_i hr
    have hrecv : (aag.subject, .receive, aag.objAbs ref) ∈ aag.policy := by
      rw [← H.own]
      exact hp.objs _ _ _ (.caps sl _ ref .receive H.cap (by simp [objRefsAc, objRefs])
        (Or.inr (Or.inl ⟨rfl, ⟨hr, by simp⟩⟩)))
    rcases bindE_mem k2 with ⟨bound, s5, m1, m2⟩ | ⟨f, s5, m1, m2⟩
    swap
    · obtain ⟨_, _, _, e⟩ := liftE_mem m1
      simp at e
    have es5 : s5 = σ := by
      obtain ⟨a, s6, g, e⟩ := liftE_mem m1
      refine (Prod.mk.inj e).2.trans ?_
      have : IsRO (getNtfnObjRef Notification.ntfnBoundTcb ref : SMonad Unit (Option ObjRef)) := by
        unfold getNtfnObjRef getSkObjRef getSimpleKo; roe0
      exact this.ro σ _ g
    rw [es5] at m2
    split at m2
    · exact done _ m2 fun y hy => receiveSignal_integrity hm hp hown hrecv htc hy
    · exact flt _ m2
  | _ => exact flt _ k2

/-- `handleRecv_core` from `IpcInvA`. -/
theorem handleRecv_kept (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ) (hv : VfhSpecA σ)
    (hown : aag.objAbs σ.curThread = aag.subject) (blocking canReply : Bool) {x : Unit × State Unit}
    (h : x ∈ ((handleRecv blocking canReply : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨tc, _, htc, _, _⟩ := I.cur.cur
  exact handleRecv_core hm hp I.core htc (fun _ _ hs hq => I.cur.ne_queued hs hq) hv hown blocking canReply h

end

end Fl4Proofs.P4
