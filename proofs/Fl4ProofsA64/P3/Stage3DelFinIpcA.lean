/-
P3 (AArch64, A64-P3 DelBodyA slice 1): **the spec finaliser's body frame, endpoint / notification** (`FinBodySpecA`).

The current SC must be an SC (`CurScA`, a fact of the hooks' record): the cancel frames speak forward.
`cancel_all_ipc` / `cancel_all_signals` change nothing, or are a `CKeepA` step ending in `choose_new_thread`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3DelBodyA
import Fl4ProofsA64.P3.Stage3DelFinVsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

/-- The current SC pointer names an SC. -/
def CurScA (σ : State Unit) : Prop := ∃ y k, σ.kheap σ.curSc = some (.schedContext y k)

/-- A weak delete frame whose action is kept (with TCB states) or `choose_new_thread` is a `DelStepA` step. -/
theorem DelStepA.ofWk {σ σ' : State Unit} (h : CurScA σ) (K : DWkA σ σ')
    (act : DSkA σ σ' ∨ σ'.schedulerAction = .chooseNewThread) : DelStepA σ σ' := by
  refine ⟨K.cur, K.time, K.last, K.csc, K.cons, fun t ht => K.rel ▸ ht, fun y' k hy => ?_, ?_, fun e x hx => ?_⟩
  · obtain ⟨y, j, hyj⟩ := h
    obtain ⟨y2, h2, e1, e2, e3⟩ := K.sc y j hyj
    rw [h2] at hy
    obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hy)
    exact ⟨y, hyj, Or.inl ⟨e1, e2, e3⟩⟩
  · exact act.imp (·.act) id
  · rcases act with S | c
    · exact S.tcb _ _ hx
    · rw [c] at e; cases e

/-- A `DSkA` prefix, then nothing or a cancel ending in `choose_new_thread`. -/
theorem DelStepA.ofCancel {σ σ1 σ' : State Unit} (h : CurScA σ) (k : DSkA σ σ1)
    (c : σ' = σ1 ∨ CKeepA σ1 σ' ∧ σ'.schedulerAction = .chooseNewThread) : DelStepA σ σ' := by
  rcases c with rfl | ⟨K, act⟩
  · exact DelStepA.ofWk h k.toDWkA (Or.inl k)
  · exact DelStepA.ofWk h (PreO.trans (R := DWkA) k.toDWkA K.toWk) (Or.inr act)

theorem setReply_ckA (p : ObjRef) (a : Reply) : CPresA (setReply (Z := Unit) p a) := by
  intro σ r hr
  obtain ⟨y, hk, hr2⟩ := setSimpleKo_memA KernelObject.reply p a hr
  rw [hr2]
  refine CKeepA.upd (fun z k e => ?_)
  rw [hk] at e
  cases e

theorem getReply_ckA (p : ObjRef) : CPresA (getReply (Z := Unit) p) := by
  unfold getReply getSimpleKo
  refine PresR.bind (getObject_ckA _) (fun _ => ?_)
  ckres

theorem replyUnlinkTcb_ckA (t r : ObjRef) : CPresA (replyUnlinkTcb (Z := Unit) t r) := by
  unfold replyUnlinkTcb setReplyObjRef updateSkObjRef
  repeat' (first
    | exact getReply_ckA _
    | exact setReply_ckA _ _
    | exact getThreadState_ckA _
    | exact setThreadState_ckA _ _
    | exact PresR.pure _
    | exact PresR.assert _
    | refine PresR.bind ?_ (fun _ => ?_)
    | dsimp only)

theorem removeAndRestartEp_ckA (t e : ObjRef) : CPresA (removeAndRestartEpQueuedThread (Z := Unit) t e) := by
  have dq : CPresA (tcbEpDequeue (Z := Unit) t e) := by
    unfold tcbEpDequeue
    refine PresR.bind (getEndpoint_ckA _) (fun _ => ?_)
    ckres
  have rs : CPresA (restartThreadIfNoFault (Z := Unit) t) := by
    unfold restartThreadIfNoFault
    refine PresR.bind (threadGet_ckA _ _) (fun _ => PresR.ite' ?_ (setThreadState_ckA _ _))
    exact PresR.bind (setThreadState_ckA _ _) fun _ => PresR.bind (getTcbObjRef_ckA _ _) fun _ =>
      PresR.bind (ifSporadicAssert_ckA _) fun _ => possibleSwitchTo_ckA _
  unfold removeAndRestartEpQueuedThread
  refine PresR.bind dq fun _ => PresR.bind (getThreadState_ckA _) fun _ => PresR.bind (PresR.pure _) fun o => ?_
  refine PresR.bind ?_ fun _ => rs
  cases o with
  | none => exact PresR.pure _
  | some r => exact replyUnlinkTcb_ckA _ _

/-- **`cancel_all_ipc` changes nothing, or is a `CKeepA` step ending in `choose_new_thread`.** -/
theorem cancelAllIpc_bodyA {p : ObjRef} {σ σ' : State Unit} (h : ((), σ') ∈ (cancelAllIpc (Z := Unit) p σ).1) :
    σ' = σ ∨ CKeepA σ σ' ∧ σ'.schedulerAction = .chooseNewThread := by
  unfold cancelAllIpc at h
  obtain ⟨⟨ep, σ1⟩, h1, h⟩ := mem_bindA.1 h
  have e1 : σ1 = σ := (getEndpoint_mem h1).2
  rw [e1] at h
  cases ep with
  | idleEP => exact Or.inl (Prod.mk.inj h).2
  | _ =>
    refine Or.inr ?_
    obtain ⟨⟨q, σ0⟩, hq, h⟩ := mem_bindA.1 h
    have eq0 : σ0 = σ := (Prod.mk.inj hq).2
    rw [eq0] at h
    obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 h
    have k1 : CKeepA σ σ2 := mapMx_presCK _ (fun t => removeAndRestartEp_ckA t p) _ σ _ h2
    have k2 : CKeepA σ2 σ' := rescheduleRequired_ckA σ2 _ h3
    exact ⟨PreO.trans k1 k2, rescheduleRequired_chooseA h3⟩

theorem finBodySpec_epA {ct : ObjRef} {m : McState} : FinBodySpecA fl4FinaliseCap .endpoint ct m CurScA := by
  intro c ac d σ x σ' _ hP hk hac hmem
  have ea : ∃ r b rs, ac = .endpointCap r b rs := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, _, (show absCapA _ = ac from hac).symm⟩
  obtain ⟨r, b, rs, rfl⟩ := ea
  change (x, σ') ∈ (NonDet.liftM (fun _ => (Cap.nullCap, Cap.nullCap))
    (NonDet.when (d = true) (cancelAllIpc (Z := Unit) r)) σ).1 at hmem
  obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 hmem
  have e3 : σ' = σ2 := (Prod.mk.inj h3).2
  subst e3
  unfold NonDet.when at h2
  split at h2
  · exact DelStepA.ofCancel hP (PreO.refl σ) (cancelAllIpc_bodyA h2)
  · have e : σ' = σ := (Prod.mk.inj h2).2
    rw [e]; exact (dlA_refl σ).step

theorem finBodySpec_ntfnA {ct : ObjRef} {m : McState} : FinBodySpecA fl4FinaliseCap .notification ct m CurScA := by
  intro c ac d σ x σ' _ hP hk hac hmem
  have ea : ∃ r b rs, ac = .notificationCap r b rs := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, _, (show absCapA _ = ac from hac).symm⟩
  obtain ⟨r, b, rs, rfl⟩ := ea
  change (x, σ') ∈ (NonDet.liftM (fun _ => (Cap.nullCap, Cap.nullCap))
    (NonDet.when (d = true) (do
      schedContextMaybeUnbindNtfn (Z := Unit) r
      unbindMaybeNotification r
      cancelAllSignals r)) σ).1 at hmem
  obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 hmem
  have e3 : σ' = σ2 := (Prod.mk.inj h3).2
  subst e3
  unfold NonDet.when at h2
  split at h2
  · obtain ⟨a1, ha1, h2⟩ := mem_bindA.1 h2
    obtain ⟨a2, ha2, h2⟩ := mem_bindA.1 h2
    have k1 : DSkA σ a1.2 := schedContextMaybeUnbindNtfn_skA _ σ a1 ha1
    have k2 : DSkA a1.2 a2.2 := unbindMaybeNotification_skA _ a1.2 a2 ha2
    exact DelStepA.ofCancel hP (PreO.trans k1 k2) (cancelAllSignals_bodyA h2)
  · have e : σ' = σ := (Prod.mk.inj h2).2
    rw [e]; exact (dlA_refl σ).step

end

end Fl4ProofsA64.P3.Sched
