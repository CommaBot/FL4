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
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Classical

noncomputable section

/-- The current SC pointer names an SC. -/
def CurScA (σ : State Unit) : Prop := ∃ y k, σ.kheap σ.curSc = some (.schedContext y k)

/-- A weak delete frame whose action is kept (with TCB states) or `choose_new_thread` is a `DelStepA` step. -/
theorem DelStepA.ofWk {σ σ' : State Unit} (h : CurScA σ) (K : DWkA σ σ')
    (act : DSkA σ σ' ∨ σ'.schedulerAction = .chooseNewThread) (ch : ChKA σ σ') : DelStepCA σ σ' := by
  refine ⟨⟨K.cur, K.time, K.last, K.csc, K.cons, fun t ht => K.rel ▸ ht, fun y' k hy => ?_, ?_, fun e x hx => ?_,
    K.off, K.ctSc⟩, ch⟩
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
    (c : σ' = σ1 ∨ CKeepA σ1 σ' ∧ σ'.schedulerAction = .chooseNewThread) (ch : ChKA σ σ') : DelStepCA σ σ' := by
  rcases c with rfl | ⟨K, act⟩
  · exact DelStepA.ofWk h k.toDWkA (Or.inl k) ch
  · exact DelStepA.ofWk h (PreO.trans (R := DWkA) k.toDWkA K.toWk) (Or.inr act) ch

theorem setReply_ckA (p : ObjRef) (a : Reply) : CPresA (setReply (Z := Unit) p a) := by
  intro σ r hr
  obtain ⟨y, hk, hr2⟩ := setSimpleKo_memA KernelObject.reply p a hr
  rw [hr2]
  refine CKeepA.upd (fun z k e => ?_) (fun x' e => by cases e)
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

theorem removeAndRestartEp_ckA (t e : ObjRef) : PresR (CNeA t) (removeAndRestartEpQueuedThread (Z := Unit) t e) := by
  have dq : CPresA (tcbEpDequeue (Z := Unit) t e) := by
    unfold tcbEpDequeue
    refine PresR.bind (getEndpoint_ckA _) (fun _ => ?_)
    ckres
  have rs : PresR (CNeA t) (restartThreadIfNoFault (Z := Unit) t) := by
    unfold restartThreadIfNoFault
    refine PresR.bind (cne_of (threadGet_ckA _ _)) (fun _ => PresR.ite' ?_ (cne_of (setThreadState_ckA _ _)))
    exact PresR.bind (cne_of (setThreadState_ckA _ _)) fun _ => PresR.bind (cne_of (getTcbObjRef_ckA _ _)) fun _ =>
      PresR.bind (cne_of (ifSporadicAssert_ckA _)) fun _ => possibleSwitchTo_ckA _
  unfold removeAndRestartEpQueuedThread
  refine PresR.bind (cne_of dq) fun _ => PresR.bind (cne_of (getThreadState_ckA _)) fun _ =>
    PresR.bind (PresR.pure _) fun o => ?_
  refine PresR.bind ?_ fun _ => rs
  cases o with
  | none => exact PresR.pure _
  | some r => exact cne_of (replyUnlinkTcb_ckA _ _)

/-- **`cancel_all_ipc` changes nothing, or is a `CKeepA` step ending in `choose_new_thread`.** -/
theorem cancelAllIpc_bodyA {p : ObjRef} {σ σ' : State Unit} (h : ((), σ') ∈ (cancelAllIpc (Z := Unit) p σ).1)
    (hne : EpQNeA p σ) :
    σ' = σ ∨ CKeepA σ σ' ∧ σ'.schedulerAction = .chooseNewThread := by
  unfold cancelAllIpc at h
  obtain ⟨⟨ep, σ1⟩, h1, h⟩ := mem_bindA.1 h
  have hk : σ.kheap p = some (.endpoint ep) := (getEndpoint_mem h1).1
  have e1 : σ1 = σ := (getEndpoint_mem h1).2
  rw [e1] at h
  cases ep with
  | idleEP => exact Or.inl (Prod.mk.inj h).2
  | _ =>
    refine Or.inr ?_
    obtain ⟨⟨q, σ0⟩, hq, h⟩ := mem_bindA.1 h
    have eqq : q = _ := (Prod.mk.inj hq).1
    have eq0 : σ0 = σ := (Prod.mk.inj hq).2
    rw [eq0] at h
    obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 h
    have k1 : CKeepA σ σ2 := (mapMx_neA _ (fun t => removeAndRestartEp_ckA t p) q q (fun _ h => h) σ _ h2).2
      (by rw [eqq]; exact hne _ hk)
    have k2 : CKeepA σ2 σ' := rescheduleRequired_ckA σ2 _ h3
    exact ⟨PreO.trans k1 k2, rescheduleRequired_chooseA h3⟩

/-- A related endpoint queue holds no thread in the current thread's state (`SActA.f2`). -/
theorem epQNe_ofRecA {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {mem : U64 → U64} {σ : State Unit}
    (hR : EpStateRel T E R Bf mem σ) (sa : SActA σ) {e : U64} (he : e ∈ E) : EpQNeA (specPtr e) σ := by
  intro z hz hm
  obtain ⟨xs, hQ, hq, hb⟩ := (hR.at_ep he hz).queue
  rw [hq, List.mem_map] at hm
  obtain ⟨y, hy, ey⟩ := hm
  obtain ⟨x, hx, hc⟩ := sa.f2
  rw [← ey] at hx
  have hst := (hR.at_tcb (hQ.mem y hy) hx).st
  have h34 := (hb y hy).2
  rcases hc with h | h | h | h <;> rw [h] at hst <;> simp [Notif.tsCode] at hst <;> omega

theorem ntfnQNe_ofRecA {N T : Set U64} {mem : U64 → U64} {σ : State Unit}
    (hR : Notif.NtfnStateRel N T mem σ) (sa : SActA σ) {n : U64} (hn : n ∈ N) : NtfnQNeA (specPtr n) σ := by
  intro y q hk hq hm
  obtain ⟨x, o, hx, ho⟩ := (ntfnQueue_blockedA hR hn hk q hq).2 _ hm
  obtain ⟨x', hx', hc⟩ := sa.f2
  rw [hx] at hx'
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
  rw [ho] at hc
  rcases hc with h | h | h | h <;> cases h

end

end Fl4ProofsA64.P3.Sched
