/-
P4 (DESIGN.md §9), S3a, AArch64: **the block-only IPC paths** (l4v `send_ipc_integrity_autarch` /
`receive_ipc_blocked`'s integrity and `pas_refined` halves): `sendIpcBlocked`, `receiveIpcBlocked`,
`doNbrecvFailedTransfer`. The only objects written are the subject's own thread, the endpoint queue (`ep` rule) and, for a
receive with a Reply object, that Reply object.

Hypotheses are authority facts about the invoking thread (it is the subject's; the subject holds the endpoint right; the
edges of the new thread state are in the policy) and, for a receive with a Reply object, `ReplyLocalA`: the Reply object and
every holder of a cap to it carry the subject's label. `ReplyLocalA.of_cap` derives it from `PasRefined` (G2,
`replyCapLabel`) and one cap to the Reply object in a subject's slot. No [J]/[P]/[W] premises.
-/
import Fl4Proofs.P4.AcIpcSc
import Fl4Proofs.P4.AcUtBase

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- **S3a**: the Reply object `r` and every holder of a cap to it are the subject's. -/
def ReplyLocalA (aag : PASX L) (r : ObjRef) (σ : State Z) : Prop :=
  aag.objAbs r = aag.subject ∧
    ∀ ptr rr, capsOfState σ ptr = some (.replyCap r rr) → aag.objAbs ptr.1 = aag.subject

theorem ReplyLocalA.of_caps {r : ObjRef} {σ σ' : State Z} (h : ReplyLocalA aag r σ)
    (hc : capsOfState σ' = capsOfState σ) : ReplyLocalA aag r σ' := by
  unfold ReplyLocalA; rw [hc]; exact h

/-- **G2** discharges `ReplyLocalA` from one cap to `r` held in a subject's slot. -/
theorem ReplyLocalA.of_cap {r : ObjRef} {σ : State Z} (hp : PasRefined aag σ) {sl : CslotPtr} {rr : CapRights}
    (hc : capsOfState σ sl = some (.replyCap r rr)) (hown : aag.objAbs sl.1 = aag.subject) : ReplyLocalA aag r σ := by
  have h : aag.objAbs r = aag.subject := (hp.replyCapLabel sl r rr hc).symm.trans hown
  exact ⟨h, fun ptr rr' hc' => (hp.replyCapLabel ptr r rr' hc').trans h⟩

/-- An object write that keeps the object's capability slots keeps `capsOfState`. -/
theorem capsOfState_update_same {σ σ' : State Z} {p : ObjRef} {old new : KernelObject}
    (hold : σ.kheap p = some old) (hk : σ'.kheap = Function.update σ.kheap p (some new))
    (hc : capOf new = capOf old) : capsOfState σ' = capsOfState σ := by
  funext ptr
  unfold capsOfState
  by_cases hx : ptr.1 = p
  · rw [hk, hx, Function.update_self, hold]; exact congrFun hc ptr.2
  · rw [hk, Function.update_of_ne hx]

instance (p : ObjRef) : IsFC (getEndpoint p : SMonad Z Endpoint) := by
  unfold getEndpoint getSimpleKo
  refine ⟨FCOp.bind (inferInstance : IsFC _).fc fun ko => FCOp.bind (FCOp.assert _) fun _ => ?_⟩
  split
  · exact FCOp.pure _
  · exact FCOp.fail

instance (t : ObjRef) (qs : List ObjRef) : IsFC (tcbAppend t qs : SMonad Z (List ObjRef)) := by
  unfold tcbAppend; infer_instance

/-- `setEndpoint` under an endpoint right of the subject (`troa_ep`). -/
theorem IV.setEndpoint_auth (hm : aag.mayEditReadyQueues) (e : ObjRef) (new : Endpoint) {a : Auth}
    (ha : a ∈ ({.receive, .syncSend, .reset} : Set Auth)) (hauth : aag.hasAuthTo {aag.subject} a e) :
    IV aag (PasRefined aag) (setEndpoint e new : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  unfold setEndpoint setSimpleKo
  refine IV.bind (Q' := fun obj σ => PasRefined aag σ ∧ σ.kheap e = some obj)
    (IV.getsThe (readObject (Z := Z) e) fun σ obj hs h => ⟨hs, h⟩) fun obj => ?_
  refine IV.bind (Q' := fun _ σ => PasRefined aag σ ∧ σ.kheap e = some obj ∧ isSimpleType obj)
    (IV.assert' _ fun σ hs hc => ⟨hs.1, hs.2, hc⟩) fun _ => ?_
  refine IV.bind (Q' := fun _ σ => PasRefined aag σ ∧ ∃ x, σ.kheap e = some (.endpoint x))
    (IV.assert' _ fun σ hs hc => ⟨hs.1, ?_⟩) fun _ => ?_
  · obtain ⟨y, hy⟩ := partialInv_ne KernelObject.endpoint obj hc
    exact ⟨y, by rw [hs.2.1, ← hy]⟩
  refine IV.setObject_rule hm e _ (fun σ hs => ?_) fun σ hs => ?_
  · obtain ⟨x, hx⟩ := hs.2
    obtain ⟨s, hsm, hp⟩ := hauth
    exact ⟨_, hx, trivial, trivial, fun hw => rfl, Relation.ReflTransGen.single (.ep x new a s ha hsm hp)⟩
  · obtain ⟨x, hx⟩ := hs.2
    refine PasRefined.of_noEdgeHeap hs.1 (fun y hy => ?_) (fun y t hy ht => ?_) rfl rfl rfl
    · by_cases h : y = e
      · subst h
        left
        show NoEdgeObj (Function.update σ.kheap y (some (.endpoint new)) y)
        rw [Function.update_self]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _ _ h; simp [capOf] at h
        · intro _ h; cases h
        · intro _ h; cases h
        · intro _ _ h; cases h
        · intro _ h; cases h
        · intro _ h; cases h
        · intro _ _ h; cases h
        · intro _ h; cases h
        · intro _ h; cases h
        · intro _ h; simp [VsEdge, PoolEnt, VsTable, VsFrame] at h
      · exact absurd (Function.update_of_ne h _ _) hy
    · by_cases h : y = e
      · subst h
        have ht' : Function.update σ.kheap y (some (.endpoint new)) y = some (.tcb t) := ht
        rw [Function.update_self] at ht'
        cases ht'
      · exact absurd (Function.update_of_ne h _ _) hy

/-- `tcbEpAppend` under an endpoint right. -/
theorem tcbEpAppend_iv (hm : aag.mayEditReadyQueues) (t e : ObjRef) (isRecv : Bool) {a : Auth}
    (ha : a ∈ ({.receive, .syncSend, .reset} : Set Auth)) (hauth : aag.hasAuthTo {aag.subject} a e) :
    IV aag (PasRefined aag) (tcbEpAppend t e isRecv : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  unfold tcbEpAppend
  refine IV.bind (IV.ofFC hm (inferInstance : IsFC (getEndpoint (Z := Z) e)).fc) fun ep => ?_
  refine IV.bind (Q' := fun _ σ => PasRefined aag σ) (IV.pure _ fun _ h => h) fun q => ?_
  refine IV.bind (IV.ofFC hm (inferInstance : IsFC (tcbAppend (Z := Z) t q)).fc) fun q' => ?_
  exact IV.setEndpoint_auth hm e _ ha hauth

/-- A write of the subject's own thread's state (`setThreadState`), with the edges of the new state in the policy. -/
theorem setThreadState_own_iv (hm : aag.mayEditReadyQueues) (t : ObjRef) (st : ThreadState)
    (hown : aag.objAbs t = aag.subject)
    (hst : ∀ x ∈ tcbStToAuth st, (aag.objAbs t, x.2, aag.objAbs x.1) ∈ aag.policy)
    (K : (CslotPtr → Option Cap) → Prop)
    (hrr : ∀ c, K c → ∀ ep r pl, st = .blockedOnReceive ep (some r) pl → aag.objAbs t = aag.objAbs r) :
    IV aag (fun σ => PasRefined aag σ ∧ K (capsOfState σ)) (setThreadState t st : SMonad Z Unit)
      (fun _ σ => PasRefined aag σ ∧ K (capsOfState σ)) := by
  unfold setThreadState
  refine IV.bind (Q' := fun _ σ => PasRefined aag σ ∧ K (capsOfState σ)) ?_ fun _ => ?_
  · refine IV.threadSet_obj hm _ t (fun σ tcb _ _ => ⟨?_, fun hw => rfl⟩) fun σ tcb hs hk => ⟨?_, ?_⟩
    · exact Relation.ReflTransGen.single (.lrefl _ _ hown)
    · exact PasRefined.of_tcbLink (p := t) (t := tcb) (t' := { tcb with tcbState := st }) hs.1 hk rfl rfl rfl rfl rfl
        rfl rfl (fun sc h => Or.inl h) (fun x hx => Or.inr (hst x hx))
        (fun ep r pl h => Or.inr (hrr _ hs.2 ep r pl h))
    · rw [capsOfState_update_same (new := .tcb { tcb with tcbState := st }) hk rfl (by rfl)]
      exact hs.2
  · intro σ hs x hx
    have hf := (inferInstance : IsFC (setThreadStateAct (Z := Z) t)).fc σ x hx
    exact ⟨Integrity.of_frameC hf hm, PasRefined.of_frameC hs.1 hf, by rw [capsOfState_frameC hf]; exact hs.2⟩

/-- **`sendIpcBlocked`**: no receiver waits; the sender blocks on the endpoint. -/
theorem sendIpcBlocked_iv (hm : aag.mayEditReadyQueues) (t e : ObjRef) (badge : Badge) (cg cgr call : Bool)
    (hown : aag.objAbs t = aag.subject) (hsend : aag.hasAuthTo {aag.subject} .syncSend e)
    (hst : ∀ x ∈ tcbStToAuth (.blockedOnSend e
        { senderBadge := badge, senderCanGrant := cg, senderCanGrantReply := cgr, senderIsCall := call }),
      (aag.objAbs t, x.2, aag.objAbs x.1) ∈ aag.policy) :
    IV aag (PasRefined aag) (sendIpcBlocked t e badge cg cgr call : SMonad Z Unit)
      (fun _ s => PasRefined aag s) := by
  unfold sendIpcBlocked
  refine IV.bind (Q' := fun _ σ => PasRefined aag σ) ?_ fun _ => ?_
  · exact (setThreadState_own_iv hm t _ hown hst (fun _ => True) (fun _ _ _ _ _ h => by cases h)).conseq
      (fun _ h => ⟨h, trivial⟩)
      fun _ _ h => h.1
  · exact tcbEpAppend_iv hm t e false (a := .syncSend) (by simp) hsend

/-- The subject's own Reply object is linked to its own thread. -/
theorem setReplyTcb_own_iv (hm : aag.mayEditReadyQueues) (r t : ObjRef) (hown : aag.objAbs t = aag.subject) :
    IV aag (fun σ => PasRefined aag σ ∧ ReplyLocalA aag r σ)
      (setReplyObjRef replyTcbUpdate r (some t) : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  unfold setReplyObjRef updateSkObjRef setSimpleKo getSimpleKo
  refine IV.bind (Q' := fun _ σ => PasRefined aag σ ∧ ReplyLocalA aag r σ) ?_ fun rep => ?_
  · refine IV.bind (Q' := fun _ σ => PasRefined aag σ ∧ ReplyLocalA aag r σ)
      (IV.getsThe (readObject (Z := Z) r) fun σ obj hs _ => hs) fun obj => ?_
    refine IV.bind (Q' := fun _ σ => PasRefined aag σ ∧ ReplyLocalA aag r σ)
      (IV.assert' _ fun σ hs _ => hs) fun _ => ?_
    split
    · exact IV.pure _ fun _ h => h
    · exact IV.fail
  refine IV.bind (Q' := fun obj σ => (PasRefined aag σ ∧ ReplyLocalA aag r σ) ∧ σ.kheap r = some obj)
    (IV.getsThe (readObject (Z := Z) r) fun σ obj hs h => ⟨hs, h⟩) fun obj => ?_
  refine IV.bind (Q' := fun _ σ => (PasRefined aag σ ∧ ReplyLocalA aag r σ) ∧ σ.kheap r = some obj)
    (IV.assert' _ fun σ hs _ => hs) fun _ => ?_
  refine IV.bind (Q' := fun _ σ => (PasRefined aag σ ∧ ReplyLocalA aag r σ) ∧ ∃ x, σ.kheap r = some (.reply x))
    (IV.assert' _ fun σ hs hc => ⟨hs.1, ?_⟩) fun _ => ?_
  · obtain ⟨y, hy⟩ := partialInv_ne KernelObject.reply obj hc
    exact ⟨y, by rw [hs.2, ← hy]⟩
  refine IV.setObject_rule hm r _ (fun σ hs => ?_) fun σ hs => ?_
  · obtain ⟨x, hx⟩ := hs.2
    exact ⟨_, hx, trivial, trivial, fun hw => rfl, Relation.ReflTransGen.single (.lrefl _ _ hs.1.2.1)⟩
  · obtain ⟨x, hx⟩ := hs.2
    refine PasRefined.of_replyUpdate (p := r) (ro := x) hs.1.1 hx rfl rfl rfl rfl (fun t' ht' => Or.inr ⟨?_, ?_⟩)
    · have e : t' = t := (Option.some.inj ht').symm
      rw [e, hown, hs.1.2.1]
      exact hs.1.1.wf.2.1 _
    intro ptr rr a hc _
    have e : t' = t := (Option.some.inj ht').symm
    rw [e, hown, hs.1.2.2 ptr rr hc]
    exact hs.1.1.wf.2.1 _

/-- **`doNbrecvFailedTransfer`**: the subject's own badge register is cleared. -/
theorem doNbrecvFailedTransfer_iv (hm : aag.mayEditReadyQueues) (t : ObjRef)
    (hown : aag.objAbs t = aag.subject) :
    IV aag (PasRefined aag) (doNbrecvFailedTransfer t : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  unfold doNbrecvFailedTransfer
  refine IV.bind (Q' := fun _ σ => PasRefined aag σ) ?_ fun _ => IV.pure _ fun _ h => h
  refine IV.asUser_ctx hm t _ (fun σ tcb a uc' hp hk _ => ⟨?_, fun hw => ?_, ?_⟩)
  · exact Relation.ReflTransGen.single (.lrefl _ _ hown)
  · rename_i h
    simp only [setRegister, NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    rfl
  · exact PasRefined.of_tcbLink (p := t) (t := tcb) (t' := { tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch })
      hp hk rfl rfl rfl rfl rfl rfl rfl (fun sc h => Or.inl h) (fun x hx => Or.inl hx)
      (fun _ _ _ _ => Or.inl rfl)

/-- **`receiveIpcBlocked`**: no sender waits; the receiver blocks (or, non-blocking, fails). -/
theorem receiveIpcBlocked_iv (hm : aag.mayEditReadyQueues) (blocking : Bool) (t e : ObjRef) (reply : Option ObjRef)
    (hown : aag.objAbs t = aag.subject) (hrecv : aag.hasAuthTo {aag.subject} .receive e) :
    IV aag (fun σ => PasRefined aag σ ∧ ∀ r, reply = some r → ReplyLocalA aag r σ)
      (receiveIpcBlocked blocking t e reply : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  unfold receiveIpcBlocked
  refine IV.ite _ (fun _ => ?_) fun _ => (doNbrecvFailedTransfer_iv hm t hown).conseq (fun _ h => h.1) fun _ _ h => h
  have hst : ∀ x ∈ tcbStToAuth (.blockedOnReceive e reply { receiverCanGrant := false }),
      (aag.objAbs t, x.2, aag.objAbs x.1) ∈ aag.policy := by
    intro x hx
    simp [tcbStToAuth] at hx
    subst hx
    obtain ⟨s, hs, hp⟩ := hrecv
    have e0 : s = aag.subject := hs
    rw [hown, ← e0]
    exact hp
  refine IV.bind (Q' := fun _ σ => PasRefined aag σ ∧ ∀ r, reply = some r → ReplyLocalA aag r σ) ?_ fun _ => ?_
  · refine (setThreadState_own_iv hm t _ hown hst
      (fun c => ∀ r, reply = some r → aag.objAbs r = aag.subject ∧
        ∀ ptr rr, c ptr = some (.replyCap r rr) → aag.objAbs ptr.1 = aag.subject)
      (fun _ hK ep r pl h => by
        cases h
        rw [hown, (hK r rfl).1])).conseq
      (fun _ h => h) fun _ _ h => h
  refine IV.bind (Q' := fun _ σ => PasRefined aag σ) ?_ fun _ =>
    tcbEpAppend_iv hm t e true (a := .receive) (by simp) hrecv
  cases reply with
  | none => exact IV.pure () fun _ h => h.1
  | some r =>
    exact (setReplyTcb_own_iv hm r t hown).conseq (fun _ h => ⟨h.1, h.2 r rfl⟩) fun _ _ h => h

end

end Fl4Proofs.P4
