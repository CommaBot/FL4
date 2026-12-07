/-
P4 (DESIGN.md §9), S3a-T, AArch64: **the timeout fault of a thread that is not the subject, β1** (handler endpoint idle or
holding a send queue): `fl4HandleTimeout c ex` where the thread `c` is deferred (`SendK … c …`). `c` records the fault and
blocks sending on its handler endpoint (`tcbTimeoutBlock` closes it, one composite step from its entry TCB), and the
endpoint's queue is appended to on `c`'s behalf (`epVia`: the subject may reply to `c`'s label, and that label has `reset`
over the endpoint, which every endpoint cap in `c`'s timeout slot confers).

No [J]/[P]/[W] premises. A handler endpoint with a waiting receiver (β2) is not covered here.
-/
import Fl4ProofsA64.P4.AcIpcSendTop
import Fl4ProofsA64.P4.AcVfhSpecA
import Fl4ProofsA64.P4.AcCsMon

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ0 σ σ' : State Z} {p : ObjRef} {B : Set ObjRef}

/-- Rewriting an endpoint leaves the policy refinement alone (an endpoint object has no edges of its own). -/
theorem PasRefined.of_epWrite (hp : PasRefined aag σ) {e : ObjRef} {new x : Endpoint}
    (hx : σ.kheap e = some (.endpoint x)) : PasRefined aag (updHeap σ e (.endpoint new)) := by
  refine PasRefined.of_noEdgeHeap hp (fun y hy => ?_) (fun y t hy ht => ?_) rfl rfl rfl
  · by_cases h : y = e
    · subst h
      left
      have e1 : (updHeap σ y (.endpoint new)).kheap y = some (.endpoint new) := updHeap_eq _ _
      rw [e1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ h; simp [capOf] at h
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ _ h; cases h
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ _ h; cases h
      · intro _ h; cases h
      · intro _ h; cases h
    · exact absurd (updHeap_ne h) hy
  · by_cases h : y = e
    · subst h
      have e1 : (updHeap σ y (.endpoint new)).kheap y = some (.endpoint new) := updHeap_eq _ _
      rw [e1] at ht
      cases ht
    · exact absurd (updHeap_ne h) hy

/-- **`tcbEpAppend` to a send queue on behalf of a thread** `tl` the subject may reply to, whose label has `reset` over
the endpoint (`epVia`). -/
theorem SendK.epAppendVia (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {t ep : ObjRef} {tl : L}
    (hrep : aag.hasAuthToLabel {aag.subject} .reply tl) (hres : (tl, .reset, aag.objAbs ep) ∈ aag.policy)
    (hep : ep ≠ p) {isRecv : Bool}
    {x : Unit × State Z} (h : x ∈ ((tcbEpAppend t ep isRecv : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ ∀ q ko, (∀ e, ko ≠ .endpoint e) → (∀ s n, ko ≠ .schedContext s n) →
      σ.kheap q = some ko → x.2.kheap q = some ko := by
  unfold tcbEpAppend at h
  obtain ⟨⟨e0, s1⟩, h1, h2⟩ := bind_mem h
  have f1 := (inferInstance : IsFC (getEndpoint (Z := Z) ep)).fc _ _ h1
  have k1 := k.fc hm f1
  obtain ⟨⟨q0, s2⟩, h3, h4⟩ := bind_mem h2
  have e3 : s2 = s1 := (Prod.mk.inj (pure_mem h3)).2
  rw [e3] at h4
  obtain ⟨⟨q1, s3⟩, h5, h6⟩ := bind_mem h4
  have f3 := (inferInstance : IsFC (tcbAppend (Z := Z) t q0)).fc _ _ h5
  have k3 := k1.fc hm f3
  change x ∈ ((setSimpleKo KernelObject.endpoint ep (updateEpQueue e0 q1 isRecv) : SMonad Z Unit) s3).1 at h6
  obtain ⟨old, hold, ex⟩ := setSimpleKo_val KernelObject.endpoint h6
  have ex2 : x.2 = updHeap s3 ep (.endpoint (updateEpQueue e0 q1 isRecv)) := by rw [ex]
  have hne : ep ≠ p := hep
  refine ⟨?_, fun q ko hn hs hq => ?_⟩
  · rw [ex2]
    exact k3.write hm hold trivial trivial (fun _ => rfl) rfl (PasRefined.of_epWrite k3.pas hold)
      (fun e => absurd e hne) (fun _ => IntegrityAtomic.epVia old _ tl hrep hres)
  · have hq1 : s3.kheap q = some ko := f3.keep_obj (f1.keep_obj hq hs) hs
    have hq2 : q ≠ ep := by
      intro e
      rw [e, hold] at hq1
      cases hq1
      exact hn _ rfl
    rw [ex2, updHeap_ne hq2]
    exact hq1

/-- **`setThreadState` of the deferred thread** to a state whose edges the policy has for its label. -/
theorem SendK.setStateSelf (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {st : ThreadState} {t : Tcb}
    (ht : σ.kheap p = some (.tcb t))
    (hst : ∀ x ∈ tcbStToAuth st, (aag.objAbs p, x.2, aag.objAbs x.1) ∈ aag.policy)
    (hrr : ∀ ep r pl, st = .blockedOnReceive ep (some r) pl → aag.objAbs p = aag.objAbs r)
    {x : Unit × State Z} (h : x ∈ ((setThreadState p st : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ x.2.kheap p = some (.tcb { t with tcbState := st }) := by
  unfold setThreadState at h
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨t', hk, e⟩ := threadSet_memT h1
  rw [ht] at hk
  cases hk
  have es : s1 = updHeap σ p (.tcb { t with tcbState := st }) := (Prod.mk.inj e).2
  subst es
  have f := (inferInstance : IsFC (setThreadStateAct (Z := Z) p)).fc _ x h2
  refine ⟨SendK.fc hm ?_ f, f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)⟩
  refine k.write hm ht trivial trivial (fun _ => rfl) rfl ?_ (fun _ => ⟨_, rfl⟩) (fun hq => absurd rfl hq)
  exact PasRefined.of_tcbLink (p := p) (t := t) (t' := { t with tcbState := st }) k.pas ht rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (fun sc h => Or.inl h) (fun y hy => Or.inr (hst y hy)) (fun ep r pl e => Or.inr (hrr ep r pl e))

/-- **Recording a fault in the deferred thread.** -/
theorem SendK.setFaultSelf (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {ex : Fault} {t : Tcb}
    (ht : σ.kheap p = some (.tcb t))
    {x : Unit × State Z} (h : x ∈ ((threadSet (fun tcb => { tcb with tcbFault := some ex }) p : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ x.2.kheap p = some (.tcb { t with tcbFault := some ex }) ∧
      ∀ q, q ≠ p → x.2.kheap q = σ.kheap q := by
  obtain ⟨t', hk, e⟩ := threadSet_memT h
  rw [ht] at hk
  cases hk
  have es : x.2 = updHeap σ p (.tcb { t with tcbFault := some ex }) := (Prod.mk.inj e).2
  rw [es]
  refine ⟨?_, updHeap_eq _ _, fun q hq => updHeap_ne hq⟩
  refine k.write hm ht trivial trivial (fun _ => rfl) rfl ?_ (fun _ => ⟨_, rfl⟩) (fun hq => absurd rfl hq)
  exact PasRefined.of_tcbLink (p := p) (t := t) (t' := { t with tcbFault := some ex }) k.pas ht rfl rfl rfl rfl
    rfl rfl rfl rfl rfl (fun sc h => Or.inl h) (fun y hy => Or.inl hy) (fun _ _ _ _ => Or.inl rfl)

/-- **`fl4HandleTimeout` of the deferred thread, β1**: its timeout handler endpoint has no waiting receiver. -/
theorem fl4HandleTimeout_blocked (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {ex : Fault} {t : Tcb}
    (ht : σ.kheap p = some (.tcb t)) {ref : ObjRef} {badge : Badge} {rights : CapRights}
    (hcap : t.tcbTimeoutHandler = .endpointCap ref badge rights) (hw : Rights.allowWrite ∈ rights)
    (edge : ∀ a, a ∈ capRightsToAuth rights true → (aag.objAbs p, a, aag.objAbs ref) ∈ aag.policy)
    (hrep : aag.hasAuthToLabel {aag.subject} .reply (aag.objAbs p))
    (hnw : ∀ dest q, σ.kheap ref ≠ some (.endpoint (.recvEP (dest :: q))))
    {x : Unit × State Z} (h : x ∈ ((fl4HandleTimeout p ex : SMonad Z Unit) σ).1) :
    ∃ pl, FaultPl aag (aag.objAbs p) ref pl ∧ SendK aag σ0 p B x.2 ∧
      x.2.kheap p = some (.tcb { t with tcbFault := some ex, tcbState := .blockedOnSend ref pl }) := by
  have hcs : capsOfState σ (getTcbTimeoutHandlerPtr p) = some (.endpointCap ref badge rights) := by
    rw [capsOfState_timeout ht, hcap]
  have hres : (aag.objAbs p, .reset, aag.objAbs ref) ∈ aag.policy := edge _ (Or.inl rfl)
  unfold fl4HandleTimeout at h
  obtain ⟨⟨valid, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : s1 = σ := by
    unfold isValidTimeoutHandler at h1
    obtain ⟨⟨sl, s0⟩, g1, g2⟩ := bind_mem h1
    have e1 : (sl, s0) = (getTcbTimeoutHandlerPtr p, σ) := pure_mem g1
    rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at g2
    obtain ⟨⟨cp, s00⟩, g3, g4⟩ := bind_mem g2
    have e4 : (valid, s1) = (isEpCap cp, s00) := pure_mem g4
    rw [(Prod.mk.inj e4).2]
    exact (getCap_memC g3).2
  rw [e1] at h2
  obtain ⟨⟨u, s2⟩, a1, a2⟩ := bind_mem h2
  have es2 : s2 = σ := (Prod.mk.inj (assert_memS a1).2).2
  rw [es2] at a2
  obtain ⟨⟨slot, s3⟩, a3, a4⟩ := bind_mem a2
  have e3 : (slot, s3) = (getTcbTimeoutHandlerPtr p, σ) := pure_mem a3
  rw [(Prod.mk.inj e3).1, (Prod.mk.inj e3).2] at a4
  obtain ⟨⟨cp, s4⟩, a5, a6⟩ := bind_mem a4
  have g5 := getCap_memC a5
  have es4 : s4 = σ := g5.2
  have ecp : cp = .endpointCap ref badge rights := Option.some.inj (g5.1.symm.trans hcs)
  rw [es4] at a6
  obtain ⟨⟨hb, s5⟩, a7, a8⟩ := bind_mem a6
  rw [ecp] at a7
  unfold fl4SendFaultIpc at a7
  dsimp only at a7
  obtain ⟨⟨u1, s6⟩, b1, b2⟩ := bind_mem a7
  obtain ⟨k6, h6c, h6o⟩ := k.setFaultSelf hm ht b1
  obtain ⟨⟨u2, s7⟩, c1, c2⟩ := bind_mem b2
  have e7 : (hb, s5) = (true, s7) := pure_mem c2
  have e8 : x.2 = s7 := by
    rw [(Prod.mk.inj (pure_mem a8)).2]
    exact (Prod.mk.inj e7).2
  -- the send on the handler endpoint
  have hsend : (aag.objAbs p, .syncSend, aag.objAbs ref) ∈ aag.policy :=
    edge _ (Or.inr (Or.inr (Or.inl ⟨rfl, hw, rfl⟩)))
  have hcallG : Rights.allowGrant ∈ rights → (aag.objAbs p, .call, aag.objAbs ref) ∈ aag.policy := fun g =>
    edge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))
  have hcallR : Rights.allowGrantReply ∈ rights → (aag.objAbs p, .call, aag.objAbs ref) ∈ aag.policy := fun g =>
    edge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, g, hw⟩)))))))
  unfold fl4SendIpc at c1
  obtain ⟨⟨e0, s0⟩, d1, d2⟩ := bind_mem c1
  obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint d1
  simp only at hk es
  rw [es] at d2
  have h6c' : s6.kheap p = some (.tcb { t with tcbFault := some ex }) := h6c
  have hk' : s6.kheap ref = some (.endpoint e0) := hk
  have hne : ref ≠ p := by
    intro e'
    rw [e', h6c'] at hk'
    cases hk'
  have hk6 : s6.kheap ref = σ.kheap ref := h6o ref hne
  have blocked : ∀ (hb : (u2, s7) ∈ ((sendIpcBlocked p ref (capEpBadge (.endpointCap ref badge rights))
        (decide (Rights.allowGrant ∈ rights)) (decide (Rights.allowGrantReply ∈ rights)) false : SMonad Z Unit) s6).1),
      ∃ pl, FaultPl aag (aag.objAbs p) ref pl ∧ SendK aag σ0 p B s7 ∧
        s7.kheap p = some (.tcb { t with tcbFault := some ex, tcbState := .blockedOnSend ref pl }) := by
    intro hb
    unfold sendIpcBlocked at hb
    obtain ⟨⟨u3, s8⟩, i1, i2⟩ := bind_mem hb
    obtain ⟨k8, h8c⟩ := k6.setStateSelf hm h6c (st := .blockedOnSend ref
        { senderBadge := capEpBadge (.endpointCap ref badge rights),
          senderCanGrant := decide (Rights.allowGrant ∈ rights),
          senderCanGrantReply := decide (Rights.allowGrantReply ∈ rights), senderIsCall := false })
      (fun y hy => by
        rcases hy with e | ⟨g, e | e⟩ | ⟨g, e⟩ <;> rw [e]
        · exact hsend
        · exact edge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true g))))))
        · exact hcallG (of_decide_eq_true g)
        · exact hcallR (of_decide_eq_true g))
      (fun _ _ _ e => by cases e) i1
    obtain ⟨k9, keep9⟩ := k8.epAppendVia hm hrep hres hne i2
    refine ⟨{ senderBadge := capEpBadge (.endpointCap ref badge rights),
        senderCanGrant := decide (Rights.allowGrant ∈ rights),
        senderCanGrantReply := decide (Rights.allowGrantReply ∈ rights), senderIsCall := false },
      ⟨rfl, fun g => edge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true g)))))),
      fun g => g.elim (fun g => hcallG (of_decide_eq_true g)) fun g => hcallR (of_decide_eq_true g)⟩, k9, ?_⟩
    exact keep9 p _ (fun _ e => by cases e) (fun _ _ e => by cases e) h8c
  rw [e8]
  cases e0 with
  | idleEP => exact blocked d2
  | sendEP q => exact blocked d2
  | recvEP q =>
    cases q with
    | nil => exact absurd d2 (by simp [NonDet.fail])
    | cons dest q =>
      exact absurd (hk6.symm.trans hk') (hnw dest q)

end

end Fl4ProofsA64.P4
