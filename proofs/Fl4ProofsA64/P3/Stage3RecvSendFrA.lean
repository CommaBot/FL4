/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **the spec frame of `receive_ipc` from a waiting non-call sender without a
fault** (the twin of `sendIpc_recv_ufrA` and `sendIpc_recv_runningA`).

* **`recvSend_run_frA`**: every outcome of `specRecvSendA` without a reply object is `UFrA` of the receiver's buffer
  bytes, and the sender ends `Running` (non-call) or `Inactive` (call).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvSendValidA
import Fl4ProofsA64.P3.Stage3TimeoutSenderA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- The arm's tail leaves the sender `Running`. -/
theorem recvTail_runningA (d : ObjRef) :
    HT (fun _ => True) (do setThreadState (Z := Unit) d .running
                           possibleSwitchTo d) (fun _ σ => StIs d .running σ) := by
  refine HT.bind (Q := fun _ σ => StIs d .running σ) ?_ fun _ => ?_
  · unfold Fl4SpecA64.setThreadState
    refine HT.bind (Q := fun _ σ => StIs d .running σ) (fun σ _ r hr y hy => ?_) fun _ σ h r hr => ?_
    · obtain ⟨x, -, e⟩ := threadSet_memA _ d hr
      rw [e] at hy
      have : ({ x with tcbState := .running } : Tcb) = y := by simpa using hy
      rw [← this]
    · rw [setThreadStateAct_eq] at hr
      have e : r = ((), stsAct σ d) := hr
      rw [e]
      exact fun y hy => h y (by rwa [stsAct_kheap] at hy)
  intro σ h r hr y hy
  exact h y (((KPresInst.pres : PresR TcbCellsEq (possibleSwitchTo (Z := Unit) d)) σ r hr).2 _ _ |>.2 hy)

/-- The tail for a call sender without a reply object leaves the sender `Inactive`. -/
theorem recvTailI_inactiveA (d : ObjRef) :
    HT (fun _ => True) (setThreadState (Z := Unit) d .inactive) (fun _ σ => StIs d .inactive σ) := by
  unfold Fl4SpecA64.setThreadState
  refine HT.bind (Q := fun _ σ => StIs d .inactive σ) (fun σ _ r hr y hy => ?_) fun _ σ h r hr => ?_
  · obtain ⟨x, -, e⟩ := threadSet_memA _ d hr
    rw [e] at hy
    have : ({ x with tcbState := .inactive } : Tcb) = y := by simpa using hy
    rw [← this]
  · rw [setThreadStateAct_eq] at hr
    have e : r = ((), stsAct σ d) := hr
    rw [e]
    exact fun y hy => h y (by rwa [stsAct_kheap] at hy)

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 1000000 in
/-- **The frame of the `SendEP` arm of `receive_ipc`** (module docstring). -/
theorem recvSend_run_frA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (rep : Option ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hsct : (dd.senderIsCall = true ∨ xs.tcbFault ≠ none) →
      (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) → rep ≠ none →
      ¬ (xs.tcbFault.elim false isTimeoutFault = true) → xt.tcbSchedContext ≠ none)
    (hcase : XferCaseA xs dd.senderCanGrant) :
    ∀ x ∈ (specRecvSendA (specPtr t) e rep (specPtr sd :: q) σ).1,
      UFrA (BufBytesA (ipcBufOfA true xt)) σ x.2 ∧
        (dd.senderIsCall = false → xs.tcbFault = none → StIs (specPtr sd) .running x.2) ∧
        (dd.senderIsCall = true ∨ xs.tcbFault ≠ none → ((dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) ∧ rep ≠ none →
          ∀ r, rep = some r → StIs (specPtr sd) (.blockedOnReply r) x.2) ∧
          (¬ ((dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) ∧ rep ≠ none) →
            StIs (specPtr sd) .inactive x.2)) := by
  intro x hx
  unfold specRecvSendA at hx
  rw [nd_bind_one (assert_true (by simp) σ), nd_pure_bind'] at hx
  rw [show the (specPtr sd :: q).head? = specPtr sd from rfl] at hx
  revert x hx
  refine HT.atA (P := fun σ' => σ' = σ)
    (Q := fun s => UFrA (BufBytesA (ipcBufOfA true xt)) σ s ∧
      (dd.senderIsCall = false → xs.tcbFault = none → StIs (specPtr sd) .running s) ∧
      (dd.senderIsCall = true ∨ xs.tcbFault ≠ none → ((dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) ∧ rep ≠ none →
          ∀ r, rep = some r → StIs (specPtr sd) (.blockedOnReply r) s) ∧
          (¬ ((dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) ∧ rep ≠ none) →
            StIs (specPtr sd) .inactive s))) ?_ rfl
  refine HT.bind (Q := fun _ s1 => TcbKeepA σ s1 ∧ UFrA (BufBytesA (ipcBufOfA true xt)) σ s1 ∧
      SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1) (fun σ' h z hz => ?_) fun _ => ?_
  · subst σ'
    exact ⟨TKInst.pres σ z hz, UFrA.of_fr (SPresInst.pres σ z hz), tcbEpDequeue_sikA _ _ trivial σ z hz⟩
  refine HT.bind (Q := fun rs s1 => (TcbKeepA σ s1 ∧ UFrA (BufBytesA (ipcBufOfA true xt)) σ s1 ∧
      SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1) ∧
      rs = .blockedOnSend e' dd) (fun σ' h z hz => ?_) fun rs => ?_
  · have hz' : z = (xs.tcbState, σ') := by
      unfold getThreadState at hz
      exact threadGet_valA _ (h.1 _ _ hks) hz
    subst hz'
    exact ⟨h, hst⟩
  intro σ' ⟨h, ers⟩ z hz
  subst ers
  dsimp only at hz
  obtain ⟨w, hw, hz1⟩ := mem_bindA.1 hz
  clear hz
  have ew : w = (dd, σ') := hw
  subst ew
  obtain ⟨u, hu, hz2⟩ := mem_bindA.1 hz1
  clear hz1
  have hU : UFrA (BufBytesA (ipcBufOfA true xt)) σ' u.2 :=
    doIpcTransfer_any_ufrA hPl sf (hR.specSchedA h.2.1.1) hV htr (h.1 _ _ hks) (h.1 _ _ hkt) hal _ _ _ hcase
      σ' rfl u hu
  have hS : SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ' u.2 :=
    doIpcTransfer_any_sikA hPl sf (hR.specSchedA h.2.1.1) hV htr (h.1 _ _ hks)
      (h.1 _ _ hkt) hal _ _ _ hcase σ' rfl u hu
  have hNF : FaultIsA (specPtr sd) xs.tcbFault u.2 := FaultIsA.sik (fun x hx => by
    rw [h.1 _ _ hks] at hx
    have : xs = x := KernelObject.tcb.inj (Option.some.inj hx)
    rw [← this]) hS
  revert z hz2
  let K : State Unit → Prop := fun s1 => UFrA (BufBytesA (ipcBufOfA true xt)) σ s1 ∧
    SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1 ∧ FaultIsA (specPtr sd) xs.tcbFault s1
  refine HT.atA (P := K)
    (Q := fun s => UFrA (BufBytesA (ipcBufOfA true xt)) σ s ∧
      (dd.senderIsCall = false → xs.tcbFault = none → StIs (specPtr sd) .running s) ∧
      (dd.senderIsCall = true ∨ xs.tcbFault ≠ none → ((dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) ∧ rep ≠ none →
          ∀ r, rep = some r → StIs (specPtr sd) (.blockedOnReply r) s) ∧
          (¬ ((dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) ∧ rep ≠ none) →
            StIs (specPtr sd) .inactive s))) ?_ ⟨PreO.trans h.2.1 hU, h.2.2.trans hS, hNF⟩
  refine HT.bind (Q := fun _ s1 => K s1) (fun s1 h z hz => by
      have e : z.2 = s1 := ((threadGet_eqPres _ _) s1 z hz).symm
      rw [e]; exact h) fun scOpt => ?_
  refine HT.bind (Q := fun _ s1 => K s1) (fun s1 h z hz => ?_) fun _ => ?_
  · have b := refillCheckAssert_sikA (i := σ.idleThread) (M := fun _ => True) (N := fun _ => False) (don := false)
      scOpt s1 z hz
    have a : UFrA (BufBytesA (ipcBufOfA true xt)) s1 z.2 := PresR.ufrA
      (by unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck; spres) s1 z hz
    exact ⟨PreO.trans h.1 a, h.2.1.trans b, h.2.2.sik b⟩
  refine HT.bind (Q := fun fault s1 => (UFrA (BufBytesA (ipcBufOfA true xt)) σ s1 ∧
      SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1) ∧ fault = xs.tcbFault)
    (HT.threadGet _ (specPtr sd) fun s1 h x hx => ⟨⟨h.1, h.2.1⟩, h.2.2 x hx⟩) fun fault => ?_
  intro s1 ⟨⟨hU1, hK1⟩, ef⟩ z hz
  subst ef
  by_cases hrun : dd.senderIsCall = false ∧ xs.tcbFault = none
  · rw [if_neg (by simp [hrun.1, hrun.2])] at hz
    have a : UFrA (BufBytesA (ipcBufOfA true xt)) s1 z.2 := PresR.ufrA (by spres) s1 z hz
    exact ⟨PreO.trans hU1 a, fun _ _ => recvTail_runningA (specPtr sd) s1 trivial z hz,
      fun h => absurd h (by simp [hrun.1, hrun.2])⟩
  · have hcf : dd.senderIsCall = true ∨ xs.tcbFault ≠ none := by
      cases h : dd.senderIsCall
      · exact Or.inr fun c => hrun ⟨h, c⟩
      · exact Or.inl rfl
    rw [if_pos hcf] at hz
    by_cases hg : (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) ∧ rep ≠ none
    · rw [if_pos hg] at hz
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hg.2
      subst hr
      obtain ⟨yt, hyt, eyt⟩ := hK1.tcbScA hkt
      obtain ⟨ys, hys, -⟩ := SIKA.tcbF hK1 hks
      rw [nd_bind_one (getTcbObjRef_eq _ hys), nd_pure_bind',
        replyPush_anyDonTA hys hyt _ (fun hcd => by
          rw [eyt]; exact hsct hcf hg.1 hg.2 (of_decide_eq_true hcd).2)] at hz
      have a : UFrA (BufBytesA (ipcBufOfA true xt)) s1 z.2 := PresR.ufrA (by unfold replyPush; spres) s1 z hz
      exact ⟨PreO.trans hU1 a, fun h1 h2 => absurd ⟨h1, h2⟩ hrun, fun _ =>
        ⟨fun _ r' hr' => by cases hr'; exact replyPush_noDon_stIsA _ _ _ s1 trivial z hz,
          fun hn => absurd hg hn⟩⟩
    · rw [if_neg hg] at hz
      have a : UFrA (BufBytesA (ipcBufOfA true xt)) s1 z.2 := PresR.ufrA (by spres) s1 z hz
      exact ⟨PreO.trans hU1 a, fun h1 h2 => absurd ⟨h1, h2⟩ hrun, fun _ =>
        ⟨fun h => absurd h hg, fun _ => recvTailI_inactiveA (specPtr sd) s1 trivial z hz⟩⟩

end

end

end Fl4ProofsA64.P3.Sched
