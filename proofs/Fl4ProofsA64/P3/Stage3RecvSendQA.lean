/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **the queue invariants' spec side across `receive_ipc` from a waiting
non-call sender without a fault** (the twin of `sendIpc_recv_stepA` / `sendIpc_recv_qsA`).

* **`recvSend_run_stepA`**: every outcome is `QStepA none none` (no reply gains a caller, no SC gains replies), for a
  non-call sender or a call sender without a reply object (it becomes `Inactive`).
* **`recvSend_run_qsA`**: every outcome is `QSendA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SendQA
import Fl4ProofsA64.P3.Stage3RecvSendSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **Every outcome of the `SendEP` arm for a non-call sender without a fault is `QStepA rep none`.** -/
theorem recvSend_run_stepA {i : ObjRef} {M N : ObjRef → Prop} {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.sendEP (specPtr sd :: q))))
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (rep : Option ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hsct : (dd.senderIsCall = true ∨ xs.tcbFault ≠ none) →
      (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) → rep ≠ none →
      ¬ (xs.tcbFault.elim false isTimeoutFault = true) → xt.tcbSchedContext ≠ none)
    (hcase : XferCaseA xs dd.senderCanGrant)
    (hMt : M (specPtr t)) (hMs : M (specPtr sd)) (hNs : dd.senderIsCall = false → xs.tcbFault = none → N (specPtr sd)) :
    ∀ x ∈ (specRecvSendA (specPtr t) e rep (specPtr sd :: q) σ).1, QStepA rep none σ x.2 := by
  suffices H : PresRC (QStepA rep none) (· = σ) (specRecvSendA (specPtr t) e rep (specPtr sd :: q))
    from fun x hx => H σ rfl x hx
  refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s)
    (fun s h => h ▸ ⟨fun _ _ h => h, PreO.refl s, SIKA.refl s⟩) ?_
  unfold specRecvSendA
  refine PresRC.bind_inv (fun s hs x hx => ?_) (fun _ => ?_)
  · have e0 : s = x.2 := (PresR.assert _ : PresR (@Eq (State Unit)) (NonDet.assert _)) s x hx
    rw [← e0]
    exact ⟨PreO.refl s, hs⟩
  refine PresRC.bind_pureA (specPtr sd) ?_
  refine PresRC.bind_inv (fun s hs x hx => ?_) (fun _ => ?_)
  · have h1 := tcbEpDequeue_sikA (i := i) (M := M) (N := N) (don := false) _ e hMs s x hx
    have h2 : SchedFrameA s x.2 := SPresInst.pres s x hx
    exact ⟨(tcbEpDequeue_qA _ e s x hx).toStep, PreO.trans hs.1 (TKInst.pres s x hx), PreO.trans hs.2.1 h2,
      hs.2.2.trans h1⟩
  refine PresRC.bind_valA (P := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s)
    (Q := fun rs => rs = xs.tcbState) (fun s hs x hx => ?_) (fun senderState hrs => ?_)
  · have hz : x = (xs.tcbState, s) := by
      unfold getThreadState at hx
      exact threadGet_valA _ (hs.1 _ _ hks) hx
    subst hz; exact ⟨PreO.refl s, hs, rfl⟩
  rw [hrs, hst]
  dsimp only
  refine PresRC.bind_pureA dd ?_
  refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s) (fun _ h => h) ?_
  intro s hs x hx
  obtain ⟨y, hy, hx⟩ := hx
  have hT : SIKA i M N false s y.2 :=
    doIpcTransfer_any_sikA hPl sf (hR.specSchedA hs.2.1.1) hV htr (hs.1 _ _ hks) (hs.1 _ _ hkt) hal _ _ _ hcase
      s rfl y hy
  have hQ : QKeepA s y.2 :=
    doIpcTransfer_any_qA hPl sf (hR.specSchedA hs.2.1.1) hV htr (hs.1 _ _ hks) (hs.1 _ _ hkt) hal _ _ _ hcase
      s rfl y hy
  refine PreO.trans hQ.toStep ?_
  refine (?_ : PresRC (QStepA rep none) (SIKA i M N false σ) _) y.2 (hs.2.2.trans hT) x hx
  have step : ∀ {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β}, PresR (SIKA i M N false) m →
      PresR QKeepA m → (∀ a, PresRC (QStepA rep none) (SIKA i M N false σ) (f a)) →
      PresRC (QStepA rep none) (SIKA i M N false σ) (NonDet.bind m f) :=
    fun h1 h2 hf => PresRC.bind_inv (fun s hs x hx => ⟨(h2 s x hx).toStep, hs.trans (h1 s x hx)⟩) hf
  refine step (eqPres_sikA (threadGet_eqPres _ _)) (fun s x hx => ?_) (fun scOpt => ?_)
  · rw [← threadGet_eqPres _ _ s x hx]; exact QKeepA.refl s
  refine step (refillCheckAssert_sikA _) (by unfold ifSporadicCurScAssertRefillUnblockCheck; qpres) (fun _ => ?_)
  refine PresRC.bind_valA (Q := fun fault => fault = xs.tcbFault) (fun s hs x hx => ?_) (fun fault hfault => ?_)
  · obtain ⟨y, hy, g⟩ := SIKA.tcbF hs hks
    have hz := threadGet_valA Tcb.tcbFault hy hx
    subst hz
    exact ⟨PreO.refl s, hs, g.fault⟩
  by_cases hrun : dd.senderIsCall = false ∧ xs.tcbFault = none
  · rw [if_neg (by simp [hfault, hrun.1, hrun.2])]
    exact PresRC.of_pres (qk_stepA (by qpres))
  · have hcf : dd.senderIsCall = true ∨ fault ≠ none := by
      cases h : dd.senderIsCall
      · exact Or.inr fun c => hrun ⟨h, hfault.symm.trans c⟩
      · exact Or.inl rfl
    rw [if_pos hcf]
    by_cases hg : (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) ∧ rep ≠ none
    · rw [if_pos hg]
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hg.2
      subst hr
      intro s hs x hx
      obtain ⟨yt, hyt, eyt⟩ := SIKA.tcbScA hs hkt
      obtain ⟨ys, hys, -⟩ := SIKA.tcbF hs hks
      rw [nd_bind_one (getTcbObjRef_eq _ hys), nd_pure_bind',
        replyPush_anyDonTA hys hyt _ (fun hcd => by
          rw [eyt]; exact hsct (by rw [← hfault]; exact hcf) hg.1 hg.2 (by rw [← hfault]; exact (of_decide_eq_true hcd).2))] at hx
      have := replyPush_stepA (i := i) (M := M) (N := N) (σ := σ) (t := specPtr sd) (d := specPtr t) (r := r) hks
        false s hs x hx
      simpa using this
    · rw [if_neg hg]
      exact PresRC.of_pres (qk_stepA (by qpres))

/-- **Every outcome of the `SendEP` arm for a non-call sender without a fault is `QSendA`.** -/
theorem recvSend_run_qsA {i : ObjRef} {M N : ObjRef → Prop} {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.sendEP (specPtr sd :: q))))
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (rep : Option ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hrep : rep = none)
    (hcase : XferCaseA xs dd.senderCanGrant)
    (hMt : M (specPtr t)) (hMs : M (specPtr sd)) (hNs : dd.senderIsCall = false → xs.tcbFault = none → N (specPtr sd)) :
    ∀ x ∈ (specRecvSendA (specPtr t) e rep (specPtr sd :: q) σ).1, QSendA σ x.2 := by
  subst hrep
  intro x hx
  have K : SIKA i M N false σ x.2 :=
    recvSend_run_sikA (i := i) (M := M) (N := N) hPl sf hR hV htr hk hkt hks hal none hst
      (fun _ _ h _ => absurd rfl h) hcase hMt hMs hNs x hx
  have Q : QStepA none none σ x.2 :=
    recvSend_run_stepA (i := i) (M := M) (N := N) hPl sf hR hV htr hk hkt hks hal none hst
      (fun _ _ h _ => absurd rfl h) hcase hMt hMs hNs x hx
  refine ⟨Q.prio, Q.ep, Q.ntfn, fun A p y' k hp hr => ?_, fun p y hp => ?_, ⟨by rw [K.frame], by rw [K.frame], by rw [K.frame], by rw [K.frame]⟩⟩
  · obtain ⟨y, k0, hy, a⟩ := Q.sc p y' k hp
    obtain ⟨y1, hy1, s⟩ := SIKA.scF K hy
    have rm : y'.scRefillMax = y.scRefillMax := by
      rw [hp] at hy1
      cases hy1
      exact s.rm
    have act : scActive y = true := (a hr).elim (A p y k0 hy) fun h => by cases h
    unfold scActive at act ⊢
    rw [rm]; exact act
  · obtain ⟨z, hz, a⟩ := Q.rt p y hp
    exact ⟨z, hz, fun n => a (fun h => by cases h) n⟩

/-- **Every outcome of the `SendEP` arm is `QBlkRA`** (and `QStepA rep none`): a call sender pushed onto an unlinked
reply object included (the reply gains a caller; `QSendA.rt` would forbid it). -/
theorem recvSend_run_qbRA {i : ObjRef} {M N : ObjRef → Prop} {E' N' : Set ObjRef} {th : TypedHeapA} {kb : U64}
    (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.sendEP (specPtr sd :: q))))
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (rep : Option ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hsct : (dd.senderIsCall = true ∨ xs.tcbFault ≠ none) →
      (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) → rep ≠ none →
      ¬ (xs.tcbFault.elim false isTimeoutFault = true) → xt.tcbSchedContext ≠ none)
    (hcase : XferCaseA xs dd.senderCanGrant)
    (hMt : M (specPtr t)) (hMs : M (specPtr sd)) (hNs : dd.senderIsCall = false → xs.tcbFault = none → N (specPtr sd))
    (hS : IpcSortedA E' N' σ) :
    ∀ x ∈ (specRecvSendA (specPtr t) e rep (specPtr sd :: q) σ).1,
      QBlkRA E' N' σ x.2 ∧ QStepA rep none σ x.2 := by
  intro x hx
  have K : SIKA i M N false σ x.2 :=
    recvSend_run_sikA (i := i) (M := M) (N := N) hPl sf hR hV htr hk hkt hks hal rep hst hsct hcase hMt hMs hNs x hx
  have Q : QStepA rep none σ x.2 :=
    recvSend_run_stepA (i := i) (M := M) (N := N) hPl sf hR hV htr hk hkt hks hal rep hst hsct hcase hMt hMs hNs x hx
  refine ⟨⟨hS.of_sub Q.prio Q.ep Q.ntfn, fun A p y' k hp hr => ?_, K.domk⟩, Q⟩
  obtain ⟨y, k0, hy, a⟩ := Q.sc p y' k hp
  obtain ⟨y1, hy1, s⟩ := SIKA.scF K hy
  have rm : y'.scRefillMax = y.scRefillMax := by
    rw [hp] at hy1
    cases hy1
    exact s.rm
  have act : scActive y = true := (a hr).elim (A p y k0 hy) fun h => by cases h
  unfold scActive at act ⊢
  rw [rm]; exact act

end

end

end Fl4ProofsA64.P3.Sched
