/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **`SchedValidA` across `receive_ipc` from a waiting non-call sender without a
fault** (the twin of `sendIpc_recv_schedValidA`).

* `recvTail_fia`: the tail of the arm (`set_thread_state sender Running`, `possible_switch_to sender`) keeps `FIA`.
* `recvTailI_fia`: the tail for a call sender without a reply object (`set_thread_state sender Inactive`).
* `refillUnblockCheck_cells`: `refill_unblock_check` keeps the ready queues and every TCB cell.
* **`recvSend_run_schedValidA`**: every outcome of `specRecvSendA` is `SchedValidA`; with a reply object (`rep ≠ none`,
  the push arm) the sender holds an SC and the receiver has one, so nothing is donated.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcSchedValidA
import Fl4ProofsA64.P3.Stage3RecvSendSpecA
import Fl4ProofsA64.P3.Stage3SendFaultValidA
import Fl4ProofsA64.P3.Stage3SendFaultSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

instance {α : Type} (a : α) : CPresInst (NonDet.pure a : SMonad Unit α) := ⟨PresR.pure a⟩

/-- `refill_unblock_check` writes only the SC's refills and `reprogramTimer`. -/
theorem refillUnblockCheck_cells (p : ObjRef) : CPres (refillUnblockCheck (Z := Unit) p) := by
  have merge : CPres (mergeOverlappingRefills (Z := Unit) p) := by
    unfold mergeOverlappingRefills refillPopHead updateRefillHd getRefillHead; cpres
  unfold refillUnblockCheck
  refine PresR.bind (by unfold isRoundRobin; cpres) (fun _ => PresR.bind (by unfold getScRefillReady; cpres)
    fun _ => PresR.when ?_)
  refine PresR.bind (PresR.gets _) (fun _ => PresR.bind (by unfold updateRefillHd; cpres) fun _ =>
    PresR.bind (PresR.modify _ fun _ => ⟨rfl, fun _ _ => Iff.rfl⟩) fun _ => ?_)
  unfold refillHeadOverlappingLoop
  exact PresR.whileLoop (fun _ => merge) _

instance (p : ObjRef) : CPresInst (refillUnblockCheck (Z := Unit) p) := ⟨refillUnblockCheck_cells p⟩

/-- The tail of the `SendEP` arm after the sender's wait ends. -/
theorem recvTail_fia (d : ObjRef) :
    HT (fun σ => FIA σ ∧ BAs [d] σ)
      (do setThreadState (Z := Unit) d .running
          possibleSwitchTo d)
      (fun _ σ => FIA σ) := by
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs [d] σ)
    (setThreadState_fia d .running rfl (BAs [d]) (fun σ p x x' hx h1 h => h.tcbUpd hx h1) (fun σ a h => h.act a))
    fun _ => ?_
  exact HT.mono (possibleSwitchTo_fia' d (fun _ => True) (fun _ _ h => h) (fun _ _ h => h))
    (fun _ h => ⟨h.1, h.2 d (List.mem_singleton_self d), trivial⟩) (fun _ _ h => h.1)

/-- The tail of the `SendEP` arm for a call sender without a reply object: the sender becomes `Inactive`. -/
theorem recvTailI_fia (d : ObjRef) :
    HT (fun σ => FIA σ ∧ BAs [d] σ) (setThreadState (Z := Unit) d .inactive) (fun _ σ => FIA σ) :=
  HT.mono (setThreadState_fia d .inactive rfl (BAs [d]) (fun σ p x x' hx h1 h => h.tcbUpd hx h1)
    (fun σ a h => h.act a)) (fun _ h => h) (fun _ _ h => h.1)

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 1000000 in
/-- **`SchedValidA` across the `SendEP` arm of `receive_ipc`** (module docstring). -/
theorem recvSend_run_schedValidA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.sendEP (specPtr sd :: q))))
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (rep : Option ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hsct : (dd.senderIsCall = true ∨ xs.tcbFault ≠ none) →
      (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) → rep ≠ none →
      ¬ (xs.tcbFault.elim false isTimeoutFault = true) → xt.tcbSchedContext ≠ none) (hsdSc : (dd.senderIsCall = true ∨ xs.tcbFault ≠ none) →
      (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) → rep ≠ none → ∃ sc, xs.tcbSchedContext = some sc)
    (hBt : BoundActive (specPtr t) σ) (hts : specPtr t ≠ specPtr sd)
    (hcase : XferCaseA xs dd.senderCanGrant)
    (hI : SchedValidA σ) (hD : RqDomPrio σ) :
    ∀ x ∈ (specRecvSendA (specPtr t) e rep (specPtr sd :: q) σ).1, SchedValidA x.2 := by
  suffices H : ∀ x ∈ (specRecvSendA (specPtr t) e rep (specPtr sd :: q) σ).1, FIA x.2 from
    fun x hx => SchedValidB.toA (H x hx).1 (H x hx).2
  have hFI : FIA σ := SchedValidA.toFIA hI
  have hBA : BAs [specPtr sd, specPtr t] σ := fun u hu x sc ex hs' => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · have : x = xs := KernelObject.tcb.inj (Option.some.inj (ex.symm.trans hks))
      subst this
      exact ⟨x, sc, ex, hs', hFI.1.blk _ x sc ex (by rw [hst]; rfl) hs'⟩
    · obtain rfl := List.mem_singleton.1 hu'
      exact hBt x sc ex hs'
  intro x hx
  unfold specRecvSendA at hx
  rw [nd_bind_one (assert_true (by simp) σ), nd_pure_bind'] at hx
  rw [show the (specPtr sd :: q).head? = specPtr sd from rfl] at hx
  revert x hx
  refine HT.atA (P := fun σ' => σ' = σ) ?_ rfl
  refine HT.bind (Q := fun _ s1 => FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr sd, specPtr t] s1 ∧ TcbKeepA σ s1 ∧
      SchedFrameA σ s1 ∧ SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1) (fun σ' h z hz => ?_)
    fun _ => ?_
  · subst σ'
    have h1 := (HT.ofTC' (by unfold tcbEpDequeue; tpres) (by unfold tcbEpDequeue; cpres) (BAs [specPtr sd, specPtr t])
      (fun _ _ k h => h.ofTKeep k) :
      HT _ (tcbEpDequeue (Z := Unit) (specPtr sd) e) _) σ ⟨hFI, hD, hBA⟩ z hz
    exact ⟨h1.1, h1.2.1, h1.2.2, TKInst.pres σ z hz, SPresInst.pres σ z hz, tcbEpDequeue_sikA _ _ trivial σ z hz⟩
  refine HT.bind (Q := fun rs s1 => (FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr sd, specPtr t] s1 ∧ TcbKeepA σ s1 ∧
      SchedFrameA σ s1 ∧ SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1) ∧
      rs = .blockedOnSend e' dd) (fun σ' h z hz => ?_) fun rs => ?_
  · have hz' : z = (xs.tcbState, σ') := by
      unfold getThreadState at hz
      exact threadGet_valA _ (h.2.2.2.1 _ _ hks) hz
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
  have hT := doIpcTransfer_any_tkA hPl sf (hR.specSchedA h.2.2.2.2.1.1) hV htr (h.2.2.2.1 _ _ hks)
    (h.2.2.2.1 _ _ hkt) hal _ _ _ hcase u hu
  have hS : SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ' u.2 :=
    doIpcTransfer_any_sikA hPl sf (hR.specSchedA h.2.2.2.2.1.1) hV htr (h.2.2.2.1 _ _ hks)
      (h.2.2.2.1 _ _ hkt) hal _ _ _ hcase σ' rfl u hu
  have hNF : FaultIsA (specPtr sd) xs.tcbFault u.2 := FaultIsA.sik (fun x hx => by
    rw [h.2.2.2.1 _ _ hks] at hx
    have : xs = x := KernelObject.tcb.inj (Option.some.inj hx)
    rw [← this]) hS
  revert z hz2
  let K : State Unit → Prop := fun s1 => (FIA s1 ∧ BAs [specPtr sd, specPtr t] s1) ∧
    SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1 ∧ FaultIsA (specPtr sd) xs.tcbFault s1 ∧ RqDomPrio s1
  refine HT.atA (P := K) ?_
    ⟨⟨h.1.ofTKeep hT.1, h.2.2.1.ofTKeep hT.1⟩, h.2.2.2.2.2.trans hS, hNF, hT.2 h.2.1⟩
  refine HT.bind (Q := fun _ s1 => K s1) (fun s1 h z hz => by
      have e : z.2 = s1 := ((threadGet_eqPres _ _) s1 z hz).symm
      rw [e]; exact h) fun scOpt => ?_
  refine HT.bind (Q := fun _ s1 => K s1) (fun s1 h z hz => ?_) fun _ => ?_
  · have a := (HT.ofTPres (by unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck; tpres)
      (BAs [specPtr sd, specPtr t]) (fun _ _ k h => h.ofTKeep k) :
      HT _ (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) scOpt) _) s1 ⟨h.1.1, h.1.2⟩ z hz
    have b := refillCheckAssert_sikA (i := σ.idleThread) (M := fun _ => True) (N := fun _ => False) (don := false)
      scOpt s1 z hz
    exact ⟨⟨a.1, a.2⟩, h.2.1.trans b, h.2.2.1.sik b, h.2.2.2.ofCells
      ((show CPres (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) scOpt) by
        unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck Fl4Spec.NonDet.maybeM; cpres) s1 z hz)⟩
  refine HT.bind (Q := fun fault s1 => (((FIA s1 ∧ BAs [specPtr sd, specPtr t] s1) ∧ RqDomPrio s1) ∧
      SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1) ∧ fault = xs.tcbFault)
    (HT.threadGet _ (specPtr sd) fun s1 h x hx => ⟨⟨⟨h.1, h.2.2.2⟩, h.2.1⟩, h.2.2.1 x hx⟩) fun fault => ?_
  intro s1 ⟨⟨⟨hFB, hRq⟩, hK1⟩, ef⟩ z hz
  subst ef
  have hFB' : FIA s1 ∧ BAs [specPtr sd] s1 :=
    ⟨hFB.1, fun u hu => hFB.2 u (List.mem_cons.2 (Or.inl (List.mem_singleton.1 hu)))⟩
  by_cases hrun : dd.senderIsCall = false ∧ xs.tcbFault = none
  · rw [if_neg (by simp [hrun.1, hrun.2])] at hz
    exact recvTail_fia (specPtr sd) s1 hFB' z hz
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
      obtain ⟨ys, hys, eys⟩ := hK1.tcbScA hks
      obtain ⟨sc, hsc⟩ := hsdSc hcf hg.1 hg.2
      have hAct : ActTcbA s1 (specPtr sd) :=
        hFB.2 (specPtr sd) (List.mem_cons_self) ys sc hys (by rw [eys]; exact hsc)
      rw [nd_bind_one (getTcbObjRef_eq _ hys), nd_pure_bind',
        replyPush_anyDonTA hys hyt _ (fun hcd => by
          rw [eyt]; exact hsct hcf hg.1 hg.2 (of_decide_eq_true hcd).2)] at hz
      exact (replyPushNoDon_fia (d := specPtr t) (t := specPtr sd) hts s1
        ⟨hFB.1, hRq, hAct, fun u hu => hFB.2 u (List.mem_cons_of_mem _ hu)⟩ z hz).1
    · rw [if_neg hg] at hz
      exact recvTailI_fia (specPtr sd) s1 hFB' z hz

end

end

end Fl4ProofsA64.P3.Sched
