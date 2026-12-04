/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **the spec keeps across `receive_ipc` from a waiting sender** (the twin of
`sendIpc_recv_sikA` for `specRecvSendA`), for a non-call sender without a fault.

* `refillCheckAssert_sikA`: `if_sporadic_cur_sc_assert_refill_unblock_check` is `SIKA`.
* **`recvSend_run_sikA`**: every outcome of `specRecvSendA` without a reply object for a sender without a fault, whose
  caps need no transfer, is `SIKA i M N false` (`M` holds the sender and the receiver, `N` the sender when it is not a
  call: a call sender becomes `Inactive` and is no switch target).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcKeepSA
import Fl4ProofsA64.P3.EpRecvSendA
import Fl4ProofsA64.P3.Stage3SendNoDonKeepA
import Fl4ProofsA64.P3.Stage3SendFaultValidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- **A reply push to a callee that has an SC donates nothing**, whatever the donation flag. -/
theorem replyPush_anyDonA {σ : State Unit} {t d r : ObjRef} {x y : Tcb} (ht : σ.kheap t = some (.tcb x))
    (hd : σ.kheap d = some (.tcb y)) (hsc : y.tcbSchedContext ≠ none) (cd : Bool) :
    replyPush (Z := Unit) t d r cd σ = replyPush (Z := Unit) t d r false σ := by
  cases cd
  · rfl
  · exact replyPush_calleeScA ht hd hsc

/-- `replyPush_anyDonA` where the callee needs an SC only if the flag asks to donate. -/
theorem replyPush_anyDonTA {σ : State Unit} {t d r : ObjRef} {x y : Tcb} (ht : σ.kheap t = some (.tcb x))
    (hd : σ.kheap d = some (.tcb y)) (cd : Bool) (hsc : cd = true → y.tcbSchedContext ≠ none) :
    replyPush (Z := Unit) t d r cd σ = replyPush (Z := Unit) t d r false σ := by
  cases cd
  · rfl
  · exact replyPush_calleeScA ht hd (hsc rfl)

section
variable {i : ObjRef} {M N : ObjRef → Prop} {don : Bool}

theorem refillCheckAssert_sikA (o : Option ObjRef) :
    PresR (SIKA i M N don) (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) o) := by
  have ruc : ∀ p, PresR (SIKA i M N don) (refillUnblockCheck (Z := Unit) p) := fun p => by
    unfold refillUnblockCheck
    refine PresR.bind (eqPres_sikA ?_) (fun _ => PresR.bind (eqPres_sikA (getScRefillReady_eqPres p)) (fun _ => ?_))
    · unfold isRoundRobin
      exact PresR.bind (getSchedContext_eqPres p) (fun _ => PresR.pure _)
    refine PresR.when ?_
    intro σ r hr
    obtain ⟨ct, hct, hr⟩ := eqPres_mem (PresR.gets _) hr
    have ect : ct = σ.curTime := congrArg Prod.fst (show (ct, σ) = (σ.curTime, σ) from hct)
    obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
    have R1 : SIKA i M N don σ u.2 := updateRefillHd_sikA _ _ (fun _ _ => by rw [ect]; exact BitVec.le_refl _) hu
    have rest : PresR (SIKA i M N don) (NonDet.modify (fun s : State Unit => { s with reprogramTimer := true }) >>= fun _ =>
        refillHeadOverlappingLoop (Z := Unit) p) := by
      refine PresR.bind (PresR.modify _ (fun σ => ?_)) (fun _ => ?_)
      · exact ⟨rfl, fun _ => .same _, fun _ _ _ a => Or.inl a, fun _ a => a, Or.inl rfl, id⟩
      · unfold refillHeadOverlappingLoop
        exact PresR.whileLoop (fun _ => mergeOverlappingRefills_sikA p) _
    exact R1.trans (rest u.2 r hr)
  unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck
  cases o with
  | none => exact PresR.pure _
  | some p =>
    show PresR _ (_ >>= _)
    refine PresR.bind (eqPres_sikA (getSchedContext_eqPres p)) (fun _ => ?_)
    refine PresR.bind (PresR.gets _) (fun _ => PresR.bind (PresR.pure _) (fun _ => ?_))
    exact PresR.when (PresR.when (ruc p))

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **Every outcome of the `SendEP` arm of `receive_ipc` for a non-call sender without a fault is `SIKA`.** -/
theorem recvSend_run_sikA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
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
    ∀ x ∈ (specRecvSendA (specPtr t) e rep (specPtr sd :: q) σ).1, SIKA i M N false σ x.2 := by
  suffices H : PresRC (SIKA i M N false) (· = σ) (specRecvSendA (specPtr t) e rep (specPtr sd :: q))
    from fun x hx => H σ rfl x hx
  refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s)
    (fun s h => h ▸ ⟨fun _ _ h => h, PreO.refl s, SIKA.refl s⟩) ?_
  unfold specRecvSendA
  refine PresRC.bind_inv (fun s hs x hx => ?_) (fun _ => ?_)
  · have e0 : s = x.2 := (PresR.assert _ : PresR (@Eq (State Unit)) (NonDet.assert _)) s x hx
    rw [← e0]
    exact ⟨SIKA.refl s, hs⟩
  refine PresRC.bind_pureA (specPtr sd) ?_
  refine PresRC.bind_inv (fun s hs x hx => ?_) (fun _ => ?_)
  · have h1 := tcbEpDequeue_sikA (i := i) (M := M) (N := N) (don := false) _ e hMs s x hx
    have h2 : SchedFrameA s x.2 := SPresInst.pres s x hx
    exact ⟨h1.upTo, PreO.trans hs.1 (TKInst.pres s x hx), PreO.trans hs.2.1 h2, hs.2.2.trans h1⟩
  refine PresRC.bind_valA (P := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s)
    (Q := fun rs => rs = xs.tcbState) (fun s hs x hx => ?_) (fun senderState hrs => ?_)
  · have hz : x = (xs.tcbState, s) := by
      unfold getThreadState at hx
      exact threadGet_valA _ (hs.1 _ _ hks) hx
    subst hz; exact ⟨SIKA.refl s, hs, rfl⟩
  rw [hrs, hst]
  dsimp only
  refine PresRC.bind_pureA dd ?_
  refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s) (fun _ h => h) ?_
  intro s hs x hx
  obtain ⟨y, hy, hx⟩ := hx
  have hT : SIKA i M N false s y.2 :=
    doIpcTransfer_any_sikA hPl sf (hR.specSchedA hs.2.1.1) hV htr (hs.1 _ _ hks) (hs.1 _ _ hkt) hal _ _ _ hcase
      s rfl y hy
  refine SIKA.trans hT ?_
  refine (?_ : PresRC (SIKA i M N false) (SIKA i M N false σ) _) y.2 (hs.2.2.trans hT) x hx
  refine PresRC.sik_stepA (eqPres_sikA (threadGet_eqPres _ _)) (fun scOpt => ?_)
  refine PresRC.sik_stepA (refillCheckAssert_sikA _) (fun _ => ?_)
  refine PresRC.bind_valA (Q := fun fault => fault = xs.tcbFault) (fun s hs x hx => ?_) (fun fault hfault => ?_)
  · obtain ⟨y, hy, g⟩ := SIKA.tcbF hs hks
    have hz := threadGet_valA Tcb.tcbFault hy hx
    subst hz
    exact ⟨SIKA.refl s, hs, g.fault⟩
  by_cases hrun : dd.senderIsCall = false ∧ xs.tcbFault = none
  · rw [if_neg (by simp [hfault, hrun.1, hrun.2])]
    exact PresRC.of_pres (PresR.bind (setThreadState_sikA _ hMs _ (by intro h; cases h)) fun _ =>
      possibleSwitchTo_sikA _ (hNs hrun.1 hrun.2))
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
      obtain ⟨yt, hyt, eyt⟩ := hs.tcbScA hkt
      obtain ⟨ys, hys, -⟩ := SIKA.tcbF hs hks
      rw [nd_bind_one (getTcbObjRef_eq _ hys), nd_pure_bind',
        replyPush_anyDonTA hys hyt _ (fun hcd => by
          rw [eyt]; exact hsct (by rw [← hfault]; exact hcf) hg.1 hg.2 (by rw [← hfault]; exact (of_decide_eq_true hcd).2))] at hx
      exact replyPush_noDon_sikA _ _ _ hMs s x hx
    · rw [if_neg hg]
      exact PresRC.of_pres (setThreadState_sikA _ hMs _ (by intro h; cases h))

end

end

end

end Fl4ProofsA64.P3.Sched
