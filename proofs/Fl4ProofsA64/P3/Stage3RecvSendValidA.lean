/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **`SchedValidA` across `receive_ipc` from a waiting non-call sender without a
fault** (the twin of `sendIpc_recv_schedValidA`).

* `recvTail_fia`: the tail of the arm (`set_thread_state sender Running`, `possible_switch_to sender`) keeps `FIA`.
* `recvTailI_fia`: the tail for a call sender without a reply object (`set_thread_state sender Inactive`).
* **`recvSend_run_schedValidA`**: every outcome of `specRecvSendA` without a reply object is `SchedValidA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcSchedValidA
import Fl4ProofsA64.P3.Stage3RecvSendSpecA
import Fl4ProofsA64.P3.Stage3SendFaultSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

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
    (hf : xs.tcbFault = none) (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (rep : Option ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hrep : rep = none)
    (hcaps : dd.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (hI : SchedValidA σ) (hD : RqDomPrio σ) :
    ∀ x ∈ (specRecvSendA (specPtr t) e rep (specPtr sd :: q) σ).1, SchedValidA x.2 := by
  suffices H : ∀ x ∈ (specRecvSendA (specPtr t) e rep (specPtr sd :: q) σ).1, FIA x.2 from
    fun x hx => SchedValidB.toA (H x hx).1 (H x hx).2
  subst hrep
  have hFI : FIA σ := SchedValidA.toFIA hI
  have hBA : BAs [specPtr sd] σ := fun u hu x sc ex hs' => by
    obtain rfl := List.mem_singleton.1 hu
    have : x = xs := KernelObject.tcb.inj (Option.some.inj (ex.symm.trans hks))
    subst this
    exact ⟨x, sc, ex, hs', hFI.1.blk _ x sc ex (by rw [hst]; rfl) hs'⟩
  intro x hx
  unfold specRecvSendA at hx
  rw [nd_bind_one (assert_true (by simp) σ), nd_pure_bind'] at hx
  rw [show the (specPtr sd :: q).head? = specPtr sd from rfl] at hx
  revert x hx
  refine HT.atA (P := fun σ' => σ' = σ) ?_ rfl
  refine HT.bind (Q := fun _ s1 => FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr sd] s1 ∧ TcbKeepA σ s1 ∧
      SchedFrameA σ s1 ∧ SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1) (fun σ' h z hz => ?_)
    fun _ => ?_
  · subst σ'
    have h1 := (HT.ofTC' (by unfold tcbEpDequeue; tpres) (by unfold tcbEpDequeue; cpres) (BAs [specPtr sd])
      (fun _ _ k h => h.ofTKeep k) :
      HT _ (tcbEpDequeue (Z := Unit) (specPtr sd) e) _) σ ⟨hFI, hD, hBA⟩ z hz
    exact ⟨h1.1, h1.2.1, h1.2.2, TKInst.pres σ z hz, SPresInst.pres σ z hz, tcbEpDequeue_sikA _ _ trivial σ z hz⟩
  refine HT.bind (Q := fun rs s1 => (FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr sd] s1 ∧ TcbKeepA σ s1 ∧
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
  have hcase : XferCaseA xs dd.senderCanGrant := Or.inl ⟨hf, hcaps⟩
  have hT := doIpcTransfer_tkA hPl sf (hR.specSchedA h.2.2.2.2.1.1) hV htr (h.2.2.2.1 _ _ hks)
    (h.2.2.2.1 _ _ hkt) hf hal _ _ _ hcaps u hu
  have hS : SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ' u.2 :=
    doIpcTransfer_sikA hPl sf (hR.specSchedA h.2.2.2.2.1.1) hV htr (h.2.2.2.1 _ _ hks)
      (h.2.2.2.1 _ _ hkt) hf hal _ _ _ hcaps σ' rfl u hu
  have hNF : NoFaultA (specPtr sd) u.2 := NoFaultA.sik (fun x hx => by
    rw [h.2.2.2.1 _ _ hks] at hx
    have : xs = x := KernelObject.tcb.inj (Option.some.inj hx)
    rw [← this]; exact hf) hS
  revert z hz2
  let K : State Unit → Prop := fun s1 => (FIA s1 ∧ BAs [specPtr sd] s1) ∧
    SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1 ∧ NoFaultA (specPtr sd) s1
  refine HT.atA (P := K) ?_
    ⟨⟨h.1.ofTKeep hT.1, h.2.2.1.ofTKeep hT.1⟩, h.2.2.2.2.2.trans hS, hNF⟩
  refine HT.bind (Q := fun _ s1 => K s1) (fun s1 h z hz => by
      have e : z.2 = s1 := ((threadGet_eqPres _ _) s1 z hz).symm
      rw [e]; exact h) fun scOpt => ?_
  refine HT.bind (Q := fun _ s1 => K s1) (fun s1 h z hz => ?_) fun _ => ?_
  · have a := (HT.ofTPres (by unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck; tpres)
      (BAs [specPtr sd]) (fun _ _ k h => h.ofTKeep k) :
      HT _ (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) scOpt) _) s1 ⟨h.1.1, h.1.2⟩ z hz
    have b := refillCheckAssert_sikA (i := σ.idleThread) (M := fun _ => True) (N := fun _ => False) (don := false)
      scOpt s1 z hz
    exact ⟨⟨a.1, a.2⟩, h.2.1.trans b, h.2.2.sik b⟩
  refine HT.bind (Q := fun fault s1 => (FIA s1 ∧ BAs [specPtr sd] s1) ∧ fault = none)
    (HT.threadGet _ (specPtr sd) fun s1 h x hx => ⟨h.1, h.2.2 x hx⟩) fun fault => ?_
  intro s1 ⟨hFB, ef⟩ z hz
  subst ef
  cases hcl : dd.senderIsCall with
  | false =>
    rw [if_neg (by simp [hcl])] at hz
    exact recvTail_fia (specPtr sd) s1 hFB z hz
  | true =>
    rw [if_pos (by simp [hcl]), if_neg (by simp)] at hz
    exact recvTailI_fia (specPtr sd) s1 hFB z hz

end

end

end Fl4ProofsA64.P3.Sched
