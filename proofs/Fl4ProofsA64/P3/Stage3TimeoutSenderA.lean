/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **the faulted sender after `send_ipc` to a waiting
receiver** (no call, no donation): it is `Inactive` or `BlockedOnReply`.

* **`sendIpc_fault_senderA`**: every outcome. The sender's fault is tracked through the dequeue, the transfer and the
  receiver's reply unlink (`FaultIsA`, as `sendIpc_recv_schedValidFA`), so the send takes the fault branch: a reply
  push (`BlockedOnReply`) or `Inactive`; the receiver's wake keeps the sender's state.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SendFaultValidA
import Fl4ProofsA64.P3.Stage3SendDonateKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The receiver's wake keeps the sender's state. -/
theorem sendTail_stIsA {t d : ObjRef} (htd : t ≠ d) (ts : ThreadState) : HT (StIs t ts) (do
    setThreadState (Z := Unit) d .running
    let destSc ← getTcbObjRef Tcb.tcbSchedContext d
    ifSporadicCurScTestRefillUnblockCheck destSc
    possibleSwitchTo d) (fun _ σ => StIs t ts σ) := by
  refine HT.bind (Q := fun _ σ => StIs t ts σ) ?_ fun _ => ?_
  · unfold Fl4SpecA64.setThreadState
    refine HT.bind (Q := fun _ σ => StIs t ts σ) (fun σ h r hr y hy => ?_) fun _ σ h r hr => ?_
    · obtain ⟨x, -, e⟩ := threadSet_memA _ d hr
      rw [e] at hy
      exact h y (by simpa only [Function.update_of_ne htd] using hy)
    · rw [setThreadStateAct_eq] at hr
      have e : r = ((), stsAct σ d) := hr
      rw [e]
      exact fun y hy => h y (by rwa [stsAct_kheap] at hy)
  refine HT.bind (Q := fun _ σ => StIs t ts σ) (fun σ h r hr => by
    have e : r.2 = σ := ((threadGet_eqPres _ _) σ r hr).symm
    rw [e]; exact h) fun sc => ?_
  have hT : TPres (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) sc) := by
    unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres
  refine HT.bind (Q := fun _ σ => StIs t ts σ) (fun σ h r hr =>
    (StIs.frame t _).keep σ _ (hT σ r hr) h) fun _ => ?_
  intro σ h r hr y hy
  exact h y (((KPresInst.pres : PresR TcbCellsEq (possibleSwitchTo (Z := Unit) d)) σ r hr).2 _ _ |>.2 hy)

/-- `setThreadState t ts` leaves `t` in `ts`. -/
theorem setThreadState_stIsA (t : ObjRef) (ts : ThreadState) :
    HT (fun _ => True) (setThreadState (Z := Unit) t ts) (fun _ σ => StIs t ts σ) := by
  unfold Fl4SpecA64.setThreadState
  refine HT.bind (Q := fun _ σ => StIs t ts σ) (fun σ _ z hz y hy => ?_) fun _ σ h z hz => ?_
  · obtain ⟨x, -, e⟩ := threadSet_memA _ t hz
    rw [e] at hy
    have : ({ x with tcbState := ts } : Tcb) = y := by simpa using hy
    rw [← this]
  · rw [setThreadStateAct_eq] at hz
    have e : z = ((), stsAct σ t) := hz
    rw [e]
    exact fun y hy => h y (by rwa [stsAct_kheap] at hy)

/-- A reply push without donation leaves the caller `BlockedOnReply`. -/
theorem replyPush_noDon_stIsA (t d r : ObjRef) :
    HT (fun _ => True) (replyPush (Z := Unit) t d r false) (fun _ σ => StIs t (.blockedOnReply r) σ) := by
  have skip : ∀ {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} {Q : β → State Unit → Prop},
      (∀ a, HT (fun _ => True) (f a) Q) → HT (fun _ => True) (m >>= f) Q :=
    fun h => HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) h
  unfold replyPush
  refine skip fun _ => skip fun _ => skip fun _ => ?_
  refine HT.bind (Q := fun _ σ => StIs t (.blockedOnReply r) σ) (setThreadState_stIsA _ _) fun _ => ?_
  refine HT.when (fun _ => ?_) (fun _ _ h => h)
  refine HT.bind (Q := fun _ σ => StIs t (.blockedOnReply r) σ)
    (fun σ h z hz => h.stk (bindScReply_stkA _ _ σ z hz)) fun _ => ?_
  intro σ h z hz
  exact h.stk (schedContextDonate_stkA _ _ σ z hz)

set_option maxHeartbeats 1000000 in
/-- **The faulted sender ends `Inactive` or `BlockedOnReply`** (module docstring). -/
theorem sendIpc_fault_senderA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    {e' : ObjRef} {rep : Option ObjRef} {dd : ReceiverPayload} (hst : xd.tcbState = .blockedOnReceive e' rep dd)
    (htd : specPtr t ≠ specPtr d) (hf : xt.tcbFault ≠ none) (blk : Bool) (badge : Badge) (g gr : Bool)
    (hcase : XferCaseA xt g) :
    ∀ x ∈ (sendIpc (Z := Unit) blk false badge g gr false (specPtr t) e σ).1,
      StIs (specPtr t) .inactive x.2 ∨ ∃ r, StIs (specPtr t) (.blockedOnReply r) x.2 := by
  let B : State Unit → Prop := fun σ => StIs (specPtr t) .inactive σ ∨ ∃ r, StIs (specPtr t) (.blockedOnReply r) σ
  have tail : HT B (do
      setThreadState (Z := Unit) (specPtr d) .running
      let destSc ← getTcbObjRef Tcb.tcbSchedContext (specPtr d)
      ifSporadicCurScTestRefillUnblockCheck destSc
      possibleSwitchTo (specPtr d)) (fun _ σ => B σ) := fun σ h r hr =>
    h.elim (fun h => Or.inl (sendTail_stIsA htd _ σ h r hr))
      (fun ⟨r', h⟩ => Or.inr ⟨r', sendTail_stIsA htd _ σ h r hr⟩)
  suffices H : HT (fun s => s = σ) (sendIpc (Z := Unit) blk false badge g gr false (specPtr t) e)
      (fun _ s => B s) from fun x hx => H σ rfl x hx
  unfold sendIpc
  intro s hs x hx
  subst hs
  obtain ⟨y, hy, hx'⟩ := mem_bindA.1 hx
  clear hx
  rw [getEndpoint_eq hk] at hy
  have ey : y = (.recvEP (specPtr d :: q), s) := hy
  subst ey
  revert x hx'
  cases blk <;> dsimp only
  all_goals
    refine HT.atA (P := fun σ' => σ' = s) ?_ rfl
    refine HT.bind (Q := fun _ s1 => TcbKeepA s s1 ∧ SchedFrameA s s1 ∧ FaultIsA (specPtr t) xt.tcbFault s1)
      (fun σ' h z hz => ?_) fun _ => ?_
    · subst h
      exact ⟨TKInst.pres σ' z hz, SPresInst.pres σ' z hz,
        FaultIsA.sik (fun x hx => by rw [hkt] at hx; cases hx; rfl)
          (tcbEpDequeue_sikA (i := σ'.idleThread) (M := fun _ => True) (N := fun _ => False) (don := false) _ _
            trivial σ' z hz)⟩
    refine HT.bind (Q := fun rs s1 => (TcbKeepA s s1 ∧ SchedFrameA s s1 ∧ FaultIsA (specPtr t) xt.tcbFault s1) ∧
        rs = .blockedOnReceive e' rep dd) (fun σ' h z hz => ?_) fun rs => ?_
    · have hz' : z = (xd.tcbState, σ') := by
        unfold getThreadState at hz
        exact threadGet_valA _ (h.1 _ _ hkd) hz
      subst hz'
      exact ⟨h, hst⟩
    intro σ' ⟨h, ers⟩ z hz
    subst ers
    dsimp only at hz
    obtain ⟨w, hw, hz1⟩ := mem_bindA.1 hz
    clear hz
    have ew : w = (rep, σ') := hw
    subst ew
    obtain ⟨u, hu, hz2⟩ := mem_bindA.1 hz1
    clear hz1
    have hS : SIKA s.idleThread (fun _ => True) (fun _ => False) false σ' u.2 :=
      doIpcTransfer_any_sikA hPl sf (hR.specSchedA h.2.1.1) hV htr (h.1 _ _ hkt) (h.1 _ _ hkd) hal _ _ _ hcase
        σ' rfl u hu
    have hNF : FaultIsA (specPtr t) xt.tcbFault u.2 := h.2.2.sik hS
    revert z hz2
    refine HT.atA (P := fun s1 => FaultIsA (specPtr t) xt.tcbFault s1) ?_ hNF
    refine HT.bind (Q := fun _ s1 => FaultIsA (specPtr t) xt.tcbFault s1) ?_ fun _ => ?_
    · cases rep with
      | none => exact HT.pure () (fun _ h => h)
      | some r =>
        intro s1 h z hz
        exact h.sik (replyUnlinkTcb_sikA (i := s.idleThread) (M := fun _ => True) (N := fun _ => False)
          (don := false) (specPtr d) r trivial s1 z hz)
    refine HT.bind (Q := fun _ s1 => FaultIsA (specPtr t) xt.tcbFault s1)
      (fun s1 h z hz => by
        have e : z.2 = s1 := ((threadGet_eqPres _ _) s1 z hz).symm
        rw [e]; exact h) fun scOpt => ?_
    refine HT.bind (Q := fun fault _ => fault = xt.tcbFault)
      (HT.threadGet _ (specPtr t) fun s1 h x hx => h x hx) fun fault => ?_
    intro s1 ef z hz
    subst ef
    revert z hz
    refine HT.atA (P := fun _ => True) ?_ trivial
    have hc1 : (false = true ∨ xt.tcbFault ≠ none) := Or.inr hf
    by_cases c2 : (g = true ∨ gr = true) ∧ rep ≠ none
    · rw [if_pos hc1, if_pos c2]
      cases rep with
      | none => exact absurd rfl c2.2
      | some r =>
        exact HT.bind (HT.mono (replyPush_noDon_stIsA _ _ _) (fun _ _ => trivial) (fun _ _ h => Or.inr ⟨_, h⟩))
          fun _ => tail
    · rw [if_pos hc1, if_neg c2]
      exact HT.bind (HT.mono (setThreadState_stIsA _ .inactive) (fun _ _ => trivial) (fun _ _ h => Or.inl h))
        fun _ => tail

end

end

end Fl4ProofsA64.P3.Sched
