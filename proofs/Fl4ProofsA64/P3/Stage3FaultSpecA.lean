/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b, item 2): **the spec side of `handle_fault`** for a faulted sender with a
waiting receiver, or with no handler.

* `handleFault_sendA`: the spec's `handle_fault` with an endpoint handler is the faulted `send_ipc` of a thread with an
  SC (donation allowed); `handleFault_nullA`: with no handler the thread becomes `Inactive`.
* `doIpcTransfer_fault_rfA`, **`relIfBoundSc_donPushFA`**: `relIfBoundSc_donPushA` for a faulted sender.
* `sendIpc_recv_faultA`: `send_ipc` of a faulted sender to a waiting receiver, up to the reply push or `Inactive`.
* **`sendIpc_recv_faultBlockA`**: without a reply push every outcome is `SIKA` without donation and leaves the sender
  `Inactive`.
* **`sendIpc_recv_faultPushA`**: with a reply push every outcome leaves the sender `BlockedOnReply`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SendDonateArmA
import Fl4ProofsA64.P3.Stage3SendFaultValidA
import Fl4ProofsA64.P3.Stage3SendFaultSpecA
import Fl4ProofsA64.P3.Stage3TimeoutSendBA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- **The spec's `handle_fault` with an endpoint handler is the faulted `send_ipc`** (outcomes). -/
theorem handleFault_sendA {σ σ1 σ' : State Unit} {t ep : ObjRef} {badge : Word} {x : Tcb} {send recv grant grantReply : Bool}
    {f : Fault} (hk : σ.kheap t = some (.tcb x)) (hsc : x.tcbSchedContext ≠ none)
    (hc : getCap (Z := Unit) (getTcbFaultHandlerPtr t) σ =
      ({(.endpointCap ep badge (rightsOfA send recv grant grantReply), σ)}, False))
    (h1 : σ1 = updK σ t (.tcb { x with tcbFault := some f }))
    (hs : ((), σ') ∈ (sendIpc (Z := Unit) true false badge grant grantReply true t ep σ1).1) :
    ((), σ') ∈ (handleFault (Z := Unit) t f σ).1 := by
  subst h1
  unfold handleFault
  rw [nd_pure_bindSc, nd_bind_oneSc hc, nd_bind_oneSc (threadGet_eq _ hk)]
  have hd (d : Decidable (x.tcbSchedContext ≠ none)) : @decide _ d = true := @decide_eq_true _ d hsc
  have hg (d : Decidable (Rights.allowGrant ∈ rightsOfA send recv grant grantReply)) :
      @decide _ d = grant := by
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    rfl
  have hgr (d : Decidable (Rights.allowGrantReply ∈ rightsOfA send recv grant grantReply)) :
      @decide _ d = grantReply := by
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    rfl
  simp only [sendFaultIpc, capEpBadge, capEpPtr, hd, hg, hgr, nd_bind_assocSc]
  rw [nd_bind_oneSc (threadSet_eqSc _ hk)]
  try simp only [nd_bind_assocSc]
  refine mem_bindA.2 ⟨((), σ'), hs, ?_⟩
  rw [nd_pure_bindSc]
  exact mem_bindA.2 ⟨((), σ'), by unfold NonDet.unless; rw [if_pos rfl]; exact Set.mem_singleton _,
    Set.mem_singleton _⟩

/-- **The spec's `handle_fault` with no handler** leaves the thread `Inactive`. -/
theorem handleFault_nullA {σ σ2 : State Unit} {t : ObjRef} {x : Tcb} {f : Fault} (hk : σ.kheap t = some (.tcb x))
    (hc : getCap (Z := Unit) (getTcbFaultHandlerPtr t) σ = ({(.nullCap, σ)}, False))
    (h2 : σ2 = stsAct (updK σ t (.tcb { x with tcbState := .inactive })) t) :
    ((), σ2) ∈ (handleFault (Z := Unit) t f σ).1 := by
  subst h2
  unfold handleFault
  rw [nd_pure_bindSc, nd_bind_oneSc hc, nd_bind_oneSc (threadGet_eq _ hk)]
  simp only [sendFaultIpc]
  rw [nd_pure_bindSc]
  refine mem_bindA.2 ⟨((), stsAct (updK σ t (.tcb { x with tcbState := .inactive })) t), ?_, Set.mem_singleton _⟩
  show ((), stsAct (updK σ t (.tcb { x with tcbState := .inactive })) t) ∈ (handleNoFault (Z := Unit) t σ).1
  unfold handleNoFault
  rw [setThreadState_eq _ hk]
  exact Set.mem_singleton _

/-- The transfer of a faulted sender keeps the refills. -/
theorem doIpcTransfer_fault_rfA {σ : State Unit} {t d : ObjRef} {xs xr : Tcb} (hks : σ.kheap t = some (.tcb xs))
    (hkr : σ.kheap d = some (.tcb xr)) {f : Fault} (hf : xs.tcbFault = some f) (ep : Option ObjRef) (badge : Badge)
    (grant : Bool) : ∀ x ∈ (doIpcTransfer (Z := Unit) t ep badge grant d σ).1, RfKA σ x.2 := by
  have key : PresRC RfKA (· = σ) (doIpcTransfer (Z := Unit) t ep badge grant d) := by
    refine doIpcTransfer_fault_genA hks hkr hf ep badge grant ?_
    refine doFaultTransfer_genA (fun a b e => e ▸ PreO.refl a) (fun t g => asUser_rfA t g) (fun p => ?_) _ _ _ _
      (fun s x regs hx => RfKA.upd fun _ _ h => by cases h) (fun rb _ k _ v => ?_)
    · unfold schedContextUpdateConsumed
      refine PresR.bind (eqPres_rfA (getSchedContext_eqPres p)) fun _ => PresR.bind (PresR.pure _) fun _ => ?_
      exact PresR.ite' (PresR.bind (updateSc_rfA p _ fun _ => ⟨rfl, rfl⟩) fun _ => PresR.pure _)
        (PresR.bind (updateSc_rfA p _ fun _ => ⟨rfl, rfl⟩) fun _ => PresR.pure _)
    · unfold storeWordOffs
      exact PresR.bind PresR.get fun _ => PresR.bind (PresR.assert _) fun _ => doMachineOp_rfA _
  exact fun x hx => key σ rfl x hx

/-- `set_thread_state t Inactive` leaves `t` `Inactive`. -/
theorem faultBlockStA (t : ObjRef) :
    HT (fun _ => True) (setThreadState (Z := Unit) t .inactive) (fun _ σ => StIs t .inactive σ) := by
  unfold Fl4SpecA64.setThreadState
  refine HT.bind (Q := fun _ σ => StIs t .inactive σ) (fun σ _ r hr y hy => ?_) fun _ σ h r hr => ?_
  · obtain ⟨x, -, e⟩ := threadSet_memA _ t hr
    rw [e] at hy
    have : ({ x with tcbState := .inactive } : Tcb) = y := by simpa using hy
    rw [← this]
  · rw [setThreadStateAct_eq] at hr
    have e : r = ((), stsAct σ t) := hr
    rw [e]
    exact fun y hy => h y (by rwa [stsAct_kheap] at hy)

/-- `reply_push t d r` leaves the sender `t` `BlockedOnReply r`. -/
theorem faultPushStA (t d r : ObjRef) (cd : Bool) :
    HT (fun _ => True) (replyPush (Z := Unit) t d r cd) (fun _ σ => StIs t (.blockedOnReply r) σ) := by
  have skip : ∀ {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} {Q : β → State Unit → Prop},
      (∀ a, HT (fun _ => True) (f a) Q) → HT (fun _ => True) (m >>= f) Q :=
    fun h => HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) h
  unfold replyPush
  refine skip fun _ => skip fun _ => skip fun _ => ?_
  refine HT.bind (Q := fun _ σ => StIs t (.blockedOnReply r) σ) ?_ fun _ => ?_
  · unfold Fl4SpecA64.setThreadState
    refine HT.bind (Q := fun _ σ => StIs t (.blockedOnReply r) σ) (fun σ _ z hz y hy => ?_) fun _ σ h z hz => ?_
    · obtain ⟨x, -, e⟩ := threadSet_memA _ t hz
      rw [e] at hy
      have : ({ x with tcbState := .blockedOnReply r } : Tcb) = y := by simpa using hy
      rw [← this]
    · rw [setThreadStateAct_eq] at hz
      have e : z = ((), stsAct σ t) := hz
      rw [e]
      exact fun y hy => h y (by rwa [stsAct_kheap] at hy)
  refine HT.when (fun _ => ?_) (fun _ _ h => h)
  refine HT.bind (Q := fun _ σ => StIs t (.blockedOnReply r) σ)
    (fun σ h z hz => h.stk (bindScReply_stkA _ _ σ z hz)) fun _ => ?_
  intro σ h z hz
  exact h.stk (schedContextDonate_stkA _ _ σ z hz)

/-- The receiver's wake-up keeps another thread's state. -/
theorem faultTailStA (t d : ObjRef) (ts : ThreadState) (htd : t ≠ d) :
    HT (StIs t ts) (do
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
  refine HT.bind (Q := fun _ σ => StIs t ts σ) (fun σ h r hr =>
    (StIs.frame t ts).keep σ _ ((by unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres :
      TPres (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) sc)) σ r hr) h) fun _ => ?_
  intro σ h r hr y hy
  exact h y (((KPresInst.pres : PresR TcbCellsEq (possibleSwitchTo (Z := Unit) d)) σ r hr).2 _ _ |>.2 hy)

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The receiver's `RelIfBoundSc` after the donating push of a faulted sender** (`relIfBoundSc_donPushA`'s
sibling). -/
theorem relIfBoundSc_donPushFA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {z : Endpoint}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint z)) (z' : Endpoint)
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    {f : Fault} (hf : xt.tcbFault = some f) (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (htd : specPtr t ≠ specPtr d) (hd0 : xd.tcbSchedContext = none) {sc : ObjRef}
    (hsc : xt.tcbSchedContext = some sc) (hD : DonA σ (specPtr t) xt)
    (hti : specPtr t ≠ σ.idleThread) (hdi : specPtr d ≠ σ.idleThread)
    (hrl : specPtr t ∉ σ.releaseQueue) (hRB : RelIfBound σ (specPtr t))
    (badge : Badge) (g : Bool) (r : ObjRef) :
    ∀ σ2 σ3 σ4,
      doIpcTransfer (Z := Unit) (specPtr t) (some e) badge g (specPtr d)
        (updK σ e (.endpoint z')) = ({((), σ2)}, False) →
      replyUnlinkTcb (Z := Unit) (specPtr d) r σ2 = ({((), σ3)}, False) →
      replyPush (Z := Unit) (specPtr t) (specPtr d) r true σ3 = ({((), σ4)}, False) →
      RelIfBoundSc σ4 (specPtr d) := by
  intro σ2 σ3 σ4 hT hU hP
  set σ0 := updK σ e (.endpoint z') with hσ0
  have hte : specPtr t ≠ e := fun h => by rw [← h, hkt] at hk; cases hk
  have hde : specPtr d ≠ e := fun h => by rw [← h, hkd] at hk; cases hk
  have hkt0 : σ0.kheap (specPtr t) = some (.tcb xt) := by rw [hσ0, updK_kheap, Function.update_of_ne hte, hkt]
  have hkd0 : σ0.kheap (specPtr d) = some (.tcb xd) := by rw [hσ0, updK_kheap, Function.update_of_ne hde, hkd]
  have HS : SpecSchedA σ σ0 := by
    refine ⟨fun p => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases h : p = e
    · subst h
      exact Or.inr (Or.inr ⟨_, _, hk, by rw [hσ0, updK_kheap, Function.update_self],
        Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))⟩)
    · exact Or.inl (by rw [hσ0, updK_kheap, Function.update_of_ne h])
  have R0 : RfKA σ σ0 := RfKA.upd fun _ _ h => by cases h
  have m2 : ((), σ2) ∈ (doIpcTransfer (Z := Unit) (specPtr t) (some e) badge g (specPtr d) σ0).1 := by
    rw [hT]; exact Set.mem_singleton _
  have m3 : ((), σ3) ∈ (replyUnlinkTcb (Z := Unit) (specPtr d) r σ2).1 := by rw [hU]; exact Set.mem_singleton _
  have m4 : ((), σ4) ∈ (replyPush (Z := Unit) (specPtr t) (specPtr d) r true σ3).1 := by
    rw [hP]; exact Set.mem_singleton _
  have R2 : RfKA σ0 σ2 := doIpcTransfer_fault_rfA hkt0 hkd0 hf _ _ _ _ m2
  have R3 : RfKA σ2 σ3 := replyUnlinkTcb_rfA _ _ _ _ m3
  have R4 : RfKA σ3 σ4 := replyPush_rfA _ _ _ _ _ _ m4
  have RF : RfKA σ σ4 := PreO.trans R0 (PreO.trans R2 (PreO.trans R3 R4))
  -- the SC bindings before the push
  have K2 : SIKA σ.idleThread (fun p => p = specPtr d) (fun _ => False) false σ0 σ2 :=
    doIpcTransfer_any_sikA hPl sf (hR.specSchedA HS) hV htr hkt0 hkd0 hal _ _ _ (Or.inr ⟨f, hf⟩) σ0 rfl _ m2
  have K3 : SIKA σ.idleThread (fun p => p = specPtr d) (fun _ => False) false σ2 σ3 :=
    replyUnlinkTcb_sikA (i := σ.idleThread) (M := fun p => p = specPtr d) (N := fun _ => False) (don := false)
      (specPtr d) r rfl _ _ m3
  have K := K2.trans K3
  obtain ⟨xt3, hkt3, gt⟩ := K.tcbF hkt0
  obtain ⟨xd3, hkd3, gd⟩ := K.tcbF hkd0
  have et : xt3.tcbSchedContext = some sc := (gt.sc.resolve_right fun c => by cases c.1).trans hsc
  have ed : xd3.tcbSchedContext = none := (gd.sc.resolve_right fun c => by cases c.1).trans hd0
  -- the push binds the sender's SC to the receiver
  have bound : ∀ y, σ4.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext = some sc := by
    have H : HT (fun s => s = σ3) (replyPush (Z := Unit) (specPtr t) (specPtr d) r true)
        (fun _ s => ∀ y, s.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext = some sc) := by
      unfold replyPush
      refine HT.bind (Q := fun a s => s = σ3 ∧ a = some sc) (fun s h x hx => ?_) fun a => ?_
      · subst h
        unfold getTcbObjRef at hx
        rw [threadGet_valA _ hkt3 hx]
        exact ⟨rfl, et⟩
      refine HT.bind (Q := fun b s => a = some sc ∧ b = none) (fun s h x hx => ?_) fun b => ?_
      · obtain ⟨rfl, ha⟩ := h
        unfold getTcbObjRef at hx
        rw [threadGet_valA _ hkd3 hx]
        exact ⟨ha, ed⟩
      refine HT.bind (Q := fun _ _ => a = some sc ∧ b = none) (fun _ h _ _ => h) fun _ => ?_
      refine HT.bind (Q := fun _ _ => a = some sc ∧ b = none) (fun _ h _ _ => h) fun _ => ?_
      intro s ⟨ha, hb⟩ x hx
      subst ha hb
      unfold NonDet.when at hx
      rw [if_pos (by simp)] at hx
      obtain ⟨u, -, hx⟩ := mem_bindA.1 hx
      exact donate_bindsA sc (specPtr d) u.2 trivial x hx
    exact H σ3 rfl _ m4
  intro x scp y n hx hscp hy ha _
  have e1 : scp = sc := Option.some.inj (hscp.symm.trans (bound x hx))
  subst e1
  obtain ⟨y0, hy0, er, em⟩ := RF.2.2 _ _ _ hy
  have a0 : scActive y0 = true := by unfold scActive at ha ⊢; rw [← em]; exact ha
  have rel := hRB xt scp y0 n hkt hsc hy0 a0 hrl
  unfold releasedSc
  unfold released at rel
  have eh : refillHd y = refillHd y0 := by unfold refillHd; rw [er]
  rw [RF.1, eh]
  exact rel


end

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
  {i : ObjRef} {M N : ObjRef → Prop} {th : TypedHeapA} {kb : U64} {σ : State Unit} {t d : U64} {e : ObjRef}
  {q : List ObjRef} {xt xd : Tcb} {f : Fault} {r : Option ObjRef} {a0 : ObjRef} {dd : ReceiverPayload}

/-- **`send_ipc` of a faulted sender to a waiting receiver**, up to the reply push or the sender's block. -/
theorem sendIpc_recv_faultA (hPl : PlaceA th kb) (sf : S) (hR : StateRelA th (L.mem sf) σ)
    (hV : SlotsValidA th (L.mem sf)) (htr : th d = some .tcb)
    (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool) (hf : xt.tcbFault = some f) (hMd : M (specPtr d))
    (hst : xd.tcbState = .blockedOnReceive a0 r dd) (Q : State Unit → Prop)
    (H : ∀ s1, SIKA i M N false σ s1 → ∀ x ∈ (((if (g = true ∨ gr = true) ∧ r ≠ none then
          replyPush (Z := Unit) (specPtr t) (specPtr d) (the r) cd
        else setThreadState (specPtr t) .inactive) >>= fun _ => do
          setThreadState (specPtr d) .running
          let destSc ← getTcbObjRef Tcb.tcbSchedContext (specPtr d)
          ifSporadicCurScTestRefillUnblockCheck destSc
          possibleSwitchTo (Z := Unit) (specPtr d)) s1).1, Q x.2) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1, Q x.2 := by
  intro x hx
  unfold sendIpc at hx
  rw [nd_bind_oneSc (getEndpoint_eq hk)] at hx
  cases blk <;> dsimp only at hx
  all_goals
    obtain ⟨y1, h1, hx⟩ := mem_bindA.1 hx
    have K1 : SIKA i M N false σ y1.2 := tcbEpDequeue_sikA (i := i) (M := M) (N := N) (don := false) _ e hMd σ y1 h1
    have T1 : TcbKeepA σ y1.2 := TKInst.pres σ y1 h1
    have F1 : SchedFrameA σ y1.2 := SPresInst.pres σ y1 h1
    obtain ⟨y2, h2, hx⟩ := mem_bindA.1 hx
    have e2 : y2 = (xd.tcbState, y1.2) := by
      unfold getThreadState at h2
      exact threadGet_valA _ (T1 _ _ hkd) h2
    subst e2
    dsimp only at hx
    rw [hst] at hx
    dsimp only at hx
    rw [nd_pure_bindSc] at hx
    obtain ⟨y3, h3, hx⟩ := mem_bindA.1 hx
    have K3 : SIKA i M N false y1.2 y3.2 :=
      doIpcTransfer_any_sikA hPl sf (hR.specSchedA F1.1) hV htr (T1 _ _ hkt) (T1 _ _ hkd) hal _ _ _
        (Or.inr ⟨f, hf⟩) y1.2 rfl y3 h3
    obtain ⟨y4, h4, hx⟩ := mem_bindA.1 hx
    have K4 : SIKA i M N false y3.2 y4.2 := by
      cases r with
      | none => exact (PresR.pure _ : PresR (SIKA i M N false) _) y3.2 y4 h4
      | some r => exact replyUnlinkTcb_sikA _ _ hMd y3.2 y4 h4
    obtain ⟨y5, h5, hx⟩ := mem_bindA.1 hx
    have e5 : y4.2 = y5.2 := by
      unfold getTcbObjRef at h5
      exact threadGet_eqPres _ _ y4.2 y5 h5
    have K : SIKA i M N false σ y5.2 := by
      rw [← e5]
      exact K1.trans (K3.trans K4)
    obtain ⟨y6, h6, hx⟩ := mem_bindA.1 hx
    obtain ⟨z, hz, gz⟩ := K.tcbF hkt
    have e6 : y6 = (some f, y5.2) := by
      have h := threadGet_valA Tcb.tcbFault hz h6
      rw [gz.fault, hf] at h
      exact h
    subst e6
    dsimp only at hx
    rw [if_pos (Or.inr (show some f ≠ none by simp))] at hx
    refine H y5.2 K x ?_
    split_ifs at hx ⊢ <;> exact hx

/-- **Without a reply push** (no grant, or no reply object at the receiver) every outcome is `SIKA` without donation
and leaves the faulted sender `Inactive`. -/
theorem sendIpc_recv_faultBlockA (hPl : PlaceA th kb) (sf : S) (hR : StateRelA th (L.mem sf) σ)
    (hV : SlotsValidA th (L.mem sf)) (htr : th d = some .tcb)
    (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool) (hf : xt.tcbFault = some f)
    (hMt : M (specPtr t)) (hMd : M (specPtr d)) (hNd : N (specPtr d)) (htd : specPtr t ≠ specPtr d)
    (hst : xd.tcbState = .blockedOnReceive a0 r dd) (hn : ¬ ((g = true ∨ gr = true) ∧ r ≠ none)) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1,
      SIKA i M N false σ x.2 ∧ StIs (specPtr t) .inactive x.2 := by
  refine sendIpc_recv_faultA (i := i) (M := M) (N := N) hPl sf hR hV htr hk hkt hkd hal blk call badge g gr cd hf hMd hst
    (fun s => SIKA i M N false σ s ∧ StIs (specPtr t) .inactive s) fun s1 K x hx => ?_
  rw [if_neg hn] at hx
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  have Ky : SIKA i M N false s1 y.2 := setThreadState_sikA (don := false) _ hMt _ (by intro h; cases h) s1 y hy
  have tailK : PresR (SIKA i M N false) (do
      setThreadState (specPtr d) .running
      let destSc ← getTcbObjRef Tcb.tcbSchedContext (specPtr d)
      ifSporadicCurScTestRefillUnblockCheck destSc
      possibleSwitchTo (Z := Unit) (specPtr d)) :=
    PresR.bind (setThreadState_sikA _ hMd _ (by intro h; cases h)) fun _ =>
      PresR.bind (eqPres_sikA (threadGet_eqPres _ _)) fun _ =>
        PresR.bind (refillCheck_sikA _) fun _ => possibleSwitchTo_sikA _ hNd
  exact ⟨K.trans (Ky.trans (tailK y.2 x hx)),
    faultTailStA (specPtr t) (specPtr d) .inactive htd y.2 (faultBlockStA (specPtr t) s1 trivial y hy) x hx⟩

/-- **With a reply push** every outcome leaves the faulted sender `BlockedOnReply`. -/
theorem sendIpc_recv_faultPushA (hPl : PlaceA th kb) (sf : S) (hR : StateRelA th (L.mem sf) σ)
    (hV : SlotsValidA th (L.mem sf)) (htr : th d = some .tcb)
    (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool) (hf : xt.tcbFault = some f) (hMd : M (specPtr d))
    (htd : specPtr t ≠ specPtr d) {rp : ObjRef} (hst : xd.tcbState = .blockedOnReceive a0 (some rp) dd)
    (hg : g = true ∨ gr = true) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1,
      StIs (specPtr t) (.blockedOnReply rp) x.2 := by
  refine sendIpc_recv_faultA (i := specPtr t) (M := fun _ => True) (N := fun _ => True) hPl sf hR hV htr hk hkt hkd
    hal blk call badge g gr cd hf trivial hst (fun s => StIs (specPtr t) (.blockedOnReply rp) s) fun s1 _ x hx => ?_
  rw [if_pos ⟨hg, by simp⟩] at hx
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  exact faultTailStA (specPtr t) (specPtr d) _ htd y.2 (faultPushStA (specPtr t) (specPtr d) rp cd s1 trivial y hy) x hx

end

end

end Fl4ProofsA64.P3.Sched
