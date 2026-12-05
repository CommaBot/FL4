/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **the body-end facts of `receive_ipc` from a waiting non-call sender without a
fault** that `BodyOKA` reads beyond the record: a pending switch is to a `schedulable` thread, and the last machine
time is kept.

* `possibleSwitchTo_swRunA`: `possible_switch_to` of a runnable target whose bound SC is active keeps `SwA`.
* `recvTail_swA`: the arm's tail (`set_thread_state sender Running`, `possible_switch_to sender`) from a state with no
  pending switch leaves `SwA`.
* `recvTailI_swA`: the tail for a call sender without a reply object (`set_thread_state sender Inactive`).
* **`recvSend_run_swA`**: every outcome of `specRecvSendA` is `SwA` and keeps `lastMachineTime`; with a reply object
  (`rep ≠ none`) the receiver has an SC, so nothing is donated.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvSendValidA
import Fl4ProofsA64.P3.Stage3RecvPreA
import Fl4ProofsA64.P3.Stage3ExitAtA
import Fl4ProofsA64.P3.Stage3SchedExitFrA
import Fl4ProofsA64.P3.DelThrTimeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- **`possible_switch_to` keeps `SwA`** for a runnable target whose bound SC (if any) is active: it makes the target
the pending one only when it has an SC and is outside the release queue. -/
theorem possibleSwitchTo_swRunA (target : ObjRef) :
    HT (fun σ => SwA σ ∧ RunT target σ ∧ BoundActive target σ) (possibleSwitchTo (Z := Unit) target)
      (fun _ σ => SwA σ) := by
  unfold Fl4SpecA64.possibleSwitchTo Fl4SpecA64.getTcbObjRef
  refine HT.bind (Q := fun scOpt σ => (SwA σ ∧ RunT target σ) ∧ (scOpt ≠ none → ActTcbA σ target))
    (HT.threadGet _ target fun σ hσ x hx => ⟨⟨hσ.1, hσ.2.1⟩, fun hne => ?_⟩) fun scOpt => ?_
  · cases hs : x.tcbSchedContext with
    | none => exact absurd hs hne
    | some sc => exact hσ.2.2 x sc hx hs
  refine HT.bind (Q := fun inq σ => ((SwA σ ∧ RunT target σ) ∧ (scOpt ≠ none → ActTcbA σ target)) ∧
      inq = inReleaseQueue target σ) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun inq => ?_
  refine HT.when (fun hc => ?_) (fun _ σ hσ => hσ.1.1.1)
  refine HT.mono (P := fun σ => SwA σ ∧ schedulable target σ = true) ?_ (fun σ hσ => ⟨hσ.1.1.1, ?_⟩)
    (fun _ _ h => h)
  swap
  · obtain ⟨x, sc, hx, hs, y, k, hy, ha⟩ := hσ.1.2 hc.1
    exact schedulable_ofA hx (hσ.1.1.2 x hx) hs hy (by simpa [scActive, activeSc] using ha)
      (fun m => hc.2 (by rw [hσ.2]; simp [inReleaseQueue, m]))
  refine HT.bind (Q := fun _ σ => SwA σ ∧ schedulable target σ = true) (HT.gets _ fun σ hσ => hσ) fun curDom => ?_
  refine HT.bind (Q := fun _ σ => SwA σ ∧ schedulable target σ = true)
    (HT.threadGet _ target fun σ hσ x hx => hσ) fun targetDom => ?_
  refine HT.bind (Q := fun _ σ => SwA σ ∧ schedulable target σ = true) (HT.gets _ fun σ hσ => hσ) fun action => ?_
  have enqT : HT (fun σ => SwA σ) (tcbSchedAction (Z := Unit) tcbSchedEnqueue target) (fun _ σ => SwA σ) :=
    tcbSchedAction_keep _ target (fun σ => SwA σ) (fun σ g h => h)
  refine HT.ite (fun _ => HT.mono enqT (fun σ h => h.1) (fun _ _ h => h)) (fun _ => ?_)
  refine HT.ite (fun _ => ?_) (fun _ => ?_)
  · exact HT.bind (Q := fun _ σ => SwA σ)
      (HT.mono resched_choose (fun _ _ => trivial) (fun _ σ h => swa_of_choose h)) fun _ => enqT
  · unfold Fl4SpecA64.setSchedulerAction
    exact HT.modify _ fun σ hσ t h => by
      injection h with e
      subst e
      exact hσ.2

/-- A non-donating `reply_push` keeps the times. -/
theorem replyPush_noDon_tmA (a b r : ObjRef) : TmPresA (replyPush (Z := Unit) a b r false) := by
  unfold replyPush
  refine PresR.bind (by tmres) (fun _ => PresR.bind (by tmres) fun _ => ?_)
  refine PresR.bind ?_ (fun _ => PresR.bind ?_ fun _ => ?_)
  · intro σ r' hr
    unfold setReplyObjRef updateSkObjRef setSimpleKo at hr
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
    have e1 : σ = y.2 := (getSimpleKo_eqPres _ _ : PresR (@Eq (State Unit)) (getSimpleKo KernelObject.reply r)) σ y hy
    obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
    have e2 : y.2 = z.2 := (show PresR (@Eq (State Unit)) (getObject (Z := Unit) r) by
      unfold getObject; exact PresR.getsThe _) y.2 z hz
    obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
    have e3 : z.2 = u.2 := (PresR.assert _ : PresR (@Eq (State Unit)) (NonDet.assert _)) z.2 u hu
    obtain ⟨v, hv, hr⟩ := mem_bindA.1 hr
    have e4 : u.2 = v.2 := (PresR.assert _ : PresR (@Eq (State Unit)) (NonDet.assert _)) u.2 v hv
    rw [e1, e2, e3, e4]
    exact setObject_tmA hr
  · unfold Fl4SpecA64.setThreadState Fl4SpecA64.setThreadStateAct; tmres
  · unfold Fl4Spec.NonDet.when
    rw [if_neg (by simp)]
    exact PresR.pure _

/-- **`SwA` across a non-donating step that wakes nobody**: the pending target does not move. -/
theorem swStepNDA {i : ObjRef} {M : ObjRef → Prop} {a b : State Unit} (R : SIKA i M (fun _ => False) false a b)
    (h : SwA a) (hp : ∀ u, a.schedulerAction = .switchThread u → ¬ M u) :
    SwA b ∧ ∀ u, b.schedulerAction = .switchThread u → a.schedulerAction = .switchThread u := by
  refine ⟨R.swA h hp (fun c => by cases c) (fun _ c => c.elim), fun u e => ?_⟩
  rcases R.act with c | c | ⟨_, c, -⟩
  · rw [← c]; exact e
  · rw [c] at e; cases e
  · exact c.elim

/-- **The arm's tail leaves `SwA`** from a state whose pending switch target is not the sender. -/
theorem recvTail_swA (d : ObjRef) :
    HT (fun σ => (FIA σ ∧ BAs [d] σ) ∧ (SwA σ ∧ ∀ u, σ.schedulerAction = .switchThread u → u ≠ d))
      (do setThreadState (Z := Unit) d .running
          possibleSwitchTo d)
      (fun _ σ => SwA σ) := by
  refine HT.bind (Q := fun _ σ => (FIA σ ∧ BAs [d] σ) ∧ (SwA σ ∧ StIs d .running σ))
    (HT.and (HT.mono (setThreadState_fia d .running rfl (BAs [d])
        (fun σ p x x' hx h1 h => h.tcbUpd hx h1) (fun σ a h => h.act a)) (fun _ h => h.1) (fun _ _ h => h)) ?_)
    fun _ => ?_
  · intro σ h r hr
    have R : SIKA σ.idleThread (· = d) (fun _ => False) false σ r.2 :=
      setThreadState_sikA (i := σ.idleThread) (M := (· = d)) (N := fun _ => False) (don := false) d rfl .running
        (fun c => by cases c) σ r hr
    refine ⟨(swStepNDA R h.2.1 h.2.2).1, ?_⟩
    unfold Fl4SpecA64.setThreadState at hr
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
    obtain ⟨x, -, e⟩ := threadSet_memA _ d hy
    have s : StIs d .running y.2 := by
      rw [e]
      intro z hz
      have : ({ x with tcbState := .running } : Tcb) = z := by simpa using hz
      rw [← this]
    rw [setThreadStateAct_eq] at hr
    have e : r = ((), stsAct y.2 d) := hr
    rw [e]
    exact fun z hz => s z (by rwa [stsAct_kheap] at hz)
  exact HT.mono (possibleSwitchTo_swRunA d)
    (fun σ h => ⟨h.2.1, fun x hx => by rw [h.2.2 x hx]; rfl,
      h.1.2 d (List.mem_singleton_self d)⟩) (fun _ _ h => h)

/-- **The tail for a call sender without a reply object leaves `SwA`**. -/
theorem recvTailI_swA (d : ObjRef) :
    HT (fun σ => SwA σ ∧ ∀ u, σ.schedulerAction = .switchThread u → u ≠ d) (setThreadState (Z := Unit) d .inactive)
      (fun _ σ => SwA σ) := by
  intro σ h r hr
  have R : SIKA σ.idleThread (· = d) (fun _ => False) false σ r.2 :=
    setThreadState_sikA (i := σ.idleThread) (M := (· = d)) (N := fun _ => False) (don := false) d rfl .inactive
      (fun c => by cases c) σ r hr
  exact (swStepNDA R h.1 h.2).1

/-- The last machine time is kept. -/
def LmKA (a b : State Unit) : Prop := b.machineState.lastMachineTime = a.machineState.lastMachineTime

instance : PreO LmKA where
  refl _ := rfl
  trans h1 h2 := h2.trans h1

/-- The frame of the message transfer with the time kept. -/
def UTmA (B : Word → Prop) (a b : State Unit) : Prop := UFrA B a b ∧ TmA a b

instance (B : Word → Prop) : PreO (UTmA B) where
  refl σ := ⟨PreO.refl σ, tmA_refl σ⟩
  trans h1 h2 := ⟨PreO.trans h1.1 h2.1, tmA_trans h1.2 h2.2⟩

theorem loadWord_mtmA (a : Word) : MTmA (loadWord a) := MTmA.ro fun ms x hx => by
  obtain ⟨y1, hy1, hx⟩ := hx
  have e1 : y1 = (ms.underlyingMemory, ms) := hy1
  subst e1
  obtain ⟨y2, hy2, hx⟩ := hx
  have e2 : y2 = ((), ms) := hy2.2
  subst e2
  rw [mem_pureA hx]

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 1000000 in
/-- **`do_ipc_transfer`** (both cases) keeps the last machine time (the fault branch). -/
theorem doIpcTransfer_fault_lmA {σ : State Unit} {snd rcv : ObjRef} {xs xr : Tcb}
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) {f : Fault}
    (hf : xs.tcbFault = some f) (ep : Option ObjRef) (badge : Badge) (grant : Bool) :
    ∀ x ∈ (doIpcTransfer (Z := Unit) snd ep badge grant rcv σ).1, LmKA σ x.2 := by
  have h : PresRC LmKA (· = σ) (doIpcTransfer (Z := Unit) snd ep badge grant rcv) := by
    refine doIpcTransfer_fault_genA hks hkr hf ep badge grant ?_
    refine doFaultTransfer_genA (fun a b e => e ▸ PreO.refl a)
      (fun t g σ0 r hr => (asUser_tmA t g σ0 r hr).2.1) (fun p σ0 r hr => ?_) _ _ _ _
      (fun _ _ _ _ => rfl) (fun rb _ k _ v σ0 r hr =>
        ((show NdTmA (storeWordOffs (Z := Unit) rb k v) by unfold storeWordOffs; tm) σ0 r hr).2.1)
    have tm : TmPresA (schedContextUpdateConsumed (Z := Unit) p) := by
      unfold schedContextUpdateConsumed; tmres
    exact (tm σ0 r hr).lmt
  exact fun x hx => h σ rfl x hx

/-- **`SwA` and the last machine time across the `SendEP` arm of `receive_ipc`** (module docstring). -/
theorem recvSend_run_swA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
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
    (hI : SchedValidA σ) (hD : RqDomPrio σ) (hsw : SwA σ)
    (hpt : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr t ∧ u ≠ specPtr sd) :
    ∀ x ∈ (specRecvSendA (specPtr t) e rep (specPtr sd :: q) σ).1,
      SwA x.2 ∧ x.2.machineState.lastMachineTime = σ.machineState.lastMachineTime := by
  have hFI : FIA σ := SchedValidA.toFIA hI
  have hBA : BAs [specPtr sd] σ := fun u hu x sc ex hs' => by
    obtain rfl := List.mem_singleton.1 hu
    have : x = xs := KernelObject.tcb.inj (Option.some.inj (ex.symm.trans hks))
    subst this
    exact ⟨x, sc, ex, hs', hFI.1.blk _ x sc ex (by rw [hst]; rfl) hs'⟩
  have nsw : ∀ s1, SIKA σ.idleThread (fun o => o = specPtr t ∨ o = specPtr sd) (fun _ => False) false σ s1 →
      SwA s1 ∧ ∀ u, s1.schedulerAction = .switchThread u → u ≠ specPtr sd := fun s1 k => by
    have g := swStepNDA k hsw (fun u e c => by rcases c with c | c; exacts [(hpt u e).1 c, (hpt u e).2 c])
    exact ⟨g.1, fun u e => (hpt u (g.2 u e)).2⟩
  intro x hx
  unfold specRecvSendA at hx
  rw [nd_bind_one (assert_true (by simp) σ), nd_pure_bind'] at hx
  rw [show the (specPtr sd :: q).head? = specPtr sd from rfl] at hx
  revert x hx
  refine HT.atA (P := fun σ' => σ' = σ)
    (Q := fun s => SwA s ∧ s.machineState.lastMachineTime = σ.machineState.lastMachineTime) ?_ rfl
  refine HT.bind (Q := fun _ s1 => FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr sd] s1 ∧ TcbKeepA σ s1 ∧
      SchedFrameA σ s1 ∧ SIKA σ.idleThread (fun o => o = specPtr t ∨ o = specPtr sd) (fun _ => False) false σ s1 ∧ LmKA σ s1)
    (fun σ' h z hz => ?_) fun _ => ?_
  · subst σ'
    have h1 := (HT.ofTC' (by unfold tcbEpDequeue; tpres) (by unfold tcbEpDequeue; cpres) (BAs [specPtr sd])
      (fun _ _ k h => h.ofTKeep k) :
      HT _ (tcbEpDequeue (Z := Unit) (specPtr sd) e) _) σ ⟨hFI, hD, hBA⟩ z hz
    exact ⟨h1.1, h1.2.1, h1.2.2, TKInst.pres σ z hz, SPresInst.pres σ z hz, tcbEpDequeue_sikA _ _ (Or.inr rfl) σ z hz,
      ((show NdTmA (tcbEpDequeue (Z := Unit) (specPtr sd) e) by unfold tcbEpDequeue; tm) σ z hz).2.1⟩
  refine HT.bind (Q := fun rs s1 => (FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr sd] s1 ∧ TcbKeepA σ s1 ∧
      SchedFrameA σ s1 ∧ SIKA σ.idleThread (fun o => o = specPtr t ∨ o = specPtr sd) (fun _ => False) false σ s1 ∧ LmKA σ s1) ∧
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
  have hS : SIKA σ.idleThread (fun o => o = specPtr t ∨ o = specPtr sd) (fun _ => False) false σ' u.2 :=
    doIpcTransfer_any_sikA hPl sf (hR.specSchedA h.2.2.2.2.1.1) hV htr (h.2.2.2.1 _ _ hks)
      (h.2.2.2.1 _ _ hkt) hal _ _ _ hcase σ' rfl u hu
  have hSt : ∀ rb, ipcBufOfA true xt = some rb → ∀ x < 128, ∀ v,
      PresR (UTmA (BufBytesA (ipcBufOfA true xt))) (storeWordOffs (Z := Unit) rb x v) := by
    intro rb erb x hx v σ0 r hr
    have a : UFrA (BufBytesA (ipcBufOfA true xt)) σ0 r.2 := by
      rw [erb]; exact storeWordOffs_ufrA rb hx v σ0 r hr
    exact ⟨a, (show NdTmA (storeWordOffs (Z := Unit) rb x v) by unfold storeWordOffs; tm) σ0 r hr⟩
  have hLm : LmKA σ' u.2 := by
   rcases hcase with ⟨hf, hcaps⟩ | ⟨f, hf⟩
   swap
   · exact doIpcTransfer_fault_lmA (h.2.2.2.1 _ _ hks) (h.2.2.2.1 _ _ hkt) hf _ _ _ u hu
   exact (doIpcTransfer_genA (R := UTmA (BufBytesA (ipcBufOfA true xt))) (fun _ _ h => h.1)
    (fun t f σ0 r hr => ⟨PresR.ufrA (asUser_presA t f) σ0 r hr, asUser_tmA t f σ0 r hr⟩)
    (fun a σ0 r hr => ⟨PresR.ufrA (doMachineOp_presA _ (loadWord_keepA a)) σ0 r hr,
      doMachineOp_mtmA (loadWord_mtmA a) σ0 r hr⟩)
    (rbo := ipcBufOfA true xt) hSt hPl sf (hR.specSchedA h.2.2.2.2.1.1) hV htr (h.2.2.2.1 _ _ hks)
    (h.2.2.2.1 _ _ hkt) rfl hf hal _ _ _ hcaps σ' rfl u hu).2.2.1
  have hNF : FaultIsA (specPtr sd) xs.tcbFault u.2 := FaultIsA.sik (fun x hx => by
    rw [h.2.2.2.1 _ _ hks] at hx
    have : xs = x := KernelObject.tcb.inj (Option.some.inj hx)
    rw [← this]) hS
  revert z hz2
  let K : State Unit → Prop := fun s1 => (FIA s1 ∧ BAs [specPtr sd] s1) ∧
    SIKA σ.idleThread (fun o => o = specPtr t ∨ o = specPtr sd) (fun _ => False) false σ s1 ∧ FaultIsA (specPtr sd) xs.tcbFault s1 ∧ LmKA σ s1
  refine HT.atA (P := K)
    (Q := fun s => SwA s ∧ s.machineState.lastMachineTime = σ.machineState.lastMachineTime) ?_
    ⟨⟨h.1.ofTKeep hT.1, h.2.2.1.ofTKeep hT.1⟩, h.2.2.2.2.2.1.trans hS, hNF, PreO.trans h.2.2.2.2.2.2 hLm⟩
  refine HT.bind (Q := fun _ s1 => K s1) (fun s1 h z hz => by
      have e : z.2 = s1 := ((threadGet_eqPres _ _) s1 z hz).symm
      rw [e]; exact h) fun scOpt => ?_
  refine HT.bind (Q := fun _ s1 => K s1) (fun s1 h z hz => ?_) fun _ => ?_
  · have a := (HT.ofTPres (by unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck; tpres)
      (BAs [specPtr sd]) (fun _ _ k h => h.ofTKeep k) :
      HT _ (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) scOpt) _) s1 ⟨h.1.1, h.1.2⟩ z hz
    have b := refillCheckAssert_sikA (i := σ.idleThread) (M := fun o => o = specPtr t ∨ o = specPtr sd) (N := fun _ => False) (don := false)
      scOpt s1 z hz
    have c : LmKA s1 z.2 :=
      ((TmInst.pres : TmPresA (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) scOpt)) s1 z hz).lmt
    exact ⟨⟨a.1, a.2⟩, h.2.1.trans b, h.2.2.1.sik b, PreO.trans h.2.2.2 c⟩
  refine HT.bind (Q := fun fault s1 => (((FIA s1 ∧ BAs [specPtr sd] s1) ∧
      (SwA s1 ∧ ∀ u, s1.schedulerAction = .switchThread u → u ≠ specPtr sd) ∧ LmKA σ s1) ∧
      SIKA σ.idleThread (fun o => o = specPtr t ∨ o = specPtr sd) (fun _ => False) false σ s1) ∧ fault = xs.tcbFault)
    (HT.threadGet _ (specPtr sd) fun s1 h x hx => ⟨⟨⟨h.1, nsw s1 h.2.1, h.2.2.2⟩, h.2.1⟩, h.2.2.1 x hx⟩) fun fault => ?_
  intro s1 ⟨⟨hFB, hK1⟩, ef⟩ z hz
  subst ef
  by_cases hrun : dd.senderIsCall = false ∧ xs.tcbFault = none
  · rw [if_neg (by simp [hrun.1, hrun.2])] at hz
    have tl : PresR LmKA (setThreadState (Z := Unit) (specPtr sd) .running >>= fun _ =>
        possibleSwitchTo (specPtr sd)) :=
      PresR.bind (fun σ0 r hr => ((show TmPresA (setThreadState (Z := Unit) (specPtr sd) .running) by
        unfold Fl4SpecA64.setThreadState Fl4SpecA64.setThreadStateAct; tmres) σ0 r hr).lmt)
        (fun _ σ0 r hr => ((TmInst.pres : TmPresA (possibleSwitchTo (Z := Unit) (specPtr sd))) σ0 r hr).lmt)
    exact ⟨recvTail_swA (specPtr sd) s1 ⟨hFB.1, hFB.2.1⟩ z hz, (tl s1 z hz).trans hFB.2.2⟩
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
      have K2 : SIKA σ.idleThread (fun o => o = specPtr t ∨ o = specPtr sd) (fun _ => False) false σ z.2 :=
        hK1.trans (replyPush_noDon_sikA (i := σ.idleThread) (M := fun o => o = specPtr t ∨ o = specPtr sd) (N := fun _ => False) _ _ _ (Or.inr rfl)
          s1 z hz)
      have tm : TmPresA (replyPush (Z := Unit) (specPtr sd) (specPtr t) r false) := replyPush_noDon_tmA _ _ _
      have tl : LmKA s1 z.2 := (tm s1 z hz).lmt
      exact ⟨(nsw z.2 K2).1, tl.trans hFB.2.2⟩
    · rw [if_neg hg] at hz
      have tl : PresR LmKA (setThreadState (Z := Unit) (specPtr sd) .inactive) := fun σ0 r hr =>
        ((show TmPresA (setThreadState (Z := Unit) (specPtr sd) .inactive) by
          unfold Fl4SpecA64.setThreadState Fl4SpecA64.setThreadStateAct; tmres) σ0 r hr).lmt
      exact ⟨recvTailI_swA (specPtr sd) s1 hFB.2.1 z hz, (tl s1 z hz).trans hFB.2.2⟩

end

end

end Fl4ProofsA64.P3.Sched
