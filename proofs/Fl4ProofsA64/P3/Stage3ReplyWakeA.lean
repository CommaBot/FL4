/-
P3 (aarch64, A64-P3 Stage 3, dispatch restore): **what a Reply leaves for the body end.**

* **`RepEndA σ σ'`**: the budget frame (`BLA`), `SwA`, and the current thread's state kept.
* `WakeEndA.ofRep`: from the caller's `Restart` and a `RepEndA` step, `WakeEndA`.
* `replyLive_blA` / `replyFault_blA`: the budget frame across the reply removal, the refill test, the transfer (or the
  fault reply) and the state write.
* **`replyTail_wakeA`**: the SC tail without the timeout send keeps the budget frame and leaves `SwA`, from a state
  with no pending switch.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcWakeA
import Fl4ProofsA64.P3.IpcScReplyTransferA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Classical

noncomputable section

/-- **What a Reply step leaves** (module docstring). -/
structure RepEndA (σ σ' : State Unit) : Prop where
  bl : BLA σ σ'
  sw : SwA σ'
  cur : ∀ y, σ'.kheap σ.curThread = some (.tcb y) → ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧ y.tcbState = x.tcbState

/-- **`WakeEndA` across the caller's `Restart` and a Reply** (module docstring). -/
theorem WakeEndA.ofRep {σ σ' : State Unit} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    (E : RepEndA { σ with kheap := Function.update σ.kheap σ.curThread (some (.tcb { x with tcbState := .restart })) } σ') :
    WakeEndA σ σ' := by
  refine ⟨PreO.trans (BLA.tcbW hk) E.bl, E.sw, fun _ y hy => Or.inr ?_⟩
  obtain ⟨z, hz, e⟩ := E.cur y hy
  have hz' : Function.update σ.kheap σ.curThread (some (.tcb { x with tcbState := .restart })) σ.curThread =
      some (.tcb z) := hz
  rw [Function.update_self] at hz'
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hz')
  exact e

theorem postpone_noSwA (p : ObjRef) : HT NoSwA (postpone (Z := Unit) p) (fun _ => NoSwA) := by
  have keep : ∀ σ σ' : State Unit, σ'.schedulerAction = σ.schedulerAction → NoSwA σ → NoSwA σ' :=
    fun σ σ' e h u c => h u (e ▸ c)
  unfold postpone
  refine HT.bind (Q := fun _ => NoSwA) (fun σ h r hr =>
    keep σ _ ((by unfold getScObjRef; tpres : TPres (getScObjRef (Z := Unit) SchedContext.scTcb p)) σ r hr).2.2.2.2.1 h)
    fun o => ?_
  refine HT.bind (Q := fun _ => NoSwA) (HT.assertOpt _ fun a _ σ h => h) fun t => ?_
  refine HT.bind (Q := fun _ => NoSwA) (tcbSchedAction_keep _ t NoSwA fun σ g h => h) fun _ => ?_
  refine HT.bind (Q := fun _ => NoSwA) ?_ fun _ => HT.modify _ fun σ h => h
  unfold tcbReleaseEnqueue
  refine HT.bind (Q := fun _ => NoSwA) (HT.gets _ fun σ h => h) fun q => ?_
  refine HT.bind (Q := fun _ => NoSwA) ?_ fun q' => ?_
  · intro σ hσ r hr
    unfold readyTimesAppend at hr
    obtain ⟨hs, -⟩ := orderedInsert_spec _ _ _ _ hr
    rw [hs]; exact hσ
  refine HT.bind (Q := fun _ => NoSwA) ?_ fun _ => ?_
  · unfold setReleaseQueue
    exact HT.modify _ fun σ h => h
  · exact HT.when (fun _ => HT.modify _ fun σ h => h) (fun _ σ h => h)

/-- **The SC tail without the timeout send** (module docstring). -/
theorem replyTail_wakeA {σ σ' : State Unit} {t : ObjRef} {x : Tcb} {fault : Option Fault}
    (hx : σ.kheap t = some (.tcb x)) (B : BoundActive t σ) (hns : NoSwA σ) (hto : ¬ ReplyTmoCondA σ t fault)
    (h : ((), σ') ∈ (replyTailSpecA t fault σ).1) : BKeepA σ σ' ∧ SwA σ' := by
  have same : σ' = σ → BKeepA σ σ' ∧ SwA σ' := fun e => by
    rw [e]; exact ⟨PreO.refl σ, fun u c => absurd c (hns u)⟩
  unfold replyTailSpecA at h
  obtain ⟨⟨o, s1⟩, a1, h⟩ := mem_bindA.1 h
  unfold getTcbObjRef at a1
  obtain ⟨eo, es1⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbSchedContext hx a1)
  rw [es1] at h
  simp only at h
  obtain ⟨⟨ts, s2⟩, a2, h⟩ := mem_bindA.1 h
  unfold getThreadState at a2
  obtain ⟨etst, es2⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbState hx a2)
  rw [es2] at h
  simp only at h
  unfold NonDet.when at h
  split_ifs at h with hg
  swap
  · exact same (Prod.mk.inj (show ((), σ') = ((), σ) from h)).2
  cases o with
  | none => exact absurd rfl hg.1
  | some p0 =>
    obtain ⟨⟨p, s3⟩, a3, h6⟩ := mem_bindA.1 h
    have e3 : (p, s3) = (p0, σ) := a3
    obtain ⟨e3a, e3b⟩ := Prod.mk.inj e3
    rw [e3a, e3b] at h6
    simp only at h6
    obtain ⟨⟨y, s4⟩, a4, h7⟩ := mem_bindA.1 h6
    have e4 : s4 = σ := (getSchedContext_eqPres p0 σ _ a4).symm
    obtain ⟨-, k, hk⟩ := getSchedContext_mem a4
    rw [e4] at h7
    simp only at h7
    obtain ⟨⟨now, s5⟩, a5, h8⟩ := mem_bindA.1 h7
    have e5 : s5 = σ := ((PresR.gets (R := @Eq (State Unit)) _) σ _ a5).symm
    have enow : now = σ.curTime := (Prod.mk.inj (show (now, s5) = (σ.curTime, σ) from a5)).1
    rw [e5] at h8
    simp only at h8
    split_ifs at h8 with hr
    · refine ⟨(show KPresB (possibleSwitchTo (Z := Unit) t) from KPresBInst.pres) σ _ h8, ?_⟩
      refine possibleSwitchTo_swRunA t σ ⟨fun u c => absurd c (hns u), fun z hz => ?_, B⟩ _ h8
      rw [hx] at hz
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
      rw [← etst]; exact hg.2
    · unfold replyLateSpecA at h8
      obtain ⟨⟨tc, s6⟩, a6, h9⟩ := mem_bindA.1 h8
      have e6 : (tc, s6) = (x, σ) := by
        have hg4 : getTcb t σ = some x := by simp [getTcb, readObject, hx]
        have := a6
        unfold NonDet.getsThe at this
        rw [hg4] at this
        exact this
      obtain ⟨e6a, e6b⟩ := Prod.mk.inj e6
      rw [e6a, e6b] at h9
      simp only at h9
      rw [if_neg (fun hc => hto ⟨x, p0, y, k, hx, eo.symm, etst ▸ hg.2, hk, enow ▸ hr, hc.1, hc.2⟩)] at h9
      refine ⟨(show KPresB (postpone (Z := Unit) p0) from KPresBInst.pres) σ _ h9, fun u c => ?_⟩
      exact absurd c (postpone_noSwA p0 σ hns _ h9 u)

/-- No pending switch at the state reached by moving only the caller `t`, which is not the switch target. -/
theorem noSw_midA {σ σ0 σ4 : State Unit} {i t : ObjRef} {M : ObjRef → Prop} {don : Bool}
    (S : SIKA i M (· = t) don σ0 σ4) (hact : σ0.schedulerAction = σ.schedulerAction) (hsw : NoSwA σ)
    (hnt : ∀ u, σ4.schedulerAction = .switchThread u → u ≠ t) : NoSwA σ4 := fun u e => by
  rcases S.act with a | a | ⟨y, hy, a⟩
  · rw [a, hact] at e; exact hsw u e
  · rw [a] at e; cases e
  · have e' := e
    rw [a] at e'
    injection e' with e'
    exact hnt u e (e' ▸ hy)

/-- A thread other than the movers keeps its state. -/
theorem curSt_midA {σ σ0 σ4 : State Unit} {i c : ObjRef} {M N : ObjRef → Prop} {don : Bool}
    (S : SIKA i M N don σ0 σ4) (hk : σ0.kheap c = σ.kheap c) (hM : ¬ M c) (y : Tcb)
    (hy : σ4.kheap c = some (.tcb y)) : ∃ x, σ.kheap c = some (.tcb x) ∧ y.tcbState = x.tcbState := by
  obtain ⟨z, hz, g⟩ := S.tcbB hy
  rw [hk] at hz
  exact ⟨z, hz, g.st.resolve_right fun h => hM h.1⟩

/-- **`RepEndA` of a Reply without the timeout send**: the prefix keeps the budget frame and moves only the caller
`t`, which is not the pending switch target; then the SC tail. -/
theorem RepEndA.ofTail {σ σ0 σ4 σ5 : State Unit} {i t : ObjRef} {don : Bool} {x : Tcb} {fault : Option Fault}
    (S : SIKA i (· = t) (· = t) don σ0 σ4) (hact : σ0.schedulerAction = σ.schedulerAction)
    (hcurk : σ0.kheap σ.curThread = σ.kheap σ.curThread) (hcur : t ≠ σ.curThread) (hsw : NoSwA σ)
    (hnt : ∀ u, σ4.schedulerAction = .switchThread u → u ≠ t) (bl : BLA σ σ4)
    (hx : σ4.kheap t = some (.tcb x)) (B : BoundActive t σ4) (hto : ¬ ReplyTmoCondA σ4 t fault)
    (h : ((), σ5) ∈ (replyTailSpecA t fault σ4).1) (hk : σ5.kheap = σ4.kheap) : RepEndA σ σ5 := by
  have ns : NoSwA σ4 := noSw_midA S hact hsw hnt
  obtain ⟨K, sw⟩ := replyTail_wakeA hx B ns hto h
  refine ⟨PreO.trans bl K.toBLA, sw, fun y hy => ?_⟩
  rw [hk] at hy
  exact curSt_midA S hcurk (fun c => hcur c.symm) y hy

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The budget frame across the live Reply up to the SC tail** (module docstring). -/
theorem replyLive_blA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S)
    {σ σ1 σ2 σ3 σ4 : State Unit} {sender t r : U64} {grant : Bool}
    (h1 : ((), σ1) ∈ (replyRemove (Z := Unit) (specPtr t) (specPtr r) σ).1)
    (h2 : ((), σ2) ∈ ((getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
      ifSporadicCurScTestRefillUnblockCheck) σ1).1)
    (hSt : StateRelA th (L.mem sf) σ2) (hSV : SlotsValidA th (L.mem sf)) (htr : th t = some .tcb)
    {xs y2 : Tcb} (hks : σ2.kheap (specPtr sender) = some (.tcb xs))
    (hky : σ2.kheap (specPtr t) = some (.tcb y2)) (hfs : xs.tcbFault = none)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (hal : ∀ rb, ipcBufOfA true y2 = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (h3 : ((), σ3) ∈ (doIpcTransfer (Z := Unit) (specPtr sender) none (0 : Badge) grant (specPtr t) σ2).1)
    (h4 : ((), σ4) ∈ (setThreadState (Z := Unit) (specPtr t) .running σ3).1) : BLA σ σ4 := by
  have B1 : BKeepA σ σ1 :=
    (show KPresB (replyRemove (Z := Unit) (specPtr t) (specPtr r)) from KPresBInst.pres) σ _ h1
  have B2 : BKeepA σ1 σ2 := (show KPresB (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
      ifSporadicCurScTestRefillUnblockCheck) by kbres) σ1 _ h2
  have B3 : BLA σ2 σ3 := (doIpcTransfer_blA hPl sf hSt hSV htr hks hky hfs hal none 0 grant hcaps σ2 rfl _ h3).2
  have B4 : BKeepA σ3 σ4 :=
    (show KPresB (setThreadState (Z := Unit) (specPtr t) .running) from KPresBInst.pres) σ3 _ h4
  exact PreO.trans B1.toBLA (PreO.trans B2.toBLA (PreO.trans B3 B4.toBLA))

end

/-- **The budget frame across the faulted Reply up to the SC tail** (module docstring). -/
theorem replyFault_blA {σ σ1 σ2 σ3 σ3c σ4 : State Unit} {t r : ObjRef}
    (h1 : ((), σ1) ∈ (replyRemove (Z := Unit) t r σ).1)
    (h2 : ((), σ2) ∈ ((getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t >>=
      ifSporadicCurScTestRefillUnblockCheck) σ1).1)
    {uc : UserContext}
    (h3 : ((), σ3) ∈ (asUser (Z := Unit) t (fun _ => ({((), uc)}, False)) σ2).1)
    (h3c : ((), σ3c) ∈ (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) t σ3).1)
    {ts : ThreadState} (h4 : ((), σ4) ∈ (setThreadState (Z := Unit) t ts σ3c).1) : BLA σ σ4 := by
  have B1 : BKeepA σ σ1 := (show KPresB (replyRemove (Z := Unit) t r) from KPresBInst.pres) σ _ h1
  have B2 : BKeepA σ1 σ2 := (show KPresB (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t >>=
      ifSporadicCurScTestRefillUnblockCheck) by kbres) σ1 _ h2
  have B3 : BKeepA σ2 σ3 := asUser_bkA t _ σ2 _ h3
  have B3c : BKeepA σ3 σ3c := threadSet_bkA _ t σ3 _ h3c
  have B4 : BKeepA σ3c σ4 := (show KPresB (setThreadState (Z := Unit) t ts) from KPresBInst.pres) σ3c _ h4
  exact (PreO.trans B1 (PreO.trans B2 (PreO.trans B3 (PreO.trans B3c B4)))).toBLA

end

end Fl4ProofsA64.P3.Sched
