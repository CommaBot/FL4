/-
P3 (aarch64, A64-P3 Stage 3, dispatch restore): **`BodyEndA` from the current thread's SC binding**.

`BodyOKA.owner` asks that the thread bound to the current SC be outside the release queue while time is consumed. The
record at the body's end state gives it once the current thread is still bound to the current SC (`CurBA`): the
binding's back link (`ScInvA.back`) names the current thread as the SC's thread, and `ZeroConsA` keeps that thread out
of the release queue while time is consumed. So an arm owes the scalars, the current SC's refills, `SwA`, the current
thread's state on a resume and `CurBA`, and no release-queue fact.

* `BodyEndA.ofCurBA`: `BodyEndA` from those facts, the record's `ScInvA` and `ZeroConsA` at the end state.
* `CurBN d`: `CurBA` with the current thread other than `d`. It survives `TPres` steps, steps keeping the heap and the
  two current pointers, a TCB write to `d`, `set_thread_state d`, `postpone`, `sched_context_resume`,
  `maybe_donate_sc d` (it donates only to a thread without an SC, from an SC without a thread), the bound receiver's
  `cancel_ipc`, and the wake tail.
* **`sendSignal_curBA`**: `send_signal` keeps `CurBA` when the current thread is runnable (the woken thread is
  blocked, so it is another one).
* **`BodyEndA.ofSignalA`** (the woken-receiver shape of the Notification send arms): the caller's `Restart` and one
  `send_signal` end in `BodyEndA`, given the record's `ScInvA` / `ZeroConsA` at the end state (`BKeepA` from
  `sendSignal_bkA`, `SwA` from `sendSignal_swa`, the caller's state from `sendSignal_ctStMA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbBodyA
import Fl4ProofsA64.P3.Stage3SigSwA
import Fl4ProofsA64.P3.Stage3SchedExitFrA
import Fl4ProofsA64.P3.Stage3SigBudgetA
import Fl4ProofsA64.P3.Stage3KEntryBudgetA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

/-- The current thread is bound to the current SC. -/
def CurBA (σ : State Unit) : Prop :=
  ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧ x.tcbSchedContext = some σ.curSc

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}

/-- **`BodyEndA` from the current thread's binding** (module docstring). -/
theorem BodyEndA.ofCurBA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hinv : ScInvA m σ') (hzc : ZeroConsA σ') (hsw : SwA σ') (htime : σ'.curTime = σ.curTime)
    (hlast : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hcur : σ'.curThread = σ.curThread) (hcsc : σ'.curSc = σ.curSc) (hcon : σ'.consumedTime = σ.consumedTime)
    (hobj : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) → ∃ y, σ.kheap σ.curSc = some (.schedContext y k) ∧
      y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax)
    (hb : CurBA σ')
    (hrun : σ'.schedulerAction = .resumeCurThread → ∀ x, σ'.kheap σ.curThread = some (.tcb x) →
      x.tcbState = .running ∨ x.tcbState = .restart) : BodyEndA σ σ' m := by
  have hd : ∀ y' y : SchedContext, y'.scRefills = y.scRefills → refillHd y' = refillHd y := fun y' y e => by
    unfold refillHd; rw [e]
  have ha : ∀ y' y : SchedContext, y'.scRefillMax = y.scRefillMax → scActive y' = scActive y := fun y' y e => by
    unfold scActive; rw [e]
  refine ⟨⟨⟨?_, fun y' k hk _ _ => ?_, fun h x hx => ?_⟩, hsw, fun h => ?_, fun y' k hk _ _ hc0 o ho => ?_⟩, hcur⟩
  · have := J.validTime
    unfold ValidMachineTimeA at this ⊢
    rw [htime, hlast]; exact this
  · rw [hcsc] at hk
    obtain ⟨y, hy, e1, e2⟩ := hobj y' k hk
    constructor
    · intro z j hz
      rw [hcsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      exact J.offReady y k hy
    · intro hpos z j hz hactive
      rw [hcsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      rw [hcon] at hpos
      refine J.offOK hpos y k hy fun h => ?_
      rw [← ha _ _ e2]; exact hactive (hcsc ▸ h)
  · rcases hrun h x (hcur ▸ hx) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [hcsc] at h ⊢; exact J.curScNotIdle h
  · obtain ⟨xb, hxb, hbs⟩ := hb
    obtain ⟨y, j, hy, hyt⟩ := hinv.back _ _ _ hxb hbs
    rw [hk] at hy
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy)
    rw [hyt] at ho
    rw [← Option.some.inj ho]
    exact fun hm => hc0 (hzc _ _ hxb hbs hm)

end

/-! ## `CurBA` across the signal -/

/-- `CurBA`, and the current thread is not `d`. -/
def CurBN (d : ObjRef) (σ : State Unit) : Prop := CurBA σ ∧ σ.curThread ≠ d

theorem CurBN.congr {d : ObjRef} {σ σ' : State Unit} (h : CurBN d σ) (hk : σ'.kheap = σ.kheap)
    (hc : σ'.curThread = σ.curThread) (hs : σ'.curSc = σ.curSc) : CurBN d σ' := by
  obtain ⟨⟨x, hx, hb⟩, ne⟩ := h
  exact ⟨⟨x, by rw [hk, hc]; exact hx, by rw [hs]; exact hb⟩, by rw [hc]; exact ne⟩

theorem CurBN.tkeep {d : ObjRef} {σ σ' : State Unit} (k : TKeepA σ σ') (h : CurBN d σ) : CurBN d σ' := by
  obtain ⟨⟨x, hx, hb⟩, ne⟩ := h
  obtain ⟨ec, -, -, -, -, -, kf, -, es⟩ := k
  obtain ⟨x', hx', e⟩ := kf _ x hx
  exact ⟨⟨x', by rw [ec]; exact hx', by rw [e, es]; exact hb⟩, by rw [ec]; exact ne⟩

theorem HT.curbT {α : Type} {m : SMonad Unit α} (h : TPres m) (d : ObjRef) : HT (CurBN d) m (fun _ => CurBN d) :=
  fun σ hσ r hr => hσ.tkeep (h σ r hr)

/-- A step keeping the heap and the current thread and SC keeps `CurBN d`. -/
theorem HT.curbK {α : Type} {m : SMonad Unit α} (d : ObjRef)
    (h : ∀ σ r, r ∈ (m σ).1 → r.2.kheap = σ.kheap ∧ r.2.curThread = σ.curThread ∧ r.2.curSc = σ.curSc) :
    HT (CurBN d) m (fun _ => CurBN d) :=
  fun σ hσ r hr => let e := h σ r hr; hσ.congr e.1 e.2.1 e.2.2

/-- A scheduler step (`SfKeepA` and `BKeepA`) keeps `CurBN d`. -/
theorem HT.curbS {α : Type} {m : SMonad Unit α} (d : ObjRef) (h1 : SfPresA m) (h2 : KPresB m) :
    HT (CurBN d) m (fun _ => CurBN d) :=
  HT.curbK d fun σ r hr => ⟨(h1 σ r hr).kh, (h2 σ r hr).ct, (h2 σ r hr).csc⟩

theorem threadSet_curb (d : ObjRef) (f : Tcb → Tcb) : HT (CurBN d) (threadSet (Z := Unit) f d) (fun _ => CurBN d) :=
  fun σ hσ r hr => by
    obtain ⟨x, hx, e⟩ := threadSet_spec hr
    obtain ⟨⟨y, hy, hb⟩, ne⟩ := hσ
    rw [e]
    exact ⟨⟨y, by simpa [Function.update_of_ne ne] using hy, hb⟩, ne⟩

theorem setThreadState_curb (d : ObjRef) (ts : ThreadState) :
    HT (CurBN d) (setThreadState (Z := Unit) d ts) (fun _ => CurBN d) := by
  unfold setThreadState setThreadStateAct
  refine HT.bind (Q := fun _ => CurBN d) (threadSet_curb d _) fun _ => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.gets _ fun σ h => h) fun cur => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.gets _ fun σ h => h) fun act => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.gets _ fun σ h => h) fun sch => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h)
  unfold setSchedulerAction
  exact HT.modify _ fun σ h => h.congr rfl rfl rfl

theorem postpone_curb (d p : ObjRef) : HT (CurBN d) (postpone (Z := Unit) p) (fun _ => CurBN d) := by
  unfold postpone
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by unfold getScObjRef; tpres) d) fun o => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.assertOpt _ fun a _ σ h => h) fun t => ?_
  refine HT.bind (Q := fun _ => CurBN d) (tcbSchedAction_keep _ t (CurBN d) fun σ g h => h.congr rfl rfl rfl)
    fun _ => ?_
  refine HT.bind (Q := fun _ => CurBN d) ?_ fun _ => HT.modify _ fun σ h => h.congr rfl rfl rfl
  unfold tcbReleaseEnqueue
  refine HT.bind (Q := fun _ => CurBN d) (HT.gets _ fun σ h => h) fun q => ?_
  refine HT.bind (Q := fun _ => CurBN d) ?_ fun q' => ?_
  · intro σ hσ r hr
    unfold readyTimesAppend at hr
    obtain ⟨hs, -⟩ := orderedInsert_spec _ _ _ _ hr
    rw [hs]; exact hσ
  refine HT.bind (Q := fun _ => CurBN d) ?_ fun _ => ?_
  · unfold setReleaseQueue
    exact HT.modify _ fun σ h => h.congr rfl rfl rfl
  · exact HT.when (fun _ => HT.modify _ fun σ h => h.congr rfl rfl rfl) (fun _ σ h => h)

theorem schedContextResume_curb (d p : ObjRef) :
    HT (CurBN d) (schedContextResume (Z := Unit) p) (fun _ => CurBN d) := by
  unfold schedContextResume
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by unfold getSchedContext; tpres) d) fun sc => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.assertOpt _ fun a _ σ h => h) fun t => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.gets _ fun σ h => h) fun sched => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h)
  refine HT.bind (Q := fun _ => CurBN d) (HT.threadGet _ t fun σ h x hx => h) fun ts => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by unfold getScRefillReady; tpres) d) fun ready => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by unfold getScRefillSufficient; tpres) d) fun suf => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h)
  refine HT.bind (Q := fun _ => CurBN d) (HT.threadGet _ t fun σ h x hx => h) fun dom => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.threadGet _ t fun σ h x hx => h) fun prio => ?_
  refine HT.bind (Q := fun _ => CurBN d) ?_ fun q => ?_
  · unfold getTcbQueue
    exact HT.bind (Q := fun _ => CurBN d) (HT.gets _ fun σ h => h) fun qs => HT.pure _ fun σ h => h
  refine HT.bind (Q := fun _ => CurBN d) (HT.assert fun _ σ h => h) fun _ => ?_
  exact postpone_curb d p

/-- `maybe_donate_sc d` keeps `CurBN d`: it donates an SC without a thread, to `d`. -/
theorem maybeDonateSc_curb (d n : ObjRef) : HT (CurBN d) (maybeDonateSc (Z := Unit) d n) (fun _ => CurBN d) := by
  unfold maybeDonateSc
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by unfold getTcbObjRef; tpres) d) fun scOpt => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h)
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by unfold getNtfnObjRef getSkObjRef; tpres) d) fun nsc => ?_
  cases nsc with
  | none => exact HT.pure () (fun σ h => h)
  | some p =>
    show HT _ ((do let scTcb ← getScObjRef SchedContext.scTcb p
                   NonDet.when (scTcb = none) (do schedContextDonate p d; schedContextResume p))) _
    refine HT.bind (Q := fun o σ => CurBN d σ ∧ (o = none → ∀ y k, σ.kheap p = some (.schedContext y k) → y.scTcb = none))
      ?_ fun o => ?_
    · intro σ hσ r hr
      obtain ⟨e, y, k, hk, hv⟩ := getScObjRef_mem hr
      obtain ⟨a, s'⟩ := r
      simp only at e hv ⊢
      subst e
      refine ⟨hσ, fun hn y' k' hk' => ?_⟩
      rw [hk] at hk'
      have := Option.some.inj hk'
      injection this with e1 e2
      subst e1
      rw [← hv]; exact hn
    refine HT.when (fun hn => ?_) (fun _ σ h => h.1)
    refine HT.bind (Q := fun _ => CurBN d) ?_ fun _ => schedContextResume_curb d p
    intro σ hσ r hr
    unfold schedContextDonate at hr
    obtain ⟨⟨fromOpt, σ1⟩, h1, h2⟩ := mem_bindA.1 hr
    obtain ⟨e1, y, k, hk, hv⟩ := getScObjRef_mem h1
    have e1' : σ1 = σ := e1
    have hnone : fromOpt = none := by
      have : fromOpt = y.scTcb := hv
      rw [this]; exact hσ.2 hn y k hk
    rw [e1'] at h2
    obtain ⟨⟨u, σ2⟩, h3, h4⟩ := mem_bindA.1 h2
    have e3 : ((u, σ2) : Unit × State Unit) = ((), σ) := by
      unfold NonDet.when at h3
      rw [if_neg (by simp [hnone])] at h3
      exact h3
    have hσ2 : σ2 = σ := (Prod.mk.inj e3).2
    rw [hσ2] at h4
    obtain ⟨⟨u2, σ3⟩, h5, h6⟩ := mem_bindA.1 h4
    have h5' : (u2, σ3) ∈ (setScObjRef (Z := Unit) scTcbUpdate p (some d) σ).1 := h5
    have k3 : TKeepA σ σ3 := (by tpres : TPres (setScObjRef (Z := Unit) scTcbUpdate p (some d))) σ _ h5'
    exact threadSet_curb d _ σ3 (hσ.1.tkeep k3) r h6

theorem replyUnlinkTcb_curb (d r : ObjRef) : HT (CurBN d) (replyUnlinkTcb (Z := Unit) d r) (fun _ => CurBN d) := by
  unfold replyUnlinkTcb
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by tpres) d) fun _ => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by tpres) d) fun _ => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by tpres) d) fun _ => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by tpres) d) fun _ => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by tpres) d) fun _ => ?_
  exact setThreadState_curb d _

theorem cancelIpcRecv_curb (d : ObjRef) :
    HT (fun σ => CurBN d σ ∧ RecvSt d σ) (cancelIpc (Z := Unit) d) (fun _ => CurBN d) := by
  unfold cancelIpc
  refine HT.bind (Q := fun st σ => CurBN d σ ∧ ∃ ep rp q, st = .blockedOnReceive ep rp q) ?_ fun st => ?_
  · show HT _ (threadGet (Z := Unit) Tcb.tcbState d) _
    exact HT.threadGet _ d fun σ hσ x hx => ⟨hσ.1, hσ.2 x hx⟩
  refine HT.bind (Q := fun _ σ => CurBN d σ ∧ ∃ ep rp q, st = .blockedOnReceive ep rp q)
    (fun σ hσ r hr => ⟨threadSet_curb d _ σ hσ.1 r hr, hσ.2⟩) fun _ => ?_
  cases st with
  | blockedOnReceive ep rp q =>
    dsimp only
    refine HT.mono (P := CurBN d) (Q := fun _ => CurBN d) ?_ (fun σ h => h.1) (fun _ _ h => h)
    unfold blockedCancelIpc getBlockingObject
    refine HT.bind (Q := fun _ => CurBN d) (HT.assertOpt _ fun a _ σ h => h) fun p => ?_
    refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by unfold tcbEpDequeue; tpres) d) fun _ => ?_
    cases rp with
    | none => exact setThreadState_curb d _
    | some r =>
      dsimp only
      exact HT.bind (Q := fun _ => CurBN d) (replyUnlinkTcb_curb d r) fun _ => setThreadState_curb d _
  | _ => exact fun σ hσ _ _ => absurd hσ.2 (by rintro ⟨ep, rp, q, h⟩; cases h)

/-- The wake-up tail of `update_waiting_ntfn` and the bound-thread arm keeps `CurBN d`. -/
theorem wakeTail_curb (d n : ObjRef) (badge : Badge) :
    HT (CurBN d)
      (do setThreadState (Z := Unit) d .running
          asUser d (setRegister badge_register badge)
          maybeDonateSc d n
          let sched ← NonDet.gets (schedulable d)
          NonDet.when sched <| possibleSwitchTo d
          let scopt ← getTcbObjRef Tcb.tcbSchedContext d
          ifSporadicCurScTestRefillUnblockCheck scopt)
      (fun _ => CurBN d) := by
  refine HT.bind (Q := fun _ => CurBN d) (setThreadState_curb d _) fun _ => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by tpres) d) fun _ => ?_
  refine HT.bind (Q := fun _ => CurBN d) (maybeDonateSc_curb d n) fun _ => ?_
  refine HT.bind (Q := fun _ => CurBN d) (HT.gets _ fun σ h => h) fun sched => ?_
  refine HT.bind (Q := fun _ => CurBN d) ?_ fun _ => ?_
  · exact HT.when (fun _ => HT.curbS d (inferInstance : SfKInst (possibleSwitchTo (Z := Unit) d)).pres
      (inferInstance : KPresBInst (possibleSwitchTo (Z := Unit) d)).pres) (fun _ σ h => h)
  refine HT.bind (Q := fun _ => CurBN d) (HT.curbT (by unfold getTcbObjRef; tpres) d) fun _ => ?_
  exact HT.curbT (by unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres) d

/-- A runnable thread is not a blocked one. -/
theorem curBN_of_blocked {d : ObjRef} {σ : State Unit} (h : CurBA σ)
    (hr : ∀ x, σ.kheap σ.curThread = some (.tcb x) → runnable x.tcbState = true)
    (hb : ∀ x, σ.kheap d = some (.tcb x) → runnable x.tcbState ≠ true) : CurBN d σ := by
  refine ⟨h, fun e => ?_⟩
  obtain ⟨x, hx, -⟩ := h
  exact hb x (e ▸ hx) (hr x hx)

/-- **`send_signal` keeps `CurBA`** of a runnable current thread (module docstring). -/
theorem sendSignal_curBA (n : ObjRef) (badge : Badge) :
    HT (fun σ => CurBA σ ∧ (∀ x, σ.kheap σ.curThread = some (.tcb x) → runnable x.tcbState = true) ∧ SigQ n σ)
      (sendSignal (Z := Unit) n badge) (fun _ => CurBA) := by
  unfold sendSignal
  let P : State Unit → Prop := fun σ =>
    CurBA σ ∧ (∀ x, σ.kheap σ.curThread = some (.tcb x) → runnable x.tcbState = true) ∧ SigQ n σ
  refine HT.bind (Q := fun ntfn σ => P σ ∧ σ.kheap n = some (.notification ntfn)) ?_ fun ntfn => ?_
  · intro σ hσ r hr
    obtain ⟨hk, hs⟩ := getNotification_mem hr
    obtain ⟨a, s'⟩ := r
    simp only at hk hs ⊢
    subst hs
    exact ⟨hσ, hk⟩
  have ns : ∀ (o : Notification), HT (fun σ => P σ ∧ σ.kheap n = some (.notification ntfn))
      (setNotification (Z := Unit) n o) (fun _ => CurBA) := fun o σ hσ r hr => by
    have k := (by tpres : TPres (setNotification (Z := Unit) n o)) σ r hr
    obtain ⟨⟨⟨x, hx, hb⟩, -⟩, -⟩ := hσ
    obtain ⟨ec, -, -, -, -, -, kf, -, es⟩ := k
    obtain ⟨x', hx', e⟩ := kf _ x hx
    exact ⟨x', by rw [ec]; exact hx', by rw [e, es]; exact hb⟩
  rcases ntfn with ⟨o, bt, nsc⟩
  cases o with
  | idleNtfn =>
    cases bt with
    | none => exact ns _
    | some tcb =>
      dsimp only
      refine HT.bind (Q := fun st σ => (P σ ∧
          σ.kheap n = some (.notification { ntfnObj := .idleNtfn, ntfnBoundTcb := some tcb, ntfnSc := nsc })) ∧
          ∃ x, σ.kheap tcb = some (.tcb x) ∧ x.tcbState = st) ?_ fun st => ?_
      · show HT _ (threadGet (Z := Unit) Tcb.tcbState tcb) _
        exact HT.threadGet _ tcb fun σ hσ x hx => ⟨hσ, x, hx, rfl⟩
      refine HT.ite (fun hc => ?_) (fun hc => HT.mono (ns _) (fun σ h => h.1) (fun _ _ h => h))
      cases st with
      | blockedOnReceive ep rp q =>
        refine HT.mono (Q := fun _ => CurBN tcb) ?_ (fun σ h => h) (fun _ _ h => h.1)
        refine HT.bind (Q := fun _ => CurBN tcb) (HT.mono (cancelIpcRecv_curb tcb) (fun σ h => ?_) (fun _ _ h => h))
          fun _ => wakeTail_curb tcb n badge
        obtain ⟨⟨⟨hB, hR, -⟩, -⟩, x, hx, hst⟩ := h
        refine ⟨curBN_of_blocked hB hR fun y hy => ?_, fun y hy => ?_⟩
        all_goals
          rw [hx] at hy
          have := KernelObject.tcb.inj (Option.some.inj hy)
          subst this
        · rw [hst]; simp [runnable]
        · exact ⟨ep, rp, q, hst⟩
      | _ => simp [receiveBlocked] at hc
  | waitingNtfn q =>
    dsimp only
    unfold updateWaitingNtfn
    refine HT.bind (Q := fun _ σ => (P σ ∧
        σ.kheap n = some (.notification { ntfnObj := .waitingNtfn q, ntfnBoundTcb := bt, ntfnSc := nsc })) ∧ q ≠ [])
      (HT.assert fun h σ hσ => ⟨hσ, h⟩) fun _ => ?_
    refine HT.pure_bind ?_
    refine HT.mono (Q := fun _ => CurBN (the q.head?)) ?_ (fun σ h => h) (fun _ _ h => h.1)
    refine HT.bind (Q := fun _ => CurBN (the q.head?))
      (HT.mono (HT.curbT (by unfold tcbNtfnDequeue; tpres) (the q.head?)) (fun σ h => ?_) (fun _ _ h => h))
      fun _ => wakeTail_curb _ n badge
    obtain ⟨⟨⟨hB, hR, hq⟩, hk⟩, hne⟩ := h
    have hm : the q.head? ∈ q := by
      cases q with
      | nil => exact absurd rfl hne
      | cons a l => exact List.mem_cons_self
    obtain ⟨y, hy, hst⟩ := hq _ q _ hk rfl hm
    refine curBN_of_blocked hB hR fun x hx => ?_
    rw [hy] at hx
    have := KernelObject.tcb.inj (Option.some.inj hx)
    subst this
    rw [hst]; simp [runnable]
  | activeNtfn b => exact ns _

end

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ2 : State Unit} {m : McState}

/-- **The Notification send arms end in `BodyEndA`** (module docstring). -/
theorem BodyEndA.ofSignalA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {xc : Tcb} (hkc : σ.kheap σ.curThread = some (.tcb xc)) {p : ObjRef} {b : Badge}
    (hm : ((), σ2) ∈ (sendSignal (Z := Unit) p b (stUpdA σ σ.curThread xc .restart)).1)
    (hI : FIA (stUpdA σ σ.curThread xc .restart)) (hD : RqDomPrio (stUpdA σ σ.curThread xc .restart))
    (hid : IdleSt (stUpdA σ σ.curThread xc .restart)) (hQ : SigQ p (stUpdA σ σ.curThread xc .restart))
    (hinv : ScInvA m σ2) (hzc : ZeroConsA σ2) : BodyEndA σ σ2 m := by
  have BK : BKeepA (stUpdA σ σ.curThread xc .restart) σ2 := sendSignal_bkA p b _ _ hm
  have hk1 : (stUpdA σ σ.curThread xc .restart).kheap σ.curThread =
      some (.tcb { xc with tcbState := .restart }) := by simp [stUpdA, setObjA]
  have ne : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e, hkc] at h0; cases h0
  have e1 : (stUpdA σ σ.curThread xc .restart).kheap σ.curSc = σ.kheap σ.curSc := by
    simp [stUpdA, setObjA, Function.update_of_ne ne]
  have SW : SwA σ2 := sendSignal_swa p b (stUpdA σ σ.curThread xc .restart) ⟨fun t e => absurd e (J.noSwitch t), hQ⟩ _ hm
  have CB : CurBA σ2 := by
    refine sendSignal_curBA p b (stUpdA σ σ.curThread xc .restart) ⟨?_, fun x hx => ?_, hQ⟩ _ hm
    · obtain ⟨t, ht, hts, -⟩ := J.curInv.tcb
      rw [hkc] at ht
      obtain rfl := KernelObject.tcb.inj (Option.some.inj ht)
      exact ⟨_, hk1, hts⟩
    · have hx' : (stUpdA σ σ.curThread xc .restart).kheap σ.curThread = some (.tcb x) := hx
      rw [hk1] at hx'
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
      rfl
  have ST := sendSignal_ctStMA p b _ hk1 (Or.inr (Or.inl rfl)) hI hD hid hQ hm
  refine BodyEndA.ofCurBA J hinv hzc SW BK.time (by rw [BK.ms]; rfl) BK.ct BK.csc BK.used (fun y' k h => ?_) CB
    (fun _ x hx => Or.inr (ST x hx))
  obtain ⟨y, hy, h1, h2⟩ := BK.sc y' k h
  exact ⟨y, by rw [← e1]; exact hy, h1, h2⟩

end

end Fl4ProofsA64.P3.Sched
