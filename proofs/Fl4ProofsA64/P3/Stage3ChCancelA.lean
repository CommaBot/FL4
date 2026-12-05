/-
P3 (aarch64, A64-P3 Stage-3 integration, line chg): **`ChKA` of the whole `cancel_all_ipc` / `cancel_all_signals`**.

The queue members' blocked states come from the state relation (`EpStateRel`, `NtfnStateRel`); they are taken at the
initial state, so no `Nodup` of the queue is needed: `RmA` allows a member to be written again.

No named premise.
-/
import Fl4ProofsA64.P3.Stage3ChKeepA
import Fl4ProofsA64.P3.Stage3DelFinIpcA
import Fl4ProofsA64.P3.Stage3DelFinReplyA

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Classical

noncomputable section

/-- **The member frame**: each TCB keeps its fault, and its state unless it is a member of `M`, which may become
`Inactive`, or `Restart` when its fault satisfies `P`. -/
def RmA (M : List ObjRef) (P : Option Fault → Prop) (σ σ' : State Unit) : Prop :=
  ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧ x'.tcbFault = x.tcbFault ∧
    (x'.tcbState = x.tcbState ∨ p ∈ M ∧ (x'.tcbState = .inactive ∨ x'.tcbState = .restart ∧ P x.tcbFault))

instance (M : List ObjRef) (P : Option Fault → Prop) : PreO (RmA M P) where
  refl _ := fun _ x h => ⟨x, h, rfl, Or.inl rfl⟩
  trans h1 h2 := fun p x'' h => by
    obtain ⟨x', hx', f2, s2⟩ := h2 p x'' h
    obtain ⟨x, hx, f1, s1⟩ := h1 p x' hx'
    refine ⟨x, hx, f2.trans f1, ?_⟩
    rcases s2 with s2 | ⟨m, s2⟩
    · rcases s1 with s1 | ⟨m, s1⟩
      · exact Or.inl (s2.trans s1)
      · exact Or.inr ⟨m, by rw [s2]; exact s1⟩
    · exact Or.inr ⟨m, s2.imp id fun ⟨a, b⟩ => ⟨a, f1 ▸ b⟩⟩

variable {M : List ObjRef} {P : Option Fault → Prop}

theorem rm_ofTk {α : Type} {m : SMonad Unit α}
    (h : ∀ σ r, r ∈ (m σ).1 → ∀ p x, r.2.kheap p = some (.tcb x) → σ.kheap p = some (.tcb x)) : PresR (RmA M P) m :=
  fun σ r hr p x hx => ⟨x, h σ r hr p x hx, rfl, Or.inl rfl⟩

theorem rm_ofEq {α : Type} {m : SMonad Unit α} (h : PresR (@Eq (State Unit)) m) : PresR (RmA M P) m :=
  PresR.ofEq' h

theorem setSimple_rmA {α : Type} [Nonempty α] (C : α → KernelObject) (hC : ∀ a x, C a ≠ .tcb x) (p : ObjRef) (a : α)
    (h : ∀ σ r, r ∈ (setSimpleKo (Z := Unit) C p a σ).1 →
      ∃ y : α, σ.kheap p = some (C y) ∧ r.2 = { σ with kheap := Function.update σ.kheap p (some (C a)) }) :
    PresR (RmA M P) (setSimpleKo (Z := Unit) C p a) := by
  refine rm_ofTk fun σ r hr q x hx => ?_
  obtain ⟨y, -, e⟩ := h σ r hr
  rw [e] at hx
  change Function.update σ.kheap p _ q = _ at hx
  by_cases eq : q = p
  · rw [eq, Function.update_self] at hx
    exact absurd (Option.some.inj hx) (hC _ _)
  · rwa [Function.update_of_ne eq] at hx

theorem setEndpoint_rmA (p : ObjRef) (a : Endpoint) : PresR (RmA M P) (setEndpoint (Z := Unit) p a) :=
  setSimple_rmA KernelObject.endpoint (fun _ _ h => by cases h) p a
    fun _ _ hr => setSimpleKo_memA KernelObject.endpoint p a hr

theorem setReply_rmA (p : ObjRef) (a : Reply) : PresR (RmA M P) (setReply (Z := Unit) p a) :=
  setSimple_rmA KernelObject.reply (fun _ _ h => by cases h) p a
    fun _ _ hr => setSimpleKo_memA KernelObject.reply p a hr

theorem setNotification_rmA (p : ObjRef) (a : Notification) : PresR (RmA M P) (setNotification (Z := Unit) p a) :=
  setSimple_rmA KernelObject.notification (fun _ _ h => by cases h) p a
    fun _ _ hr => setSimpleKo_memA KernelObject.notification p a hr

theorem resched_rmA : PresR (RmA M P) (rescheduleRequired (Z := Unit)) := by
  refine rm_ofTk fun σ r hr p x hx => ?_
  obtain ⟨Q, e, -⟩ := rescheduleRequired_shapeA hr
  rw [e] at hx; exact hx

theorem enqueue_rmA (t : ObjRef) : PresR (RmA M P) (tcbSchedAction (Z := Unit) tcbSchedEnqueue t) := by
  refine rm_ofTk fun σ r hr p x hx => ?_
  obtain ⟨Q, e, -⟩ := tcbSchedEnqueue_enqA t σ r hr
  rw [e] at hx; exact hx

theorem setAction_rmA (a : SchedulerAction) : PresR (RmA M P) (setSchedulerAction (Z := Unit) a) := by
  unfold setSchedulerAction
  exact PresR.modify _ fun σ p x hx => ⟨x, hx, rfl, Or.inl rfl⟩

theorem possibleSwitchTo_rmA (t : ObjRef) : PresR (RmA M P) (possibleSwitchTo (Z := Unit) t) := by
  unfold possibleSwitchTo
  repeat' (first
    | exact setAction_rmA _
    | exact enqueue_rmA _
    | exact resched_rmA
    | exact rm_ofEq (PresR.ofEq' (threadGet_eqPres _ _))
    | exact rm_ofEq (PresR.ofEq' (threadGet_eqPres _ _))
    | exact PresR.gets _
    | exact PresR.pure _
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.ite' ?_ ?_
    | unfold getTcbObjRef
    | dsimp only
    | split)

theorem ifSporadic_rmA (o : Option ObjRef) :
    PresR (RmA M P) (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) o) := by
  unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck
  cases o with
  | none => exact PresR.pure _
  | some p =>
    intro σ r hr
    simp only [NonDet.maybeM] at hr
    obtain ⟨⟨sc, σ1⟩, h1, hr⟩ := mem_bindA.1 hr
    have e1 : σ1 = σ := (getSchedContext_mem h1).1
    rw [e1] at hr
    dsimp only at hr
    rw [nd_gets_bindSc, nd_pure_bindSc] at hr
    try dsimp only at hr
    unfold NonDet.when at hr
    split at hr
    · split at hr
      · have h := refillUnblockCheck_onlyCkA p σ r hr
        exact fun q x hx => ⟨x, h.tcb _ _ hx, rfl, Or.inl rfl⟩
      · have : r = ((), σ) := hr
        rw [this]; exact PreO.refl (R := RmA M P) _
    · have : r = ((), σ) := hr
      rw [this]; exact PreO.refl (R := RmA M P) _

/-- A member written `Inactive`, or `Restart` under `P` of its fault. -/
theorem setState_rmA {t : ObjRef} {s : ThreadState} (ht : t ∈ M) {σ : State Unit}
    (hs : s = .inactive ∨ s = .restart ∧ ∀ x, σ.kheap t = some (.tcb x) → P x.tcbFault) {r : Unit × State Unit}
    (hr : r ∈ (setThreadState (Z := Unit) t s σ).1) : RmA M P σ r.2 := by
  unfold setThreadState at hr
  obtain ⟨a, ha, h2⟩ := mem_bindA.1 hr
  obtain ⟨x, hx, ea⟩ := threadSet_memA _ t ha
  have k : PresR (RmA M P) (setThreadStateAct (Z := Unit) t) := by
    unfold setThreadStateAct
    repeat' (first
      | exact setAction_rmA _
      | exact PresR.gets _
      | exact PresR.pure _
      | refine PresR.bind ?_ (fun _ => ?_)
      | refine PresR.when ?_
      | dsimp only)
  refine PreO.trans (R := RmA M P) (fun p z hz => ?_) (k a.2 r h2)
  rw [ea] at hz
  change Function.update σ.kheap t _ p = _ at hz
  by_cases e : p = t
  · subst e
    rw [Function.update_self] at hz
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
    exact ⟨x, hx, rfl, Or.inr ⟨ht, hs.imp id fun h => ⟨h.1, h.2 x hx⟩⟩⟩
  · rw [Function.update_of_ne e] at hz
    exact ⟨z, hz, rfl, Or.inl rfl⟩

theorem restartNoFault_rmA {t : ObjRef} (ht : t ∈ M) :
    PresR (RmA M (· = none)) (restartThreadIfNoFault (Z := Unit) t) := by
  intro σ r hr
  unfold restartThreadIfNoFault at hr
  obtain ⟨⟨f, σ1⟩, h1, hr⟩ := mem_bindA.1 hr
  have e1 : σ = σ1 := threadGet_eqPres _ _ σ _ h1
  subst e1
  dsimp only at hr
  split at hr
  · rename_i hf
    obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
    have k1 : RmA M (· = none) σ a.2 := by
      refine setState_rmA ht (Or.inr ⟨rfl, fun x hx => ?_⟩) ha
      unfold threadGet at h1
      obtain ⟨⟨y, σ2⟩, h3, h4⟩ := mem_bindA.1 h1
      have hg : getTcb (Z := Unit) t σ = some x := by simp [getTcb, readObject, hx]
      change (y, σ2) ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 at h3
      rw [hg] at h3
      have e2 : (y, σ2) = (x, σ) := h3
      have e3 : (f, σ) = (y.tcbFault, σ2) := h4
      rw [← (Prod.mk.inj e2).1, ← (Prod.mk.inj e3).1]
      exact hf
    have k2 : PresR (RmA M (· = none)) (do
        let scOpt ← getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t
        ifSporadicCurScAssertRefillUnblockCheck scOpt
        possibleSwitchTo t) := by
      refine PresR.bind (rm_ofEq (PresR.ofEq' ?_)) fun _ => PresR.bind (ifSporadic_rmA _) fun _ =>
        possibleSwitchTo_rmA _
      unfold getTcbObjRef; exact threadGet_eqPres _ _
    exact PreO.trans (R := RmA M (· = none)) k1 (k2 a.2 r hr)
  · exact setState_rmA ht (Or.inl rfl) hr

theorem unlink_rmA {t rp : ObjRef} (ht : t ∈ M) : PresR (RmA M P) (replyUnlinkTcb (Z := Unit) t rp) := by
  have su : PresR (RmA M P) (setThreadState (Z := Unit) t .inactive) := fun σ r hr =>
    setState_rmA ht (Or.inl rfl) hr
  unfold replyUnlinkTcb setReplyObjRef updateSkObjRef
  repeat' (first
    | exact su
    | exact rm_ofEq (getReply_eqPresR _)
    | exact setReply_rmA _ _
    | exact rm_ofEq (PresR.ofEq' (threadGet_eqPres _ _))
    | exact PresR.pure _
    | exact PresR.assert _
    | refine PresR.bind ?_ (fun _ => ?_)
    | unfold getThreadState
    | dsimp only)

theorem removeRestartEp_rmA {t e : ObjRef} (ht : t ∈ M) :
    PresR (RmA M (· = none)) (removeAndRestartEpQueuedThread (Z := Unit) t e) := by
  have dq : PresR (RmA M (· = none)) (tcbEpDequeue (Z := Unit) t e) := by
    unfold tcbEpDequeue
    refine PresR.bind (rm_ofEq (getEndpoint_eqPresR _)) (fun _ => ?_)
    repeat' (first
      | exact setEndpoint_rmA _ _
      | exact PresR.pure _
      | exact PresR.assert _
      | refine PresR.bind ?_ (fun _ => ?_)
      | dsimp only
      | split)
  unfold removeAndRestartEpQueuedThread
  have gs : PresR (RmA M (· = none)) (getThreadState (Z := Unit) t) := by
    unfold getThreadState; exact rm_ofEq (PresR.ofEq' (threadGet_eqPres _ _))
  refine PresR.bind dq fun _ => PresR.bind gs fun _ =>
    PresR.bind (PresR.pure _) fun o => ?_
  refine PresR.bind ?_ fun _ => restartNoFault_rmA ht
  cases o with
  | none => exact PresR.pure _
  | some r => exact unlink_rmA ht

theorem removeRestartNtfn_rmA {t n : ObjRef} (ht : t ∈ M) :
    PresR (RmA M (fun _ => True)) (removeAndRestartNtfnQueuedThread (Z := Unit) t n) := by
  have dq : PresR (RmA M (fun _ => True)) (tcbNtfnDequeue (Z := Unit) t n) := by
    unfold tcbNtfnDequeue getNotification getSimpleKo
    repeat' (first
      | exact setNotification_rmA _ _
      | exact rm_ofEq (getObject_eqPres _)
      | exact PresR.pure _
      | exact PresR.assert _
      | exact PresR.assertOpt _
      | exact PresR.fail
      | refine PresR.bind ?_ (fun _ => ?_)
      | dsimp only
      | split)
  have su : PresR (RmA M (fun _ => True)) (setThreadState (Z := Unit) t .restart) := fun σ r hr =>
    setState_rmA ht (Or.inr ⟨rfl, fun _ _ => trivial⟩) hr
  unfold removeAndRestartNtfnQueuedThread
  refine PresR.bind dq fun _ => PresR.bind su fun _ => PresR.bind (rm_ofEq (PresR.ofEq' ?_)) fun _ =>
    PresR.bind (ifSporadic_rmA _) fun _ => possibleSwitchTo_rmA _
  unfold getTcbObjRef; exact threadGet_eqPres _ _

theorem mapMx_rmA {β : Type} (f : ObjRef → SMonad Unit β) (hf : ∀ x ∈ M, PresR (RmA M P) (f x)) :
    ∀ l : List ObjRef, (∀ x ∈ l, x ∈ M) → PresR (RmA M P) (NonDet.mapMx f l)
  | [], _ => by unfold NonDet.mapMx; exact PresR.pure _
  | x :: l, h => by
    unfold NonDet.mapMx
    exact PresR.bind (hf x (h x (List.mem_cons_self ..)))
      fun _ => mapMx_rmA f hf l fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- The member frame, with the current thread and SC kept, gives `ChKA` when every member was blocked in a class
state whenever `P` lets it restart, i.e. `Restart` does not bring it into the classes. -/
theorem ChKA.ofRm {σ σ' : State Unit} (hs : CurScA σ) (K : CBaseA σ σ') (R : RmA M P σ σ')
    (hM : ∀ p ∈ M, ∀ x, σ.kheap p = some (.tcb x) → P x.tcbFault → inClassRSc x.tcbState x.tcbFault) :
    ChKA σ σ' := by
  refine ⟨K.cur, K.csc, fun p x' hx' => ?_, fun y' k o hy ho => ?_⟩
  · obtain ⟨x, hx, ef, e | ⟨hm, e | ⟨e, hp⟩⟩⟩ := R p x' hx'
    · exact ⟨x, hx, by rw [e, ef]; exact id, by rw [e]; exact id⟩
    · refine ⟨x, hx, fun h => ?_, fun h => by rw [e] at h; cases h⟩
      rw [e] at h
      simp [inClassRSc, runnable] at h
    · exact ⟨x, hx, fun _ => hM p hm x hx hp, fun h => by rw [e] at h; cases h⟩
  · obtain ⟨y, j, hyj⟩ := hs
    rw [K.sc y j hyj] at hy
    obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hy)
    exact Or.inl ⟨y, j, hyj, ho⟩

/-- The endpoint's queue members are blocked sending or receiving. -/
def EpQBlkA (p : ObjRef) (σ : State Unit) : Prop :=
  ∀ z, σ.kheap p = some (.endpoint z) → ∀ t ∈ z.epQueue, ∀ x, σ.kheap t = some (.tcb x) →
    (∃ e d, x.tcbState = .blockedOnSend e d) ∨ ∃ e r d, x.tcbState = .blockedOnReceive e r d

theorem epQBlk_ofRecA {T E R : Set Aeneas.Std.U64} {Bf : Set (Aeneas.Std.U64 × Fl4SpecA64.Word)}
    {mem : Aeneas.Std.U64 → Aeneas.Std.U64} {σ : State Unit}
    (hR : EpStateRel T E R Bf mem σ) {e : Aeneas.Std.U64} (he : e ∈ E) : EpQBlkA (specPtr e) σ := by
  intro z hz t hm x hx
  obtain ⟨xs, hQ, hq, hb⟩ := (hR.at_ep he hz).queue
  rw [hq, List.mem_map] at hm
  obtain ⟨y, hy, ey⟩ := hm
  rw [← ey] at hx
  have hst := (hR.at_tcb (hQ.mem y hy) hx).st
  have h34 := (hb y hy).2
  cases h : x.tcbState with
  | blockedOnSend e d => exact Or.inl ⟨e, d, rfl⟩
  | blockedOnReceive e r d => exact Or.inr ⟨e, r, d, rfl⟩
  | ext v => cases v; rw [h] at hst; simp [Notif.tsCode] at hst; omega
  | _ => rw [h] at hst; simp [Notif.tsCode] at hst; omega

/-- **`cancel_all_ipc` keeps `ChKA`.** -/
theorem cancelAllIpc_chA {p : ObjRef} {σ σ' : State Unit} (h : ((), σ') ∈ (cancelAllIpc (Z := Unit) p σ).1)
    (hs : CurScA σ) (hne : EpQNeA p σ) (hb : EpQBlkA p σ) : ChKA σ σ' := by
  rcases cancelAllIpc_bodyA h hne with rfl | ⟨K, -⟩
  · exact ChKA.refl _
  unfold cancelAllIpc at h
  obtain ⟨⟨ep, σ1⟩, h1, h⟩ := mem_bindA.1 h
  have hk : σ.kheap p = some (.endpoint ep) := (getEndpoint_mem h1).1
  have e1 : σ1 = σ := (getEndpoint_mem h1).2
  rw [e1] at h
  have R : RmA ep.epQueue (· = none) σ σ' := by
    cases ep with
    | idleEP =>
      obtain rfl : σ' = σ := (Prod.mk.inj h).2
      exact PreO.refl (R := RmA _ _) _
    | _ =>
      obtain ⟨⟨q, σ0⟩, hq, h⟩ := mem_bindA.1 h
      have eqq : q = _ := (Prod.mk.inj hq).1
      have eq0 : σ0 = σ := (Prod.mk.inj hq).2
      rw [eq0] at h
      obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 h
      subst eqq
      exact PreO.trans (R := RmA _ _)
        (mapMx_rmA _ (fun t ht => removeRestartEp_rmA ht) _ (fun _ h => h) σ _ h2) (resched_rmA σ2 _ h3)
  refine ChKA.ofRm hs K.toCBaseA R fun t ht x hx hf => ?_
  rcases hb ep hk t ht x hx with ⟨e, d, es⟩ | ⟨e, r, d, es⟩
  · exact Or.inr (Or.inr (Or.inl ⟨e, d, es, fun b c => by rw [hf] at c; cases c⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e, r, d, es⟩))

/-- **`cancel_all_signals` keeps `ChKA`.** -/
theorem cancelAllSignals_chA {p : ObjRef} {σ σ' : State Unit} (h : ((), σ') ∈ (cancelAllSignals (Z := Unit) p σ).1)
    (hs : CurScA σ) (hne : NtfnQNeA p σ)
    (hb : ∀ y q, σ.kheap p = some (.notification y) → y.ntfnObj = .waitingNtfn q → ∀ t ∈ q, NtfnBlockedA σ t) :
    ChKA σ σ' := by
  rcases cancelAllSignals_bodyA h hne with rfl | ⟨K, -⟩
  · exact ChKA.refl _
  unfold cancelAllSignals at h
  obtain ⟨⟨y, σ1⟩, h1, h⟩ := mem_bindA.1 h
  have hk : σ.kheap p = some (.notification y) := (getNotification_mem h1).1
  have e1 : σ1 = σ := (getNotification_mem h1).2
  rw [e1] at h
  cases ho : y.ntfnObj with
  | waitingNtfn q =>
    simp only [ho] at h
    obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 h
    have R : RmA q (fun _ => True) σ σ' := PreO.trans (R := RmA _ _)
      (mapMx_rmA _ (fun t ht => removeRestartNtfn_rmA ht) _ (fun _ h => h) σ _ h2) (resched_rmA σ2 _ h3)
    refine ChKA.ofRm hs K.toCBaseA R fun t ht x hx _ => ?_
    obtain ⟨x', o, hx', es⟩ := hb y q hk ho t ht
    rw [hx] at hx'
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
    exact Or.inr (Or.inl ⟨o, es⟩)
  | idleNtfn =>
    simp only [ho] at h
    obtain rfl : σ' = σ := (Prod.mk.inj h).2
    exact ChKA.refl _
  | activeNtfn b =>
    simp only [ho] at h
    obtain rfl : σ' = σ := (Prod.mk.inj h).2
    exact ChKA.refl _

end

end Fl4ProofsA64.P3.Sched
