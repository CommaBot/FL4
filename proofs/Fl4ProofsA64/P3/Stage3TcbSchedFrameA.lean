/-
P3 (aarch64, A64-P3 Stage 4, tcbsched): **the SC-link frame of the fault-handler deletion and of `set_priority`**.

SetSchedParams with a changed SC (or with the caller as target) runs its SC step / reschedule after the deletion of TCB
slot 3 and after `set_priority`, so the decode-time checks must survive them.

* `LkA ct p0`: the current thread, SC and time are kept; every TCB keeps its scheduling context (no TCB appears or
  disappears) and enters no IPC queue; the SC at `p0` is the same object when `p0` is the current SC or no TCB is
  bound to it (the refill unblock checks touch only a woken thread's non-current SC).
* **`capDelete_noe_lkA`**: `cap_delete` of a slot holding a null or an endpoint cap is `LkA`.
* **`setPriority_lkA`**: `set_priority` is `LkA`.
* **`fl4TcbBindSc_eq_l4v`**: FL4's local TCB bind is l4v's `schedContextBindTcb`.

Named premises: the bridge's [P] `hmin`; the frame lemmas have none. New module.
-/
import Fl4ProofsA64.P3.Stage3LiftTcbSspEpA
import Fl4ProofsA64.P3.Stage3SetPrioFrA
import Fl4ProofsA64.P3.Stage3CancelBodyA
import Fl4ProofsA64.P3.Stage3TcbResumeSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- FL4's local TCB bind is l4v's `sched_context_bind_tcb`; [P] `hmin` (the two minimum budgets agree). -/
theorem fl4TcbBindSc_eq_l4v (hmin : fl4MinBudget = MIN_BUDGET) (sc t : ObjRef) :
    fl4TcbBindSc (Z := Unit) sc t = schedContextBindTcb sc t := by
  unfold fl4TcbBindSc schedContextBindTcb
  rw [fl4SchedContextResume_eq_l4v (Z := Unit) hmin]

/-- Module docstring. -/
structure LkA (ct p0 : ObjRef) (σ σ' : State Unit) : Prop where
  cur : σ'.curThread = σ.curThread
  csc : σ'.curSc = σ.curSc
  time : σ'.curTime = σ.curTime
  fwd : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧
    y.tcbSchedContext = x.tcbSchedContext ∧ (y.tcbState = x.tcbState ∨ ipcQueuedThreadState y.tcbState = false)
  bwd : ∀ p y, σ'.kheap p = some (.tcb y) → ∃ x, σ.kheap p = some (.tcb x) ∧ y.tcbSchedContext = x.tcbSchedContext
  sc : (p0 = σ.curSc ∨ ∀ p x, σ.kheap p = some (.tcb x) → x.tcbSchedContext ≠ some p0) →
    ∀ y k, σ.kheap p0 = some (.schedContext y k) → σ'.kheap p0 = some (.schedContext y k)
  stc : ∀ x y, σ.kheap ct = some (.tcb x) → σ'.kheap ct = some (.tcb y) → y.tcbState = x.tcbState

instance (ct p0 : ObjRef) : PreO (LkA ct p0) where
  refl _ := ⟨rfl, rfl, rfl, fun _ x h => ⟨x, h, rfl, Or.inl rfl⟩, fun _ y h => ⟨y, h, rfl⟩, fun _ _ _ h => h,
    fun x y hx hy => by rw [hx] at hy; cases hy; rfl⟩
  trans {a b c} h1 h2 := by
    refine ⟨h2.cur.trans h1.cur, h2.csc.trans h1.csc, h2.time.trans h1.time, fun p x h => ?_, fun p z h => ?_,
      fun g y k h => ?_, fun x z hx hz => ?_⟩
    · obtain ⟨y, hy, s1, t1⟩ := h1.fwd p x h
      obtain ⟨z, hz, s2, t2⟩ := h2.fwd p y hy
      refine ⟨z, hz, s2.trans s1, ?_⟩
      rcases t2 with t2 | t2
      · rcases t1 with t1 | t1
        · exact Or.inl (t2.trans t1)
        · exact Or.inr (by rw [t2]; exact t1)
      · exact Or.inr t2
    · obtain ⟨y, hy, s2⟩ := h2.bwd p z h
      obtain ⟨x, hx, s1⟩ := h1.bwd p y hy
      exact ⟨x, hx, s2.trans s1⟩
    · refine h2.sc ?_ y k (h1.sc g y k h)
      rcases g with g | g
      · exact Or.inl (g.trans h1.csc.symm)
      · refine Or.inr fun p x hx => ?_
        obtain ⟨x0, hx0, e⟩ := h1.bwd p x hx
        rw [e]; exact g p x0 hx0
    · obtain ⟨y, hy, -⟩ := h2.bwd ct z hz
      exact (h2.stc y z hy hz).trans (h1.stc x y hx hy)

namespace LkA
variable {ct p0 : ObjRef} {σ σ' : State Unit}

theorem of_kheap (h : σ'.kheap = σ.kheap) (c : σ'.curThread = σ.curThread) (s : σ'.curSc = σ.curSc)
    (t : σ'.curTime = σ.curTime) : LkA ct p0 σ σ' :=
  ⟨c, s, t, fun _ x hx => ⟨x, by rw [h]; exact hx, rfl, Or.inl rfl⟩, fun _ y hy => ⟨y, by rw [← h]; exact hy, rfl⟩,
    fun _ _ _ hy => by rw [h]; exact hy, fun x y hx hy => by rw [h, hx] at hy; cases hy; rfl⟩

/-- One object replaced that was not an SC; a TCB stays a TCB with the same scheduling context. -/
theorem upd {q : ObjRef} {o o' : KernelObject} (hq : σ.kheap q = some o)
    (ht : ∀ x, o = .tcb x → ∃ y, o' = .tcb y ∧ y.tcbSchedContext = x.tcbSchedContext ∧
      (y.tcbState = x.tcbState ∨ ipcQueuedThreadState y.tcbState = false))
    (htb : ∀ y, o' = .tcb y → ∃ x, o = .tcb x) (hs : ∀ y k, o ≠ .schedContext y k)
    (hc : q = ct → ∀ x y, o = .tcb x → o' = .tcb y → y.tcbState = x.tcbState) :
    LkA ct p0 σ { σ with kheap := Function.update σ.kheap q (some o') } := by
  refine ⟨rfl, rfl, rfl, fun p x h => ?_, fun p y h => ?_, fun _ y k h => ?_, fun x y hx hy => ?_⟩
  · by_cases e : p = q
    · subst e; rw [hq] at h
      obtain ⟨y, rfl, r⟩ := ht x (Option.some.inj h)
      exact ⟨y, Function.update_self _ _ _, r⟩
    · exact ⟨x, by show Function.update σ.kheap q _ p = _; rw [Function.update_of_ne e]; exact h, rfl, Or.inl rfl⟩
  · change Function.update σ.kheap q (some o') p = _ at h
    by_cases e : p = q
    · subst e; rw [Function.update_self] at h
      obtain ⟨x, rfl⟩ := htb y (Option.some.inj h)
      obtain ⟨y', e', r⟩ := ht x rfl
      rw [e'] at h
      cases h
      exact ⟨x, hq, r.1⟩
    · rw [Function.update_of_ne e] at h; exact ⟨y, h, rfl⟩
  · have e : p0 ≠ q := fun e => by
      rw [e, hq] at h
      exact hs y k (Option.some.inj h)
    show Function.update σ.kheap q _ p0 = _
    rw [Function.update_of_ne e]; exact h
  · change Function.update σ.kheap q (some o') ct = _ at hy
    by_cases e : ct = q
    · subst e
      rw [Function.update_self] at hy
      rw [hq] at hx
      exact hc rfl x y (Option.some.inj hx) (Option.some.inj hy)
    · rw [Function.update_of_ne e] at hy
      rw [hx] at hy; cases hy; rfl

end LkA

abbrev LkPresA (ct p0 : ObjRef) {α : Type} (m : SMonad Unit α) : Prop := PresR (LkA ct p0) m

section prims
variable {ct p0 : ObjRef}

theorem eq_lkA {α : Type} {m : NonDet (State Unit) α} (h : PresR (@Eq (State Unit)) m) : PresR (LkA ct p0) m :=
  fun σ r hr => by rw [← h σ r hr]; exact PreO.refl σ

theorem threadSet_lkA (f : Tcb → Tcb) (t : ObjRef)
    (hf : ∀ x, (f x).tcbSchedContext = x.tcbSchedContext ∧
      ((f x).tcbState = x.tcbState ∨ ipcQueuedThreadState (f x).tcbState = false))
    (hc : t = ct → ∀ x, (f x).tcbState = x.tcbState) :
    LkPresA ct p0 (threadSet (Z := Unit) f t) := fun σ r hr => by
  obtain ⟨x, hx, e⟩ := threadSet_memA f t hr
  rw [e]
  exact LkA.upd hx (fun z hz => by cases hz; exact ⟨_, rfl, hf x⟩) (fun _ _ => ⟨x, rfl⟩) (fun _ _ h => by cases h)
    (fun e x1 y1 h1 h2 => by cases h1; cases h2; exact hc e x)

theorem setSimpleKo_lkA {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) (v : α)
    (ht : ∀ a x, C a ≠ .tcb x) (hs : ∀ a x n, C a ≠ .schedContext x n) :
    LkPresA ct p0 (setSimpleKo (Z := Unit) C p v) := fun σ r hr => by
  unfold setSimpleKo at hr
  obtain ⟨o, ho, hr⟩ := eqPres_mem (getObject_eqPres p) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨_, hpi, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨ko, -, e⟩ := setObject_memA hr
  have hgo : σ.kheap p = some o := by
    have ho' : (o, σ) ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := ho
    cases hk : σ.kheap p with
    | none => rw [hk] at ho'; exact absurd ho' (Set.notMem_empty _)
    | some o' =>
      rw [hk] at ho'
      have := congrArg Prod.fst (show (o, σ) = (o', σ) from ho')
      exact congrArg some this.symm
  have hn : ∃ a, C a = o := by
    have h1 := hpi.1
    unfold partialInv at h1
    split_ifs at h1 with hu
    · obtain ⟨a, ha, -⟩ := hu
      exact ⟨a, ha⟩
    · exact absurd rfl h1
  obtain ⟨a, ea⟩ := hn
  rw [e]
  exact LkA.upd hgo (fun x h => absurd (ea.trans h) (ht a x)) (fun y h => absurd h (ht _ y))
    (fun x n h => absurd (ea.trans h) (hs a x n)) (fun _ x _ h1 _ => absurd (ea.trans h1) (ht a x))

theorem getSimpleKo_lkA {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) :
    LkPresA ct p0 (getSimpleKo (Z := Unit) C p) := by
  refine eq_lkA ?_
  unfold getSimpleKo
  refine PresR.bind (getObject_eqPres p) (fun _ => ?_)
  eqpres

theorem getThreadState_lkA (t : ObjRef) : LkPresA ct p0 (getThreadState (Z := Unit) t) := by
  unfold getThreadState
  exact eq_lkA (threadGet_eqPres _ t)

theorem setSchedulerAction_lkA (a : SchedulerAction) : LkPresA ct p0 (setSchedulerAction (Z := Unit) a) := by
  unfold setSchedulerAction
  exact PresR.modify _ fun _ => LkA.of_kheap rfl rfl rfl rfl

theorem setThreadState_lkA (t : ObjRef) (ts : ThreadState) (hts : ipcQueuedThreadState ts = false)
    (hne : t ≠ ct) : LkPresA ct p0 (setThreadState (Z := Unit) t ts) := by
  unfold setThreadState
  refine PresR.bind (threadSet_lkA _ t (fun _ => ⟨rfl, Or.inr hts⟩) (fun e => absurd e hne)) (fun _ σ r hr => ?_)
  rw [setThreadStateAct_eq] at hr
  have e : r = ((), stsAct σ t) := hr
  rw [e]
  show LkA ct p0 σ (stsAct σ t)
  unfold stsAct
  split_ifs
  · exact LkA.of_kheap rfl rfl rfl rfl
  · exact PreO.refl _

theorem schedShape_lkA {σ σ' : State Unit}
    (h : σ' = { σ with readyQueues := σ'.readyQueues, schedulerAction := σ'.schedulerAction }) : LkA ct p0 σ σ' := by
  rw [h]
  exact LkA.of_kheap rfl rfl rfl rfl

theorem enq_lkA (t : ObjRef) : LkPresA ct p0 (tcbSchedAction (Z := Unit) tcbSchedEnqueue t) := fun _ _ hr =>
  schedShape_lkA (tcbSchedAction_enq_memA t hr).1.1

theorem deq_lkA (t : ObjRef) : LkPresA ct p0 (tcbSchedAction (Z := Unit) tcbSchedDequeue t) := fun _ _ hr =>
  schedShape_lkA (tcbSchedAction_shapeA tcbSchedDequeue (fun _ _ _ h => Or.inr (List.mem_filter.1 h).1) t hr).1.1

theorem resched_lkA : LkPresA ct p0 (rescheduleRequired (Z := Unit)) := fun _ _ hr =>
  schedShape_lkA (rescheduleRequired_memA hr).1.1

theorem pst_lkA (t : ObjRef) : LkPresA ct p0 (possibleSwitchTo (Z := Unit) t) := fun _ _ hr =>
  schedShape_lkA (possibleSwitchTo_memA t hr).1.1

theorem tcbAppend_lkA (t : ObjRef) (qs : List ObjRef) : LkPresA ct p0 (tcbAppend (Z := Unit) t qs) := fun σ r hr => by
  unfold tcbAppend at hr
  rw [(orderedInsert_spec t qs _ _ hr).1]
  exact PreO.refl (R := LkA ct p0) σ

end prims

macro "lkres" : tactic => `(tactic|
  repeat' (first
    | exact getSimpleKo_lkA _ _
    | exact getThreadState_lkA _
    | exact eq_lkA (threadGet_eqPres _ _)
    | exact tcbAppend_lkA _ _
    | exact setSimpleKo_lkA _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | exact setThreadState_lkA _ _ rfl
    | exact enq_lkA _
    | exact deq_lkA _
    | exact resched_lkA
    | exact pst_lkA _
    | exact PresR.pure _
    | exact PresR.assert _
    | exact PresR.assertOpt _
    | exact PresR.gets _
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.ite' ?_ ?_
    | dsimp only
    | split))

section
variable {ct p0 : ObjRef}

/-- `set_priority` is `LkA` (module docstring). -/
theorem setPriority_lkA (t : ObjRef) (p : Priority) : LkPresA ct p0 (setPriority (Z := Unit) t p) := by
  have hp : LkPresA ct p0 (threadSetPriority (Z := Unit) t p) := by
    unfold threadSetPriority
    exact threadSet_lkA _ _ (fun _ => ⟨rfl, Or.inl rfl⟩) (fun _ _ => rfl)
  have he : ∀ e, LkPresA ct p0 (reorderEp (Z := Unit) e t) := fun e => by
    unfold reorderEp getEndpoint setEndpoint
    lkres
  have hn : ∀ n, LkPresA ct p0 (reorderNtfn (Z := Unit) n t) := fun n => by
    unfold reorderNtfn getNotification setNotification
    lkres
  have hq : ∀ d q, LkPresA ct p0 (getTcbQueue (Z := Unit) d q) := fun d q => eq_lkA (by unfold getTcbQueue; eqpres)
  unfold setPriority
  refine PresR.bind (getThreadState_lkA t) (fun ts => ?_)
  refine PresR.ite' ?_ ?_
  · refine PresR.bind (eq_lkA (threadGet_eqPres _ _)) (fun _ => ?_)
    refine PresR.bind (eq_lkA (threadGet_eqPres _ _)) (fun _ => ?_)
    refine PresR.bind (hq _ _) (fun _ => PresR.bind (PresR.gets _) fun _ => PresR.ite' ?_ hp)
    exact PresR.bind (deq_lkA _) fun _ => PresR.bind hp fun _ => PresR.bind (enq_lkA _) fun _ => resched_lkA
  · refine PresR.bind hp (fun _ => PresR.bind ?_ (fun _ => ?_))
    · cases epBlocked ts
      · exact PresR.pure _
      · exact he _
    · cases ntfnBlocked ts
      · exact PresR.pure _
      · exact hn _

theorem mapMx_lkA {α : Type} (f : α → SMonad Unit Unit) :
    ∀ l : List α, (∀ x ∈ l, LkPresA ct p0 (f x)) → LkPresA ct p0 (NonDet.mapMx f l)
  | [], _ => by unfold NonDet.mapMx; exact PresR.pure _
  | x :: l, hf => by
    unfold NonDet.mapMx
    exact PresR.bind (hf x (List.mem_cons_self ..)) fun _ => mapMx_lkA f l fun y hy => hf y (List.mem_cons_of_mem _ hy)

/-- The sporadic refill check of a woken thread's SC: it skips the current SC, and its SC is bound to a TCB. -/
theorem wakeRefill_lkA (t : ObjRef) {σ : State Unit} {x : Tcb} (hx : σ.kheap t = some (.tcb x))
    {r : Unit × State Unit}
    (hr : r ∈ (ifCondRefillUnblockCheck (Z := Unit) x.tcbSchedContext (some false) (some true) σ).1) :
    LkA ct p0 σ r.2 := by
  unfold ifCondRefillUnblockCheck at hr
  cases ho : x.tcbSchedContext with
  | none =>
    rw [ho] at hr
    have e : r = ((), σ) := hr
    rw [e]; exact PreO.refl _
  | some p =>
    rw [ho] at hr
    simp only [NonDet.maybeM] at hr
    obtain ⟨⟨sc, σ1⟩, h1, hr⟩ := mem_bindA.1 hr
    have e1 : σ1 = σ := (getSchedContext_mem h1).1
    have hk : ∃ y k, σ.kheap p = some (.schedContext y k) := by
      have := (getSchedContext_mem h1).2
      exact ⟨_, _, this.choose_spec⟩
    rw [e1] at hr
    dsimp only at hr
    rw [nd_gets_bindSc, nd_pure_bindSc] at hr
    try dsimp only at hr
    unfold NonDet.when at hr
    split at hr
    · split at hr
      · rename_i c
        have ne : p ≠ σ.curSc := c rfl
        have O := refillUnblockCheck_onlyCkA p σ r hr
        obtain ⟨y0, k0, hk⟩ := hk
        have nt : ∀ q z, σ.kheap q = some (.tcb z) → q ≠ p := fun q z h e => by
          rw [e, hk] at h; cases h
        refine ⟨O.cur, O.csc, O.time, fun q z h => ⟨z, by rw [O.other q (nt q z h)]; exact h, rfl, Or.inl rfl⟩,
          fun q z h => ⟨z, O.tcb q z h, rfl⟩, fun g y k h => ?_, fun x' y' hx' hy' => ?_⟩
        swap
        · have := O.tcb ct y' hy'
          rw [hx'] at this; cases this; rfl
        have np : p0 ≠ p := fun e => by
          rcases g with g | g
          · exact ne (e.symm.trans g)
          · exact g t x hx (by rw [ho, e])
        rw [O.other p0 np]; exact h
      · have : r = ((), σ) := hr
        rw [this]; exact PreO.refl _
    · have : r = ((), σ) := hr
      rw [this]; exact PreO.refl _

theorem restartThreadIfNoFault_lkA (t : ObjRef) (hne : t ≠ ct) :
    LkPresA ct p0 (restartThreadIfNoFault (Z := Unit) t) := by
  unfold restartThreadIfNoFault
  refine PresR.bind (eq_lkA (threadGet_eqPres _ _)) (fun _ => PresR.ite' ?_ (setThreadState_lkA _ _ rfl hne))
  refine PresR.bind (setThreadState_lkA _ _ rfl hne) (fun _ σ r hr => ?_)
  unfold getTcbObjRef at hr
  obtain ⟨scOpt, hs, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 hr
  obtain ⟨x, hx⟩ : ∃ x, σ.kheap t = some (.tcb x) := by
    have hs' := hs
    unfold threadGet at hs'
    obtain ⟨y1, hy1, -⟩ := hs'
    have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
    cases hg : getTcb (Z := Unit) t σ with
    | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
    | some x =>
      refine ⟨x, ?_⟩
      unfold getTcb readObject at hg
      cases hk : σ.kheap t with
      | none => simp [hk] at hg
      | some o => cases o <;> simp [hk] at hg ⊢ <;> exact hg
  have ex : scOpt = x.tcbSchedContext := (Prod.mk.inj (threadGet_valA _ hx hs)).1
  rw [ex] at h2
  exact PreO.trans (wakeRefill_lkA t hx h2) (pst_lkA t σ2 r h3)


theorem finaliseEp_lkA {ct p0 r : ObjRef} {b : Badge} {rs : CapRights} (f : Bool) {σ : State Unit}
    {y : (Cap × Cap) × State Unit} (h : y ∈ (fl4FinaliseCap (Z := Unit) (.endpointCap r b rs) f σ).1)
    (hne : EpQNeA r σ) (hct : ct = σ.curThread) : LkA ct p0 σ y.2 := by
  have hu : ∀ t q, t ≠ ct → LkPresA ct p0 (replyUnlinkTcb (Z := Unit) t q) := fun t q htc => by
    unfold replyUnlinkTcb
    refine PresR.bind (eq_lkA (getReply_eqPres q)) (fun _ => ?_)
    refine PresR.bind (PresR.assert _) (fun _ => ?_)
    refine PresR.bind (getThreadState_lkA t) (fun _ => ?_)
    refine PresR.bind (PresR.assert _) (fun _ => ?_)
    refine PresR.bind ?_ (fun _ => setThreadState_lkA _ _ rfl htc)
    unfold setReplyObjRef updateSkObjRef
    exact PresR.bind (getSimpleKo_lkA _ _) (fun _ =>
      setSimpleKo_lkA _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h))
  have hd : ∀ t, LkPresA ct p0 (tcbEpDequeue (Z := Unit) t r) := fun t => by
    unfold tcbEpDequeue
    refine PresR.bind (getSimpleKo_lkA _ _) (fun _ => ?_)
    refine PresR.bind (PresR.pure _) (fun _ => ?_)
    refine PresR.bind (PresR.assert _) (fun _ => ?_)
    refine PresR.bind (PresR.pure _) (fun _ => ?_)
    refine PresR.bind (PresR.pure _) (fun _ => ?_)
    exact setSimpleKo_lkA _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
  have hr : ∀ t, t ≠ ct → LkPresA ct p0 (removeAndRestartEpQueuedThread (Z := Unit) t r) := fun t htc => by
    unfold removeAndRestartEpQueuedThread
    refine PresR.bind (hd t) fun _ => PresR.bind (getThreadState_lkA t) fun _ =>
      PresR.bind (PresR.pure _) fun o => PresR.bind ?_ fun _ => restartThreadIfNoFault_lkA t htc
    cases o
    · exact PresR.pure _
    · exact hu _ _ htc
  have hc : ∀ {σ' : State Unit}, ((), σ') ∈ (cancelAllIpc (Z := Unit) r σ).1 → LkA ct p0 σ σ' := fun {σ'} h => by
    unfold cancelAllIpc at h
    obtain ⟨⟨ep, σ1⟩, h1, h⟩ := mem_bindA.1 h
    have hk : σ.kheap r = some (.endpoint ep) := (getEndpoint_mem h1).1
    have e1 : σ1 = σ := (getEndpoint_mem h1).2
    rw [e1] at h
    cases ep with
    | idleEP => rw [(Prod.mk.inj h).2]; exact PreO.refl σ
    | _ =>
      obtain ⟨⟨q, σ0⟩, hq, h⟩ := mem_bindA.1 h
      have eqq : q = _ := (Prod.mk.inj hq).1
      have eq0 : σ0 = σ := (Prod.mk.inj hq).2
      rw [eq0] at h
      obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 h
      have k1 : LkA ct p0 σ σ2 := mapMx_lkA _ q (fun t ht => hr t fun e => hne _ hk (by
          rw [eqq] at ht; rw [← hct, ← e]; exact ht)) σ _ h2
      exact PreO.trans k1 (resched_lkA σ2 _ h3)
  change y ∈ (NonDet.liftM (fun _ => (Cap.nullCap, Cap.nullCap))
    (NonDet.when (f = true) (cancelAllIpc (Z := Unit) r)) σ).1 at h
  unfold NonDet.liftM at h
  obtain ⟨⟨u, σ1⟩, h1, h2⟩ := mem_bindA.1 h
  rw [(Prod.mk.inj h2).2]
  unfold NonDet.when at h1
  split at h1
  · exact hc h1
  · rw [(Prod.mk.inj h1).2]; exact PreO.refl σ

theorem setCap_lkA {ct p0 : ObjRef} (c : Cap) (sl : CslotPtr) : LkPresA ct p0 (setCap (Z := Unit) c sl) := fun σ r hr => by
  obtain ⟨o, cref⟩ := sl
  unfold setCap at hr
  dsimp only at hr
  obtain ⟨obj, hobj, hr⟩ := eqPres_mem (getObject_eqPres o) hr
  have hk : σ.kheap o = some obj := by
    have ho' : (obj, σ) ∈ (NonDet.assertOpt (σ.kheap o) σ).1 := hobj
    cases hk : σ.kheap o with
    | none => rw [hk] at ho'; exact absurd ho' (Set.notMem_empty _)
    | some o' =>
      rw [hk] at ho'
      have := congrArg Prod.fst (show (obj, σ) = (o', σ) from ho')
      exact congrArg some this.symm
  have fin : ∀ obj' : KernelObject, r ∈ ((NonDet.pure obj' >>= fun x => setObject (Z := Unit) o x) σ).1 →
      (∀ x, obj = .tcb x → ∃ y, obj' = .tcb y ∧ y.tcbSchedContext = x.tcbSchedContext ∧ y.tcbState = x.tcbState) →
      (∀ y, obj' = .tcb y → ∃ x, obj = .tcb x) → (∀ y k, obj ≠ .schedContext y k) → LkA ct p0 σ r.2 := by
    intro obj' h k1 k2 k3
    obtain ⟨x, hx, h⟩ := mem_bindA.1 h
    have ex : x = (obj', σ) := hx
    subst ex
    obtain ⟨ko, -, e⟩ := setObject_memA h
    rw [e]
    exact LkA.upd hk (fun x h => by
      obtain ⟨y, a, b, c⟩ := k1 x h
      exact ⟨y, a, b, Or.inl c⟩) k2 k3
      (fun _ x y h1 h2 => by
        obtain ⟨y', e', -, hs⟩ := k1 x h1
        rw [e'] at h2; cases h2; exact hs)
  have bad : ∀ {α : Type} (f : α → SMonad Unit Unit), ¬ r ∈ ((NonDet.fail >>= f) σ).1 := fun f h => by
    obtain ⟨x, hx, -⟩ := mem_bindA.1 h
    exact absurd hx (Set.notMem_empty _)
  cases obj with
  | cnode sz cn =>
    dsimp only at hr
    split at hr
    · exact fin _ hr (fun x h => by cases h) (fun y h => by cases h) (fun y k h => by cases h)
    · exact absurd hr (bad _)
  | tcb t =>
    dsimp only at hr
    repeat' split at hr
    all_goals
      first
      | exact absurd hr (bad _)
      | exact fin _ hr (fun x h => by cases h; exact ⟨_, rfl, rfl, rfl⟩) (fun y _ => ⟨t, rfl⟩)
          (fun y k h => by cases h)
  | _ => exact absurd hr (bad _)

theorem setCdt_lkA {ct p0 : ObjRef} (t : Cdt) : LkPresA ct p0 (setCdt (Z := Unit) t) := fun σ r hr => by
  unfold setCdt at hr
  obtain ⟨x, hx, h⟩ := mem_bindA.1 hr
  have ex : x = (σ, σ) := hx
  subst ex
  have e : r = ((), { σ with cdt := t }) := h
  rw [e]
  exact LkA.of_kheap rfl rfl rfl rfl

theorem emptySlot_lkA {ct p0 : ObjRef} (sl : CslotPtr) : LkPresA ct p0 (emptySlot (Z := Unit) sl .nullCap) := by
  unfold emptySlot postCapDeletion setOriginal doExtendedOp
  repeat' (first
    | exact eq_lkA (getCap_eqPres _)
    | exact setCap_lkA _ _
    | exact setCdt_lkA _
    | exact PresR.selectF _
    | exact PresR.get
    | exact PresR.pure _
    | exact PresR.gets _
    | exact PresR.assert _
    | refine PresR.modify _ (fun _ => LkA.of_kheap rfl rfl rfl rfl)
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.ite' ?_ ?_
    | dsimp only
    | split)

/-- **`cap_delete` of a slot holding a null or an endpoint cap is `LkA`** (module docstring). -/
theorem capDelete_noe_lkA {ct p0 : ObjRef} {sl : CslotPtr} {σ σ' : State Unit} {c : Cap}
    (hg : getCap (Z := Unit) sl σ = ({(c, σ)}, False))
    (hc : c = .nullCap ∨ ∃ r b rs, c = .endpointCap r b rs ∧ EpQNeA r σ) (hct : ct = σ.curThread)
    (h : (.ok (), σ') ∈ ((fl4CapDelete (Z := Unit) sl).run σ).1) : LkA ct p0 σ σ' := by
  rw [← capDeleteGA_fl4] at h
  unfold capDeleteGA at h
  rw [ExceptT.run_bind] at h
  obtain ⟨⟨x, τ⟩, h1, h2⟩ := mem_bindA.1 h
  obtain v | v := x
  · cases (Set.mem_singleton_iff.mp h2)
  have e2 : σ' = τ := by
    change _ ∈ ((NonDetE.returnOk () : PMonad Unit Unit).run τ).1 at h2
    rw [run_returnOkD] at h2
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 h2)).2
  rw [e2]
  let G : State Unit → Prop := fun s => ct = s.curThread ∧ ∃ c, getCap (Z := Unit) sl s = ({(c, s)}, False) ∧
    (c = .nullCap ∨ ∃ r b rs, c = .endpointCap r b rs ∧ EpQNeA r s)
  have main := rd_inductGA (Fn := fl4FinaliseCap)
    (fun d s y => (d = .finaliseSlotCall sl true → G s → LkA ct p0 s y.2 ∧ ∀ w, y.1 = .ok w → w.2 = .nullCap) ∧
      (d = .cTEDeleteCall sl true → G s → LkA ct p0 s y.2))
    (fun d s y hy => ?_) h1
  · exact main.2 rfl ⟨hct, c, hg, hc⟩
  refine ⟨fun ed hG => ?_, fun ed hG => ?_⟩
  · subst ed
    obtain ⟨hct, c, hg, hc⟩ := hG
    unfold recDelFGA withoutPreemption at hy
    dsimp only at hy
    rw [ExceptT.run_bind] at hy
    obtain ⟨⟨r1, s1⟩, h1, hy⟩ := mem_bindA.1 hy
    rw [run_liftE_stD hg] at h1
    obtain ⟨rfl, e1⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h1)
    subst s1
    dsimp only at hy
    rcases hc with rfl | ⟨r, b, rs, rfl, hEq⟩
    · simp only [↓reduceIte] at hy
      rw [run_returnOkD] at hy
      rw [Set.mem_singleton_iff.1 hy]
      exact ⟨PreO.refl _, fun w e => by cases e; rfl⟩
    · rw [if_neg (by simp), ExceptT.run_bind] at hy
      obtain ⟨⟨r2, s2⟩, h2, hy⟩ := mem_bindA.1 hy
      rw [liftE_runD] at h2
      obtain ⟨⟨f, s3⟩, h3, h4⟩ := mem_bindA.1 h2
      have e4 := Prod.mk.inj h4
      have e3 : s = s3 := (show PresR (@Eq (State Unit)) (isFinalCap (Z := Unit) _) by unfold isFinalCap; eqpres) s _ h3
      obtain ⟨rfl, e5⟩ := e4
      subst e5
      subst e3
      dsimp only at hy
      rw [ExceptT.run_bind] at hy
      obtain ⟨⟨r6, s6⟩, h6, hy⟩ := mem_bindA.1 hy
      rw [liftE_runD] at h6
      obtain ⟨⟨rc, s7⟩, h7, h8⟩ := mem_bindA.1 h6
      have e8 := Prod.mk.inj h8
      have L7 : LkA ct p0 s s7 := finaliseEp_lkA (r := r) (b := b) (rs := rs) _ h7 hEq hct
      have erc : rc = (Cap.nullCap, Cap.nullCap) := by
        change (rc, s7) ∈ (NonDet.liftM (fun _ => (Cap.nullCap, Cap.nullCap))
          (NonDet.when (f = true) (cancelAllIpc (Z := Unit) r)) s).1 at h7
        unfold NonDet.liftM at h7
        obtain ⟨u, -, hu⟩ := mem_bindA.1 h7
        exact (Prod.mk.inj hu).1
      obtain ⟨rfl, e9⟩ := e8
      subst e9
      subst erc
      dsimp only at hy
      rw [if_pos (show capRemoveable Cap.nullCap sl from trivial), run_returnOkD] at hy
      rw [Set.mem_singleton_iff.1 hy]
      exact ⟨L7, fun w e => by cases e; rfl⟩
  · subst ed
    unfold recDelFGA withoutPreemption at hy
    dsimp only at hy
    erw [ExceptT.run_bind] at hy
    obtain ⟨⟨r1, s1⟩, h1, hy⟩ := mem_bindA.1 hy
    have P := h1.1 rfl hG
    cases r1 with
    | error e =>
      rw [Set.mem_singleton_iff.1 hy]
      exact P.1
    | ok w =>
      have ew := P.2 w rfl
      obtain ⟨succ, cl⟩ := w
      dsimp only at ew hy
      subst ew
      erw [ExceptT.run_bind] at hy
      obtain ⟨⟨r2, s2⟩, h2, hy⟩ := mem_bindA.1 hy
      rw [liftE_runD] at h2
      obtain ⟨⟨u, s3⟩, h3, h4⟩ := mem_bindA.1 h2
      obtain ⟨rfl, e5⟩ := Prod.mk.inj h4
      subst e5
      have L3 : LkA ct p0 s1 s2 := PresR.when (emptySlot_lkA sl) s1 _ h3
      dsimp only at hy
      rw [run_returnOkD] at hy
      rw [Set.mem_singleton_iff.1 hy]
      exact PreO.trans P.1 L3

/-- **`cap_insert` is `LkA`.** -/
theorem capInsert_lkA {ct p0 : ObjRef} (c : Cap) (s d : CslotPtr) : LkPresA ct p0 (capInsert (Z := Unit) c s d) := by
  unfold capInsert setUntypedCapAsFull updateCdt setOriginal doExtendedOp
  repeat' (first
    | exact eq_lkA (getCap_eqPres _)
    | exact setCap_lkA _ _
    | exact setCdt_lkA _
    | exact PresR.selectF _
    | exact PresR.get
    | exact PresR.pure _
    | exact PresR.gets _
    | exact PresR.assert _
    | refine PresR.modify _ (fun _ => LkA.of_kheap rfl rfl rfl rfl)
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.ite' ?_ ?_
    | dsimp only
    | split)

end

end

end Fl4ProofsA64.P3
