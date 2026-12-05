/-
P3 (aarch64, A64-P3-IPC gen 4): **determinism of spec computations** (`Det`; x86 `P3/SpecDet`, its generic part
verbatim on the shared `Fl4Spec.NonDet` monad): at every state, at most one outcome. The combinators (`det_bind`,
`det_when`, `det_maybeM`, `det_mapMx`, `det_whileLoop`, …) and the `det` tactic, then the `Fl4SpecA64` functions of the
endpoint and notification cancellation paths (`restart_thread_if_no_fault`, `remove_and_restart_badged_thread`,
`remove_and_restart_ep_queued_thread` (with `reply_unlink_tcb`), `remove_and_restart_ntfn_queued_thread`,
`reschedule_required`, `possible_switch_to`, the sporadic unblock check, …).

Used to turn the non-failure of the one outcome FL4's run is related to into the non-failure of a whole `mapM_x` loop
(`detAt_bind_fail`: with one outcome, a bind fails only where that outcome's continuation fails). No hypothesis.
-/
import Fl4SpecA64

namespace Fl4ProofsA64.P3.Det
open Fl4Spec

/-- At every state, at most one outcome (a structure, so that `intro` does not unfold it). -/
structure Det {σ α : Type} (m : NonDet σ α) : Prop where
  det : ∀ s x y, x ∈ (m s).1 → y ∈ (m s).1 → x = y

/-- At the state `s`, at most one outcome. -/
def DetAt {σ α : Type} (m : NonDet σ α) (s : σ) : Prop := ∀ x y, x ∈ (m s).1 → y ∈ (m s).1 → x = y

section
variable {σ α β : Type}

theorem Det.at {m : NonDet σ α} (h : Det m) (s : σ) : DetAt m s := h.det s

theorem det_pure (a : α) : Det (NonDet.pure a : NonDet σ α) := by
  constructor; intro s x y hx hy; rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]

theorem det_pure' (a : α) : Det (pure a : NonDet σ α) := det_pure a

theorem det_get : Det (NonDet.get : NonDet σ σ) := by
  constructor; intro s x y hx hy; rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]

theorem det_put (t : σ) : Det (NonDet.put t : NonDet σ Unit) := by
  constructor; intro s x y hx hy; rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]

theorem det_gets (f : σ → α) : Det (NonDet.gets f : NonDet σ α) := by
  constructor; intro s x y hx hy; rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]

theorem det_modify (f : σ → σ) : Det (NonDet.modify f : NonDet σ Unit) := by
  constructor; intro s x y hx hy; rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]

theorem det_fail : Det (NonDet.fail : NonDet σ α) := by
  constructor; intro s x y hx; cases hx

theorem det_assert (P : Prop) : Det (NonDet.assert P : NonDet σ Unit) := by
  constructor; intro s x y hx hy; rw [hx.2, hy.2]

theorem det_assertOpt (o : Option α) : Det (NonDet.assertOpt o : NonDet σ α) := by
  cases o
  · exact det_fail
  · exact det_pure _

theorem det_getsThe (f : σ → Option α) : Det (NonDet.getsThe f : NonDet σ α) := ⟨fun s =>
  (det_assertOpt (f s)).det s⟩

theorem det_stateAssert (P : σ → Prop) : Det (NonDet.stateAssert P) := ⟨fun s => (det_assert (P s)).det s⟩

theorem det_bind {m : NonDet σ α} {f : α → NonDet σ β} (hm : Det m) (hf : ∀ a, Det (f a)) :
    Det (m >>= f) := by
  constructor
  intro s x y hx hy
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hyv⟩ := hy
  have e := hm.det s u v hu hv
  subst e
  exact (hf u.1).det u.2 x y hxu hyv

theorem det_bind' {m : NonDet σ α} {f : α → NonDet σ β} (hm : Det m) (hf : ∀ a, Det (f a)) :
    Det (NonDet.bind m f) := det_bind hm hf

theorem det_when (P : Prop) {_ : Decidable P} {m : NonDet σ Unit} (h : Det m) : Det (NonDet.when P m) := by
  unfold NonDet.when; split
  · exact h
  · exact det_pure _

theorem det_maybeM {f : α → NonDet σ Unit} (h : ∀ a, Det (f a)) (o : Option α) : Det (NonDet.maybeM f o) := by
  cases o
  · exact det_pure _
  · exact h _

theorem det_mapMx {f : α → NonDet σ β} (h : ∀ a, Det (f a)) : ∀ l, Det (NonDet.mapMx f l)
  | [] => det_pure _
  | a :: l => det_bind' (h a) fun _ => det_mapMx h l

theorem det_liftM {f : α → β} {m : NonDet σ α} (h : Det m) : Det (NonDet.liftM f m) :=
  det_bind' h fun _ => det_pure _

theorem whileResults_det {C : α → σ → Prop} {B : α → NonDet σ α} (hB : ∀ r, Det (B r)) {r : α} {s : σ}
    {x : α × σ} (hx : NonDet.WhileResults C B r s x) :
    ∀ {y}, NonDet.WhileResults C B r s y → x = y := by
  induction hx with
  | done hc =>
    intro y hy
    cases hy with
    | done _ => rfl
    | step hc' _ _ => exact absurd hc' hc
  | step hc hm _ ih =>
    intro y hy
    cases hy with
    | done hc' => exact absurd hc hc'
    | step _ hm' hy' =>
      have e := (hB _).det _ _ _ hm hm'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ih hy'

theorem det_whileLoop {C : α → σ → Prop} {B : α → NonDet σ α} (hB : ∀ r, Det (B r)) (r : α) :
    Det (NonDet.whileLoop C B r) := by
  constructor
  intro s x y hx hy
  exact whileResults_det hB hx hy

/-- **A bind with one outcome fails only where that outcome's continuation fails** (new). -/
theorem detAt_bind_fail {m : NonDet σ α} {f : α → NonDet σ β} {s : σ} (hm : DetAt m s) (hm0 : ¬ (m s).2)
    {u : α × σ} (hu : u ∈ (m s).1) (h : (NonDet.bind m f s).2) : (f u.1 u.2).2 := by
  rcases h with h | ⟨v, hv, h⟩
  · exact absurd h hm0
  · rw [hm v u hv hu] at h; exact h

end

/-- **The `det` tactic**: the combinators, and `split` for `if` and `match`. -/
macro "det" : tactic => `(tactic| repeat' (first
  | exact det_pure _ | exact det_pure' _ | exact det_get | exact det_put _ | exact det_gets _
  | exact det_modify _ | exact det_fail | exact det_assert _ | exact det_assertOpt _ | exact det_getsThe _
  | exact det_stateAssert _
  | apply det_bind | apply det_bind' | apply det_when | apply det_maybeM | apply det_mapMx
  | apply det_liftM | apply det_whileLoop
  | (intro)
  | (split)))

/-! ## The spec functions of the cancellation paths -/

section Spec
open Fl4SpecA64

theorem det_getObject (p : ObjRef) : Det (getObject (Z := Unit) p) := det_getsThe _

theorem det_setObject (p : ObjRef) (o : KernelObject) : Det (setObject (Z := Unit) p o) := by
  unfold setObject; det
  all_goals exact det_getObject _

theorem det_threadGet {α : Type} (f : Tcb → α) (t : ObjRef) : Det (threadGet (Z := Unit) f t) := by
  unfold threadGet; det

theorem det_threadSet (f : Tcb → Tcb) (t : ObjRef) : Det (threadSet (Z := Unit) f t) := by
  unfold threadSet; det
  all_goals exact det_setObject _ _

theorem det_getSimpleKo {α : Type} [Nonempty α] (f : α → KernelObject) (p : ObjRef) :
    Det (getSimpleKo (Z := Unit) f p) := by
  unfold getSimpleKo; det
  all_goals exact det_getObject _

theorem det_setSimpleKo {α : Type} [Nonempty α] (f : α → KernelObject) (p : ObjRef) (e : α) :
    Det (setSimpleKo (Z := Unit) f p e) := by
  unfold setSimpleKo; det
  all_goals first | exact det_getObject _ | exact det_setObject _ _

theorem det_getSchedContext (p : ObjRef) : Det (getSchedContext (Z := Unit) p) := by
  unfold getSchedContext; det
  all_goals exact det_getObject _

theorem det_updateSchedContext (p : ObjRef) (f : SchedContext → SchedContext) :
    Det (updateSchedContext (Z := Unit) p f) := by
  unfold updateSchedContext; det
  all_goals first | exact det_getObject _ | exact det_setObject _ _

theorem det_tcbEpDequeue (t e : ObjRef) : Det (tcbEpDequeue (Z := Unit) t e) := by
  unfold tcbEpDequeue; det
  all_goals first | exact det_getSimpleKo _ _ | exact det_setSimpleKo _ _ _

theorem det_tcbNtfnDequeue (t n : ObjRef) : Det (tcbNtfnDequeue (Z := Unit) t n) := by
  unfold tcbNtfnDequeue; det
  all_goals first | exact det_getSimpleKo _ _ | exact det_setSimpleKo _ _ _

theorem det_rescheduleRequired : Det (rescheduleRequired (Z := Unit)) := by
  unfold rescheduleRequired tcbSchedAction getTcbQueue setTcbQueue setSchedulerAction
    getScRefillSufficient getScRefillReady; det
  all_goals exact det_threadGet _ _

theorem det_setThreadState (t : ObjRef) (ts : ThreadState) : Det (setThreadState (Z := Unit) t ts) := by
  unfold setThreadState setThreadStateAct setSchedulerAction; det
  all_goals exact det_threadSet _ _

theorem det_possibleSwitchTo (t : ObjRef) : Det (possibleSwitchTo (Z := Unit) t) := by
  unfold possibleSwitchTo getTcbObjRef tcbSchedAction getTcbQueue setTcbQueue setSchedulerAction; det
  all_goals first | exact det_threadGet _ _ | exact det_rescheduleRequired

theorem det_refillUnblockCheck (p : ObjRef) : Det (refillUnblockCheck (Z := Unit) p) := by
  unfold refillUnblockCheck isRoundRobin getScRefillReady refillHeadOverlappingLoop mergeOverlappingRefills
    refillPopHead getRefillHead updateRefillHd; det
  all_goals first | exact det_getSchedContext _ | exact det_updateSchedContext _ _

theorem det_ifCondRefillUnblockCheck (o : Option ObjRef) (ac as' : Option Bool) :
    Det (ifCondRefillUnblockCheck (Z := Unit) o ac as') := by
  unfold ifCondRefillUnblockCheck; det
  all_goals first | exact det_getSchedContext _ | exact det_refillUnblockCheck _

/-- `restart_thread_if_no_fault` has one outcome. -/
theorem det_restartThreadIfNoFault (t : ObjRef) : Det (restartThreadIfNoFault (Z := Unit) t) := by
  unfold restartThreadIfNoFault getTcbObjRef; det
  all_goals first | exact det_threadGet _ _ | exact det_setThreadState _ _ | exact det_ifCondRefillUnblockCheck _ _ _ | exact det_possibleSwitchTo _

/-- `remove_and_restart_badged_thread` has one outcome. -/
theorem det_removeAndRestartBadged (t e : ObjRef) (b : Badge) :
    Det (removeAndRestartBadgedThread (Z := Unit) t e b) := by
  unfold removeAndRestartBadgedThread getThreadState; det
  all_goals first | exact det_threadGet _ _ | exact det_tcbEpDequeue _ _ | exact det_restartThreadIfNoFault _

/-- `remove_and_restart_ntfn_queued_thread` has one outcome. -/
theorem det_removeAndRestartNtfn (t n : ObjRef) : Det (removeAndRestartNtfnQueuedThread (Z := Unit) t n) := by
  unfold removeAndRestartNtfnQueuedThread getTcbObjRef; det
  all_goals first | exact det_tcbNtfnDequeue _ _ | exact det_setThreadState _ _ | exact det_threadGet _ _ | exact det_ifCondRefillUnblockCheck _ _ _ | exact det_possibleSwitchTo _

theorem det_updateSkObjRef {α : Type} [Nonempty α] (C : α → KernelObject)
    (f : (Option ObjRef → Option ObjRef) → α → α) (p : ObjRef) (n : Option ObjRef) :
    Det (updateSkObjRef (Z := Unit) C f p n) := by
  unfold updateSkObjRef; det
  all_goals first | exact det_getSimpleKo _ _ | exact det_setSimpleKo _ _ _

theorem det_replyUnlinkTcb (t r : ObjRef) : Det (replyUnlinkTcb (Z := Unit) t r) := by
  unfold replyUnlinkTcb getThreadState; det
  all_goals first | exact det_getSimpleKo _ _ | exact det_threadGet _ _ | exact det_updateSkObjRef _ _ _ _ | exact det_setThreadState _ _

/-- `remove_and_restart_ep_queued_thread` has one outcome. -/
theorem det_removeAndRestartEp (t e : ObjRef) : Det (removeAndRestartEpQueuedThread (Z := Unit) t e) := by
  unfold removeAndRestartEpQueuedThread getThreadState; det
  all_goals first | exact det_tcbEpDequeue _ _ | exact det_threadGet _ _ | exact det_replyUnlinkTcb _ _ | exact det_restartThreadIfNoFault _

end Spec

end Fl4ProofsA64.P3.Det
