/-
P3 (aarch64, A64-P3 line RecvPreA): **`maybe_return_sc` under a pending switch**.

When the current thread returns its SC, `reschedule_required` first enqueues a pending (schedulable) switch target
and then leaves `choose_new_thread`. `preschedA σ` is `σ` after that enqueue; it is `σ` when no switch is pending,
and in both cases has no switch pending. So `maybe_return_sc` is `unbWaitA` at `preschedA σ`, and the arms that
unbind run their record argument from `preschedA σ`.

* `preschedA`, `preschedA_noswitchA`, `preschedA_cases` (what it changes).
* **`maybeReturnSc_unbSwA`**: `maybe_return_sc` unbinds (`maybeReturnSc_unbA` without "no switch pending").
* `ActReadyA.congr`, `preschedA_sikaA`, `preschedA_schedValidA`.

Needs `ActReadyA` (the pending target's refill is sufficient and ready; from `SchedSRA.actReady`). No premise. New
module.
-/
import Fl4ProofsA64.P3.Stage3RecvWaitUnbA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
  Fl4Spec Fl4SpecA64

noncomputable section

/-- The ready queues with `u` enqueued at its domain and priority. -/
def enqRqA (σ : State Unit) (u : ObjRef) (x : Tcb) : Domain → Priority → ReadyQueue :=
  fun d p => if d = x.tcbDomain ∧ p = x.tcbPriority then tcbSchedEnqueue u (σ.readyQueues d p)
    else σ.readyQueues d p

/-- The state after `reschedule_required`'s enqueue of a pending switch target, with `choose_new_thread` left;
`σ` itself when no switch is pending. -/
def preschedA (σ : State Unit) : State Unit :=
  match σ.schedulerAction with
  | .switchThread u =>
    match σ.kheap u with
    | some (.tcb x) =>
      if schedulable u σ = true then
        { σ with readyQueues := enqRqA σ u x, schedulerAction := .chooseNewThread }
      else { σ with schedulerAction := .chooseNewThread }
    | _ => { σ with schedulerAction := .chooseNewThread }
  | _ => σ

theorem preschedA_noswitchA {σ : State Unit} (h : ∀ u, σ.schedulerAction ≠ .switchThread u) : preschedA σ = σ := by
  unfold preschedA
  cases e : σ.schedulerAction with
  | switchThread u => exact absurd e (h u)
  | _ => rfl

theorem preschedA_notschedA {σ : State Unit} {u : ObjRef} (e : σ.schedulerAction = .switchThread u)
    (hs : ¬ schedulable u σ = true) : preschedA σ = { σ with schedulerAction := .chooseNewThread } := by
  unfold preschedA
  simp only [e]
  split
  · rw [if_neg hs]
  · rfl

/-- `preschedA` changes only the ready queues (by the pending, schedulable target) and the scheduler action. -/
theorem preschedA_casesA (σ : State Unit) :
    ∃ q a, preschedA σ = { σ with readyQueues := q, schedulerAction := a } ∧
      (∀ d p y, y ∈ q d p → y ∈ σ.readyQueues d p ∨ (σ.schedulerAction = .switchThread y ∧ schedulable y σ = true)) ∧
      (∀ u, a ≠ .switchThread u) ∧ (a = .resumeCurThread → σ.schedulerAction = .resumeCurThread) := by
  by_cases h : ∃ u, σ.schedulerAction = .switchThread u
  swap
  · refine ⟨σ.readyQueues, σ.schedulerAction, ?_, fun _ _ _ h => Or.inl h, fun u e => h ⟨u, e⟩, fun e => e⟩
    rw [preschedA_noswitchA (fun u e => h ⟨u, e⟩)]
  obtain ⟨u, e⟩ := h
  by_cases hs : schedulable u σ = true
  · obtain ⟨-, -, x, hx, -⟩ := schedulable_actA hs
    have eq : preschedA σ = { σ with readyQueues := enqRqA σ u x, schedulerAction := .chooseNewThread } := by
      unfold preschedA
      simp only [e, hx, hs, ↓reduceIte]
    refine ⟨_, _, eq, fun d p y hy => ?_, (by intro u c; cases c), fun h => by cases h⟩
    unfold enqRqA at hy
    split_ifs at hy
    · unfold tcbSchedEnqueue at hy
      split_ifs at hy
      all_goals first
        | exact Or.inl hy
        | (rcases List.mem_cons.1 hy with rfl | hy
           exacts [Or.inr ⟨e, hs⟩, Or.inl hy])
    · exact Or.inl hy
  · exact ⟨σ.readyQueues, .chooseNewThread, preschedA_notschedA e hs, fun _ _ _ h => Or.inl h,
      (by intro u c; cases c), fun h => by cases h⟩

/-- `reschedule_required` is `preschedA` with `choose_new_thread` left. -/
theorem rescheduleRequired_preschedA {σ : State Unit} (hr : ActReadyA σ) :
    rescheduleRequired (Z := Unit) σ = ({((), { preschedA σ with schedulerAction := .chooseNewThread })}, False) := by
  cases e : σ.schedulerAction with
  | resumeCurThread =>
    rw [preschedA_noswitchA (fun u c => by rw [e] at c; cases c)]
    exact rescheduleRequired_noswitchA (fun u c => by rw [e] at c; cases c)
  | chooseNewThread =>
    rw [preschedA_noswitchA (fun u c => by rw [e] at c; cases c)]
    exact rescheduleRequired_noswitchA (fun u c => by rw [e] at c; cases c)
  | switchThread u =>
    by_cases hs : schedulable u σ = true
    · obtain ⟨-, -, x, hx, -⟩ := schedulable_actA hs
      have he : tcbSchedAction (Z := Unit) tcbSchedEnqueue u σ = ({((), { σ with
          readyQueues := enqRqA σ u x })}, False) := by
        unfold tcbSchedAction
        rw [nd_bind_oneSc (threadGet_eqSc _ hx), nd_bind_oneSc (threadGet_eqSc _ hx)]
        unfold getTcbQueue
        rw [nd_bind_oneSc (nd_bind_oneSc (show (Fl4Spec.NonDet.gets fun s : State Unit => s.readyQueues) σ =
          ({(σ.readyQueues, σ)}, False) from rfl) _), nd_pure_bindSc]
        have q : enqRqA σ u x = fun d p => if d = x.tcbDomain ∧ p = x.tcbPriority
            then tcbSchedEnqueue u (σ.readyQueues x.tcbDomain x.tcbPriority) else σ.readyQueues d p := by
          funext d p
          unfold enqRqA
          by_cases c : d = x.tcbDomain ∧ p = x.tcbPriority
          · rw [if_pos c, if_pos c, c.1, c.2]
          · rw [if_neg c, if_neg c]
        rw [q]
        rfl
      rw [rescheduleRequired_schedA e hs hr he]
      unfold preschedA
      simp only [e, hx, hs, ↓reduceIte]
    · have hs' : schedulable u σ = false := by simpa using hs
      rw [rescheduleRequired_notschedA e hs', preschedA_notschedA e hs]

theorem readScRefillSufficient_of_getA {σ : State Unit} {p : ObjRef} {u : Ticks} {b : Bool}
    (hr : getScRefillSufficient (Z := Unit) p u σ = ({(b, σ)}, False)) :
    readScRefillSufficient (Z := Unit) p u σ = some b := by
  cases c : readScRefillSufficient (Z := Unit) p u σ with
  | none =>
    simp [getScRefillSufficient, Fl4Spec.NonDet.getsThe, c, Fl4Spec.NonDet.assertOpt] at hr
    exact absurd (congrArg Prod.snd hr) (by simp [Fl4Spec.NonDet.gets, Bind.bind, Fl4Spec.NonDet.bind,
      Fl4Spec.NonDet.fail])
  | some b' =>
    have : getScRefillSufficient (Z := Unit) p u σ = ({(b', σ)}, False) := by
      simp [getScRefillSufficient, Fl4Spec.NonDet.getsThe, c, Fl4Spec.NonDet.assertOpt]; rfl
    rw [this] at hr
    have := Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hr).1
    rw [(Prod.mk.inj this).1]

/-- A successful refill-ready read of an SC depends only on the object and the clock. -/
theorem getScRefillReady_congrA {σ σ' : State Unit} {p : ObjRef} (h : σ'.kheap p = σ.kheap p)
    (ht : σ'.curTime = σ.curTime) (hr : getScRefillReady (Z := Unit) p σ = ({(true, σ)}, False)) :
    getScRefillReady (Z := Unit) p σ' = ({(true, σ')}, False) := by
  have e : readScRefillReady (Z := Unit) p σ' = readScRefillReady (Z := Unit) p σ := by
    have h1 : readSchedContext (Z := Unit) p σ' = readSchedContext (Z := Unit) p σ := by
      show Option.bind (readObject p σ') _ = Option.bind (readObject p σ) _
      have h2 : readObject p σ' = readObject p σ := by simp [readObject, h]
      rw [h2]; exact congrArg _ (funext fun k => by cases k <;> rfl)
    have h3 : readRefillHead (Z := Unit) p σ' = readRefillHead (Z := Unit) p σ := by
      show Option.bind (readSchedContext p σ') _ = Option.bind (readSchedContext p σ) _
      rw [h1]
      refine congrArg _ (funext fun sc => ?_)
      show Option.bind (Fl4Spec.Lookup.oassert (sc.scRefills ≠ []) σ') _ =
        Option.bind (Fl4Spec.Lookup.oassert (sc.scRefills ≠ []) σ) _
      unfold Fl4Spec.Lookup.oassert
      split_ifs <;> rfl
    show Option.bind (readRefillHead p σ') (fun h => Option.bind (Fl4Spec.Lookup.asks
      (fun s : State Unit => s.curTime) σ') (fun ct => Fl4Spec.Lookup.oreturn (refillReady ct h) σ')) =
      Option.bind (readRefillHead p σ) (fun h => Option.bind (Fl4Spec.Lookup.asks
      (fun s : State Unit => s.curTime) σ) (fun ct => Fl4Spec.Lookup.oreturn (refillReady ct h) σ))
    rw [h3, show Fl4Spec.Lookup.asks (fun s : State Unit => s.curTime) σ' =
      Fl4Spec.Lookup.asks (fun s : State Unit => s.curTime) σ from congrArg some ht]
    rfl
  have v : readScRefillReady (Z := Unit) p σ = some true := by
    cases c : readScRefillReady (Z := Unit) p σ with
    | none =>
      simp [getScRefillReady, Fl4Spec.NonDet.getsThe, c, Fl4Spec.NonDet.assertOpt] at hr
      exact absurd (congrArg Prod.snd hr) (by simp [Fl4Spec.NonDet.gets, Bind.bind, Fl4Spec.NonDet.bind,
        Fl4Spec.NonDet.fail])
    | some b =>
      have : getScRefillReady (Z := Unit) p σ = ({(b, σ)}, False) := by
        simp [getScRefillReady, Fl4Spec.NonDet.getsThe, c, Fl4Spec.NonDet.assertOpt]; rfl
      rw [this] at hr
      have := Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hr).1
      rw [(Prod.mk.inj this).1]
  simp [getScRefillReady, Fl4Spec.NonDet.getsThe, e, v, Fl4Spec.NonDet.assertOpt]; rfl

/-- A successful refill-sufficient read of an SC depends only on the object. -/
theorem getScRefillSufficient_congrA {σ σ' : State Unit} {p : ObjRef} {u : Ticks} (h : σ'.kheap p = σ.kheap p)
    (hr : getScRefillSufficient (Z := Unit) p u σ = ({(true, σ)}, False)) :
    getScRefillSufficient (Z := Unit) p u σ' = ({(true, σ')}, False) := by
  have e : readScRefillSufficient (Z := Unit) p u σ' = readScRefillSufficient (Z := Unit) p u σ := by
    have h1 : readSchedContext (Z := Unit) p σ' = readSchedContext (Z := Unit) p σ := by
      show Option.bind (readObject p σ') _ = Option.bind (readObject p σ) _
      have h2 : readObject p σ' = readObject p σ := by simp [readObject, h]
      rw [h2]; exact congrArg _ (funext fun k => by cases k <;> rfl)
    have h3 : readRefillHead (Z := Unit) p σ' = readRefillHead (Z := Unit) p σ := by
      show Option.bind (readSchedContext p σ') _ = Option.bind (readSchedContext p σ) _
      rw [h1]
      refine congrArg _ (funext fun sc => ?_)
      show Option.bind (Fl4Spec.Lookup.oassert (sc.scRefills ≠ []) σ') _ =
        Option.bind (Fl4Spec.Lookup.oassert (sc.scRefills ≠ []) σ) _
      unfold Fl4Spec.Lookup.oassert
      split_ifs <;> rfl
    show Option.bind (readRefillHead p σ') (fun h => Fl4Spec.Lookup.oreturn (refillSufficient u h) σ') =
      Option.bind (readRefillHead p σ) (fun h => Fl4Spec.Lookup.oreturn (refillSufficient u h) σ)
    rw [h3]; rfl
  have v := readScRefillSufficient_of_getA hr
  simp [getScRefillSufficient, Fl4Spec.NonDet.getsThe, e, v, Fl4Spec.NonDet.assertOpt]; rfl

/-- `ActReadyA` across a step keeping the pending target's TCB, its SC object, the clock and the release queue. -/
theorem ActReadyA.congr {σ σ' : State Unit} (h : ActReadyA σ) (ha : σ'.schedulerAction = σ.schedulerAction)
    (ht : σ'.curTime = σ.curTime) (hr : σ'.releaseQueue = σ.releaseQueue)
    (hk : ∀ u, σ.schedulerAction = .switchThread u → σ'.kheap u = σ.kheap u ∧
      ∀ x sc, σ.kheap u = some (.tcb x) → x.tcbSchedContext = some sc → σ'.kheap sc = σ.kheap sc) :
    ActReadyA σ' := by
  intro t e hs
  rw [ha] at e
  obtain ⟨k1, k2⟩ := hk t e
  have hs0 : schedulable t σ = true := by
    obtain ⟨⟨x, sc, hx, hxs, y, n, hy, act⟩, hnr, z, hz, hrun⟩ := schedulable_actA hs
    rw [hx] at hz; cases hz
    rw [k1] at hx
    rw [k2 x sc hx hxs] at hy
    refine schedulable_ofA hx hrun hxs hy ?_ (hr ▸ hnr)
    simpa [scActive, activeSc] using act
  obtain ⟨x, scp, hx, hxs, h1, h2⟩ := h t e hs0
  have es := k2 x scp hx hxs
  exact ⟨x, scp, k1 ▸ hx, hxs, getScRefillSufficient_congrA es h1, getScRefillReady_congrA es ht h2⟩

/-- **`maybe_return_sc` unbinds, a switch to another thread possibly pending** (`maybeReturnSc_unbA` at
`preschedA σ`). -/
theorem maybeReturnSc_unbSwA {σ : State Unit} {n t sc : ObjRef} {xn : Notification} {xt : Tcb} {xs : SchedContext}
    {ns : Nat} (hkn : σ.kheap n = some (.notification xn)) (hkt : σ.kheap t = some (.tcb xt))
    (hsn : xn.ntfnSc = some sc) (hst : xt.tcbSchedContext = some sc)
    (hks : σ.kheap sc = some (.schedContext xs ns)) (hNT : sc ≠ t) (hct : t = σ.curThread)
    (hr : ActReadyA σ)
    (hu : ∀ u, σ.schedulerAction = .switchThread u → u ≠ t ∧
      ∀ x, σ.kheap u = some (.tcb x) → x.tcbSchedContext ≠ some sc) :
    maybeReturnSc (Z := Unit) n t σ =
      ({((), unbWaitA (preschedA σ) t sc xs ns xt)}, False) := by
  have hstep : maybeReturnSc (Z := Unit) n t σ = rescheduleRequired (Z := Unit) (unbStA σ sc t xs ns xt) := by
    unfold maybeReturnSc getTcbObjRef
    rw [nd_bind_oneSc (getNtfnSc_eqSc hkn), nd_bind_oneSc (threadGet_eqSc _ hkt), hsn, hst]
    rw [Fl4Spec.NonDet.when, if_pos ⟨rfl, by simp⟩]
    rw [nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some sc) σ = ({(sc, σ)}, False) from rfl)]
    rw [nd_bind_oneSc (threadSet_eqSc _ hkt)]
    have hks1 : (updKSc σ t (.tcb (tcbSchedContextUpdate (fun _ => none) xt))).kheap sc =
        some (.schedContext xs ns) := by simp [updKSc, hNT, hks]
    show (updateSchedContext sc _ >>= _) _ = _
    rw [nd_bind_oneSc (Fl4ProofsA64.P3.Sched.updateSchedContext_eqA hks1 _), nd_gets_bindSc]
    show Fl4Spec.NonDet.when (t = (unbStA σ sc t xs ns xt).curThread) rescheduleRequired
      (unbStA σ sc t xs ns xt) = _
    rw [Fl4Spec.NonDet.when, if_pos (show t = (unbStA σ sc t xs ns xt).curThread from hct)]
  have keep : ∀ p, p ≠ t → p ≠ sc → (unbStA σ sc t xs ns xt).kheap p = σ.kheap p := fun p h1 h2 => by
    rw [unbStA_kheap hNT, if_neg h1, if_neg h2]
  have hpend : ∀ u, σ.schedulerAction = .switchThread u →
      (unbStA σ sc t xs ns xt).kheap u = σ.kheap u ∨ schedulable u σ = false := fun u e => by
    obtain ⟨u1, u2⟩ := hu u e
    by_cases c : u = sc
    · refine Or.inr (by
        cases hs : schedulable u σ
        · rfl
        · obtain ⟨-, -, x, hx, -⟩ := schedulable_actA hs
          rw [c, hks] at hx; cases hx)
    · exact Or.inl (keep u u1 c)
  have sched_eq : ∀ u, σ.schedulerAction = .switchThread u →
      schedulable u (unbStA σ sc t xs ns xt) = schedulable u σ := fun u e => by
    obtain ⟨u1, u2⟩ := hu u e
    have iff : schedulable u (unbStA σ sc t xs ns xt) = true ↔ schedulable u σ = true := by
      constructor
      · intro hs
        obtain ⟨⟨x, c, hx, hxs, y, k, hy, act⟩, hnr, z, hz, hrun⟩ := schedulable_actA hs
        rw [hx] at hz; cases hz
        have e1 : u ≠ sc := fun h => by
          rw [h, unbStA_kheap hNT, if_neg hNT, if_pos rfl] at hx; cases hx
        rw [keep u u1 e1] at hx
        have e2 : c ≠ sc := fun h => u2 x hx (h ▸ hxs)
        have e3 : c ≠ t := fun h => by
          rw [h, unbStA_kheap hNT, if_pos rfl] at hy; cases hy
        rw [keep c e3 e2] at hy
        refine schedulable_ofA hx hrun hxs hy ?_ hnr
        simpa [scActive, activeSc] using act
      · intro hs
        obtain ⟨⟨x, c, hx, hxs, y, k, hy, act⟩, hnr, z, hz, hrun⟩ := schedulable_actA hs
        rw [hx] at hz; cases hz
        have e1 : u ≠ sc := fun h => by rw [h, hks] at hx; cases hx
        have e2 : c ≠ sc := fun h => u2 x hx (h ▸ hxs)
        have e3 : c ≠ t := fun h => by rw [h, hkt] at hy; cases hy
        refine schedulable_ofA (by rw [keep u u1 e1]; exact hx) hrun hxs (by rw [keep c e3 e2]; exact hy) ?_ hnr
        simpa [scActive, activeSc] using act
    exact Bool.eq_iff_iff.2 iff
  have hr' : ActReadyA (unbStA σ sc t xs ns xt) := by
    intro u e hs
    have e' : σ.schedulerAction = .switchThread u := e
    obtain ⟨u1, u2⟩ := hu u e'
    rw [sched_eq u e'] at hs
    obtain ⟨x, scp, hx, hxs, h1, h2⟩ := hr u e' hs
    have c1 : u ≠ sc := fun h => by rw [h, hks] at hx; cases hx
    have c2 : scp ≠ sc := fun h => u2 x hx (h ▸ hxs)
    have c3 : scp ≠ t := fun h => by
      rw [h] at h1
      have v := readScRefillSufficient_of_getA h1
      have h2 : readSchedContext (Z := Unit) t σ = none := by
        show Option.bind (readObject t σ) _ = none
        simp [readObject, hkt, Fl4Spec.Lookup.ofail]
      have : readScRefillSufficient (Z := Unit) t 0 σ = none := by
        show Option.bind (Option.bind (readSchedContext t σ) _) _ = none
        rw [h2]; rfl
      rw [this] at v; cases v
    have es : (unbStA σ sc t xs ns xt).kheap scp = σ.kheap scp := keep scp c3 c2
    exact ⟨x, scp, (keep u u1 c1).trans hx, hxs, getScRefillSufficient_congrA es h1,
      getScRefillReady_congrA es rfl h2⟩
  rw [hstep, rescheduleRequired_preschedA hr']
  refine congrArg (fun σ2 : State Unit => (({((), σ2)} : Set (Unit × State Unit)), False)) ?_
  show ({ preschedA (unbStA σ sc t xs ns xt) with schedulerAction := .chooseNewThread } : State Unit) =
    unbWaitA (preschedA σ) t sc xs ns xt
  have flds : ∀ (π : State Unit), ({ unbStA π sc t xs ns xt with schedulerAction := .chooseNewThread } : State Unit) =
      unbWaitA π t sc xs ns xt := fun _ => rfl
  rw [← flds (preschedA σ)]
  cases e : σ.schedulerAction with
  | resumeCurThread =>
    have ns0 : ∀ u, σ.schedulerAction ≠ .switchThread u := fun u c => by rw [e] at c; cases c
    rw [preschedA_noswitchA ns0, preschedA_noswitchA (σ := unbStA σ sc t xs ns xt) (fun u => ns0 u)]
  | chooseNewThread =>
    have ns0 : ∀ u, σ.schedulerAction ≠ .switchThread u := fun u c => by rw [e] at c; cases c
    rw [preschedA_noswitchA ns0, preschedA_noswitchA (σ := unbStA σ sc t xs ns xt) (fun u => ns0 u)]
  | switchThread u =>
    have e1 : (unbStA σ sc t xs ns xt).schedulerAction = .switchThread u := e
    have se := sched_eq u e
    by_cases hs : schedulable u σ = true
    · obtain ⟨-, -, x, hx, -⟩ := schedulable_actA hs
      have c1 : u ≠ sc := fun h => by rw [h, hks] at hx; cases hx
      have hx' : (unbStA σ sc t xs ns xt).kheap u = some (.tcb x) := (keep u (hu u e).1 c1).trans hx
      unfold preschedA
      simp only [e, e1, hx, hx', se, hs, ↓reduceIte]
      rfl
    · have hs' : ¬ schedulable u (unbStA σ sc t xs ns xt) = true := by rw [se]; exact hs
      rw [preschedA_notschedA e hs, preschedA_notschedA e1 hs']
      rfl

/-- `preschedA` is `SIKA`. -/
theorem preschedA_sikaA {i : ObjRef} {M N : ObjRef → Prop} {don : Bool} {σ : State Unit} (hr : ActReadyA σ) :
    SIKA i M N don σ (preschedA σ) := by
  by_cases hp : ∃ u, σ.schedulerAction = .switchThread u
  swap
  · rw [preschedA_noswitchA (fun u e => hp ⟨u, e⟩)]
    exact SIKA.refl σ
  obtain ⟨u, hu⟩ := hp
  have e : { preschedA σ with schedulerAction := .chooseNewThread } = preschedA σ := by
    obtain ⟨q, a, h, -, -, -⟩ := preschedA_casesA σ
    have : (preschedA σ).schedulerAction = .chooseNewThread := by
      unfold preschedA
      simp only [hu]
      split
      · split_ifs <;> rfl
      · rfl
    rw [← this]
  have h := rescheduleRequired_sikA (i := i) (M := M) (N := N) (don := don) σ ((), preschedA σ)
    (by rw [rescheduleRequired_preschedA hr, e]; exact Set.mem_singleton _)
  exact h

/-- `SchedValidA` across `preschedA`. -/
theorem preschedA_schedValidA {σ : State Unit} (V : SchedValidA σ) : SchedValidA (preschedA σ) := by
  obtain ⟨q, a, h, hq, -, ha⟩ := preschedA_casesA σ
  rw [h]
  have act : ∀ p, ScActiveAtA σ p → ScActiveAtA { σ with readyQueues := q, schedulerAction := a } p := fun _ h => h
  refine ⟨fun d p y hy => ?_, fun e1 e2 => ?_, fun u x sc hx hb hs => act _ (V.blk u x sc hx hb hs),
    fun u hu => V.rls u hu⟩
  · rcases hq d p y hy with hm | ⟨-, hs⟩
    · exact V.rq d p y hm
    · obtain ⟨⟨x, sc, hx, hxs, k, n, hk, act'⟩, hnr, -⟩ := schedulable_actA hs
      exact ⟨⟨x, sc, hx, hxs, k, n, hk, act'⟩, hnr⟩
  · exact V.act (ha e1) e2

/-- The fields `preschedA` keeps. -/
structure PreSchedKeepA (σ σ' : State Unit) : Prop where
  kh : σ'.kheap = σ.kheap
  cur : σ'.curThread = σ.curThread
  idle : σ'.idleThread = σ.idleThread
  csc : σ'.curSc = σ.curSc
  time : σ'.curTime = σ.curTime
  con : σ'.consumedTime = σ.consumedTime
  rls : σ'.releaseQueue = σ.releaseQueue
  mach : σ'.machineState = σ.machineState
  noSw : ∀ u, σ'.schedulerAction ≠ .switchThread u
  spec : SpecSchedA σ σ'
  qk : QKeepA σ σ'
  notin : ∀ t, (∀ d p, t ∉ σ.readyQueues d p) → σ.schedulerAction ≠ .switchThread t →
    ∀ d p, t ∉ σ'.readyQueues d p

theorem preschedA_keepA (σ : State Unit) : PreSchedKeepA σ (preschedA σ) := by
  obtain ⟨q, a, h, hq, hna, -⟩ := preschedA_casesA σ
  rw [h]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hna, ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    QKeepA.of_kheap rfl ⟨rfl, rfl, rfl, rfl⟩, fun t h1 h2 d p hm => ?_⟩
  rcases hq d p t hm with c | ⟨c, -⟩
  exacts [h1 d p c, h2 c]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {AR : A → HwRootA → Prop} {Z : XSetsA}
  {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s : S}
  {a : A} {σ : State Unit} {m : McState}

/-- A pending switch target is not the current thread and does not hold the current thread's SC. -/
theorem RecvPreA.pendingSc (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {xt : Tcb} {sc : ObjRef} (hkt : σ.kheap (specPtr (L.curW s)) = some (.tcb xt))
    (hst : xt.tcbSchedContext = some sc) :
    ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr (L.curW s) ∧
      ∀ x, σ.kheap u = some (.tcb x) → x.tcbSchedContext ≠ some sc := fun u e => by
  have u1 := (J.pending e).1
  refine ⟨u1, fun x hx h => ?_⟩
  obtain ⟨y1, j, hy1, hb1⟩ := J.sr.inv.back u x sc hx h
  obtain ⟨y2, j2, hy2, hb2⟩ := J.sr.inv.back _ xt sc hkt hst
  rw [hy2] at hy1; cases hy1
  exact u1 (Option.some.inj (hb1.symm.trans hb2))

end

end

end Fl4ProofsA64.P3
