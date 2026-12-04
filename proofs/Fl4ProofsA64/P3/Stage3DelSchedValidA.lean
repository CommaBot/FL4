/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8, delete hooks): **F8 across the leaves of the cancel hooks**
(`cancel_all_ipc`, `cancel_all_signals`, `cancel_badged_sends`, `reply_remove`), shared pieces.

On `FIA` (`P3/Stage3SchedValidStepA`: F8 on the current thread's own SC, with the temporary F8(d)):

* `BoundActive t σ`: if `t`'s TCB has a bound SC, the SC is active (`ActTcbA`). For a woken waiter it is F8(c)'s
  `blk` captured before the state write.
* `possibleSwitchTo_fia'`: `possibleSwitchTo` keeps `FIA` from `BoundActive` of its target (a target without SC does
  nothing: the guard).
* `FIA.setNS`: a heap write that replaces a non-TCB, non-SC object by one keeps `FIA` (endpoint, notification, reply).
* `setThreadState_fia`: `setThreadState r ts` for a non-blocked `ts` keeps `FIA` and any predicate `R` preserved by
  a TCB replacement with the same SC and by action writes (`BoundActive t0`, ...).

No premise; new module.
-/
import Fl4ProofsA64.P3.Stage3SchedActivateA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Classical

noncomputable section

/-- A bound SC of `t`'s TCB is active. -/
def BoundActive (t : ObjRef) (σ : State Unit) : Prop :=
  ∀ x sc, σ.kheap t = some (.tcb x) → x.tcbSchedContext = some sc → ActTcbA σ t

theorem BoundActive.ofAct {t : ObjRef} {σ : State Unit} (h : ActTcbA σ t) : BoundActive t σ := fun _ _ _ _ => h

/-- `R` together with the target's `TgtA`. -/
abbrev RT (R : State Unit → Prop) (target : ObjRef) (σ : State Unit) : Prop := R σ ∧ TgtA target σ

/-- `possibleSwitchTo` keeps `FIA` and a frame `R` (preserved by queue and action writes) when its target's bound SC
(if any) is active. -/
theorem possibleSwitchTo_fia' (target : ObjRef) (R : State Unit → Prop)
    (hq : ∀ σ f, R σ → R { σ with readyQueues := f }) (ha : ∀ σ a, R σ → R { σ with schedulerAction := a }) :
    HT (fun σ => FIA σ ∧ BoundActive target σ ∧ R σ) (possibleSwitchTo (Z := Unit) target)
      (fun _ σ => FIA σ ∧ R σ) := by
  unfold Fl4SpecA64.possibleSwitchTo Fl4SpecA64.getTcbObjRef
  refine HT.bind (Q := fun scOpt σ => FIA σ ∧ R σ ∧ (scOpt ≠ none → ActTcbA σ target))
    (HT.threadGet _ target fun σ hσ x hx => ⟨hσ.1, hσ.2.2, fun hne => ?_⟩) fun scOpt => ?_
  · cases hs : x.tcbSchedContext with
    | none => exact absurd hs hne
    | some sc => exact hσ.2.1 x sc hx hs
  refine HT.bind (Q := fun inq σ => (FIA σ ∧ R σ ∧ (scOpt ≠ none → ActTcbA σ target)) ∧ inq = inReleaseQueue target σ)
    (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun inq => ?_
  refine HT.when (fun hc => ?_) (fun _ σ hσ => ⟨hσ.1.1, hσ.1.2.1⟩)
  refine HT.mono (P := fun σ => FIA σ ∧ RT R target σ) ?_
    (fun σ hσ => ⟨hσ.1.1, hσ.1.2.1, hσ.1.2.2 hc.1,
      fun m => hc.2 (by rw [hσ.2]; simp [inReleaseQueue, m])⟩) (fun _ _ h => h)
  have hq' : ∀ σ f, RT R target σ → RT R target { σ with readyQueues := f } := fun σ f h => ⟨hq σ f h.1, h.2⟩
  have ha' : ∀ σ a, RT R target σ → RT R target { σ with schedulerAction := a } := fun σ a h => ⟨ha σ a h.1, h.2⟩
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RT R target σ) (HT.gets _ fun σ hσ => hσ) fun curDom => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RT R target σ) (HT.threadGet _ target fun σ hσ x hx => hσ) fun targetDom => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RT R target σ) (HT.gets _ fun σ hσ => hσ) fun action => ?_
  have enqT : HT (fun σ => FIA σ ∧ RT R target σ) (tcbSchedAction (Z := Unit) tcbSchedEnqueue target)
      (fun _ σ => FIA σ ∧ RT R target σ) :=
    HT.mono (HT.enq target (RT R target) hq') (fun σ hσ => ⟨hσ.1, hσ.2, hσ.2.2.1, hσ.2.2.2⟩) (fun _ _ h => h)
  refine HT.mono (Q := fun _ σ => FIA σ ∧ RT R target σ) ?_ (fun σ hσ => hσ) (fun _ σ h => ⟨h.1, h.2.1⟩)
  refine HT.ite (fun _ => enqT) (fun _ => ?_)
  refine HT.ite (fun _ => ?_) (fun _ => ?_)
  · exact HT.bind (Q := fun _ σ => FIA σ ∧ RT R target σ) (resched_fia (RT R target) hq' ha') fun _ => enqT
  · exact HT.setAct (.switchThread target) (by intro e; cases e) (RT R target) ha'

/-- `BoundActive` of a family, and its preservation along `TKeepA`. -/
def BAs (S : List ObjRef) (σ : State Unit) : Prop := ∀ u ∈ S, BoundActive u σ

theorem BAs.ofTKeep {S : List ObjRef} {σ σ' : State Unit} (h : BAs S σ) (k : TKeepA σ σ') : BAs S σ' := by
  intro u hu x sc e hs
  obtain ⟨kc, kr, kq, ki, ka, kb, kf, ks, kcs⟩ := k
  obtain ⟨x0, e0, sc0, _⟩ := kb u x e
  exact (h u hu x0 sc e0 (by rw [← sc0]; exact hs)).ofTKeep ⟨kc, kr, kq, ki, ka, kb, kf, ks, kcs⟩

theorem BAs.queue {S : List ObjRef} {σ : State Unit} (h : BAs S σ) (f) : BAs S { σ with readyQueues := f } := h
theorem BAs.act {S : List ObjRef} {σ : State Unit} (h : BAs S σ) (a) : BAs S { σ with schedulerAction := a } := h
theorem BAs.tail {a : ObjRef} {S : List ObjRef} {σ : State Unit} (h : BAs (a :: S) σ) : BAs S σ :=
  fun u hu => h u (List.mem_cons_of_mem _ hu)

/-- Induction for `mapMx` with a list-indexed invariant. -/
theorem HT.mapMx {γ : Type} {f : γ → SMonad Unit Unit} (I : List γ → State Unit → Prop)
    (hs : ∀ a l, HT (I (a :: l)) (f a) (fun _ => I l)) :
    ∀ l, HT (I l) (NonDet.mapMx f l) (fun _ => I []) 
  | [] => fun σ h r hr => by
      have : r = ((), σ) := hr
      subst this; exact h
  | a :: l => by
      have : NonDet.mapMx f (a :: l) = (f a >>= fun _ => NonDet.mapMx f l) := rfl
      rw [this]
      exact HT.bind (hs a l) fun _ => HT.mapMx I hs l

/-- A heap object that is neither a TCB nor an SC. -/
def NSKo (ko : KernelObject) : Prop := (∀ x, ko ≠ .tcb x) ∧ ∀ y n, ko ≠ .schedContext y n

theorem setNS_tkeep {σ : State Unit} {p : ObjRef} {ko o : KernelObject} (hp : σ.kheap p = some ko)
    (hko : NSKo ko) (ho : NSKo o) :
    TKeepA σ { σ with kheap := Function.update σ.kheap p (some o) } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q y' hq => ?_, fun q y hq => ?_, ⟨fun q y k hq => ?_, rfl⟩⟩
  · by_cases e : q = p
    · subst e
      have hq' : o = .tcb y' := by simpa using hq
      exact absurd hq' (ho.1 y')
    · exact ⟨y', by simpa [Function.update_of_ne e] using hq, rfl, rfl⟩
  · by_cases e : q = p
    · subst e; rw [hp] at hq
      have hq' : ko = .tcb y := Option.some.inj hq
      exact absurd hq' (hko.1 y)
    · exact ⟨y, by simpa [Function.update_of_ne e] using hq, rfl⟩
  · by_cases e : q = p
    · subst e; rw [hp] at hq
      have hq' : ko = .schedContext y k := Option.some.inj hq
      exact absurd hq' (hko.2 y k)
    · exact ⟨y, by simpa [Function.update_of_ne e] using hq, rfl⟩

theorem FIA.setNS {σ : State Unit} {p : ObjRef} {ko o : KernelObject} (h : FIA σ) (hp : σ.kheap p = some ko)
    (hko : NSKo ko) (ho : NSKo o) : FIA { σ with kheap := Function.update σ.kheap p (some o) } :=
  h.ofTKeep (setNS_tkeep hp hko ho)

/-- **`setThreadState r ts` (a non-blocked `ts`) keeps `FIA` and any frame predicate `R`** preserved by a TCB
replacement with the same SC and by action writes. -/
theorem setThreadState_fia (r : ObjRef) (ts : ThreadState) (hts : BlockedTsA ts = false) (R : State Unit → Prop)
    (hT : ∀ σ p x x', σ.kheap p = some (.tcb x) → x'.tcbSchedContext = x.tcbSchedContext → R σ →
      R { σ with kheap := Function.update σ.kheap p (some (.tcb x')) })
    (hA : ∀ σ a, R σ → R { σ with schedulerAction := a }) :
    HT (fun σ => FIA σ ∧ R σ) (setThreadState (Z := Unit) r ts) (fun _ σ => FIA σ ∧ R σ) := by
  unfold Fl4SpecA64.setThreadState Fl4SpecA64.setThreadStateAct
  refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) ?_ fun _ => ?_
  · intro σ hσ r' hr
    unfold Fl4SpecA64.threadSet at hr
    obtain ⟨y1, hy1, h⟩ := mem_bindA.1 hr
    change y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) r σ) σ).1 at hy1
    cases hg : getTcb (Z := Unit) r σ with
    | none => rw [hg] at hy1; exact absurd hy1 (Set.notMem_empty _)
    | some x =>
      rw [hg] at hy1
      have e1 : y1 = (x, σ) := hy1
      subst e1
      obtain ⟨ko, hko, hr2⟩ := setObject_memA h
      rw [hr2]
      have hx := getTcb_kheapA hg
      exact ⟨hσ.1.ofTcbUpd hx (x' := { x with tcbState := ts }) rfl (fun hb => by rw [hts] at hb; cases hb),
        hT σ r x { x with tcbState := ts } hx rfl hσ.2⟩
  · refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) (HT.gets _ fun σ hσ => hσ) fun cur => ?_
    refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) (HT.gets _ fun σ hσ => hσ) fun act => ?_
    refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) (HT.gets _ fun σ hσ => hσ) fun sched => ?_
    exact HT.when (fun _ => HT.setAct .chooseNewThread (by intro e; cases e) R hA) (fun _ σ hσ => hσ)


/-! ## Endpoint/notification/reply writes and reads keep `TKeepA` -/

theorem nsko_ntfn (e : Notification) : NSKo (.notification e) := by
  unfold NSKo; exact ⟨fun x h => (by cases h), fun y n h => (by cases h)⟩
theorem nsko_ep (e : Endpoint) : NSKo (.endpoint e) := by
  unfold NSKo; exact ⟨fun x h => (by cases h), fun y n h => (by cases h)⟩
theorem nsko_reply (e : Reply) : NSKo (.reply e) := by
  unfold NSKo; exact ⟨fun x h => (by cases h), fun y n h => (by cases h)⟩

theorem setSimpleKo_tpres {α : Type} [Nonempty α] (f : α → KernelObject) (hf : ∀ e, NSKo (f e)) (p : ObjRef)
    (e : α) : TPres (setSimpleKo (Z := Unit) f p e) := by
  intro σ r hr
  unfold setSimpleKo at hr
  obtain ⟨y1, hy1, h1⟩ := mem_bindA.1 hr
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, h2⟩ := mem_bindA.1 h1
    obtain ⟨hP2, rfl⟩ := hy2
    obtain ⟨y3, hy3, h3⟩ := mem_bindA.1 h2
    obtain ⟨hP3, rfl⟩ := hy3
    obtain ⟨ko', hko, hr2⟩ := setObject_memA h3
    have hns : NSKo ko := by
      unfold partialInv at hP3
      by_cases hu : ∃! y, f y = ko
      · obtain ⟨y, hy, _⟩ := hu
        rw [← hy]; exact hf y
      · rw [if_neg hu] at hP3; exact absurd rfl hP3
    rw [hr2]
    exact setNS_tkeep hk hns (hf e)

theorem getSimpleKo_tpres {α : Type} [Nonempty α] (f : α → KernelObject) (p : ObjRef) :
    TPres (getSimpleKo (Z := Unit) f p) := by
  unfold getSimpleKo
  refine PresR.bind TPresInst.pres (fun kobj => ?_)
  refine PresR.bind TPresInst.pres (fun _ => ?_)
  cases partialInv f kobj with
  | some e => exact PresR.pure e
  | none => exact PresR.fail

instance (p : ObjRef) : TPresInst (getNotification (Z := Unit) p) := ⟨getSimpleKo_tpres _ p⟩
instance (p : ObjRef) : TPresInst (getEndpoint (Z := Unit) p) := ⟨getSimpleKo_tpres _ p⟩
instance (p : ObjRef) : TPresInst (getReply (Z := Unit) p) := ⟨getSimpleKo_tpres _ p⟩
instance (p : ObjRef) (e : Notification) : TPresInst (setNotification (Z := Unit) p e) :=
  ⟨setSimpleKo_tpres _ nsko_ntfn p e⟩
instance (p : ObjRef) (e : Endpoint) : TPresInst (setEndpoint (Z := Unit) p e) :=
  ⟨setSimpleKo_tpres _ nsko_ep p e⟩
instance (p : ObjRef) (e : Reply) : TPresInst (setReply (Z := Unit) p e) :=
  ⟨setSimpleKo_tpres _ nsko_reply p e⟩

theorem HT.ofTPres {α : Type} {m : SMonad Unit α} (h : TPres m) (R : State Unit → Prop)
    (hR : ∀ σ σ', TKeepA σ σ' → R σ → R σ') :
    HT (fun σ => FIA σ ∧ R σ) m (fun _ σ => FIA σ ∧ R σ) :=
  fun σ hσ r hr => ⟨hσ.1.ofTKeep (h σ r hr), hR _ _ (h σ r hr) hσ.2⟩

theorem tcbNtfnDequeue_fia (t n : ObjRef) (R : State Unit → Prop) (hR : ∀ σ σ', TKeepA σ σ' → R σ → R σ') :
    HT (fun σ => FIA σ ∧ R σ) (tcbNtfnDequeue (Z := Unit) t n) (fun _ σ => FIA σ ∧ R σ) :=
  HT.ofTPres (by unfold tcbNtfnDequeue; tpres) R hR

theorem tcbEpDequeue_fia (t n : ObjRef) (R : State Unit → Prop) (hR : ∀ σ σ', TKeepA σ σ' → R σ → R σ') :
    HT (fun σ => FIA σ ∧ R σ) (tcbEpDequeue (Z := Unit) t n) (fun _ σ => FIA σ ∧ R σ) :=
  HT.ofTPres (by unfold tcbEpDequeue; tpres) R hR

instance (p : ObjRef) : TPresInst (refillPopHead (Z := Unit) p) := ⟨by unfold refillPopHead; tpres⟩
instance (p : ObjRef) (f : Refill → Refill) : TPresInst (updateRefillHd (Z := Unit) p f) :=
  ⟨by unfold updateRefillHd; tpres⟩
instance (p : ObjRef) : TPresInst (mergeOverlappingRefills (Z := Unit) p) :=
  ⟨by unfold mergeOverlappingRefills; tpres⟩
instance (p : ObjRef) : TPresInst (refillHeadOverlappingLoop (Z := Unit) p) :=
  ⟨by unfold refillHeadOverlappingLoop; tpres⟩
instance (p : ObjRef) : TPresInst (refillUnblockCheck (Z := Unit) p) :=
  ⟨by unfold refillUnblockCheck; tpres⟩

theorem refillCheck_fia (scOpt : Option ObjRef) (R : State Unit → Prop) (hR : ∀ σ σ', TKeepA σ σ' → R σ → R σ') :
    HT (fun σ => FIA σ ∧ R σ) (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) scOpt)
      (fun _ σ => FIA σ ∧ R σ) :=
  HT.ofTPres (by unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck; tpres) R hR

/-! ## `BAs` across a TCB replacement with the same SC -/

theorem actTcb_upd {σ : State Unit} {p : ObjRef} {x x' : Tcb} (hx : σ.kheap p = some (.tcb x))
    (h1 : x'.tcbSchedContext = x.tcbSchedContext) {u : ObjRef} (h : ActTcbA σ u) :
    ActTcbA { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } u := by
  obtain ⟨z, sc, e, es, y, k, ey, ea⟩ := h
  have hne : sc ≠ p := fun h => by subst h; rw [hx] at ey; cases ey
  by_cases hu : u = p
  · subst hu
    rw [hx] at e
    have hz := Option.some.inj e
    injection hz with hz
    subst hz
    exact ⟨x', sc, by simp, h1.trans es, y, k, by simp [Function.update_of_ne hne, ey], ea⟩
  · exact ⟨z, sc, by simp [Function.update_of_ne hu, e], es, y, k, by simp [Function.update_of_ne hne, ey], ea⟩

theorem BAs.tcbUpd {S : List ObjRef} {σ : State Unit} {p : ObjRef} {x x' : Tcb} (h : BAs S σ)
    (hx : σ.kheap p = some (.tcb x)) (h1 : x'.tcbSchedContext = x.tcbSchedContext) :
    BAs S { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
  intro u hu z sc e hs
  by_cases hup : u = p
  · subst hup
    have hz : x' = z := by simpa using e
    subst hz
    exact actTcb_upd hx h1 (h u hu x sc hx (by rw [← h1]; exact hs))
  · have e' : σ.kheap u = some (.tcb z) := by simpa [Function.update_of_ne hup] using e
    exact actTcb_upd hx h1 (h u hu z sc e' hs)

/-- `removeAndRestartNtfnQueuedThread`'s per-thread step keeps `FIA` and the bound-SC activity of the rest. -/
theorem removeNtfn_fia (t n : ObjRef) (S : List ObjRef) :
    HT (fun σ => FIA σ ∧ BAs (t :: S) σ) (removeAndRestartNtfnQueuedThread (Z := Unit) t n)
      (fun _ σ => FIA σ ∧ BAs S σ) := by
  unfold removeAndRestartNtfnQueuedThread
  have hR : ∀ σ σ', TKeepA σ σ' → BAs (t :: S) σ → BAs (t :: S) σ' := fun _ _ k h => h.ofTKeep k
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ) (tcbNtfnDequeue_fia t n _ hR) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ)
    (setThreadState_fia t .restart rfl (BAs (t :: S)) (fun σ p x x' hx h1 h => h.tcbUpd hx h1)
      (fun σ a h => h.act a)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ)
    (HT.mono (P := fun σ => FIA σ ∧ BAs (t :: S) σ) (m := getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t)
      (HT.ofTPres (by unfold getTcbObjRef; tpres) _ hR) (fun σ h => h) (fun _ _ h => h)) fun scOpt => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ) (refillCheck_fia scOpt _ hR) fun _ => ?_
  exact HT.mono (possibleSwitchTo_fia' t (BAs S) (fun σ f h => h.queue f) (fun σ a h => h.act a))
    (fun σ h => ⟨h.1, fun x sc hx hs => h.2 t (List.mem_cons_self ..) x sc hx hs, h.2.tail⟩) (fun _ _ h => h)



theorem partialInv_ntfn {kobj : KernelObject} {e : Notification}
    (he : partialInv KernelObject.notification kobj = some e) : KernelObject.notification e = kobj := by
  unfold partialInv at he
  by_cases hu : ∃! y, KernelObject.notification y = kobj
  · rw [if_pos hu] at he
    have := Option.some.inj he
    unfold The at this
    rw [dif_pos hu] at this
    rw [← this]; exact (Classical.choose_spec hu).1
  · rw [if_neg hu] at he; cases he

/-- `getNotification` returns the stored notification and leaves the state alone. -/
theorem getNotification_mem {σ : State Unit} {n : ObjRef} {r : Notification × State Unit}
    (h : r ∈ (getNotification (Z := Unit) n σ).1) : σ.kheap n = some (.notification r.1) ∧ r.2 = σ := by
  unfold getNotification getSimpleKo at h
  obtain ⟨y1, hy1, h1⟩ := mem_bindA.1 h
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap n) σ).1 := hy1
  cases hk : σ.kheap n with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, h2⟩ := mem_bindA.1 h1
    obtain ⟨hP2, rfl⟩ := hy2
    cases hp : partialInv KernelObject.notification ko with
    | none => rw [hp] at h2; exact absurd h2 (Set.notMem_empty _)
    | some e =>
      rw [hp] at h2
      have e2 : r = (e, σ) := h2
      subst e2
      exact ⟨by rw [partialInv_ntfn hp], rfl⟩

/-- **`cancelAllSignals` keeps `FIA`**, given that the bound SCs of the waiting queue are active. -/
theorem cancelAllSignals_fia (n : ObjRef) :
    HT (fun σ => FIA σ ∧ ∀ x q, σ.kheap n = some (.notification x) → x.ntfnObj = .waitingNtfn q → BAs q σ)
      (cancelAllSignals (Z := Unit) n) (fun _ σ => FIA σ) := by
  unfold cancelAllSignals
  refine HT.bind (Q := fun nt σ => FIA σ ∧ ∀ q, nt.ntfnObj = .waitingNtfn q → BAs q σ) ?_ fun nt => ?_
  · intro σ hσ r hr
    obtain ⟨hk, hs⟩ := getNotification_mem hr
    obtain ⟨a, s'⟩ := r
    simp only at hk hs ⊢
    subst hs
    exact ⟨hσ.1, fun q hq => hσ.2 a q hk hq⟩
  · rcases nt with ⟨o, b, s⟩
    cases o with
    | waitingNtfn q =>
      dsimp only
      refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs [] σ)
        (HT.mono (HT.mapMx (fun l σ => FIA σ ∧ BAs l σ) (fun a l => removeNtfn_fia a n l) q)
          (fun σ h => ⟨h.1, h.2 q rfl⟩) (fun _ _ h => h)) fun _ => ?_
      exact HT.mono (resched_fia (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (fun σ h => ⟨h.1, trivial⟩) (fun _ _ h => h.1)
    | idleNtfn => exact HT.pure () (fun σ h => h.1)
    | activeNtfn _ => exact HT.pure () (fun σ h => h.1)


/-! ## The IPC restarts and the endpoint hooks -/

structure FrameOK (R : State Unit → Prop) : Prop where
  keep : ∀ σ σ', TKeepA σ σ' → R σ → R σ'
  tcb : ∀ σ p x x', σ.kheap p = some (.tcb x) → x'.tcbSchedContext = x.tcbSchedContext → R σ →
    R { σ with kheap := Function.update σ.kheap p (some (.tcb x')) }
  act : ∀ σ a, R σ → R { σ with schedulerAction := a }

theorem FrameOK.bas (S : List ObjRef) : FrameOK (BAs S) :=
  ⟨fun _ _ k h => h.ofTKeep k, fun _ _ _ _ hx h1 h => h.tcbUpd hx h1, fun _ a h => h.act a⟩

instance (r : ObjRef) (u : (Option ObjRef → Option ObjRef) → Reply → Reply) (v : Option ObjRef) :
    TPresInst (setReplyObjRef (Z := Unit) u r v) :=
  ⟨by
    unfold setReplyObjRef updateSkObjRef
    exact PresR.bind (getSimpleKo_tpres _ _) fun _ => setSimpleKo_tpres _ nsko_reply _ _⟩

theorem replyUnlinkTcb_fia (t r : ObjRef) (R : State Unit → Prop) (F : FrameOK R) :
    HT (fun σ => FIA σ ∧ R σ) (replyUnlinkTcb (Z := Unit) t r) (fun _ σ => FIA σ ∧ R σ) := by
  unfold replyUnlinkTcb
  have tp : ∀ {β : Type} {m : SMonad Unit β}, TPres m →
      HT (fun σ => FIA σ ∧ R σ) m (fun _ σ => FIA σ ∧ R σ) := fun h => HT.ofTPres h R F.keep
  refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) (tp (by tpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) (tp (by tpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) (tp (by tpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) (tp (by tpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) (tp (by tpres)) fun _ => ?_
  exact setThreadState_fia t .inactive rfl R F.tcb F.act

/-- The restart sequence of `restart_thread_if_no_fault`'s fault-free arm. -/
theorem restartSeq_fia (t : ObjRef) (S : List ObjRef) :
    HT (fun σ => FIA σ ∧ BAs (t :: S) σ)
      (do setThreadState (Z := Unit) t .restart
          let scOpt ← getTcbObjRef Tcb.tcbSchedContext t
          ifSporadicCurScAssertRefillUnblockCheck scOpt
          possibleSwitchTo t)
      (fun _ σ => FIA σ ∧ BAs S σ) := by
  have hR : ∀ σ σ', TKeepA σ σ' → BAs (t :: S) σ → BAs (t :: S) σ' := fun _ _ k h => h.ofTKeep k
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ)
    (setThreadState_fia t .restart rfl (BAs (t :: S)) (fun σ p x x' hx h1 h => h.tcbUpd hx h1)
      (fun σ a h => h.act a)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ)
    (HT.ofTPres (by unfold getTcbObjRef; tpres) _ hR) fun scOpt => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ) (refillCheck_fia scOpt _ hR) fun _ => ?_
  exact HT.mono (possibleSwitchTo_fia' t (BAs S) (fun σ f h => h.queue f) (fun σ a h => h.act a))
    (fun σ h => ⟨h.1, fun x sc hx hs => h.2 t (List.mem_cons_self ..) x sc hx hs, h.2.tail⟩) (fun _ _ h => h)

theorem restartThreadIfNoFault_fia (t : ObjRef) (S : List ObjRef) :
    HT (fun σ => FIA σ ∧ BAs (t :: S) σ) (restartThreadIfNoFault (Z := Unit) t)
      (fun _ σ => FIA σ ∧ BAs S σ) := by
  unfold restartThreadIfNoFault
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ)
    (HT.ofTPres (by tpres) _ (FrameOK.bas _).keep) fun fault => ?_
  refine HT.ite (fun _ => restartSeq_fia t S) (fun _ => ?_)
  exact HT.mono (setThreadState_fia t .inactive rfl (BAs (t :: S)) (FrameOK.bas _).tcb (FrameOK.bas _).act)
    (fun σ h => h) (fun _ σ h => ⟨h.1, h.2.tail⟩)

theorem removeEp_fia (t ep : ObjRef) (S : List ObjRef) :
    HT (fun σ => FIA σ ∧ BAs (t :: S) σ) (removeAndRestartEpQueuedThread (Z := Unit) t ep)
      (fun _ σ => FIA σ ∧ BAs S σ) := by
  unfold removeAndRestartEpQueuedThread
  have F := FrameOK.bas (t :: S)
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ) (tcbEpDequeue_fia t ep _ F.keep) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ) (HT.ofTPres (by tpres) _ F.keep) fun st => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ) (HT.ofTPres (by tpres) _ F.keep) fun replyOpt => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ) ?_ fun _ => restartThreadIfNoFault_fia t S
  cases replyOpt with
  | none => exact HT.ofTPres (PresR.pure _) _ F.keep
  | some r => exact replyUnlinkTcb_fia t r _ F



theorem partialInv_ep {kobj : KernelObject} {e : Endpoint}
    (he : partialInv KernelObject.endpoint kobj = some e) : KernelObject.endpoint e = kobj := by
  unfold partialInv at he
  by_cases hu : ∃! y, KernelObject.endpoint y = kobj
  · rw [if_pos hu] at he
    have := Option.some.inj he
    unfold The at this
    rw [dif_pos hu] at this
    rw [← this]; exact (Classical.choose_spec hu).1
  · rw [if_neg hu] at he; cases he

theorem getEndpoint_mem {σ : State Unit} {n : ObjRef} {r : Endpoint × State Unit}
    (h : r ∈ (getEndpoint (Z := Unit) n σ).1) : σ.kheap n = some (.endpoint r.1) ∧ r.2 = σ := by
  unfold getEndpoint getSimpleKo at h
  obtain ⟨y1, hy1, h1⟩ := mem_bindA.1 h
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap n) σ).1 := hy1
  cases hk : σ.kheap n with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, h2⟩ := mem_bindA.1 h1
    obtain ⟨hP2, rfl⟩ := hy2
    cases hp : partialInv KernelObject.endpoint ko with
    | none => rw [hp] at h2; exact absurd h2 (Set.notMem_empty _)
    | some e =>
      rw [hp] at h2
      have e2 : r = (e, σ) := h2
      subst e2
      exact ⟨by rw [partialInv_ep hp], rfl⟩

/-- **`cancelAllIpc` keeps `FIA`**, given that the bound SCs of the endpoint's queue are active. -/
theorem cancelAllIpc_fia (ep : ObjRef) :
    HT (fun σ => FIA σ ∧ ∀ x, σ.kheap ep = some (.endpoint x) → BAs x.epQueue σ)
      (cancelAllIpc (Z := Unit) ep) (fun _ σ => FIA σ) := by
  unfold cancelAllIpc
  refine HT.bind (Q := fun e σ => FIA σ ∧ BAs e.epQueue σ) ?_ fun e => ?_
  · intro σ hσ r hr
    obtain ⟨hk, hs⟩ := getEndpoint_mem hr
    obtain ⟨a, s'⟩ := r
    simp only at hk hs ⊢
    subst hs
    exact ⟨hσ.1, hσ.2 a hk⟩
  · have main : ∀ q : List ObjRef, HT (fun σ => FIA σ ∧ BAs q σ)
        (do let queue ← (pure q : SMonad Unit (List ObjRef))
            NonDet.mapMx (fun t => removeAndRestartEpQueuedThread (Z := Unit) t ep) queue
            rescheduleRequired) (fun _ σ => FIA σ) := fun q =>
      HT.bind (Q := fun r σ => FIA σ ∧ BAs r σ) (HT.pure q fun σ h => h) fun queue =>
      HT.bind (Q := fun _ σ => FIA σ ∧ BAs [] σ)
        (HT.mapMx (fun l σ => FIA σ ∧ BAs l σ) (fun a l => removeEp_fia a ep l) queue) fun _ =>
        HT.mono (resched_fia (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (fun σ h => ⟨h.1, trivial⟩) (fun _ _ h => h.1)
    cases e with
    | idleEP => exact HT.pure () (fun σ h => h.1)
    | sendEP q => exact HT.mono (main q) (fun σ h => h) (fun _ _ h => h)
    | recvEP q => exact HT.mono (main q) (fun σ h => h) (fun _ _ h => h)

theorem removeBadged_fia (t ep : ObjRef) (badge : Badge) (S : List ObjRef) :
    HT (fun σ => FIA σ ∧ BAs (t :: S) σ) (removeAndRestartBadgedThread (Z := Unit) t ep badge)
      (fun _ σ => FIA σ ∧ BAs S σ) := by
  unfold removeAndRestartBadgedThread
  have F := FrameOK.bas (t :: S)
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ) (HT.ofTPres (by tpres) _ F.keep) fun st => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => ⟨h.1, h.2.tail⟩)
  exact HT.bind (Q := fun _ σ => FIA σ ∧ BAs (t :: S) σ) (tcbEpDequeue_fia t ep _ F.keep) fun _ =>
    restartThreadIfNoFault_fia t S

theorem cancelBadgedSends_fia (ep : ObjRef) (badge : Badge) :
    HT (fun σ => FIA σ ∧ ∀ x, σ.kheap ep = some (.endpoint x) → BAs x.epQueue σ)
      (cancelBadgedSends (Z := Unit) ep badge) (fun _ σ => FIA σ) := by
  unfold cancelBadgedSends
  refine HT.bind (Q := fun e σ => FIA σ ∧ BAs e.epQueue σ) ?_ fun e => ?_
  · intro σ hσ r hr
    obtain ⟨hk, hs⟩ := getEndpoint_mem hr
    obtain ⟨a, s'⟩ := r
    simp only at hk hs ⊢
    subst hs
    exact ⟨hσ.1, hσ.2 a hk⟩
  · cases e with
    | sendEP q =>
      exact HT.bind (Q := fun _ σ => FIA σ ∧ BAs [] σ)
        (HT.mapMx (fun l σ => FIA σ ∧ BAs l σ) (fun a l => removeBadged_fia a ep badge l) q) fun _ =>
        HT.mono (resched_fia (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (fun σ h => ⟨h.1, trivial⟩) (fun _ _ h => h.1)
    | idleEP => exact HT.pure () (fun σ h => h.1)
    | recvEP q => exact HT.pure () (fun σ h => h.1)


/-- **The side premise of the cancel hooks from F8(c)**: the queue's threads are blocked, so their bound SCs are
active. -/
theorem BAs.ofBlocked {σ : State Unit} (h : FIA σ) {q : List ObjRef}
    (hb : ∀ t ∈ q, ∀ x, σ.kheap t = some (.tcb x) → BlockedTsA x.tcbState = true) : BAs q σ :=
  fun u hu x sc e hs =>
    let ⟨y, k, ey, ea⟩ := h.1.blk u x sc e (hb u hu x e) hs
    ⟨x, sc, e, hs, y, k, ey, ea⟩

end

end Fl4ProofsA64.P3.Sched
