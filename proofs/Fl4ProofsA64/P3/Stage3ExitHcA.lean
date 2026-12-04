/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8, queue item 4): **the exit state's spec facts for `JSyscallA`**.

At the end of a kernel exit (`fl4Schedule`, then `fl4ActivateThread`) from a state `σ0`:

* **`exit_hc`**: the current thread's TCB has `σ.curSc` as its SC (`HcA`). `fl4ScAndTimer`'s `fl4SwitchSchedContext`
  sets `curSc` to the current thread's SC (`fl4ScAndTimer_hc`) and nothing after it moves the current thread, an SC
  binding or `curSc`; the activation keeps all three (`CcEq`).
* **`activate_run`**: after `fl4ActivateThread` the current thread's TCB is `running` if it was restarting, and
  otherwise in the state it had (`running`, `runningVM`, `idleThreadState`), so a non-idle current thread that was not
  in `idleThreadState` is `running` or `runningVM`.
* **`exit_fields_rel`**: with `YieldQueueRelA` at the exit state (`finish_refinesA`'s post), `JSyscallA`'s `running`,
  `curSc` and `cur` fields.

Named premises: the current thread at the exit is not the idle thread and, before the activation, not in
`idleThreadState` (`SInvXA.idleTcb` makes only the idle TCB so), the entry's.

No premise otherwise; new module.
-/
import Fl4ProofsA64.P3.Stage3SigSchedValidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

/-- The current thread's TCB (if any) has `curSc` as its SC. -/
def HcA (σ : State Unit) : Prop :=
  ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some σ.curSc

theorem HcA.ofTKeep {σ σ' : State Unit} (h : HcA σ) (k : TKeepA σ σ') : HcA σ' := by
  obtain ⟨kc, kr, kq, ki, ka, kb, kf, ks, kcs⟩ := k
  intro x hx
  obtain ⟨x0, e0, sc0, -⟩ := kb _ x hx
  rw [kc] at e0
  rw [sc0, kcs]
  exact h x0 e0

theorem HT.ofTP {α : Type} {m : SMonad Unit α} (h : TPres m) (R : State Unit → Prop)
    (hR : ∀ σ σ', TKeepA σ σ' → R σ → R σ') : HT R m (fun _ => R) :=
  fun σ hσ r hr => hR _ _ (h σ r hr) hσ

theorem HT.ofAP {α : Type} {m : SMonad Unit α} (h : APres m) (R : State Unit → Prop)
    (hR : ∀ σ σ', ActKeepA σ σ' → R σ → R σ') : HT R m (fun _ => R) :=
  fun σ hσ r hr => hR _ _ (h σ r hr) hσ

instance (q : List ObjRef) : TPresInst (fl4ReleaseDeadline (Z := Unit) q) := ⟨by unfold fl4ReleaseDeadline; tpres⟩
instance (timer : State Unit → Fl4TimerView) : TPresInst (fl4SetNextInterrupt (Z := Unit) timer) :=
  ⟨by unfold fl4SetNextInterrupt; tpres⟩

/-- **`fl4SwitchSchedContext` leaves the current thread's SC as `curSc`.** -/
theorem fl4SwitchSchedContext_hc :
    HT (fun _ => True) (fl4SwitchSchedContext (Z := Unit)) (fun _ τ => HcA τ) := by
  unfold fl4SwitchSchedContext
  refine HT.bind (Q := fun s σ => σ = s) (HT.get fun σ _ => rfl) fun s => ?_
  refine HT.bind (Q := fun target σ => ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some target)
    (HT.bind (Q := fun tOpt σ => σ = s ∧ ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = tOpt) ?_
      fun tOpt => ?_) fun target => ?_
  · show HT _ (threadGet (Z := Unit) Tcb.tcbSchedContext s.curThread) _
    refine HT.threadGet _ _ fun σ hσ x hx => ⟨hσ, fun y hy => ?_⟩
    subst hσ
    rw [hx] at hy
    have := KernelObject.tcb.inj (Option.some.inj hy)
    subst this; rfl
  · exact HT.assertOpt _ fun a ha σ hσ x hx => by rw [hσ.2 x hx]; exact ha
  have hR : ∀ σ σ', ActKeepA σ σ' → (∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some target) →
      (∀ x, σ'.kheap σ'.curThread = some (.tcb x) → x.tcbSchedContext = some target) := fun σ σ' k h x hx => by
    rw [k.2.1] at hx
    exact h x ((k.2.2.2.1 _ x).1 hx)
  refine HT.bind (Q := fun _ σ => ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some target)
    (HT.ofAP (by apres) _ hR) fun _ => ?_
  refine HT.bind (Q := fun _ σ => ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some target)
    (HT.gets _ fun σ hσ => hσ) fun reprogram => ?_
  refine HT.bind (Q := fun _ σ => ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some target)
    (HT.when (fun _ => HT.ofAP (by apres) _ hR) (fun _ σ hσ => hσ)) fun _ => ?_
  exact HT.modify _ fun σ hσ x hx => hσ x hx

theorem hcOfKeep {σ σ' : State Unit} (h : HcA σ) (k : TKeepA σ σ') : HcA σ' := h.ofTKeep k

/-- **`fl4ScAndTimer` leaves the current thread's SC as `curSc`.** -/
theorem fl4ScAndTimer_hc (timer : State Unit → Fl4TimerView) :
    HT (fun _ => True) (fl4ScAndTimer (Z := Unit) timer) (fun _ τ => HcA τ) := by
  unfold fl4ScAndTimer
  refine HT.bind (Q := fun _ σ => HcA σ) fl4SwitchSchedContext_hc fun _ => ?_
  refine HT.bind (Q := fun _ σ => HcA σ) (HT.gets _ fun σ hσ => hσ) fun reprogram => ?_
  exact HT.when (fun _ => HT.ofTP (by tpres) _ fun σ σ' k h => h.ofTKeep k) (fun _ σ hσ => hσ)

theorem fl4Schedule_hc (limit : Nat) (timer : State Unit → Fl4TimerView) :
    HT (fun _ => True) (fl4Schedule (Z := Unit) limit timer) (fun _ τ => HcA τ) := by
  unfold fl4Schedule
  refine HT.bind (Q := fun _ _ => True) (fun σ _ r hr => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun σ _ r hr => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun σ _ r hr => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun σ _ r hr => trivial) fun _ => ?_
  exact fl4ScAndTimer_hc timer


/-! ## The activation keeps the current thread, `curSc` and the current TCB's SC -/

def CcEq (σ σ' : State Unit) : Prop :=
  σ'.curThread = σ.curThread ∧ σ'.curSc = σ.curSc ∧
    ∀ x', σ'.kheap σ.curThread = some (.tcb x') → ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      x'.tcbSchedContext = x.tcbSchedContext

instance : PreO CcEq where
  refl _ := ⟨rfl, rfl, fun x' h => ⟨x', h, rfl⟩⟩
  trans {a b c} h1 h2 := by
    obtain ⟨c1, s1, t1⟩ := h1
    obtain ⟨c2, s2, t2⟩ := h2
    refine ⟨c2.trans c1, s2.trans s1, fun x'' hx => ?_⟩
    have hx' : c.kheap b.curThread = some (.tcb x'') := by rw [c1]; exact hx
    obtain ⟨x', e', sc'⟩ := t2 x'' hx'
    rw [c1] at e'
    obtain ⟨x, e, sc⟩ := t1 x' e'
    exact ⟨x, e, sc'.trans sc⟩

class QPresInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : PresR CcEq m

instance (priority := 10) {α : Type} {m : SMonad Unit α} [h : TPresInst m] : QPresInst m :=
  ⟨fun s x hx => by
    have k := h.pres s x hx
    obtain ⟨kc, kr, kq, ki, ka, kb, kf, ks, kcs⟩ := k
    refine ⟨kc, kcs, fun x' hx' => ?_⟩
    rw [← kc] at hx'
    obtain ⟨x0, e0, sc0, -⟩ := kb _ x' hx'
    rw [kc] at e0
    exact ⟨x0, e0, sc0⟩⟩

instance (priority := 900) {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : QPresInst m]
    [hf : ∀ a, QPresInst (f a)] : QPresInst (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩
instance (priority := 900) {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : QPresInst m] :
    QPresInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩
instance (priority := 900) {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : QPresInst a]
    [hb : QPresInst b] : QPresInst (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩

macro "qpresHc" : tactic => `(tactic|
  repeat' (first
    | exact QPresInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.ite' ?_ ?_
    | (refine PresR.modify _ (fun _ => ⟨rfl, rfl, fun x' hx' => ⟨x', hx', rfl⟩⟩))
    | dsimp only
    | split))

instance (r : ObjRef) (ts : ThreadState) : QPresInst (setThreadState (Z := Unit) r ts) :=
  ⟨by
    unfold setThreadState setThreadStateAct
    refine PresR.bind (fun σ x hx => ?_) (fun _ => ?_)
    · obtain ⟨x0, hx0, hr2⟩ := threadSet_spec hx
      rw [hr2]
      refine ⟨rfl, rfl, fun x' hx' => ?_⟩
      have hx'' : Function.update σ.kheap r (some (.tcb { x0 with tcbState := ts })) σ.curThread =
          some (.tcb x') := hx'
      by_cases e : σ.curThread = r
      · rw [e] at hx''
        simp only [Function.update_self] at hx''
        have := KernelObject.tcb.inj (Option.some.inj hx'')
        subst this
        exact ⟨x0, e ▸ hx0, rfl⟩
      · rw [Function.update_of_ne e] at hx''
        exact ⟨x', hx'', rfl⟩
    · qpresHc⟩

theorem activate_cc : PresR CcEq (fl4ActivateThread (Z := Unit)) := by
  unfold fl4ActivateThread fl4ActivateState getTcbObjRef
  qpresHc

theorem HcA.ofCc {σ σ' : State Unit} (h : HcA σ) (c : CcEq σ σ') : HcA σ' := by
  intro x hx
  rw [c.1] at hx
  obtain ⟨x0, e0, sc0⟩ := c.2.2 x hx
  rw [sc0, c.2.1]
  exact h x0 e0

/-- **`exit_hc`**: the current thread's SC is `curSc` after `fl4Schedule` and `fl4ActivateThread`. -/
theorem exit_hc (limit : Nat) (timer : State Unit → Fl4TimerView) {σ0 τ1 τ2 : State Unit}
    (h1 : ((), τ1) ∈ (fl4Schedule (Z := Unit) limit timer σ0).1)
    (h2 : ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1) : HcA τ2 :=
  (fl4Schedule_hc limit timer σ0 trivial ((), τ1) h1).ofCc (activate_cc τ1 ((), τ2) h2)


/-! ## The current thread's state after the activation -/

theorem setThreadStateSt (r : ObjRef) (ts : ThreadState) (R : State Unit → Prop)
    (hT : ∀ σ x, σ.kheap r = some (.tcb x) → R σ →
      R { σ with kheap := Function.update σ.kheap r (some (.tcb { x with tcbState := ts })) })
    (hA : ∀ σ a, R σ → R { σ with schedulerAction := a }) :
    HT R (setThreadState (Z := Unit) r ts) (fun _ σ => R σ ∧ StIs r ts σ) := by
  unfold Fl4SpecA64.setThreadState Fl4SpecA64.setThreadStateAct
  refine HT.bind (Q := fun _ σ => R σ ∧ StIs r ts σ) ?_ fun _ => ?_
  · intro σ hσ r' hr
    obtain ⟨x, hx, hr2⟩ := threadSet_spec hr
    rw [hr2]
    refine ⟨hT σ x hx hσ, fun y hy => ?_⟩
    have : ({ x with tcbState := ts } : Tcb) = y := by simpa using hy
    rw [← this]
  · refine HT.bind (Q := fun _ σ => R σ ∧ StIs r ts σ) (HT.gets _ fun σ hσ => hσ) fun cur => ?_
    refine HT.bind (Q := fun _ σ => R σ ∧ StIs r ts σ) (HT.gets _ fun σ hσ => hσ) fun act => ?_
    refine HT.bind (Q := fun _ σ => R σ ∧ StIs r ts σ) (HT.gets _ fun σ hσ => hσ) fun sched => ?_
    exact HT.when (fun _ => by
      unfold Fl4SpecA64.setSchedulerAction
      exact HT.modify _ fun σ hσ => ⟨hA σ _ hσ.1, hσ.2⟩) (fun _ σ hσ => hσ)

/-- What the activation leaves of the current thread: it is the same thread, `running` if it was restarting, and
otherwise in the state it had, one of `running`, `runningVM`, `idleThreadState`. -/
def ActPost (τ1 τ : State Unit) : Prop :=
  τ.curThread = τ1.curThread ∧ ∀ x, τ.kheap τ.curThread = some (.tcb x) → ∀ y, τ1.kheap τ1.curThread = some (.tcb y) →
    (y.tcbState = .restart ∧ x.tcbState = .running) ∨
      ((y.tcbState = .running ∨ y.tcbState = .ext .runningVM ∨ y.tcbState = .idleThreadState) ∧
        x.tcbState = y.tcbState)

theorem activate_run (τ1 : State Unit) :
    HT (fun σ => σ = τ1) (fl4ActivateThread (Z := Unit)) (fun _ τ => ActPost τ1 τ) := by
  unfold Fl4SpecA64.fl4ActivateThread Fl4SpecA64.getTcbObjRef
  refine HT.bind (Q := fun ct σ => TKeepA τ1 σ ∧ ct = σ.curThread)
    (HT.gets _ fun σ hσ => ⟨by subst hσ; exact PreO.refl _, rfl⟩) fun ct => ?_
  refine HT.bind (Q := fun _ σ => TKeepA τ1 σ ∧ ct = σ.curThread)
    (HT.threadGet _ _ fun σ hσ x hx => hσ) fun yt => ?_
  refine HT.bind (Q := fun _ σ => TKeepA τ1 σ ∧ ct = σ.curThread)
    (HT.when (fun _ σ hσ r hr => ?_) (fun _ σ hσ => hσ)) fun _ => ?_
  · have k := (inferInstance : TPresInst (fl4CompleteYieldTo (Z := Unit) ct)).pres σ r hr
    exact ⟨PreO.trans hσ.1 k, hσ.2.trans k.1.symm⟩
  unfold Fl4SpecA64.fl4ActivateState
  refine HT.bind (Q := fun st σ => (TKeepA τ1 σ ∧ ct = σ.curThread) ∧
      ∃ x, σ.kheap ct = some (.tcb x) ∧ x.tcbState = st) ?_ fun st => ?_
  · unfold Fl4SpecA64.getThreadState
    exact HT.threadGet _ ct fun σ hσ x hx => ⟨hσ, x, hx, rfl⟩
  have fin : ∀ σ, ((TKeepA τ1 σ ∧ ct = σ.curThread) ∧ ∃ x, σ.kheap ct = some (.tcb x) ∧ x.tcbState = st) →
      (st = .running ∨ st = .ext .runningVM ∨ st = .idleThreadState) → ActPost τ1 σ := by
    intro σ ⟨⟨k, hct⟩, x0, e0, hs0⟩ hst
    refine ⟨k.1, fun x hx y hy => ?_⟩
    obtain ⟨y', ey', -, st'⟩ := k.2.2.2.2.2.1 _ x hx
    rw [k.1] at ey'
    rw [ey'] at hy
    have : y' = y := KernelObject.tcb.inj (Option.some.inj hy)
    subst this
    refine Or.inr ⟨?_, st'⟩
    rw [← st']
    rw [← hct] at hx
    rw [e0] at hx
    have := KernelObject.tcb.inj (Option.some.inj hx)
    subst this
    rw [hs0]; exact hst
  have restartCase : HT (fun σ => ((TKeepA τ1 σ ∧ ct = σ.curThread) ∧
      ∃ x, σ.kheap ct = some (.tcb x) ∧ x.tcbState = .restart))
      (show SMonad Unit Unit from do
        let pc ← asUser (Z := Unit) ct getRestartPC
        asUser (Z := Unit) ct (setNextPC pc)
        setThreadState (Z := Unit) ct .running)
      (fun _ τ => ActPost τ1 τ) := by
    have RS : ∀ σ, ((TKeepA τ1 σ ∧ ct = σ.curThread) ∧ ∃ x, σ.kheap ct = some (.tcb x) ∧ x.tcbState = .restart) →
        (TKeepA τ1 σ ∧ ct = σ.curThread) ∧ ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → y.tcbState = .restart := by
      intro σ ⟨⟨k, hct⟩, x, ex, hs⟩
      refine ⟨⟨k, hct⟩, fun y hy => ?_⟩
      obtain ⟨y0, ey0, -, st0⟩ := k.2.2.2.2.2.1 ct x ex
      have hc1 : τ1.curThread = ct := by rw [hct, k.1]
      rw [hc1] at hy
      rw [ey0] at hy
      have := KernelObject.tcb.inj (Option.some.inj hy)
      subst this
      rw [← st0]; exact hs
    refine HT.bind (Q := fun _ σ => (TKeepA τ1 σ ∧ ct = σ.curThread) ∧
        ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → y.tcbState = .restart)
      (HT.mono (HT.ofTP (m := asUser (Z := Unit) ct getRestartPC) (inferInstance : TPresInst _).pres
        (fun σ => (TKeepA τ1 σ ∧ ct = σ.curThread) ∧ ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → y.tcbState = .restart)
        (fun σ σ' k h => ⟨⟨PreO.trans h.1.1 k, h.1.2.trans k.1.symm⟩, h.2⟩)) RS (fun _ _ h => h)) fun pc => ?_
    refine HT.bind (Q := fun _ σ => (TKeepA τ1 σ ∧ ct = σ.curThread) ∧
        ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → y.tcbState = .restart)
      (HT.ofTP (m := asUser (Z := Unit) ct (setNextPC pc)) (inferInstance : TPresInst _).pres
        (fun σ => (TKeepA τ1 σ ∧ ct = σ.curThread) ∧ ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → y.tcbState = .restart)
        (fun σ σ' k h => ⟨⟨PreO.trans h.1.1 k, h.1.2.trans k.1.symm⟩, h.2⟩)) fun _ => ?_
    refine HT.mono (setThreadStateSt ct .running
      (fun σ => σ.curThread = τ1.curThread ∧ ct = τ1.curThread ∧
        ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → y.tcbState = .restart)
      (fun σ x hx h => h) (fun σ a h => h))
      (fun σ h => ⟨h.1.1.1, h.1.2.trans h.1.1.1, h.2⟩) (fun _ σ h => ?_)
    obtain ⟨⟨hc, hc2, hrs⟩, hst⟩ := h
    refine ⟨hc, fun x hx y hy => Or.inl ⟨hrs y hy, ?_⟩⟩
    have : σ.curThread = ct := hc.trans hc2.symm
    rw [this] at hx
    exact hst x hx
  cases st
  all_goals dsimp only
  all_goals first
    | exact HT.fail
    | exact restartCase
    | exact HT.pure () (fun σ hσ => fin σ hσ (Or.inl rfl))
    | (unfold Fl4SpecA64.archActivateIdleThread
       exact HT.pure () fun σ hσ => fin σ hσ (Or.inr (Or.inr rfl)))
    | (rename_i e; cases e; exact HT.pure () fun σ hσ => fin σ hσ (Or.inr (Or.inl rfl)))


/-! ## `JSyscallA`'s `running`, `curSc` and `cur` at the exit state -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`JSyscallA`'s exit fields from the exit relation**: with `YieldQueueRelA` at the word state `s'` and the spec state
`τ2` left by `fl4Schedule` and `fl4ActivateThread`, `running`, `curSc` and `cur`.
Named premises (all spec-level, the entry's): the current thread at the exit is not the idle thread (`hnid`); before the
activation the current TCB is in an activatable state (`legal`, `activate_thread_stepA`'s) and not in
`idleThreadState` (`hn`, `SInvXA.idleTcb`: only the idle TCB is); F8 at `τ2` and `resumeCurThread` come from
`exit_spec`. -/
theorem exit_fields_rel {Z : XSetsA} {m : McState} {κ : U64 → U64} {s' : S} (limit : Nat)
    (timer : State Unit → Fl4TimerView) {σ0 τ1 τ2 : State Unit}
    (h1 : ((), τ1) ∈ (fl4Schedule (Z := Unit) limit timer σ0).1)
    (h2 : ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1)
    (H : YieldQueueRelA (st := st) Z m κ s' τ2) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    (hF : SchedValidA τ2) (hA : τ2.schedulerAction = .resumeCurThread) (hnid : τ2.curThread ≠ τ2.idleThread)
    (legal : ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → ActivateStateOKA y.tcbState)
    (hn : ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → y.tcbState ≠ .idleThreadState) :
    Runnable (L.mem s' (stA (L.curW s'))) ∧
      (L.mem s' (scA (L.curW s')) ≠ 0#u64 → L.cscW s' = L.mem s' (scA (L.curW s'))) ∧
      (L.mem s' (inqA (L.curW s')) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s' (scA (L.curW s')) ≠ 0#u64 := by
  have hc := exit_hc limit timer h1 h2
  obtain ⟨hcs, hcur⟩ := exit_cur_fields H hC0 hc hA hnid hF
  refine ⟨?_, hcs, hcur⟩
  have ht := H.sched.curT
  have hcw := H.sched.sch.curThread
  obtain ⟨x2, k2, -⟩ := H.sched.sch.tcb (L.curW s') ht
  have k2' : τ2.kheap τ2.curThread = some (.tcb x2) := by rw [hcw]; exact k2
  obtain ⟨y, ey, -⟩ := (activate_cc τ1 ((), τ2) h2).2.2 x2 (by
    rw [(activate_cc τ1 ((), τ2) h2).1] at k2'
    exact k2')
  have post := (activate_run τ1 τ1 rfl ((), τ2) h2).2 x2 k2' y ey
  refine H.runnable_cur k2' ?_
  rcases post with ⟨-, hx⟩ | ⟨hy, hx⟩
  · exact Or.inl hx
  · rcases hy with hy | hy | hy
    · exact Or.inl (hx.trans hy)
    · exact Or.inr (hx.trans hy)
    · exact absurd hy (hn y ey)

end

end

end Fl4ProofsA64.P3.Sched
