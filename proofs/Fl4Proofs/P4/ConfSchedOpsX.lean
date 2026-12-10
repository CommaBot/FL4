/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1: one-run forms of the scheduler's queue operations**.
State updaters (`rqUpd`, `rqMap`, `schedUpd`, `relDeq`), membership lemmas and the exits of `rescheduleRequired`,
`possibleSwitchTo` and `tcbReleaseDequeue`. Port of the A64 `ConfSched`/`ConfDonate`/`ConfSchedAwaken` parts. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.AcTcbBase
import Fl4Proofs.P4.AcIpcPush

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

def rqUpd (s : State Z) (d : Domain) (p : Priority) (q : ReadyQueue) : State Z :=
  { s with readyQueues := Function.update s.readyQueues d (Function.update (s.readyQueues d) p q) }

def rqMap (σ : State Z) (d : Domain) (p : Priority) (f : ReadyQueue → ReadyQueue) : State Z :=
  rqUpd σ d p (f (σ.readyQueues d p))

def schedUpd (s : State Z) (a : SchedulerAction) : State Z := { s with schedulerAction := a }

def relDeq (s : State Z) (t : ObjRef) (b : Bool) : State Z :=
  { s with releaseQueue := tcbSchedDequeue t s.releaseQueue, reprogramTimer := b }

theorem rqUpd_eq (σ : State Z) (d : Domain) (p : Priority) (q : ReadyQueue) :
    rqUpd σ d p q = { σ with readyQueues := fun d' p' => if d' = d ∧ p' = p then q else σ.readyQueues d' p' } := by
  have h : Function.update σ.readyQueues d (Function.update (σ.readyQueues d) p q) =
      fun d' p' => if d' = d ∧ p' = p then q else σ.readyQueues d' p' := by
    funext d' p'
    by_cases h1 : d' = d <;> by_cases h2 : p' = p <;> simp [Function.update_apply, h1, h2]
  unfold rqUpd
  rw [h]

theorem threadGet_memZ {α : Type} {f : Tcb → α} {p : ObjRef} {σ : State Z} {a : α × State Z}
    (h : a ∈ ((threadGet f p : SMonad Z α) σ).1) : ∃ x, σ.kheap p = some (.tcb x) ∧ a = (f x, σ) := by
  unfold threadGet at h
  obtain ⟨y, hy, h2⟩ := bind_mem h
  obtain ⟨hg, hs⟩ := getsThe_mem' hy
  have e : a = (f y.1, y.2) := pure_mem h2
  refine ⟨y.1, ?_, by rw [e, hs]⟩
  unfold getTcb readObject at hg
  cases hk : σ.kheap p with
  | none => rw [hk] at hg; cases hg
  | some o =>
    rw [hk] at hg
    cases o <;> simp at hg
    rw [hg]

theorem assertOpt_memZ {α : Type} {o : Option α} {σ : State Z} {a : α × State Z}
    (h : a ∈ ((NonDet.assertOpt o : SMonad Z α) σ).1) : o = some a.1 ∧ a.2 = σ := by
  cases o with
  | none => exact absurd (show a ∈ (∅ : Set (α × State Z)) from h) (Set.notMem_empty _)
  | some v =>
    have e : a = (v, σ) := h
    rw [e]
    exact ⟨rfl, rfl⟩

theorem tcbSchedAction_eqZ {σ : State Z} {t : ObjRef} {x : Tcb} (act : ObjRef → List ObjRef → List ObjRef)
    (hk : σ.kheap t = some (.tcb x)) :
    tcbSchedAction (Z := Z) act t σ = ({((), rqMap σ x.tcbDomain x.tcbPriority (act t))}, False) := by
  unfold tcbSchedAction
  rw [nd_bind_one (threadGet_eq _ hk), nd_bind_one (threadGet_eq _ hk)]
  have g : getTcbQueue (Z := Z) x.tcbDomain x.tcbPriority σ = ({(σ.readyQueues x.tcbDomain x.tcbPriority, σ)}, False) := by
    unfold getTcbQueue; rw [nd_gets_bind]; rfl
  rw [nd_bind_one g, nd_pure_bind']
  show setTcbQueue _ _ _ σ = _
  unfold rqMap
  rw [rqUpd_eq]
  rfl

theorem tcbReleaseRemove_eqZ (σ : State Z) (t : ObjRef) :
    tcbReleaseRemove (Z := Z) t σ = ({((), relDeq σ t (if σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = t then true
      else σ.reprogramTimer))}, False) := by
  unfold tcbReleaseRemove
  rw [nd_gets_bind]
  unfold NonDet.when
  by_cases h : σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = t
  · rw [if_pos h, if_pos h, nd_bind_one (show (NonDet.modify (fun s : State Z => { s with reprogramTimer := true }) :
      NonDet (State Z) Unit) σ = ({((), { σ with reprogramTimer := true })}, False) from rfl), nd_pure_bind']
    rfl
  · rw [if_neg h, if_neg h, nd_bind_one (show (NonDet.pure () : NonDet (State Z) Unit) σ = ({((), σ)}, False) from rfl),
      nd_pure_bind']
    rfl

theorem enq_sub {t z : ObjRef} {q : List ObjRef} (h : z ∈ tcbSchedEnqueue t q) : z ∈ q ∨ z = t := by
  unfold tcbSchedEnqueue at h
  split_ifs at h
  · exact Or.inl h
  · exact (List.mem_cons.mp h).symm

theorem app_sub {t z : ObjRef} {q : List ObjRef} (h : z ∈ tcbSchedAppend t q) : z ∈ q ∨ z = t := by
  unfold tcbSchedAppend at h
  split_ifs at h
  · exact Or.inl h
  · exact (List.mem_append.mp h).imp_right List.mem_singleton.mp

/-- **`rescheduleRequired`, one run**: the action becomes `chooseNewThread`; a schedulable `switchThread` candidate is enqueued. -/
theorem resched_out {σ : State Z} {x : Unit × State Z} (hx : x ∈ ((rescheduleRequired : SMonad Z Unit) σ).1) :
    x.2 = schedUpd σ .chooseNewThread ∨ ∃ p y, σ.schedulerAction = .switchThread p ∧ schedulable p σ = true ∧
      σ.kheap p = some (.tcb y) ∧ x.2 = schedUpd (rqMap σ y.tcbDomain y.tcbPriority (tcbSchedEnqueue p)) .chooseNewThread := by
  unfold rescheduleRequired at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (σ.schedulerAction, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  have plain : x = ((), schedUpd σ .chooseNewThread) → x.2 = schedUpd σ .chooseNewThread := fun ex => by rw [ex]
  cases hact : σ.schedulerAction with
  | resumeCurThread => rw [hact] at h1; exact Or.inl (plain h1)
  | chooseNewThread => rw [hact] at h1; exact Or.inl (plain h1)
  | switchThread p =>
    rw [hact] at h1
    dsimp only at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (schedulable p σ, σ) := hy2
    rw [e2] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    have ex : x = ((), schedUpd y3.2 .chooseNewThread) := h3
    rcases when_memS hy3 with ⟨hc, h4⟩ | ⟨-, e4⟩
    · obtain ⟨a1, ha1, h5⟩ := bind_mem h4
      obtain ⟨xs, hks, ea1⟩ := threadGet_memZ ha1
      obtain ⟨a2, ha2, h6⟩ := bind_mem h5
      obtain ⟨-, hsc2⟩ := assertOpt_memZ ha2
      rw [ea1] at hsc2
      dsimp only at hsc2
      obtain ⟨a3, ha3, h7⟩ := bind_mem h6
      obtain ⟨-, hs3⟩ := getsThe_mem' ha3
      obtain ⟨a4, ha4, h8⟩ := bind_mem h7
      obtain ⟨-, hs4⟩ := getsThe_mem' ha4
      obtain ⟨a5, ha5, h9⟩ := bind_mem h8
      have e5 : a5 = ((), a4.2) := ha5.2
      have sa : a5.2 = σ := by rw [e5]; exact hs4.trans (hs3.trans hsc2)
      rw [sa, tcbSchedAction_eqZ _ hks] at h9
      refine Or.inr ⟨p, xs, rfl, hc, hks, ?_⟩
      rw [ex, Set.mem_singleton_iff.mp h9]
    · exact Or.inl (by rw [ex, e4])

/-- **`possibleSwitchTo` of a thread with a context outside the release queue, one run**: the three arms. -/
theorem psw_cases {ρ : State Z} {h : ObjRef} {x : Tcb} (hk : ρ.kheap h = some (.tcb x)) (hsc : x.tcbSchedContext ≠ none)
    (hnq : h ∉ ρ.releaseQueue) {r : Unit × State Z} (hr : r ∈ ((possibleSwitchTo h : SMonad Z Unit) ρ).1) :
    (x.tcbDomain ≠ ρ.curDomain ∧ r.2 = rqMap ρ x.tcbDomain x.tcbPriority (tcbSchedEnqueue h)) ∨
    (x.tcbDomain = ρ.curDomain ∧ ρ.schedulerAction = .resumeCurThread ∧ r.2 = schedUpd ρ (.switchThread h)) ∨
    (x.tcbDomain = ρ.curDomain ∧ ρ.schedulerAction ≠ .resumeCurThread ∧ ∃ y ∈ ((rescheduleRequired : SMonad Z Unit) ρ).1,
      r.2 = rqMap y.2 x.tcbDomain x.tcbPriority (tcbSchedEnqueue h)) := by
  have same : ∀ y : Tcb, ρ.kheap h = some (.tcb y) → y = x := fun y hy => by
    rw [hk] at hy; exact KernelObject.tcb.inj (Option.some.inj hy.symm)
  unfold possibleSwitchTo at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  obtain ⟨xs1, hk1, e1⟩ := threadGet_memZ hy1
  rw [same _ hk1] at e1
  rw [e1] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (inReleaseQueue h ρ, ρ) := hy2
  rw [e2] at h2
  rcases when_memS h2 with ⟨-, h3⟩ | ⟨hc, -⟩
  · obtain ⟨c1, hc1, h4⟩ := bind_mem h3
    have ec1 : c1 = (ρ.curDomain, ρ) := hc1
    rw [ec1] at h4
    obtain ⟨c2, hc2, h5⟩ := bind_mem h4
    obtain ⟨xs2, hk2, ec2⟩ := threadGet_memZ hc2
    rw [same _ hk2] at ec2
    rw [ec2] at h5
    obtain ⟨c3, hc3, h6⟩ := bind_mem h5
    have ec3 : c3 = (ρ.schedulerAction, ρ) := hc3
    rw [ec3] at h6
    dsimp only at h6
    by_cases h1c : x.tcbDomain ≠ ρ.curDomain
    · rw [if_pos h1c, tcbSchedAction_eqZ _ hk] at h6
      exact Or.inl ⟨h1c, by rw [Set.mem_singleton_iff.mp h6]⟩
    · have hd : x.tcbDomain = ρ.curDomain := not_not.mp h1c
      rw [if_neg h1c] at h6
      by_cases h2c : ρ.schedulerAction ≠ .resumeCurThread
      · rw [if_pos h2c] at h6
        obtain ⟨d4, hd4, h7⟩ := bind_mem h6
        have hk' : d4.2.kheap h = some (.tcb x) := by
          rcases resched_out hd4 with e | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> exact hk
        rw [tcbSchedAction_eqZ _ hk'] at h7
        exact Or.inr (Or.inr ⟨hd, h2c, d4, hd4, by rw [Set.mem_singleton_iff.mp h7]⟩)
      · rw [if_neg h2c] at h6
        have h6' : r = ((), schedUpd ρ (.switchThread h)) := h6
        exact Or.inr (Or.inl ⟨hd, not_not.mp h2c, by rw [h6']⟩)
  · exact absurd ⟨hsc, by simp [inReleaseQueue, hnq]⟩ hc

/-- **`tcbReleaseDequeue`, one run**: the head leaves the release queue, then `possibleSwitchTo` of it. -/
theorem round_cases {σ : State Z} {h : ObjRef} {q : List ObjRef} (hq : σ.releaseQueue = h :: q) {r : Unit × State Z}
    (hr : r ∈ ((tcbReleaseDequeue : SMonad Z Unit) σ).1) : ∃ b, r ∈ ((possibleSwitchTo h : SMonad Z Unit) (relDeq σ h b)).1 := by
  unfold tcbReleaseDequeue at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (σ.releaseQueue, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = ((), σ) := hy2.2
  rw [e2] at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  simp only [hq, List.head?_cons, show the (some h) = h from rfl] at hy3 h3
  rw [tcbReleaseRemove_eqZ] at hy3
  rw [Set.mem_singleton_iff.mp hy3] at h3
  exact ⟨_, h3⟩

end

end Fl4Proofs.P4
