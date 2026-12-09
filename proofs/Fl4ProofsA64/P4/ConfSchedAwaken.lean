/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, `awaken`** (l4v `awaken`, MCS release-queue loop).

`awaken` pops the head of the release queue while its refill is ready (`tcbReleaseDequeue` = `tcbReleaseRemove head`, `possibleSwitchTo head`). The loop never writes the
kernel heap, so each run has a **fixed** readiness predicate; the queue is `TimeSorted`, so each run wakes a prefix. The two runs wake different numbers of threads when a head is
**silent** (its refill is in neither equivalence): that is an asynchronous simulation, `whileRel`: a silent head is processed in one run only (`awake_silent`), and a readable
head is processed in both (`awake_lock`; the filtered queues are equal, so the readable heads are the same thread). If one run stops, the other's head is silent (`TimeSorted`).

Scope hypotheses (single-state, named): `AwInv` (valid release queue: every member has a TCB with a context whose refill list is not empty; `TimeSorted` by head refill time; `PasRefined.domMap`;
`SwDom`: a `switchThread p` candidate is in the current domain; **[S] `RqCls`: every queued thread is readable or silent**, not readable by `l` only). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedAct

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-- **Two `whileLoop` runs, asynchronously**: `R` is kept when one side's round is silent (`hL`, `hR`), or when both rounds are the same (`hB`); the loops stop with `R`. -/
theorem whileRel {α σ : Type} (C : α → σ → Prop) (B : α → NonDet σ α) (R : α → σ → α → σ → Prop)
    (hL : ∀ r s r2 t, R r s r2 t → C r s → ¬ C r2 t → ∀ r' s', (r', s') ∈ (B r s).1 → R r' s' r2 t)
    (hR : ∀ r s r2 t, R r s r2 t → ¬ C r s → C r2 t → ∀ r' t', (r', t') ∈ (B r2 t).1 → R r s r' t')
    (hB : ∀ r s r2 t, R r s r2 t → C r s → C r2 t →
      (∀ r' s', (r', s') ∈ (B r s).1 → R r' s' r2 t) ∨ (∀ r' t', (r', t') ∈ (B r2 t).1 → R r s r' t') ∨
      (∀ r' s' r2' t', (r', s') ∈ (B r s).1 → (r2', t') ∈ (B r2 t).1 → R r' s' r2' t'))
    {r s r2 t : _} {x y : α × σ} (h1 : NonDet.WhileResults C B r s x) (h2 : NonDet.WhileResults C B r2 t y) (h : R r s r2 t) :
    R x.1 x.2 y.1 y.2 := by
  induction h1 generalizing r2 t y with
  | done hc1 =>
    induction h2 with
    | done hc2 => exact h
    | step hc2 hb2 h2' ih2 => exact ih2 (hR _ _ _ _ h hc1 hc2 _ _ hb2)
  | step hc1 hb1 h1' ih1 =>
    induction h2 with
    | done hc2 => exact ih1 (NonDet.WhileResults.done hc2) (hL _ _ _ _ h hc1 hc2 _ _ hb1)
    | step hc2 hb2 h2' ih2 =>
      rcases hB _ _ _ _ h hc1 hc2 with a | a | a
      · exact ih1 (NonDet.WhileResults.step hc2 hb2 h2') (a _ _ hb1)
      · exact ih2 (a _ _ hb2)
      · exact ih1 h2' (a _ _ _ _ hb1 hb2)

variable {L : Type}

/-- The single-state facts the loop needs (see the header). -/
structure AwInv (aag : PASA L) (l : L) (σ : State DetExt) : Prop where
  rqOk : ∀ t ∈ σ.releaseQueue, ∃ x sc c n, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some sc ∧
    σ.kheap sc = some (.schedContext c n) ∧ c.scRefills ≠ []
  sorted : σ.releaseQueue.Pairwise (fun a b => the (readTcbReadyTime a σ) ≤ the (readTcbReadyTime b σ))
  dom : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain
  swDom : ∀ p, σ.schedulerAction = .switchThread p → ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbDomain = σ.curDomain
  cls : ∀ t ∈ σ.releaseQueue, aag.canRead t ∨ Silent aag l t
  scRead : ∀ t x sc, σ.kheap t = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead t → aag.canRead sc

theorem the_someA {α : Type} [Nonempty α] (a : α) : the (some a) = a := rfl

theorem getTcb_someA {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) : getTcb (Z := DetExt) t σ = some x := by
  unfold getTcb readObject
  rw [hk]

theorem rt_eq {σ : State DetExt} {t sc : ObjRef} {x : Tcb} {c : SchedContext} {n : Nat} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbSchedContext = some sc) (hsc : σ.kheap sc = some (.schedContext c n)) (hne : c.scRefills ≠ []) :
    readTcbReadyTime t σ = some (refillHd c).rTime := by
  have hg := getTcb_someA hk
  simp [readTcbReadyTime, readReadyTime, readRefillHead, readSchedContext, readObject, threadRead, Lookup.oliftM, Lookup.oassert,
    Lookup.oassertOpt, Lookup.oreturn, Lookup.ofail, ReaderT.bind, ReaderT.pure, Option.bind, hg, hs, hsc, hne, the_someA, bind, pure]

theorem rdy_eq {σ : State DetExt} {h : ObjRef} {q : List ObjRef} (hq : σ.releaseQueue = h :: q) {x : Tcb} {sc : ObjRef} {c : SchedContext}
    {n : Nat} (hk : σ.kheap h = some (.tcb x)) (hs : x.tcbSchedContext = some sc) (hsc : σ.kheap sc = some (.schedContext c n))
    (hne : c.scRefills ≠ []) :
    readReleaseQNonEmptyAndReady σ = some (decide ((refillHd c).rTime ≤ σ.curTime)) := by
  have hg := getTcb_someA hk
  simp [readReleaseQNonEmptyAndReady, readTcbRefillReady, readScRefillReady, readRefillHead, readSchedContext, readObject, readTcbObjRef,
    threadRead, Lookup.oliftM, Lookup.oassert, Lookup.oassertOpt, Lookup.oreturn, Lookup.ofail, Lookup.asks, ReaderT.bind, ReaderT.pure,
    Option.bind, hq, hg, hs, hsc, hne, refillReady, refillReady', the_someA, bind, pure]

/-- **`rescheduleRequired`, one run, the frame**: the heap, the domain, the thread, the clock and the release queue are kept, the action is `chooseNewThread`. -/
theorem resched_out {σ : State DetExt} {x : Unit × State DetExt} (hx : x ∈ ((rescheduleRequired : SMonad DetExt Unit) σ).1) :
    x.2.kheap = σ.kheap ∧ x.2.schedulerAction = .chooseNewThread ∧ x.2.curDomain = σ.curDomain ∧ x.2.curThread = σ.curThread ∧
      x.2.curTime = σ.curTime ∧ x.2.releaseQueue = σ.releaseQueue := by
  unfold rescheduleRequired at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (σ.schedulerAction, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  have plain : x = ((), { σ with schedulerAction := .chooseNewThread }) →
      x.2.kheap = σ.kheap ∧ x.2.schedulerAction = .chooseNewThread ∧ x.2.curDomain = σ.curDomain ∧ x.2.curThread = σ.curThread ∧
        x.2.curTime = σ.curTime ∧ x.2.releaseQueue = σ.releaseQueue := by
    intro ex
    rw [ex]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hact : σ.schedulerAction with
  | resumeCurThread => rw [hact] at h1; exact plain h1
  | chooseNewThread => rw [hact] at h1; exact plain h1
  | switchThread p =>
    rw [hact] at h1
    dsimp only at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (schedulable p σ, σ) := hy2
    rw [e2] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    have ex : x = ((), { y3.2 with schedulerAction := .chooseNewThread }) := h3
    suffices h : y3.2.kheap = σ.kheap ∧ y3.2.curDomain = σ.curDomain ∧ y3.2.curThread = σ.curThread ∧ y3.2.curTime = σ.curTime ∧
        y3.2.releaseQueue = σ.releaseQueue by
      rw [ex]
      exact ⟨h.1, rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    rcases when_memS hy3 with ⟨hc, h4⟩ | ⟨hc, e4⟩
    · obtain ⟨a1, ha1, h5⟩ := bind_mem h4
      obtain ⟨xs, hks, ea1⟩ := threadGet_memZ ha1
      obtain ⟨a2, ha2, h6⟩ := bind_mem h5
      obtain ⟨hsc1, hsc2⟩ := assertOpt_memZ ha2
      rw [ea1] at hsc1 hsc2
      dsimp only at hsc1 hsc2
      obtain ⟨a3, ha3, h7⟩ := bind_mem h6
      obtain ⟨-, hs3⟩ := getsThe_mem' ha3
      obtain ⟨a4, ha4, h8⟩ := bind_mem h7
      obtain ⟨-, hs4⟩ := getsThe_mem' ha4
      obtain ⟨a5, ha5, h9⟩ := bind_mem h8
      have e5 : a5 = ((), a4.2) := ha5.2
      have sa : a5.2 = σ := by rw [e5]; exact hs4.trans (hs3.trans hsc2)
      rw [sa, tcbSchedAction_eq _ hks] at h9
      rw [Set.mem_singleton_iff.mp h9]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [e4]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`possibleSwitchTo` of a thread with a context outside the release queue, one run**: the three arms. -/
theorem psw_cases {ρ : State DetExt} {h : ObjRef} {x : Tcb} (hk : ρ.kheap h = some (.tcb x)) (hsc : x.tcbSchedContext ≠ none)
    (hnq : h ∉ ρ.releaseQueue) {r : Unit × State DetExt} (hr : r ∈ ((possibleSwitchTo h : SMonad DetExt Unit) ρ).1) :
    (x.tcbDomain ≠ ρ.curDomain ∧ r.2 = rqMap ρ x.tcbDomain x.tcbPriority (tcbSchedEnqueue h)) ∨
    (x.tcbDomain = ρ.curDomain ∧ ρ.schedulerAction = .resumeCurThread ∧ r.2 = schedUpd ρ (.switchThread h)) ∨
    (x.tcbDomain = ρ.curDomain ∧ ρ.schedulerAction ≠ .resumeCurThread ∧ ∃ y ∈ ((rescheduleRequired : SMonad DetExt Unit) ρ).1,
      r.2 = rqMap y.2 x.tcbDomain x.tcbPriority (tcbSchedEnqueue h)) := by
  unfold possibleSwitchTo at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  obtain ⟨xs1, hk1, e1⟩ := threadGet_memZ hy1
  have c1 : xs1 = x := by rw [hk] at hk1; exact KernelObject.tcb.inj (Option.some.inj hk1.symm)
  subst c1
  rw [e1] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (inReleaseQueue h ρ, ρ) := hy2
  rw [e2] at h2
  rcases when_memS h2 with ⟨hc, h3⟩ | ⟨hc, e3⟩
  · obtain ⟨c1, hc1, h4⟩ := bind_mem h3
    have ec1 : c1 = (ρ.curDomain, ρ) := hc1
    rw [ec1] at h4
    obtain ⟨c2, hc2, h5⟩ := bind_mem h4
    obtain ⟨xs2, hk2, ec2⟩ := threadGet_memZ hc2
    have c2' : xs2 = xs1 := by rw [hk] at hk2; exact KernelObject.tcb.inj (Option.some.inj hk2.symm)
    subst c2'
    rw [ec2] at h5
    obtain ⟨c3, hc3, h6⟩ := bind_mem h5
    have ec3 : c3 = (ρ.schedulerAction, ρ) := hc3
    rw [ec3] at h6
    dsimp only at h6
    by_cases h1c : xs2.tcbDomain ≠ ρ.curDomain
    · rw [if_pos h1c, tcbSchedAction_eq _ hk] at h6
      exact Or.inl ⟨h1c, by rw [Set.mem_singleton_iff.mp h6]⟩
    · have hd : xs2.tcbDomain = ρ.curDomain := not_not.mp h1c
      rw [if_neg h1c] at h6
      by_cases h2c : ρ.schedulerAction ≠ .resumeCurThread
      · rw [if_pos h2c] at h6
        obtain ⟨d4, hd4, h7⟩ := bind_mem h6
        have hk' : d4.2.kheap h = some (.tcb xs2) := by rw [(resched_out hd4).1]; exact hk
        rw [tcbSchedAction_eq _ hk'] at h7
        exact Or.inr (Or.inr ⟨hd, h2c, d4, hd4, by rw [Set.mem_singleton_iff.mp h7]⟩)
      · rw [if_neg h2c] at h6
        have h6' : r = ((), { ρ with schedulerAction := .switchThread h }) := h6
        exact Or.inr (Or.inl ⟨hd, not_not.mp h2c, by rw [h6']; rfl⟩)
  · exact absurd ⟨hsc, by simp [inReleaseQueue, hnq]⟩ hc

theorem round_cases {σ : State DetExt} {h : ObjRef} {q : List ObjRef} (hq : σ.releaseQueue = h :: q) {r : Unit × State DetExt}
    (hr : r ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) σ).1) : ∃ b, r ∈ ((possibleSwitchTo h : SMonad DetExt Unit) (relDeq σ h b)).1 := by
  unfold tcbReleaseDequeue at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (σ.releaseQueue, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = ((), σ) := hy2.2
  rw [e2] at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  simp only [hq, List.head?_cons, the_someA] at hy3 h3
  rw [tcbReleaseRemove_eq] at hy3
  have e3 := Set.mem_singleton_iff.mp hy3
  rw [e3] at h3
  exact ⟨_, h3⟩

theorem round_out {aag : PASA L} {l : L} {σ : State DetExt} (hI : AwInv aag l σ) {h : ObjRef} {q : List ObjRef} (hq : σ.releaseQueue = h :: q)
    {r : Unit × State DetExt} (hr : r ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) σ).1) :
    ∃ x, σ.kheap h = some (.tcb x) ∧ x.tcbSchedContext ≠ none ∧ r.2.kheap = σ.kheap ∧ r.2.curDomain = σ.curDomain ∧
      r.2.curThread = σ.curThread ∧ r.2.curTime = σ.curTime ∧ r.2.releaseQueue = tcbSchedDequeue h σ.releaseQueue ∧
      (r.2.schedulerAction = σ.schedulerAction ∨ (r.2.schedulerAction = .switchThread h ∧ x.tcbDomain = σ.curDomain) ∨
        r.2.schedulerAction = .chooseNewThread) := by
  obtain ⟨b, hb⟩ := round_cases hq hr
  obtain ⟨x, sc, c, n, hk, hs, hsc, hne⟩ := hI.rqOk h (by rw [hq]; simp)
  have hsc0 : x.tcbSchedContext ≠ none := by rw [hs]; simp
  have hnq : h ∉ (relDeq σ h b).releaseQueue := by simp [relDeq, tcbSchedDequeue]
  have hk' : (relDeq σ h b).kheap h = some (.tcb x) := hk
  refine ⟨x, hk, hsc0, ?_⟩
  rcases psw_cases hk' hsc0 hnq hb with ⟨hd, e⟩ | ⟨hd, ha, e⟩ | ⟨hd, ha, y, hy, e⟩
  · rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, hd⟩)⟩
  · obtain ⟨f1, f2, f3, f4, f5, f6⟩ := resched_out hy
    rw [e]
    exact ⟨f1, f3, f4, f5, f6, Or.inr (Or.inr f2)⟩

theorem rt_kheap {aag : PASA L} {l : L} {σ σ' : State DetExt} (hI : AwInv aag l σ) (h : σ'.kheap = σ.kheap) {t : ObjRef} (ht : t ∈ σ.releaseQueue) :
    readTcbReadyTime t σ' = readTcbReadyTime t σ := by
  obtain ⟨x, sc, c, n, hk, hs, hsc, hne⟩ := hI.rqOk t ht
  rw [rt_eq (σ := σ) hk hs hsc hne, rt_eq (σ := σ') (by rw [h]; exact hk) hs (by rw [h]; exact hsc) hne]

theorem dequeue_mem {h t : ObjRef} {l : List ObjRef} (ht : t ∈ tcbSchedDequeue h l) : t ∈ l := (List.mem_filter.mp ht).1

/-- **A round keeps `AwInv`.** -/
theorem awInv_round {aag : PASA L} {l : L} {σ : State DetExt} (hI : AwInv aag l σ) {h : ObjRef} {q : List ObjRef}
    (hq : σ.releaseQueue = h :: q) {r : Unit × State DetExt} (hr : r ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) σ).1) : AwInv aag l r.2 := by
  obtain ⟨x, hk, hsc0, f1, f2, f3, f4, f5, f6⟩ := round_out hI hq hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [f5] at ht
    obtain ⟨x', sc, c, n, h1, h2, h3, h4⟩ := hI.rqOk t (dequeue_mem ht)
    exact ⟨x', sc, c, n, by rw [f1]; exact h1, h2, by rw [f1]; exact h3, h4⟩
  · rw [f5]
    have := hI.sorted.sublist (List.filter_sublist (p := fun x => decide (h ≠ x)))
    refine this.imp_of_mem (fun {a b} ha hb hab => ?_)
    rw [rt_kheap hI f1 (dequeue_mem (h := h) (l := σ.releaseQueue) ha), rt_kheap hI f1 (dequeue_mem (h := h) (l := σ.releaseQueue) hb)]
    exact hab
  · intro p x' h'
    rw [f1] at h'
    exact hI.dom p x' h'
  · intro p hp
    rcases f6 with e | ⟨e, hd⟩ | e
    · obtain ⟨x', hk', hd'⟩ := hI.swDom p (e ▸ hp)
      exact ⟨x', by rw [f1]; exact hk', by rw [f2]; exact hd'⟩
    · rw [e] at hp
      cases hp
      exact ⟨x, by rw [f1]; exact hk, by rw [f2]; exact hd⟩
    · rw [e] at hp
      cases hp
  · intro t ht
    rw [f5] at ht
    exact hI.cls t (dequeue_mem ht)
  · intro t x' sc h1 h2 h3
    rw [f1] at h1
    exact hI.scRead t x' sc h1 h2 h3

theorem filter_deq_silent {P : ObjRef → Prop} {h : ObjRef} (hP : ¬ P h) (l : List ObjRef) :
    (tcbSchedDequeue h l).filter (fun x => decide (P x)) = l.filter (fun x => decide (P x)) := by
  unfold tcbSchedDequeue
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hx : P x
  · have : h ≠ x := fun e => hP (e ▸ hx)
    simp [hx, this]
  · simp [hx]

theorem StatesEquivFor.relDeqS {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {h : ObjRef} (hP : ¬ P h)
    (σ : State DetExt) (b : Bool) : StatesEquivFor P Q R S σ (Fl4ProofsA64.P4.relDeq σ h b) where
  kheap := fun _ _ => rfl
  machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  cdt := fun _ _ => rfl
  cdtList := fun _ _ => rfl
  isOriginal := fun _ _ => rfl
  irqStates := fun _ _ => rfl
  irqNode := fun _ _ => rfl
  readyQueues := fun _ _ => rfl
  asids := fun a _ _ => ⟨rfl, fun _ _ => ⟨Iff.rfl, fun q q' h h' => by
    change asidPoolOf σ _ = some q' at h'
    rw [h] at h'; cases h'; rfl⟩⟩
  hyp := fun _ _ => ⟨rfl, rfl, rfl⟩
  fpu := fun _ _ => rfl
  releaseQueue := (filter_deq_silent hP _).symm

/-- Dequeuing a thread the subject cannot read is invisible to `ReadsEquiv`, and one `l` cannot read (or affect) is invisible to `AffectsEquiv`. -/
theorem relDeq_silent {aag : PASA L} {l : L} (σ : State DetExt) {h : ObjRef} (b : Bool) (hs : Silent aag l h) :
    SchedEq aag σ (relDeq σ h b) ∧ AffectsEquiv aag l σ (relDeq σ h b) := by
  refine ⟨fun c a => ?_, fun hc => StatesEquivFor.relDeqS (P := fun x => SubjectReads aag.policy l (aag.objAbs x))
    (show ¬ SubjectReads aag.policy l (aag.objAbs h) from fun hS => hs.2 ⟨hc, hS⟩) σ b⟩
  exact
    { states := fun d hd => StatesEquivFor.relDeqS (fun e => hs.1 (by
        have e' : aag.objAbs h = d := e
        show SubjectReads aag.policy aag.subject (aag.objAbs h)
        rw [e']; exact hd)) (setCA σ c a) b
      curThread := rfl, curDomain := rfl, schedulerAction := rfl, irqState := rfl, curTime := rfl, consumedTime := rfl, domainTime := rfl
      domSched := rfl, curSc := fun _ => rfl, workUnits := rfl, timeState := rfl, lastMachineTime := rfl, irqMasks := rfl
      releaseQueue := (filter_deq_silent (P := fun x => SubjectReads aag.policy aag.subject (aag.objAbs x)) hs.1 _).symm }

/-- The current domain is neither readable nor affectable. -/
def DomSil (aag : PASA L) (l : L) (d : Domain) : Prop := ¬ aag.canReadDomain d ∧ ¬ aag.canAffectDomain l d

/-- In a silent current domain every `switchThread` candidate is silent (it is in the current domain: `SwDom`, `domMap`). -/
theorem silentAct_of_domSil {aag : PASA L} {l : L} {σ : State DetExt}
    (hdm : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hsw : ∀ p, σ.schedulerAction = .switchThread p → ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbDomain = σ.curDomain)
    (hd : DomSil aag l σ.curDomain) : SilentAct aag l σ := by
  intro p hp
  obtain ⟨x, hk, hdom⟩ := hsw p hp
  have hm := hdm p x hk
  rw [hdom] at hm
  exact ⟨fun hr => hd.1 ⟨_, hm, hr⟩, fun ⟨hc, hr⟩ => hd.2 ⟨hc, _, hm, hr⟩⟩

/-- **A round on a silent head** (one run): `SchedEq` and `AffectsEquiv` to its own start, and the action is kept or the current domain is silent. -/
theorem round_silent (aag : PASA L) (l : L) {σ : State DetExt} (hI : AwInv aag l σ) (hd : aag.DomainsDistinct) {h : ObjRef} {q : List ObjRef}
    (hq : σ.releaseQueue = h :: q) (hs : Silent aag l h) {r : Unit × State DetExt}
    (hr : r ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ r.2 ∧ AffectsEquiv aag l σ r.2 ∧ (r.2.schedulerAction = σ.schedulerAction ∨ DomSil aag l σ.curDomain) := by
  obtain ⟨b, hb⟩ := round_cases hq hr
  obtain ⟨x, sc, c, n, hk, hsx, hsc, hne⟩ := hI.rqOk h (by rw [hq]; simp)
  have hsc0 : x.tcbSchedContext ≠ none := by rw [hsx]; simp
  have hnq : h ∉ (relDeq σ h b).releaseQueue := by simp [relDeq, tcbSchedDequeue]
  have hk' : (relDeq σ h b).kheap h = some (.tcb x) := hk
  obtain ⟨a0, b0⟩ := relDeq_silent (aag := aag) (l := l) σ b hs
  obtain ⟨hdr, hda⟩ := silent_domain (σ := σ) hI.dom hd hk hs
  rcases psw_cases hk' hsc0 hnq hb with ⟨hd1, e⟩ | ⟨hd1, ha, e⟩ | ⟨hd1, ha, y, hy, e⟩
  · obtain ⟨a1, b1⟩ := rqMap_silent (aag := aag) (l := l) (σ := relDeq σ h b) hdr hda x.tcbPriority (tcbSchedEnqueue h)
    rw [e]
    exact ⟨a0.trans a1, b0.trans b1, Or.inl rfl⟩
  · have hds : DomSil aag l σ.curDomain := (show x.tcbDomain = σ.curDomain from hd1) ▸ ⟨hdr, hda⟩
    rw [e]
    exact ⟨a0.trans ((SchedEq.refl aag _).actUpd _), b0.trans ((AffectsEquiv.refl aag l (relDeq σ h b)).schedUpd_any _ _), Or.inr hds⟩
  · have hds : DomSil aag l σ.curDomain := (show x.tcbDomain = σ.curDomain from hd1) ▸ ⟨hdr, hda⟩
    have hsa : SilentAct aag l (relDeq σ h b) := silentAct_of_domSil (σ := relDeq σ h b) hI.dom hI.swDom hds
    obtain ⟨e1, f1, -, -⟩ := rescheduleRequired_silent aag l (σ := relDeq σ h b) hI.dom hd hsa hy
    obtain ⟨a2, b2⟩ := rqMap_silent (aag := aag) (l := l) (σ := y.2) hdr hda x.tcbPriority (tcbSchedEnqueue h)
    rw [e]
    exact ⟨(a0.trans e1).trans a2, (b0.trans f1).trans b2, Or.inr hds⟩

/-- What the loop keeps between the two runs (see the header). -/
structure AwRel (aag : PASA L) (l : L) (s t : State DetExt) : Prop where
  eq : SchedEq aag s t
  aff : AffectsEquiv aag l s t
  ct : s.curThread = t.curThread
  act : s.schedulerAction = t.schedulerAction ∨ DomSil aag l s.curDomain
  hs : AwInv aag l s
  ht : AwInv aag l t

theorem AwRel.curDomain {aag : PASA L} {l : L} {s t : State DetExt} (h : AwRel aag l s t) : s.curDomain = t.curDomain :=
  (h.eq 0 .resumeCurThread).curDomain

theorem AwRel.symm {aag : PASA L} {l : L} {s t : State DetExt} (h : AwRel aag l s t) : AwRel aag l t s :=
  ⟨h.eq.symm, h.aff.symm, h.ct.symm, by
    rcases h.act with e | d
    · exact Or.inl e.symm
    · exact Or.inr (by rw [← h.curDomain]; exact d), h.ht, h.hs⟩

theorem kheap_eq_sched {aag : PASA L} {s t : State DetExt} (h : SchedEq aag s t) {p : ObjRef} (hp : aag.canRead p) : s.kheap p = t.kheap p :=
  ((h 0 .resumeCurThread).states _ hp).kheap p rfl

/-- A round on a silent head of `s` keeps the relation (the other run waits). -/
theorem AwRel.roundL {aag : PASA L} {l : L} {s t : State DetExt} (hR : AwRel aag l s t) (hd : aag.DomainsDistinct) {h : ObjRef} {q : List ObjRef}
    (hq : s.releaseQueue = h :: q) (hs : Silent aag l h) {r : Unit × State DetExt}
    (hr : r ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) s).1) : AwRel aag l r.2 t := by
  obtain ⟨e, a, hact⟩ := round_silent aag l hR.hs hd hq hs hr
  obtain ⟨x, -, -, -, f2, f3, -, -, -⟩ := round_out hR.hs hq hr
  refine ⟨e.symm.trans hR.eq, a.symm.trans hR.aff, by rw [f3]; exact hR.ct, ?_, awInv_round hR.hs hq hr, hR.ht⟩
  rcases hR.act with e2 | d2
  · rcases hact with e1 | d
    · exact Or.inl (e1.trans e2)
    · exact Or.inr (by rw [f2]; exact d)
  · exact Or.inr (by rw [f2]; exact d2)

theorem cond_nil {σ : State DetExt} (hq : σ.releaseQueue = []) : ¬ (the (readReleaseQNonEmptyAndReady σ) = true) := by
  simp [readReleaseQNonEmptyAndReady, hq, Lookup.asks, Lookup.oreturn, ReaderT.bind, Option.bind, bind, pure, the_someA]

theorem cond_iff {aag : PASA L} {l : L} {σ : State DetExt} (hI : AwInv aag l σ) {h : ObjRef} {q : List ObjRef} (hq : σ.releaseQueue = h :: q) :
    (the (readReleaseQNonEmptyAndReady σ) = true) ↔ the (readTcbReadyTime h σ) ≤ σ.curTime := by
  obtain ⟨x, sc, c, n, hk, hs, hsc, hne⟩ := hI.rqOk h (by rw [hq]; simp)
  rw [rdy_eq hq hk hs hsc hne, rt_eq hk hs hsc hne, the_someA, the_someA]
  exact decide_eq_true_iff

/-- A readable queued thread has the same ready time in both runs. -/
theorem rt_agree {aag : PASA L} {l : L} {s t : State DetExt} (hR : AwRel aag l s t) {u : ObjRef} (hu : u ∈ s.releaseQueue) (hrd : aag.canRead u) :
    the (readTcbReadyTime u s) = the (readTcbReadyTime u t) := by
  obtain ⟨x, sc, c, n, hk, hs, hsc, hne⟩ := hR.hs.rqOk u hu
  have e1 : s.kheap u = t.kheap u := kheap_eq_sched hR.eq hrd
  have e2 : s.kheap sc = t.kheap sc := kheap_eq_sched hR.eq (hR.hs.scRead u x sc hk hs hrd)
  rw [rt_eq hk hs hsc hne, rt_eq (σ := t) (by rw [← e1]; exact hk) hs (by rw [← e2]; exact hsc) hne]

theorem head_eq {aag : PASA L} {s t : State DetExt} (h : SchedEq aag s t) {h1 h2 : ObjRef} {q1 q2 : List ObjRef} (hq1 : s.releaseQueue = h1 :: q1)
    (hq2 : t.releaseQueue = h2 :: q2) (r1 : aag.canRead h1) (r2 : aag.canRead h2) : h1 = h2 := by
  have e : s.releaseQueue.filter (fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) =
      t.releaseQueue.filter (fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) := (h 0 .resumeCurThread).releaseQueue
  have d1 : decide (SubjectReads aag.policy aag.subject (aag.objAbs h1)) = true := decide_eq_true r1
  have d2 : decide (SubjectReads aag.policy aag.subject (aag.objAbs h2)) = true := decide_eq_true r2
  rw [hq1, hq2, List.filter_cons_of_pos (p := fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) d1,
    List.filter_cons_of_pos (p := fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) d2] at e
  exact (List.cons.inj e).1

theorem AffectsEquiv.setCA {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (c : ObjRef) (a : SchedulerAction) :
    AffectsEquiv aag l (setCA s c a) (setCA t c a) := fun hc => StatesEquivFor.setCA (h hc) c a

theorem AffectsEquiv.rqMapA {aag : PASA L} {l : L} {s t : State DetExt} (hA : AffectsEquiv aag l s t) (d : Domain) (p : Priority)
    (f : ReadyQueue → ReadyQueue) : AffectsEquiv aag l (rqMap s d p f) (rqMap t d p f) := by
  unfold rqMap
  by_cases hd : aag.canAffectDomain l d
  · obtain ⟨hc, l', hm, hr⟩ := hd
    have e : s.readyQueues d = t.readyQueues d := (hA hc).readyQueues d ⟨l', hm, hr⟩
    rw [e]
    exact hA.rqUpd_same d p _
  · exact hA.rqUpd_unobs hd p p _ _

/-- **A round on the same readable head in both runs** keeps the relation. -/
theorem round_lock (aag : PASA L) (l : L) {s t : State DetExt} (hR : AwRel aag l s t) (hd : aag.DomainsDistinct) {h : ObjRef} {q1 q2 : List ObjRef}
    (hq1 : s.releaseQueue = h :: q1) (hq2 : t.releaseQueue = h :: q2) (hrd : aag.canRead h) {r1 r2 : Unit × State DetExt}
    (hr1 : r1 ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) s).1) (hr2 : r2 ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) t).1) :
    AwRel aag l r1.2 r2.2 := by
  obtain ⟨b1, hb1⟩ := round_cases hq1 hr1
  obtain ⟨b2, hb2⟩ := round_cases hq2 hr2
  obtain ⟨x, hk, hsc0, -⟩ := round_out hR.hs hq1 hr1
  obtain ⟨y, hkt, -⟩ := round_out hR.ht hq2 hr2
  have hxy : x = y := by
    have e := kheap_eq_sched hR.eq hrd
    rw [hk, hkt] at e
    exact KernelObject.tcb.inj (Option.some.inj e)
  subst hxy
  have hnq1 : h ∉ (relDeq s h b1).releaseQueue := by simp [relDeq, tcbSchedDequeue]
  have hnq2 : h ∉ (relDeq t h b2).releaseQueue := by simp [relDeq, tcbSchedDequeue]
  have hk1 : (relDeq s h b1).kheap h = some (.tcb x) := hk
  have hk2 : (relDeq t h b2).kheap h = some (.tcb x) := hkt
  have hS12 : SchedEq aag (relDeq s h b1) (relDeq t h b2) := fun c a => (hR.eq c a).relDeq h b1 b2
  have hA12 : AffectsEquiv aag l (relDeq s h b1) (relDeq t h b2) := hR.aff.relDeq h b1 b2
  have hdr : aag.canReadDomain x.tcbDomain := ⟨aag.objAbs h, hR.hs.dom h x hk, hrd⟩
  by_cases hdc : x.tcbDomain = s.curDomain
  · have hact : s.schedulerAction = t.schedulerAction := by
      rcases hR.act with e | dd
      · exact e
      · exact absurd (hdc ▸ hdr) dd.1
    have hI12 : ReadsEquiv aag (relDeq s h b1) (relDeq t h b2) := hS12.reads hR.ct hact
    have hSw : SwOk aag (relDeq s h b1) := fun p hp => by
      obtain ⟨xp, hkp, hdp⟩ := hR.hs.swDom p hp
      obtain ⟨l0, e0⟩ := hd x.tcbDomain
      have m1 := hR.hs.dom p xp hkp
      rw [hdp, ← hdc, e0] at m1
      have m2 := hR.hs.dom h x hk
      rw [e0] at m2
      have : aag.objAbs p = aag.objAbs h := (Set.mem_singleton_iff.mp m1).trans (Set.mem_singleton_iff.mp m2).symm
      show SubjectReads aag.policy aag.subject (aag.objAbs p)
      rw [this]
      exact hrd
    have hsc' : ∀ p x' sc', (relDeq s h b1).schedulerAction = .switchThread p → (relDeq s h b1).kheap p = some (.tcb x') →
        x'.tcbSchedContext = some sc' → aag.canRead sc' := fun p x' sc' hp hk' hs' => hR.hs.scRead p x' sc' hk' hs' (hSw p hp)
    obtain ⟨hI', hA', -, -⟩ := possibleSwitchTo_rr aag l hI12 hA12 hSw hsc' hrd hk1 hk2 hb1 hb2
    exact ⟨hI'.sched, hA', hI'.curThread, Or.inl hI'.schedulerAction, awInv_round hR.hs hq1 hr1, awInv_round hR.ht hq2 hr2⟩
  · have hdc' : ¬ x.tcbDomain = t.curDomain := by rw [← hR.curDomain]; exact hdc
    have e1 : r1.2 = rqMap (relDeq s h b1) x.tcbDomain x.tcbPriority (tcbSchedEnqueue h) := by
      rcases psw_cases hk1 hsc0 hnq1 hb1 with ⟨-, e⟩ | ⟨hd1, -⟩ | ⟨hd1, -⟩
      · exact e
      · exact absurd hd1 hdc
      · exact absurd hd1 hdc
    have e2 : r2.2 = rqMap (relDeq t h b2) x.tcbDomain x.tcbPriority (tcbSchedEnqueue h) := by
      rcases psw_cases hk2 hsc0 hnq2 hb2 with ⟨-, e⟩ | ⟨hd1, -⟩ | ⟨hd1, -⟩
      · exact e
      · exact absurd hd1 hdc'
      · exact absurd hd1 hdc'
    refine ⟨?_, ?_, ?_, ?_, awInv_round hR.hs hq1 hr1, awInv_round hR.ht hq2 hr2⟩
    · rw [e1, e2]
      exact fun c a => (rqMap_equiv (hS12 c a) (hA12.setCA c a) _ _ _).1
    · rw [e1, e2]
      exact hA12.rqMapA _ _ _
    · rw [e1, e2]
      exact hR.ct
    · rw [e1, e2]
      exact hR.act

/-- If one run stops while the other continues, the other's head is silent (`TimeSorted`: a readable ready thread behind a stopped head is impossible). -/
theorem head_silent {aag : PASA L} {l : L} {s t : State DetExt} (hR : AwRel aag l s t) {h : ObjRef} {q : List ObjRef}
    (hq : s.releaseQueue = h :: q) (hc : the (readReleaseQNonEmptyAndReady s) = true) (hnc : ¬ the (readReleaseQNonEmptyAndReady t) = true) :
    Silent aag l h := by
  rcases hR.hs.cls h (by rw [hq]; simp) with hrd | hsil
  · exfalso
    have hmem : h ∈ s.releaseQueue := by rw [hq]; simp
    have hmt : h ∈ t.releaseQueue := (releaseQueue_mem_equiv (hR.eq 0 .resumeCurThread) hrd).1 hmem
    obtain ⟨h2, q2, hq2⟩ : ∃ h2 q2, t.releaseQueue = h2 :: q2 := by
      cases ht : t.releaseQueue with
      | nil => rw [ht] at hmt; simp at hmt
      | cons h2 q2 => exact ⟨h2, q2, rfl⟩
    have h1 := (cond_iff hR.hs hq).1 hc
    have h2' : ¬ the (readTcbReadyTime h2 t) ≤ t.curTime := fun hh => hnc ((cond_iff hR.ht hq2).2 hh)
    have hct : s.curTime = t.curTime := (hR.eq 0 .resumeCurThread).curTime
    have hag := rt_agree hR hmem hrd
    have hsorted := hR.ht.sorted
    rw [hq2, List.pairwise_cons] at hsorted
    rw [hq2] at hmt
    rcases List.mem_cons.mp hmt with e | hm
    · rw [← e] at h2'
      exact h2' (by rw [← hag, ← hct]; exact h1)
    · exact h2' (BitVec.le_trans (hsorted.1 h hm) (show the (readTcbReadyTime h t) ≤ t.curTime by rw [← hag, ← hct]; exact h1))
  · exact hsil

theorem AwRel.toSchedRel {aag : PASA L} {l : L} {s t : State DetExt} (h : AwRel aag l s t) : SchedRel aag l s t :=
  ⟨h.eq, h.aff, h.ct, by
    rcases h.act with e | d
    · exact Or.inl e
    · exact Or.inr ⟨silentAct_of_domSil h.hs.dom h.hs.swDom d,
        silentAct_of_domSil h.ht.dom h.ht.swDom (by rw [← h.curDomain]; exact d)⟩⟩

/-- **`awaken` keeps the relation** in two related runs, whatever their (different) numbers of rounds. -/
theorem awaken_rr (aag : PASA L) (l : L) {s t : State DetExt} (hR : AwRel aag l s t) (hd : aag.DomainsDistinct) {x y : Unit × State DetExt}
    (hx : x ∈ ((awaken : SMonad DetExt Unit) s).1) (hy : y ∈ ((awaken : SMonad DetExt Unit) t).1) : AwRel aag l x.2 y.2 := by
  have nonempty : ∀ u : State DetExt, the (readReleaseQNonEmptyAndReady u) = true → ∃ h q, u.releaseQueue = h :: q := fun u hc => by
    cases hu : u.releaseQueue with
    | nil => exact absurd hc (cond_nil hu)
    | cons h q => exact ⟨h, q, rfl⟩
  unfold awaken at hx hy
  refine whileRel (fun _ u => the (readReleaseQNonEmptyAndReady u) = true) (fun _ => tcbReleaseDequeue) (fun _ u _ v => AwRel aag l u v)
    ?_ ?_ ?_ hx hy hR
  · intro _ u _ v hR' hc hnc _ u' hb
    obtain ⟨h, q, hq⟩ := nonempty u hc
    exact hR'.roundL hd hq (head_silent hR' hq hc hnc) hb
  · intro _ u _ v hR' hnc hc _ v' hb
    obtain ⟨h, q, hq⟩ := nonempty v hc
    exact (hR'.symm.roundL hd hq (head_silent hR'.symm hq hc hnc) hb).symm
  · intro _ u _ v hR' hc1 hc2
    obtain ⟨h1, q1, hq1⟩ := nonempty u hc1
    obtain ⟨h2, q2, hq2⟩ := nonempty v hc2
    rcases hR'.hs.cls h1 (by rw [hq1]; simp) with hr1 | hs1
    · rcases hR'.ht.cls h2 (by rw [hq2]; simp) with hr2 | hs2
      · have e : h1 = h2 := head_eq hR'.eq hq1 hq2 hr1 hr2
        subst e
        exact Or.inr (Or.inr fun _ u' _ v' hb1 hb2 => round_lock aag l hR' hd hq1 hq2 hr1 hb1 hb2)
      · exact Or.inr (Or.inl fun _ v' hb => (hR'.symm.roundL hd hq2 hs2 hb).symm)
    · exact Or.inl fun _ u' hb => hR'.roundL hd hq1 hs1 hb

end

end Fl4ProofsA64.P4
