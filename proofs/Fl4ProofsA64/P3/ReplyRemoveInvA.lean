/-
P3 (AArch64, delete hooks W3 Reply): **`SInvXA ∧ SIdleA ∧ SActA` across the spec's `reply_remove`**
(`replyRemove_stepA`), on the spec definitions alone: the head pop donates the SC (the holder is dequeued, possibly
rescheduled), the cut and the unlink touch reply words and the caller's state. Also keeps every SC's `scYieldFrom`.

* `DObjA`: object changes off the idle thread's SC binding and off `idle_sc_ptr`'s binding / replies.
* `LoopInvA.heapD`: the three invariants across such changes with queues only shrinking.

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelEpLoopA
import Fl4ProofsA64.P3.DelRvVrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched

noncomputable section

/-- The object changes of `reply_remove`, at pointer `p` with idle thread `i`. -/
inductive DObjA (i p : ObjRef) : Option KernelObject → Option KernelObject → Prop
  | same (o : Option KernelObject) : DObjA i p o o
  | tcb (x y : Tcb) (hs : y.tcbState = x.tcbState) (hm : tcbCnodeMap y = tcbCnodeMap x)
      (hv : y.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu)
      (hi : p = i → y.tcbSchedContext = x.tcbSchedContext) (hfl : y.tcbFault = x.tcbFault) :
      DObjA i p (some (.tcb x)) (some (.tcb y))
  | sc (x y : SchedContext) (k : Nat) (hr : y.scRefillMax = x.scRefillMax) (hf : y.scRefills = x.scRefills)
      (hi : p = idleScPtr → y.scTcb = x.scTcb ∧ y.scReplies = x.scReplies)
      (hn : y.scTcb = x.scTcb ∨ y.scTcb ≠ some i) :
      DObjA i p (some (.schedContext x k)) (some (.schedContext y k))
  | reply (a b : Reply) : DObjA i p (some (.reply a)) (some (.reply b))

/-- (record edit #8b-C2, item 11) A TCB newly bound to the current SC is in no release queue (or no time is
consumed): what `ZeroConsA` needs of a step that rebinds SCs. -/
def NewScTcbA (σ σ' : State Unit) : Prop :=
  ∀ p x y, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb y) → y.tcbSchedContext = some σ.curSc →
    x.tcbSchedContext = some σ.curSc ∨ p ∉ σ.releaseQueue ∨ σ.consumedTime = 0

theorem NewScTcbA.of_nt {σ σ' : State Unit} {p : ObjRef} (hk : ∀ q, q ≠ p → σ'.kheap q = σ.kheap q)
    (hp : ∀ x, σ.kheap p ≠ some (.tcb x)) : NewScTcbA σ σ' := fun q x y hx hy hs => by
  by_cases e : q = p
  · subst e; exact absurd hx (hp x)
  · rw [hk q e, hx] at hy
    have := KernelObject.tcb.inj (Option.some.inj hy)
    subst this
    exact Or.inl hs

theorem NewScTcbA.of_kheap {σ σ' : State Unit} (hk : σ'.kheap = σ.kheap) : NewScTcbA σ σ' :=
  fun q x y hx hy hs => by
    rw [hk, hx] at hy
    have := KernelObject.tcb.inj (Option.some.inj hy)
    subst this
    exact Or.inl hs

/-- **The three invariants across object changes `DObjA`, queues only shrinking.** -/
theorem LoopInvA.heapD {σ σ' : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n)
    (e : σ' = { σ with kheap := σ'.kheap, readyQueues := σ'.readyQueues, releaseQueue := σ'.releaseQueue,
                       reprogramTimer := σ'.reprogramTimer })
    (hq : ∀ d p y, y ∈ σ'.readyQueues d p → y ∈ σ.readyQueues d p)
    (hl : ∀ y, y ∈ σ'.releaseQueue → y ∈ σ.releaseQueue) (hz : NewScTcbA σ σ')
    (R : ∀ p, DObjA σ.idleThread p (σ.kheap p) (σ'.kheap p)) : LoopInvA σ' m n := by
  have hcur : σ'.curThread = σ.curThread := by rw [e]
  have hidle : σ'.idleThread = σ.idleThread := by rw [e]
  have hcsc : σ'.curSc = σ.curSc := by rw [e]
  have hact : σ'.schedulerAction = σ.schedulerAction := by rw [e]
  have hnode : σ'.interruptIrqNode = σ.interruptIrqNode := by rw [e]
  have tcbF : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbState = x.tcbState ∧
      (p = σ.idleThread → y.tcbSchedContext = x.tcbSchedContext) := fun p x hp => by
    have hR := R p
    rw [hp] at hR
    generalize eb : σ'.kheap p = b at hR
    cases hR with
    | same => exact ⟨x, rfl, rfl, fun _ => rfl⟩
    | tcb _ y hs _ _ hi _ => exact ⟨y, rfl, hs, hi⟩
  have tcbB : ∀ p y, σ'.kheap p = some (.tcb y) → ∃ x, σ.kheap p = some (.tcb x) ∧ y.tcbState = x.tcbState ∧
      y.tcbFault = x.tcbFault :=
    fun p y hp => by
    have hR := R p
    rw [hp] at hR
    generalize ea : σ.kheap p = a at hR
    cases hR with
    | same => exact ⟨y, rfl, rfl, rfl⟩
    | tcb x _ hs _ _ _ hf => exact ⟨x, rfl, hs, hf⟩
  have scF : ∀ p x k, σ.kheap p = some (.schedContext x k) → ∃ y, σ'.kheap p = some (.schedContext y k) ∧
      (p = idleScPtr → y.scTcb = x.scTcb ∧ y.scReplies = x.scReplies) := fun p x k hp => by
    have hR := R p
    rw [hp] at hR
    generalize eb : σ'.kheap p = b at hR
    cases hR with
    | same => exact ⟨x, rfl, fun _ => ⟨rfl, rfl⟩⟩
    | sc _ y _ _ _ hi _ => exact ⟨y, rfl, hi⟩
  have scB : ∀ p y k, σ'.kheap p = some (.schedContext y k) → ∃ x, σ.kheap p = some (.schedContext x k) ∧
      y.scRefillMax = x.scRefillMax ∧ y.scRefills = x.scRefills ∧
      (p = idleScPtr → y.scReplies = x.scReplies) ∧ (y.scTcb = x.scTcb ∨ y.scTcb ≠ some σ.idleThread) :=
    fun p y k hp => by
    have hR := R p
    rw [hp] at hR
    generalize ea : σ.kheap p = a at hR
    cases hR with
    | same => exact ⟨y, rfl, rfl, rfl, fun _ => rfl, Or.inl rfl⟩
    | sc x _ _ hr hf hi hn => exact ⟨x, rfl, hr, hf, fun h => (hi h).2, hn⟩
  have hct : ∀ k p, capTableAt k p σ' ↔ capTableAt k p σ := fun k p => by
    have hR := R p
    unfold capTableAt
    generalize σ.kheap p = a at hR ⊢
    generalize σ'.kheap p = b at hR ⊢
    cases hR <;> simp
  have capB : ∀ p o' b c, σ'.kheap p = some o' → capOf o' b = some c →
      ∃ o, σ.kheap p = some o ∧ capOf o b = some c := fun p o' b c hp hc => by
    have hR := R p
    rw [hp] at hR
    generalize ea : σ.kheap p = a at hR
    cases hR with
    | same => exact ⟨o', rfl, hc⟩
    | tcb x y _ hm _ _ _ => exact ⟨_, rfl, by simpa [capOf, hm] using hc⟩
    | sc => cases hc
    | reply => cases hc
  have specCap : ∀ sl, specCapAtA σ' sl = specCapAtA σ sl := fun sl => by
    have hR := R sl.1
    unfold specCapAtA
    generalize σ.kheap sl.1 = a at hR ⊢
    generalize σ'.kheap sl.1 = b at hR ⊢
    cases hR with
    | same => rfl
    | tcb x y _ hm _ _ _ => simp only [hm]
    | sc => rfl
    | reply => rfl
  have idleVt : ∀ c < n, vtCapA σ' (m.idleThreadOf c) = some .nullCap ∧ vcpuOfA σ' (m.idleThreadOf c) = none := by
    intro c hc
    obtain ⟨x, hx, -⟩ := h.sidle.f3 c hc
    have hR := R (m.idleThreadOf c)
    rw [hx] at hR
    generalize eb : σ'.kheap (m.idleThreadOf c) = b at hR
    cases hR with
    | same => exact idleVtSameA (by rw [eb, hx]) (h.sidle.idleSlot c hc) (h.sidle.idleBound c hc)
    | tcb _ y _ hm hv _ _ =>
      exact idleVtKeepA hx eb (Option.some.inj (show some y.tcbVtable = some x.tcbVtable from
        congrFun hm (tcbCnodeIndex 1))) hv (h.sidle.idleSlot c hc) (h.sidle.idleBound c hc)
  have S := h.sinv
  refine
    { sinv :=
        { mc := S.mc
          view := by unfold McView; rw [hidle]; exact S.view
          curTcb := by
            obtain ⟨x, hx⟩ := S.curTcb
            obtain ⟨y, hy, -⟩ := tcbF _ _ hx
            exact ⟨y, by rw [hcur]; exact hy⟩
          idleTcb := by
            obtain ⟨x, hx, hs⟩ := S.idleTcb
            obtain ⟨y, hy, es, -⟩ := tcbF _ _ hx
            exact ⟨y, by rw [hidle]; exact hy, es.trans hs⟩
          onlyIdle := fun t y hy hs => by
            obtain ⟨x, hx, es, -⟩ := tcbB t y hy
            exact S.onlyIdle t x hx (es.symm.trans hs)
          idleSc := by
            obtain ⟨x, y, k, h1, h2, h3, h4⟩ := S.idleSc
            obtain ⟨x', h1', -, ex⟩ := tcbF _ _ h1
            obtain ⟨y', h3', ey⟩ := scF _ _ _ h3
            exact ⟨x', y', k, by rw [hidle]; exact h1', (ex rfl).trans h2, h3', by rw [hidle]; exact (ey rfl).1.trans h4⟩
          curSc := by
            obtain ⟨y, k, hy⟩ := S.curSc
            obtain ⟨y', h', -⟩ := scF _ _ _ hy
            exact ⟨y', k, by rw [hcsc]; exact h'⟩
          ctQ := fun hres d p hm => S.ctQ (hact.symm.trans hres) d p (by rw [hcur] at hm; exact hq _ _ _ hm)
          idleQ := fun d p c hc hm => S.idleQ d p c hc (hq _ _ _ hm)
          rq := fun d p t ht => by
            obtain ⟨x, hx, hr⟩ := S.rq d p t (hq _ _ _ ht)
            obtain ⟨y, hy, es, -⟩ := tcbF _ _ hx
            exact ⟨y, hy, by rw [es]; exact hr⟩
          rls := fun t ht => by
            obtain ⟨x, hx⟩ := S.rls t (hl _ ht)
            obtain ⟨y, hy, -⟩ := tcbF _ _ hx
            exact ⟨y, hy⟩
          rpos := fun p y k hy a => by
            obtain ⟨x, hx, er, ef, -⟩ := scB p y k hy
            rw [ef]
            exact S.rpos p x k hx (by unfold scActive at a ⊢; rw [← er]; exact a)
          zc := fun t y hy hs hr => by
            obtain ⟨x, hx, -⟩ := tcbB t y hy
            rw [hcsc] at hs
            rw [show σ'.consumedTime = σ.consumedTime by rw [e]]
            rcases hz t x y hx hy hs with e1 | e1 | e1
            · exact S.zc t x hx e1 (hl t hr)
            · exact absurd (hl t hr) e1
            · exact e1
          rlsRun := fun t ht => by
            obtain ⟨x, hx, hr⟩ := S.rlsRun t (hl _ ht)
            obtain ⟨y, hy, es, -⟩ := tcbF _ _ hx
            exact ⟨y, hy, by rw [es]; exact hr⟩
          curScReady := fun hc y k hy a => by
            rw [show σ'.consumedTime = σ.consumedTime by rw [e]] at hc
            rw [hcsc] at hy
            obtain ⟨x, hx, er, ef, -⟩ := scB _ y k hy
            rw [show σ'.curTime = σ.curTime by rw [e]]
            have a0 : scActive x = true := by unfold scActive at a ⊢; rw [← er]; exact a
            have := S.curScReady hc x k hx a0
            unfold refillHd at this ⊢
            rw [ef]; exact this
          faultSt := fun t y hy f => by
            obtain ⟨x, hx, es, ef⟩ := tcbB t y hy
            rw [es]; exact S.faultSt t x hx (by rw [← ef]; exact f)
          irqN := by
            obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := S.irqN
            refine ⟨⟨⟨?_, fun irq hi => ?_⟩, fun irq hi k hk => ?_⟩, fun irq hi o b c ho hc => ?_,
              fun p o b c ho hc => ?_⟩
            · rw [hnode]; exact hinj
            · rw [hnode]; exact (hct _ _).2 (hcn irq hi)
            · rw [hnode] at hk; exact hdom irq hi k ((hct _ _).1 hk)
            · rw [hnode] at ho
              obtain ⟨o0, h0, hc0⟩ := capB _ _ _ _ ho hc
              exact hsl irq hi o0 b c h0 hc0
            · rw [hnode]
              obtain ⟨o0, h0, hc0⟩ := capB _ _ _ _ ho hc
              exact href p o0 b c h0 hc0 }
      sidle :=
        { f3 := fun c hc => by
            obtain ⟨x, hx, hs⟩ := h.sidle.f3 c hc
            obtain ⟨y, hy, es, -⟩ := tcbF _ _ hx
            exact ⟨y, hy, es.trans hs⟩
          f4 := fun y k hy => by
            obtain ⟨x, hx, -, -, er, -⟩ := scB _ y k hy
            rw [er rfl]; exact h.sidle.f4 x k hx
          f5 := fun p y k hy he => by
            obtain ⟨x, hx, -, -, -, en⟩ := scB p y k hy
            rw [hidle] at he
            rcases en with en | en
            · exact h.sidle.f5 p x k hx (en.symm.trans he)
            · exact absurd he en
          f6 := h.sidle.f6.of_eq specCap
          f7 := fun y k hy => by
            obtain ⟨x, hx, er, ef, -⟩ := scB _ y k hy
            have a := h.sidle.f7 x k hx
            have a1 := a.1
            unfold scActive at a1 ⊢
            unfold refillHd at a ⊢
            rw [er, ef, show σ'.curTime = σ.curTime by rw [e]]
            exact ⟨a1, a.2⟩
          idleSlot := fun c hc => (idleVt c hc).1
          idleBound := fun c hc => (idleVt c hc).2 }
      sact :=
        { f1 := fun u eu => by
            rw [hact] at eu; rw [hcur, hidle]; exact h.sact.f1 u eu
          f2 := by
            obtain ⟨x, hx, hs⟩ := h.sact.f2
            obtain ⟨y, hy, es, -⟩ := tcbF _ _ hx
            exact ⟨y, by rw [hcur]; exact hy, by rw [es]; exact hs⟩ } }

/-- What one step of `reply_remove` keeps. -/
structure RStepA (m : McState) (n : Nat) (σ σ' : State Unit) : Prop where
  inv : LoopInvA σ' m n
  ns : NoSwA σ → NoSwA σ'
  cur : σ'.curThread = σ.curThread
  idle : σ'.idleThread = σ.idleThread
  st : ∀ q x, σ.kheap q = some (.tcb x) → ∃ y, σ'.kheap q = some (.tcb y) ∧ y.tcbState = x.tcbState
  /-- (record edit #8b-C2, item 11: refills and their count kept, for `curScReady` / readiness at the resume.) -/
  sc : ∀ q x k, σ.kheap q = some (.schedContext x k) →
    ∃ y, σ'.kheap q = some (.schedContext y k) ∧ y.scYieldFrom = x.scYieldFrom ∧ y.scRefills = x.scRefills ∧
      y.scRefillMax = x.scRefillMax
  csc : σ'.curSc = σ.curSc

theorem RStepA.refl {m : McState} {n : Nat} {σ : State Unit} (h : LoopInvA σ m n) : RStepA m n σ σ :=
  ⟨h, id, rfl, rfl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ x _ hx => ⟨x, hx, rfl, rfl, rfl⟩, rfl⟩

theorem RStepA.trans {m : McState} {n : Nat} {σ σ1 σ2 : State Unit} (h1 : RStepA m n σ σ1)
    (h2 : RStepA m n σ1 σ2) : RStepA m n σ σ2 := by
  refine ⟨h2.inv, fun h => h2.ns (h1.ns h), h2.cur.trans h1.cur, h2.idle.trans h1.idle, fun q x hx => ?_, fun q x k hx => ?_,
    h2.csc.trans h1.csc⟩
  · obtain ⟨y, hy, e⟩ := h1.st q x hx
    obtain ⟨z, hz, e'⟩ := h2.st q y hy
    exact ⟨z, hz, e'.trans e⟩
  · obtain ⟨y, hy, e, e2, e3⟩ := h1.sc q x k hx
    obtain ⟨z, hz, e', e2', e3'⟩ := h2.sc q y k hy
    exact ⟨z, hz, e'.trans e, e2'.trans e2, e3'.trans e3⟩

/-- A queue / action step that keeps the invariants keeps the heap. -/
theorem RStepA.of_queue {m : McState} {n : Nat} {P : ObjRef → Prop} {σ σ' : State Unit}
    (h : LoopInvA σ' m n) (Q : QueueE P σ σ') (hs : σ'.schedulerAction = .chooseNewThread) :
    RStepA m n σ σ' := by
  have e := Q.1
  have hk : σ'.kheap = σ.kheap := by rw [e]
  exact ⟨h, (fun _ u c => by rw [hs] at c; cases c), by rw [e], by rw [e], fun _ x hx => ⟨x, by rw [hk]; exact hx, rfl⟩,
    fun _ x _ hx => ⟨x, by rw [hk]; exact hx, rfl, rfl, rfl⟩, by rw [e]⟩

/-- One TCB's SC binding, off the idle thread. -/
theorem RStepA.tcbSc {m : McState} {n : Nat} {σ : State Unit} (h : LoopInvA σ m n) {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (ht : t ≠ σ.idleThread) (v : Option ObjRef)
    (hz : v = some σ.curSc → t ∈ σ.releaseQueue → σ.consumedTime = 0) :
    RStepA m n σ { σ with kheap := Function.update σ.kheap t (some (.tcb { x with tcbSchedContext := v })) } := by
  refine ⟨h.heapD rfl (fun _ _ _ a => a) (fun _ a => a) (fun q x0 y0 hx0 hy0 hs0 => ?_) fun q => ?_, id, rfl, rfl,
    fun q y hy => ?_, fun q y k hy => ?_, rfl⟩
  · by_cases e : q = t
    · subst e
      rw [hk] at hx0
      cases hx0
      change Function.update σ.kheap q _ q = _ at hy0
      rw [Function.update_self] at hy0
      have := KernelObject.tcb.inj (Option.some.inj hy0)
      subst this
      by_cases hq : q ∈ σ.releaseQueue
      · exact Or.inr (Or.inr (hz hs0 hq))
      · exact Or.inr (Or.inl hq)
    · change Function.update σ.kheap t _ q = _ at hy0
      rw [Function.update_of_ne e, hx0] at hy0
      have := KernelObject.tcb.inj (Option.some.inj hy0)
      subst this
      exact Or.inl hs0
  · show DObjA σ.idleThread q (σ.kheap q) (Function.update σ.kheap t _ q)
    by_cases e : q = t
    · subst e
      rw [Function.update_self, hk]
      exact .tcb _ _ rfl rfl rfl (fun e => absurd e ht) rfl
    · rw [Function.update_of_ne e]; exact .same _
  · show ∃ z, Function.update σ.kheap t _ q = some (.tcb z) ∧ _
    by_cases e : q = t
    · subst e
      rw [hk] at hy
      cases hy
      exact ⟨_, Function.update_self _ _ _, rfl⟩
    · exact ⟨y, by rw [Function.update_of_ne e]; exact hy, rfl⟩
  · have e : q ≠ t := fun e => by rw [e, hk] at hy; cases hy
    exact ⟨y, by show Function.update σ.kheap t _ q = _; rw [Function.update_of_ne e]; exact hy, rfl, rfl, rfl⟩

/-- One SC off `idle_sc_ptr`: the binding (not to the idle thread) and the replies. -/
theorem RStepA.updSc {m : McState} {n : Nat} {σ : State Unit} (h : LoopInvA σ m n) {p : ObjRef}
    {x y : SchedContext} {k : Nat} (hk : σ.kheap p = some (.schedContext x k)) (hp : p ≠ idleScPtr)
    (hr : y.scRefillMax = x.scRefillMax) (hf : y.scRefills = x.scRefills) (hy : y.scYieldFrom = x.scYieldFrom)
    (hn : y.scTcb = x.scTcb ∨ y.scTcb ≠ some σ.idleThread) :
    RStepA m n σ { σ with kheap := Function.update σ.kheap p (some (.schedContext y k)) } := by
  refine ⟨h.heapD rfl (fun _ _ _ a => a) (fun _ a => a) (NewScTcbA.of_nt (p := p)
    (fun q e => Function.update_of_ne e _ _) (fun x0 e => by rw [hk] at e; cases e)) fun q => ?_, id, rfl, rfl, fun q z hz => ?_, fun q z j hz => ?_, rfl⟩
  · show DObjA σ.idleThread q (σ.kheap q) (Function.update σ.kheap p _ q)
    by_cases e : q = p
    · subst e
      rw [Function.update_self, hk]
      exact .sc _ _ _ hr hf (fun e => absurd e hp) hn
    · rw [Function.update_of_ne e]; exact .same _
  · have e : q ≠ p := fun e => by rw [e, hk] at hz; cases hz
    exact ⟨z, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne e]; exact hz, rfl⟩
  · show ∃ w, Function.update σ.kheap p _ q = some (.schedContext w j) ∧ _
    by_cases e : q = p
    · subst e
      rw [hk] at hz
      cases hz
      exact ⟨_, Function.update_self _ _ _, hy, hf, hr⟩
    · exact ⟨z, by rw [Function.update_of_ne e]; exact hz, rfl, rfl, rfl⟩

theorem getReply_eqPres (p : ObjRef) : PresR (@Eq (State Unit)) (getReply (Z := Unit) p) := by
  show PresR (@Eq (State Unit)) (getSimpleKo KernelObject.reply p)
  unfold getSimpleKo
  refine PresR.bind (getObject_eqPres p) (fun _ => ?_)
  eqpres

/-- Writing a reply object. -/
theorem setReply_stepA {m : McState} {n : Nat} (p : ObjRef) (y' : Reply) {σ : State Unit} (h : LoopInvA σ m n)
    {r : Unit × State Unit} (hr : r ∈ (setSimpleKo (Z := Unit) KernelObject.reply p y' σ).1) :
    RStepA m n σ r.2 := by
  unfold setSimpleKo at hr
  obtain ⟨o, ho, hr⟩ := eqPres_mem (getObject_eqPres p) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨_, hpi, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨ko, hko, e⟩ := setObject_memA hr
  have hgo : σ.kheap p = some o := by
    have ho' : (o, σ) ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := ho
    cases hk : σ.kheap p with
    | none => rw [hk] at ho'; exact absurd ho' (Set.notMem_empty _)
    | some o' =>
      rw [hk] at ho'
      have := congrArg Prod.fst (show (o, σ) = (o', σ) from ho')
      exact congrArg some this.symm
  have hn : ∃ a, o = .reply a := by
    have h1 := hpi.1
    unfold partialInv at h1
    split_ifs at h1 with hu
    · obtain ⟨a, ha, -⟩ := hu
      exact ⟨a, ha.symm⟩
    · exact absurd rfl h1
  obtain ⟨a, ea⟩ := hn
  rw [ea] at hgo
  rw [e]
  refine ⟨h.heapD rfl (fun _ _ _ x => x) (fun _ x => x) (NewScTcbA.of_nt (p := p)
    (fun q e => Function.update_of_ne e _ _) (fun x0 e => by rw [hgo] at e; cases e)) fun q => ?_, id, rfl, rfl, fun q z hz => ?_, fun q z j hz => ?_, rfl⟩
  · show DObjA σ.idleThread q (σ.kheap q) (Function.update σ.kheap p _ q)
    by_cases eq : q = p
    · subst eq; rw [Function.update_self, hgo]; exact .reply _ _
    · rw [Function.update_of_ne eq]; exact .same _
  · have eq : q ≠ p := fun eq => by rw [eq, hgo] at hz; cases hz
    exact ⟨z, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne eq]; exact hz, rfl⟩
  · have eq : q ≠ p := fun eq => by rw [eq, hgo] at hz; cases hz
    exact ⟨z, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne eq]; exact hz, rfl, rfl, rfl⟩

theorem setReplyObjRef_stepA {m : McState} {n : Nat} (u : (Option ObjRef → Option ObjRef) → Reply → Reply)
    (p : ObjRef) (v : Option ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    {r : Unit × State Unit} (hr : r ∈ (setReplyObjRef (Z := Unit) u p v σ).1) : RStepA m n σ r.2 := by
  unfold setReplyObjRef updateSkObjRef at hr
  obtain ⟨x, -, hr⟩ := eqPres_mem (getReply_eqPres p) hr
  exact setReply_stepA p _ h hr

theorem threadSet_memA (f : Tcb → Tcb) (t : ObjRef) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (threadSet (Z := Unit) f t σ).1) :
    ∃ x, σ.kheap t = some (.tcb x) ∧
      r.2 = { σ with kheap := Function.update σ.kheap t (some (.tcb (f x))) } := by
  obtain ⟨y1, hy1, h⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨ko, -, hr2⟩ := setObject_memA h
    exact ⟨x, getTcb_kheapA hg, hr2⟩

/-- `tcb_sched_action tcb_sched_dequeue`. -/
theorem tcbSchedDeq_stepA {m : McState} {n : Nat} (t : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    {r : Unit × State Unit} (hr : r ∈ (tcbSchedAction (Z := Unit) tcbSchedDequeue t σ).1) : RStepA m n σ r.2 := by
  unfold tcbSchedAction at hr
  obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have hq : PresR (@Eq (State Unit)) (getTcbQueue (Z := Unit) d pr) := by unfold getTcbQueue; eqpres
  obtain ⟨q, hq', hr⟩ := eqPres_mem hq hr
  have eq : q = σ.readyQueues d pr := by
    unfold getTcbQueue at hq'
    obtain ⟨x, hx, hq'⟩ := mem_bindA.1 hq'
    have ex : x = (σ.readyQueues, σ) := hx
    subst ex
    exact congrArg Prod.fst (show (q, σ) = (σ.readyQueues d pr, σ) from hq')
  obtain ⟨q', hq'', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (tcbSchedDequeue t q, σ) := hq''
  subst eq'
  have er : r = ((), { σ with readyQueues := fun d' p =>
      if d' = d ∧ p = pr then tcbSchedDequeue t q else σ.readyQueues d' p }) := hr
  rw [er]
  refine ⟨h.heapD rfl (fun d' p y hy => ?_) (fun _ a => a) (NewScTcbA.of_kheap rfl) (fun _ => .same _), id, rfl, rfl,
    fun _ x hx => ⟨x, hx, rfl⟩, fun _ x _ hx => ⟨x, hx, rfl, rfl, rfl⟩, rfl⟩
  simp only at hy
  split_ifs at hy with hh
  · unfold tcbSchedDequeue at hy
    rw [hh.1, hh.2, ← eq]
    exact (List.mem_filter.1 hy).1
  · exact hy

theorem tcbReleaseRemove_stepA {m : McState} {n : Nat} (t : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    {r : Unit × State Unit} (hr : r ∈ (tcbReleaseRemove (Z := Unit) t σ).1) : RStepA m n σ r.2 := by
  unfold tcbReleaseRemove at hr
  obtain ⟨qs, hqs, hr⟩ := eqPres_mem (PresR.gets _) hr
  have eqs : qs = σ.releaseQueue := congrArg Prod.fst (show (qs, σ) = (σ.releaseQueue, σ) from hqs)
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have h1 : u.2 = { σ with reprogramTimer := u.2.reprogramTimer } := by
    unfold NonDet.when at hu
    split_ifs at hu
    · have : u = ((), { σ with reprogramTimer := true }) := hu
      rw [this]
    · have : u = ((), σ) := hu
      rw [this]
  obtain ⟨q', hq', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (tcbSchedDequeue t qs, u.2) := hq'
  subst eq'
  have er : r = ((), { u.2 with releaseQueue := tcbSchedDequeue t qs }) := hr
  have er2 : r.2 = { σ with reprogramTimer := u.2.reprogramTimer, releaseQueue := tcbSchedDequeue t qs } := by
    rw [er]
    show ({ u.2 with releaseQueue := tcbSchedDequeue t qs } : State Unit) = _
    rw [h1]
  rw [er2]
  refine ⟨h.heapD rfl (fun _ _ _ a => a) (fun y hy => ?_) (NewScTcbA.of_kheap rfl) (fun _ => .same _), id, rfl, rfl,
    fun _ x hx => ⟨x, hx, rfl⟩, fun _ x _ hx => ⟨x, hx, rfl, rfl, rfl⟩, rfl⟩
  change y ∈ tcbSchedDequeue t qs at hy
  unfold tcbSchedDequeue at hy
  rw [← eqs]
  exact (List.mem_filter.1 hy).1

/-- `tcb_release_remove` filters the thread out of the release queue (and may set the timer flag). -/
theorem tcbReleaseRemove_memA (t : ObjRef) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (tcbReleaseRemove (Z := Unit) t σ).1) :
    ∃ b, r.2 = { σ with reprogramTimer := b, releaseQueue := tcbSchedDequeue t σ.releaseQueue } := by
  unfold tcbReleaseRemove at hr
  obtain ⟨qs, hqs, hr⟩ := eqPres_mem (PresR.gets _) hr
  have eqs : qs = σ.releaseQueue := congrArg Prod.fst (show (qs, σ) = (σ.releaseQueue, σ) from hqs)
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have h1 : u.2 = { σ with reprogramTimer := u.2.reprogramTimer } := by
    unfold NonDet.when at hu
    split_ifs at hu
    · have : u = ((), { σ with reprogramTimer := true }) := hu
      rw [this]
    · have : u = ((), σ) := hu
      rw [this]
  obtain ⟨q', hq', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (tcbSchedDequeue t qs, u.2) := hq'
  subst eq'
  have er : r = ((), { u.2 with releaseQueue := tcbSchedDequeue t qs }) := hr
  refine ⟨u.2.reprogramTimer, ?_⟩
  rw [er]
  show ({ u.2 with releaseQueue := tcbSchedDequeue t qs } : State Unit) = _
  rw [h1, eqs]

theorem testReschedule_stepA {m : McState} {n : Nat} (t : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    {r : Unit × State Unit} (hr : r ∈ (testReschedule (Z := Unit) t σ).1) : RStepA m n σ r.2 := by
  unfold testReschedule at hr
  obtain ⟨cur, -, hr⟩ := eqPres_mem (PresR.gets _) hr
  obtain ⟨act, -, hr⟩ := eqPres_mem (PresR.gets _) hr
  obtain ⟨flag, -, hr⟩ := eqPres_mem (PresR.pure _) hr
  unfold NonDet.when at hr
  split_ifs at hr
  · exact RStepA.of_queue (h.reschedule hr) (rescheduleRequired_memA hr).1 (rescheduleRequired_memA hr).2
  · have : r = ((), σ) := hr
    rw [this]
    exact RStepA.refl h

/-- `tcb_sched_action tcb_sched_dequeue` leaves the release queue, the heap, the consumed time and the current SC
alone. -/
theorem tcbSchedDeq_rlA (t : ObjRef) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (tcbSchedAction (Z := Unit) tcbSchedDequeue t σ).1) :
    r.2.releaseQueue = σ.releaseQueue ∧ r.2.consumedTime = σ.consumedTime ∧ r.2.curSc = σ.curSc ∧
      r.2.kheap = σ.kheap := by
  unfold tcbSchedAction at hr
  obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have hq : PresR (@Eq (State Unit)) (getTcbQueue (Z := Unit) d pr) := by unfold getTcbQueue; eqpres
  obtain ⟨q, hq', hr⟩ := eqPres_mem hq hr
  obtain ⟨q', hq'', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (tcbSchedDequeue t q, σ) := hq''
  subst eq'
  have er : r = ((), { σ with readyQueues := fun d' p =>
      if d' = d ∧ p = pr then tcbSchedDequeue t q else σ.readyQueues d' p }) := hr
  rw [er]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `test_reschedule` leaves the release queue alone. -/
theorem testReschedule_rlA (t : ObjRef) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (testReschedule (Z := Unit) t σ).1) : r.2.releaseQueue = σ.releaseQueue := by
  unfold testReschedule at hr
  obtain ⟨cur, -, hr⟩ := eqPres_mem (PresR.gets _) hr
  obtain ⟨act, -, hr⟩ := eqPres_mem (PresR.gets _) hr
  obtain ⟨flag, -, hr⟩ := eqPres_mem (PresR.pure _) hr
  unfold NonDet.when at hr
  split_ifs at hr
  · have e := (rescheduleRequired_memA hr).1.1
    rw [e]
  · have : r = ((), σ) := hr
    rw [this]

/-- **`sched_context_donate`** of an SC that is not `idle_sc_ptr` to a thread that is not idle and in no release
queue; (record edit #8b-C2, item 11) afterwards the thread's SC is `p` and `p`'s thread is the thread. -/
theorem donate_stepA {m : McState} {n : Nat} {p t : ObjRef} {σ : State Unit} (h : LoopInvA σ m n)
    (hp : p ≠ idleScPtr) (ht : t ≠ σ.idleThread) (hnr : t ∉ σ.releaseQueue)
    {r : Unit × State Unit} (hr : r ∈ (schedContextDonate (Z := Unit) p t σ).1) :
    RStepA m n σ r.2 ∧ (∃ x, r.2.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some p) ∧
      (∀ y k, r.2.kheap p = some (.schedContext y k) → y.scTcb = some t) := by
  unfold schedContextDonate at hr
  have hg : PresR (@Eq (State Unit)) (getScObjRef (Z := Unit) SchedContext.scTcb p) := by
    unfold getScObjRef
    refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
    eqpres
  obtain ⟨fo, hfo, hr⟩ := eqPres_mem hg hr
  have hfrom : ∀ f, fo = some f → f ≠ σ.idleThread := by
    intro f ef ei
    unfold getScObjRef at hfo
    obtain ⟨y, hy, hfo⟩ := eqPres_mem (getSchedContext_eqPres p) hfo
    have efo : fo = y.scTcb := congrArg Prod.fst (show (fo, σ) = (y.scTcb, σ) from hfo)
    have : ∃ k, σ.kheap p = some (.schedContext y k) := by
      unfold getSchedContext at hy
      obtain ⟨o, ho, hy⟩ := eqPres_mem (getObject_eqPres p) hy
      have ho' : (o, σ) ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := ho
      cases hk : σ.kheap p with
      | none => rw [hk] at ho'; exact absurd ho' (Set.notMem_empty _)
      | some o' =>
        rw [hk] at ho'
        have eo : o = o' := congrArg Prod.fst (show (o, σ) = (o', σ) from ho')
        subst eo
        cases o with
        | schedContext z k =>
          have : y = z := congrArg Prod.fst (show (y, σ) = (z, σ) from hy)
          exact ⟨k, by rw [this]⟩
        | _ => exact absurd hy (Set.notMem_empty _)
    obtain ⟨k, hk⟩ := this
    exact hp (h.sidle.f5 p y k hk (by rw [← efo, ef, ei]))
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have S1 : RStepA m n σ u.2 ∧ ∀ y ∈ u.2.releaseQueue, y ∈ σ.releaseQueue := by
    unfold NonDet.when at hu
    split_ifs at hu with hne
    swap
    · have : u = ((), σ) := hu
      rw [this]
      exact ⟨RStepA.refl h, fun _ hh => hh⟩
    obtain ⟨f, hf, hu⟩ := eqPres_mem (PresR.assertOpt _) hu
    have ef : fo = some f := by
      cases hfo' : fo with
      | none => exact absurd hfo' hne
      | some g =>
        rw [hfo'] at hf
        have : f = g := congrArg Prod.fst (show (f, σ) = (g, σ) from hf)
        rw [this]
    have hfi := hfrom f ef
    obtain ⟨a, ha, hu⟩ := mem_bindA.1 hu
    have A := tcbSchedDeq_stepA f h ha
    obtain ⟨b, hb, hu⟩ := mem_bindA.1 hu
    have B := tcbReleaseRemove_stepA f A.inv hb
    obtain ⟨c, hc, hu⟩ := mem_bindA.1 hu
    have C : RStepA m n b.2 c.2 := by
      unfold setTcbObjRef at hc
      obtain ⟨x, hx, ec⟩ := threadSet_memA _ _ hc
      rw [ec]
      exact RStepA.tcbSc B.inv hx (by rw [B.idle, A.idle]; exact hfi) none (fun h0 => by cases h0)
    have D := testReschedule_stepA f C.inv hu
    refine ⟨A.trans (B.trans (C.trans D)), fun y hy => ?_⟩
    have sC : c.2.releaseQueue = b.2.releaseQueue := by
      unfold setTcbObjRef at hc
      obtain ⟨x, hx, ec⟩ := threadSet_memA _ _ hc
      rw [ec]
    obtain ⟨bb, hbb⟩ := tcbReleaseRemove_memA f hb
    rw [testReschedule_rlA f hu, sC, hbb] at hy
    change y ∈ tcbSchedDequeue f a.2.releaseQueue at hy
    unfold tcbSchedDequeue at hy
    have := (List.mem_filter.1 hy).1
    rw [(tcbSchedDeq_rlA f ha).1] at this
    exact this
  obtain ⟨v, hv, hr⟩ := mem_bindA.1 hr
  unfold setScObjRef at hv
  obtain ⟨x2, k2, hk2, ev⟩ := updateSchedContext_memA _ _ hv
  have S2 : RStepA m n u.2 v.2 := by
    rw [ev]
    exact RStepA.updSc S1.1.inv hk2 hp rfl rfl rfl (Or.inr fun e => by
      rw [S1.1.idle] at e
      exact ht (Option.some.inj e))
  have shr : ∀ y ∈ v.2.releaseQueue, y ∈ σ.releaseQueue := fun y hy => by
    have : v.2.releaseQueue = u.2.releaseQueue := by rw [ev]
    rw [this] at hy
    exact S1.2 y hy
  unfold setTcbObjRef at hr
  obtain ⟨x, hx, er⟩ := threadSet_memA _ _ hr
  have S3 : RStepA m n v.2 r.2 := by
    rw [er]
    exact RStepA.tcbSc S2.inv hx (by rw [S2.idle, S1.1.idle]; exact ht) (some p) (fun _ hq => absurd (shr t hq) hnr)
  have hpt : p ≠ t := fun e => by
    obtain ⟨y', h1⟩ : ∃ y', v.2.kheap p = some (.schedContext y' k2) :=
      ⟨_, by rw [ev]; exact Function.update_self ..⟩
    rw [e, hx] at h1
    cases h1
  refine ⟨S1.1.trans (S2.trans S3), ⟨{ x with tcbSchedContext := some p }, ?_, rfl⟩, fun y k hy => ?_⟩
  · rw [er]; exact Function.update_self ..
  · rw [er] at hy
    change Function.update v.2.kheap t _ p = _ at hy
    rw [Function.update_of_ne hpt, ev] at hy
    change Function.update u.2.kheap p _ p = _ at hy
    rw [Function.update_self] at hy
    have := Option.some.inj hy
    injection this with h1 h2
    rw [← h1]
    rfl

/-- **`reply_unlink_sc`** of an SC that is not `idle_sc_ptr`. -/
theorem replyUnlinkSc_stepA {m : McState} {n : Nat} {p rp : ObjRef} {σ : State Unit} (h : LoopInvA σ m n)
    (hp : p ≠ idleScPtr)
    {r : Unit × State Unit} (hr : r ∈ (replyUnlinkSc (Z := Unit) p rp σ).1) : RStepA m n σ r.2 := by
  unfold replyUnlinkSc at hr
  have hg : PresR (@Eq (State Unit)) (NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) p)) := by
    unfold NonDet.liftM
    refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
    eqpres
  obtain ⟨l, -, hr⟩ := eqPres_mem hg hr
  obtain ⟨rep, -, hr⟩ := eqPres_mem (getReply_eqPres rp) hr
  have upd : ∀ (g : List ObjRef → List ObjRef) {τ : State Unit} (_ : LoopInvA τ m n) {w : Unit × State Unit},
      w ∈ (updateSchedContext (Z := Unit) p (scRepliesUpdate g) τ).1 → RStepA m n τ w.2 := by
    intro g τ ht w hw
    obtain ⟨x, k, hk, ew⟩ := updateSchedContext_memA _ _ hw
    rw [ew]
    exact RStepA.updSc ht hk hp rfl rfl rfl (Or.inl rfl)
  split_ifs at hr
  · obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
    obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
    have A := upd _ h ha
    cases htl : l.tail with
    | nil =>
      simp only [htl] at hr
      exact A.trans (setReplyObjRef_stepA _ _ _ A.inv hr)
    | cons r' rest =>
      simp only [htl] at hr
      obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
      have B := setReplyObjRef_stepA _ _ _ A.inv hb
      exact A.trans (B.trans (setReplyObjRef_stepA _ _ _ B.inv hr))
  · obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
    exact upd _ h hr

/-- **`reply_unlink_tcb`** of a thread that is neither current nor idle. -/
theorem replyUnlinkTcb_stepA {m : McState} {n : Nat} {t rp : ObjRef} {σ : State Unit} (h : LoopInvA σ m n)
    {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (hb : runnable x.tcbState = false) (o : OffCurA σ m n t)
    {r : Unit × State Unit} (hr : r ∈ (replyUnlinkTcb (Z := Unit) t rp σ).1) :
    LoopInvA r.2 m n ∧ (∀ q y k, σ.kheap q = some (.schedContext y k) → r.2.kheap q = some (.schedContext y k)) ∧
      (∀ q y, q ≠ t → σ.kheap q = some (.tcb y) → r.2.kheap q = some (.tcb y)) ∧
      (∃ y, r.2.kheap t = some (.tcb y) ∧ y.tcbState = .inactive) ∧
      (∃ z, r.2.kheap rp = some (.reply z) ∧ z.replyTcb = none) ∧ (NoSwA σ → NoSwA r.2) := by
  unfold replyUnlinkTcb at hr
  obtain ⟨rep, -, hr⟩ := eqPres_mem (getReply_eqPres rp) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  have hg : PresR (@Eq (State Unit)) (getThreadState (Z := Unit) t) := by
    unfold getThreadState
    exact threadGet_eqPres _ t
  obtain ⟨ts, -, hr⟩ := eqPres_mem hg hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have ha0 := ha
  unfold setReplyObjRef updateSkObjRef at ha0
  obtain ⟨xr, -, ha1⟩ := eqPres_mem (getReply_eqPres rp) ha0
  have keepA : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .reply z) → a.2.kheap q = some o := by
    intro q o hq no
    have ha2 := ha1
    unfold setSimpleKo at ha2
    obtain ⟨ko, hko, ha2⟩ := eqPres_mem (getObject_eqPres rp) ha2
    obtain ⟨_, -, ha2⟩ := eqPres_mem (PresR.assert _) ha2
    obtain ⟨_, hpi, ha2⟩ := eqPres_mem (PresR.assert _) ha2
    obtain ⟨_, -, e⟩ := setObject_memA ha2
    have ne : q ≠ rp := by
      intro e0
      have ho' : (ko, σ) ∈ (NonDet.assertOpt (σ.kheap rp) σ).1 := hko
      rw [← e0, hq] at ho'
      have eo : ko = o := congrArg Prod.fst (show (ko, σ) = (o, σ) from ho')
      have h1 := hpi.1
      unfold partialInv at h1
      split_ifs at h1 with hu
      · obtain ⟨a', ha', -⟩ := hu
        exact no a' (eo ▸ ha'.symm)
      · exact h1 rfl
    rw [e]
    show Function.update σ.kheap rp _ q = _
    rw [Function.update_of_ne ne]
    exact hq
  have wrA : ∃ z, a.2.kheap rp = some (.reply z) ∧ z.replyTcb = none := by
    have ha2 := ha1
    unfold setSimpleKo at ha2
    obtain ⟨ko, -, ha2⟩ := eqPres_mem (getObject_eqPres rp) ha2
    obtain ⟨_, -, ha2⟩ := eqPres_mem (PresR.assert _) ha2
    obtain ⟨_, -, ha2⟩ := eqPres_mem (PresR.assert _) ha2
    obtain ⟨_, -, e⟩ := setObject_memA ha2
    refine ⟨replyTcbUpdate (fun _ => none) xr, ?_, rfl⟩
    rw [e]
    exact Function.update_self _ _ _
  have A := setReplyObjRef_stepA _ _ _ h ha
  have hka : a.2.kheap t = some (.tcb x) := keepA _ _ hk (fun _ e => by cases e)
  have oa : OffCurA a.2 m n t := ⟨by rw [A.cur]; exact o.cur, by rw [A.idle]; exact o.idle, o.idles⟩
  unfold setThreadState at hr
  obtain ⟨b, hbm, hr⟩ := mem_bindA.1 hr
  obtain ⟨y, hy, eb⟩ := threadSet_memA _ _ hbm
  rw [hka] at hy
  cases hy
  have K := A.inv.setBlk hka hb oa (ts := .inactive) (Or.inr rfl) (fun e => by cases e)
  have ebst : b.2 = Notif.updK a.2 t (.tcb { x with tcbState := .inactive }) := eb
  have noact : Notif.stsAct b.2 t = b.2 := by
    unfold Notif.stsAct
    rw [if_neg]
    intro c
    apply oa.cur
    rw [ebst] at c
    exact c.1
  have er : r.2 = b.2 := by
    unfold setThreadStateAct at hr
    obtain ⟨cur, hcur, hr⟩ := eqPres_mem (PresR.gets _) hr
    have ecur : cur = b.2.curThread := congrArg Prod.fst (show (cur, b.2) = (b.2.curThread, b.2) from hcur)
    obtain ⟨act, -, hr⟩ := eqPres_mem (PresR.gets _) hr
    obtain ⟨sch, -, hr⟩ := eqPres_mem (PresR.gets _) hr
    unfold NonDet.when at hr
    split_ifs at hr with c
    · exfalso
      apply oa.cur
      rw [c.1, ecur, ebst]
      rfl
    · exact congrArg Prod.snd (show r = ((), b.2) from hr)
  rw [← ebst, noact] at K
  have off : ∀ q, q ≠ t → r.2.kheap q = a.2.kheap q := fun q ne => by
    rw [er, ebst]
    show Function.update a.2.kheap t _ q = _
    rw [Function.update_of_ne ne]
  have ns : NoSwA σ → NoSwA r.2 := fun h0 u c => by
    rw [er, ebst] at c
    exact A.ns h0 u c
  refine ⟨by rw [er]; exact K, fun q y k hq => ?_, fun q y ne hq => ?_, ?_, ?_, ns⟩
  · have A' := keepA q _ hq (fun _ e => by cases e)
    have ne : q ≠ t := fun e0 => by rw [e0, hka] at A'; cases A'
    rw [off q ne]; exact A'
  · rw [off q ne]; exact keepA q _ hq (fun _ e => by cases e)
  · refine ⟨{ x with tcbState := .inactive }, ?_, rfl⟩
    rw [er, ebst]
    exact Function.update_self _ _ _
  · obtain ⟨z, hz, ez⟩ := wrA
    have ne : rp ≠ t := fun e0 => by rw [e0, hka] at hz; cases hz
    exact ⟨z, by rw [off rp ne]; exact hz, ez⟩

/-- **The three invariants and every `sc_yield_from` across `reply_remove`** of a caller blocked on this reply. -/
theorem replyRemove_stepA {m : McState} {n : Nat} {t rp : ObjRef} {σ : State Unit} (h : LoopInvA σ m n)
    {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hst : x.tcbState = .blockedOnReply rp ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some rp) d)
    {r : Unit × State Unit} (hr : r ∈ (replyRemove (Z := Unit) t rp σ).1) :
    LoopInvA r.2 m n ∧ (∀ q y k, σ.kheap q = some (.schedContext y k) →
      ∃ y', r.2.kheap q = some (.schedContext y' k) ∧ y'.scYieldFrom = y.scYieldFrom) ∧
      (∀ q y, q ≠ t → σ.kheap q = some (.tcb y) → ∃ y', r.2.kheap q = some (.tcb y') ∧ y'.tcbState = y.tcbState) ∧
      (∃ y, r.2.kheap t = some (.tcb y) ∧ y.tcbState = .inactive) ∧
      (∃ z, r.2.kheap rp = some (.reply z) ∧ z.replyTcb = none) ∧ (NoSwA σ → NoSwA r.2) := by
  have blk : x.tcbState ≠ .running ∧ x.tcbState ≠ .restart ∧ x.tcbState ≠ .inactive ∧
      x.tcbState ≠ .idleThreadState ∧ runnable x.tcbState = false := by
    rcases hst with e | ⟨_, _, e⟩ <;> rw [e] <;>
      exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), rfl⟩
  have off : OffCurA σ m n t := by
    refine ⟨fun e => ?_, fun e => ?_, fun c hc e => ?_⟩
    · obtain ⟨z, hz, hz'⟩ := h.sact.f2
      rw [← e, hk] at hz
      have := KernelObject.tcb.inj (Option.some.inj hz)
      subst this
      rcases hz' with a | a | a | a
      · exact blk.1 a
      · exact blk.2.1 a
      · exact blk.2.2.1 a
      · exact blk.2.2.2.1 a
    · obtain ⟨z, hz, hz'⟩ := h.sinv.idleTcb
      rw [← e, hk] at hz
      have := KernelObject.tcb.inj (Option.some.inj hz)
      subst this
      exact blk.2.2.2.1 hz'
    · obtain ⟨z, hz, hz'⟩ := h.sidle.f3 c hc
      rw [e, hk] at hz
      have := KernelObject.tcb.inj (Option.some.inj hz)
      subst this
      exact blk.2.2.2.1 hz'
  unfold replyRemove at hr
  obtain ⟨rep, -, hr⟩ := eqPres_mem (getReply_eqPres rp) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨so, hso, hr⟩ := eqPres_mem (PresR.gets _) hr
  have eso : so = scWithReply rp σ := congrArg Prod.fst (show (so, σ) = (scWithReply rp σ, σ) from hso)
  have fin : ∀ τ : State Unit, RStepA m n σ τ → ∀ w ∈ (replyUnlinkTcb (Z := Unit) t rp τ).1,
      LoopInvA w.2 m n ∧ (∀ q y k, σ.kheap q = some (.schedContext y k) →
        ∃ y', w.2.kheap q = some (.schedContext y' k) ∧ y'.scYieldFrom = y.scYieldFrom) ∧
        (∀ q y, q ≠ t → σ.kheap q = some (.tcb y) → ∃ y', w.2.kheap q = some (.tcb y') ∧ y'.tcbState = y.tcbState) ∧
        (∃ y, w.2.kheap t = some (.tcb y) ∧ y.tcbState = .inactive) ∧
        (∃ z, w.2.kheap rp = some (.reply z) ∧ z.replyTcb = none) ∧ (NoSwA σ → NoSwA w.2) := by
    intro τ S w hw
    obtain ⟨y, hy, es⟩ := S.st _ _ hk
    have oy : OffCurA τ m n t := ⟨by rw [S.cur]; exact off.cur, by rw [S.idle]; exact off.idle, off.idles⟩
    obtain ⟨I, K, Kt, hin, hre, nsw⟩ := replyUnlinkTcb_stepA S.inv hy (by rw [es]; exact blk.2.2.2.2) oy hw
    refine ⟨I, fun q z k hz => ?_, fun q z ne hz => ?_, hin, hre, fun h0 => nsw (S.ns h0)⟩
    · obtain ⟨z', hz', e⟩ := S.sc q z k hz
      exact ⟨z', K q z' k hz', e.1⟩
    · obtain ⟨z', hz', e⟩ := S.st q z hz
      exact ⟨z', Kt q z' ne hz', e⟩
  cases so with
  | none => exact fin σ (RStepA.refl h) r hr
  | some p =>
    dsimp only at hr
    have hp : p ≠ idleScPtr := by
      intro ep
      have hw := eso.symm
      unfold scWithReply partialInv at hw
      split_ifs at hw with hun
      have hsp := (Classical.choose_spec hun).1
      have eThe := Option.some.inj hw
      unfold The at eThe
      rw [dif_pos hun] at eThe
      have hsat : ∃ sc k, σ.kheap p = some (.schedContext sc k) ∧ rp ∈ sc.scReplies := by
        rw [← eThe]
        simpa only [decide_eq_true_eq] using hsp
      obtain ⟨sc, k, hsc, hm⟩ := hsat
      rw [ep] at hsc
      rw [h.sidle.f4 sc k hsc] at hm
      cases hm
    have hg : PresR (@Eq (State Unit))
        (NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) p)) := by
      unfold NonDet.liftM
      refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
      eqpres
    obtain ⟨l, -, hr⟩ := eqPres_mem hg hr
    have hg2 : PresR (@Eq (State Unit)) (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t) := by
      unfold getTcbObjRef
      exact threadGet_eqPres _ t
    obtain ⟨cs, -, hr⟩ := eqPres_mem hg2 hr
    obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
    have A := replyUnlinkSc_stepA h hp ha
    have hnr : t ∉ a.2.releaseQueue := fun hq => by
      obtain ⟨xa, hxa, hrun⟩ := A.inv.sinv.rlsRun t hq
      obtain ⟨ya, hya, esa⟩ := A.st t x hk
      rw [hxa] at hya
      have := KernelObject.tcb.inj (Option.some.inj hya)
      subst this
      rw [esa, blk.2.2.2.2] at hrun
      cases hrun
    obtain ⟨w, hw, hr⟩ := mem_bindA.1 hr
    have B : RStepA m n a.2 w.2 := by
      unfold NonDet.when at hw
      split_ifs at hw
      · exact (donate_stepA A.inv hp (by rw [A.idle]; exact off.idle) hnr hw).1
      · have : w = ((), a.2) := hw
        rw [this]
        exact RStepA.refl A.inv
    exact fin w.2 (A.trans B) r hr

end

end Fl4ProofsA64.P3
