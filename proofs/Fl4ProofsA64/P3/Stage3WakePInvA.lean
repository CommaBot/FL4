/-
P3 (aarch64, A64-P3 sigwake2): **`SInvXA ∧ SIdleA` across the spec's wake, without `SActA`** (`SPairA.wake`). A waking
signal may run with a switch already pending, or with the current thread blocked; `LoopInvA`'s third part (`SActA`) is
then false, while the record (`JStage3A`) only asks for the first two.

`hatA σ` (current thread := the idle thread, action := `chooseNewThread`) satisfies `SActA`, so the object and queue
steps are `LoopInvA`'s own, at `hatA σ` (`SPairA.hat` / `SPairA.ofHat`). The woken thread may be the current one: its
domain is the current domain (`hdom`), so `possible_switch_to` never enqueues while the action stays
`resumeCurThread`. No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3WakeInvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

noncomputable section

/-- The two spec invariants of `JStage3A` (`LoopInvA` without `SActA`). -/
structure SPairA (σ : State Unit) (m : McState) (n : Nat) : Prop where
  sinv : SInvXA σ m n
  sidle : SIdleA σ m n

/-- The state with the idle thread current and no switch pending. -/
def hatA (σ : State Unit) : State Unit :=
  { σ with curThread := σ.idleThread, schedulerAction := .chooseNewThread }

theorem SPairA.hat {σ : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n) : LoopInvA (hatA σ) m n := by
  obtain ⟨x, hx, hs⟩ := h.sinv.idleTcb
  exact
    { sinv := { h.sinv with
        curTcb := ⟨x, hx⟩
        ctQ := fun e => by cases e
        irqN := SpecIrqA.of_eq h.sinv.irqN rfl rfl }
      sidle := { h.sidle with }
      sact :=
        { f1 := fun u e => by cases e
          f2 := ⟨x, hx, Or.inr (Or.inr (Or.inr hs))⟩ } }

theorem SPairA.ofHat {σ : State Unit} {m : McState} {n : Nat} (H : LoopInvA (hatA σ) m n)
    (hc : ∃ x, σ.kheap σ.curThread = some (.tcb x))
    (hq : σ.schedulerAction = .resumeCurThread → ∀ d p, σ.curThread ∉ σ.readyQueues d p) : SPairA σ m n :=
  ⟨{ H.sinv with
      curTcb := hc
      ctQ := hq
      irqN := SpecIrqA.of_eq H.sinv.irqN rfl rfl }, { H.sidle with }⟩

/-- What one step of the wake keeps. -/
structure PStepA (m : McState) (n : Nat) (σ σ' : State Unit) : Prop where
  inv : SPairA σ' m n
  idle : σ'.idleThread = σ.idleThread
  dom : σ'.curDomain = σ.curDomain
  tcb : ∀ q x, σ.kheap q = some (.tcb x) → ∃ y, σ'.kheap q = some (.tcb y) ∧ y.tcbState = x.tcbState ∧
    y.tcbDomain = x.tcbDomain
  sc : ∀ q x k, σ.kheap q = some (.schedContext x k) →
    ∃ y, σ'.kheap q = some (.schedContext y k) ∧ y.scRefills = x.scRefills ∧ y.scRefillMax = x.scRefillMax
  csc : σ'.curSc = σ.curSc

theorem PStepA.refl {m : McState} {n : Nat} {σ : State Unit} (h : SPairA σ m n) : PStepA m n σ σ :=
  ⟨h, rfl, rfl, fun _ x hx => ⟨x, hx, rfl, rfl⟩, fun _ x _ hx => ⟨x, hx, rfl, rfl⟩, rfl⟩

theorem PStepA.trans {m : McState} {n : Nat} {σ σ1 σ2 : State Unit} (h1 : PStepA m n σ σ1)
    (h2 : PStepA m n σ1 σ2) : PStepA m n σ σ2 := by
  refine ⟨h2.inv, h2.idle.trans h1.idle, h2.dom.trans h1.dom, fun q x hx => ?_, fun q x k hx => ?_,
    h2.csc.trans h1.csc⟩
  · obtain ⟨y, hy, a, b⟩ := h1.tcb q x hx
    obtain ⟨z, hz, a', b'⟩ := h2.tcb q y hy
    exact ⟨z, hz, a'.trans a, b'.trans b⟩
  · obtain ⟨y, hy, a, b⟩ := h1.sc q x k hx
    obtain ⟨z, hz, a', b'⟩ := h2.sc q y k hy
    exact ⟨z, hz, a'.trans a, b'.trans b⟩

/-- A step that keeps the heap, the idle thread, the current domain and SC. -/
theorem PStepA.of_kheap {m : McState} {n : Nat} {σ σ' : State Unit} (h : SPairA σ' m n) (hk : σ'.kheap = σ.kheap)
    (hi : σ'.idleThread = σ.idleThread) (hd : σ'.curDomain = σ.curDomain) (hc : σ'.curSc = σ.curSc) :
    PStepA m n σ σ' :=
  ⟨h, hi, hd, fun _ x hx => ⟨x, by rw [hk]; exact hx, rfl, rfl⟩, fun _ x _ hx => ⟨x, by rw [hk]; exact hx, rfl, rfl⟩,
    hc⟩

/-- A thread that may be enqueued. -/
def EnqSA (σ : State Unit) (m : McState) (n : Nat) (y : ObjRef) : Prop :=
  y ≠ σ.idleThread ∧ (∀ c < n, m.idleThreadOf c ≠ y) ∧ ∃ x, σ.kheap y = some (.tcb x) ∧ runnable x.tcbState = true

theorem SPairA.enqS {σ : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n) {y : ObjRef} {x : Tcb}
    (hx : σ.kheap y = some (.tcb x)) (hr : runnable x.tcbState = true) : EnqSA σ m n y := by
  refine ⟨fun e => ?_, fun c hc e => ?_, x, hx, hr⟩
  · obtain ⟨z, hz, hs⟩ := h.sinv.idleTcb
    rw [← e, hx] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hs] at hr
    cases hr
  · obtain ⟨z, hz, hs⟩ := h.sidle.f3 c hc
    rw [e, hx] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hs] at hr
    cases hr

/-- A queue / action step that does not leave the action at `resumeCurThread`. -/
theorem SPairA.queueA {P : ObjRef → Prop} {σ σ' : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n)
    (Q : QueueE P σ σ') (hP : ∀ y, P y → EnqSA σ m n y) (ha : σ'.schedulerAction ≠ .resumeCurThread) :
    PStepA m n σ σ' := by
  have e := Q.1
  have Q' : QueueE P (hatA σ) (hatA σ') := ⟨by rw [e]; rfl, Q.2⟩
  have H := h.hat.queueE Q' (fun y p => ⟨(hP y p).1, (hP y p).2.1, (hP y p).2.2⟩) (fun u eu => by cases eu)
    (fun eu => by cases eu)
  have hk : σ'.kheap = σ.kheap := by rw [e]
  have hcur : σ'.curThread = σ.curThread := by rw [e]
  refine PStepA.of_kheap (SPairA.ofHat H (by rw [hk, hcur]; exact h.sinv.curTcb) (fun hr => absurd hr ha)) hk
    (by rw [e]) (by rw [e]) (by rw [e])

theorem SPairA.reschedule {σ : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n)
    {r : Unit × State Unit} (hr : r ∈ (rescheduleRequired (Z := Unit) σ).1) :
    PStepA m n σ r.2 ∧ r.2.schedulerAction = .chooseNewThread := by
  obtain ⟨q, e⟩ := rescheduleRequired_memA hr
  refine ⟨h.queueA q (fun y p => ?_) (by rw [e]; intro c; cases c), e⟩
  have hs := p.2
  obtain ⟨x, hx⟩ := schedulable_tcbA hs
  exact h.enqS hx ((Sched.schedulable_partsA hs).1 x hx)

/-- **`possible_switch_to`** of a runnable thread of the current domain. -/
theorem SPairA.possibleSwitch {σ : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n) {t : ObjRef} {x : Tcb}
    (hx : σ.kheap t = some (.tcb x)) (hrun : runnable x.tcbState = true) (hdom : x.tcbDomain = σ.curDomain)
    {r : Unit × State Unit} (hr : r ∈ (possibleSwitchTo (Z := Unit) t σ).1) : PStepA m n σ r.2 := by
  unfold possibleSwitchTo getTcbObjRef at hr
  obtain ⟨scOpt, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨inq, -, hr⟩ := eqPres_mem (PresR.gets _) hr
  unfold NonDet.when at hr
  split_ifs at hr with hg
  swap
  · have : r = ((), σ) := hr
    rw [this]; exact PStepA.refl h
  obtain ⟨cd, hcd, hr⟩ := eqPres_mem (PresR.gets _) hr
  obtain ⟨td, htd, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨act, hact, hr⟩ := eqPres_mem (PresR.gets _) hr
  have ecd : cd = σ.curDomain := congrArg Prod.fst (show (cd, σ) = (σ.curDomain, σ) from hcd)
  have etd : td = x.tcbDomain := by
    rw [threadGet_eq _ hx] at htd
    exact congrArg Prod.fst (show (td, σ) = (x.tcbDomain, σ) from htd)
  have eact : act = σ.schedulerAction := congrArg Prod.fst (show (act, σ) = (σ.schedulerAction, σ) from hact)
  have same : ¬ td ≠ cd := fun c => c (by rw [etd, ecd]; exact hdom)
  rw [if_neg same] at hr
  have ht := h.enqS hx hrun
  by_cases h2 : act ≠ .resumeCurThread
  · rw [if_pos h2] at hr
    obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
    obtain ⟨A, e1⟩ := h.reschedule hu
    obtain ⟨q2, e2⟩ := tcbSchedAction_enq_memA t hr
    have ht' : EnqSA u.2 m n t := by
      obtain ⟨y, hy, es, -⟩ := A.tcb t x hx
      exact A.inv.enqS hy (by rw [es]; exact hrun)
    exact A.trans (A.inv.queueA q2 (fun y p => by rw [p]; exact ht') (by rw [e2, e1]; intro c; cases c))
  · rw [if_neg h2] at hr
    obtain ⟨q, e⟩ := setSchedulerAction_memA _ hr
    exact h.queueA q (fun _ p => p.elim) (by rw [e]; intro c; cases c)

theorem SPairA.refK {σ σ' : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n) (R : RefK σ σ') :
    SPairA σ' m n := by
  have e := R.1
  have R' : RefK (hatA σ) (hatA σ') := ⟨by rw [e]; rfl, R.2.1, R.2.2⟩
  refine SPairA.ofHat (h.hat.refK R') ?_ (fun hr d p => ?_)
  · obtain ⟨x, hx⟩ := h.sinv.curTcb
    obtain ⟨y, hy, -⟩ := (R.2.1 _).tcbF hx
    exact ⟨y, by rw [show σ'.curThread = σ.curThread by rw [e]]; exact hy⟩
  · rw [show σ'.curThread = σ.curThread by rw [e], show σ'.readyQueues = σ.readyQueues by rw [e]]
    exact h.sinv.ctQ (by rw [e] at hr; exact hr) d p

/-- One TCB's SC binding, off the idle thread. -/
theorem SPairA.tcbSc {σ : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n) {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (ht : t ≠ σ.idleThread) (v : Option ObjRef)
    (hz : v = some σ.curSc → t ∈ σ.releaseQueue → σ.consumedTime = 0) :
    PStepA m n σ { σ with kheap := Function.update σ.kheap t (some (.tcb { x with tcbSchedContext := v })) } := by
  have R := RStepA.tcbSc (m := m) (n := n) (σ := hatA σ) h.hat (x := x) hk ht v hz
  refine ⟨SPairA.ofHat R.inv ?_ h.sinv.ctQ, rfl, rfl, fun q y hy => ?_, fun q y k hy => ?_, rfl⟩
  · show ∃ z, Function.update σ.kheap t _ σ.curThread = some (.tcb z)
    by_cases e : σ.curThread = t
    · rw [e, Function.update_self]; exact ⟨_, rfl⟩
    · rw [Function.update_of_ne e]; exact h.sinv.curTcb
  · show ∃ z, Function.update σ.kheap t _ q = some (.tcb z) ∧ _
    by_cases e : q = t
    · subst e
      rw [hk] at hy
      cases hy
      exact ⟨_, Function.update_self _ _ _, rfl, rfl⟩
    · exact ⟨y, by rw [Function.update_of_ne e]; exact hy, rfl, rfl⟩
  · have e : q ≠ t := fun e => by rw [e, hk] at hy; cases hy
    exact ⟨y, by show Function.update σ.kheap t _ q = _; rw [Function.update_of_ne e]; exact hy, rfl, rfl⟩

/-- One SC off `idle_sc_ptr`: the binding (not to the idle thread). -/
theorem SPairA.updSc {σ : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n) {p : ObjRef}
    {x y : SchedContext} {k : Nat} (hk : σ.kheap p = some (.schedContext x k)) (hp : p ≠ idleScPtr)
    (hr : y.scRefillMax = x.scRefillMax) (hf : y.scRefills = x.scRefills) (hy : y.scYieldFrom = x.scYieldFrom)
    (hn : y.scTcb = x.scTcb ∨ y.scTcb ≠ some σ.idleThread) :
    PStepA m n σ { σ with kheap := Function.update σ.kheap p (some (.schedContext y k)) } := by
  have R := RStepA.updSc (m := m) (n := n) (σ := hatA σ) h.hat (x := x) (y := y) (k := k) hk hp hr hf hy hn
  refine ⟨SPairA.ofHat R.inv ?_ h.sinv.ctQ, rfl, rfl, fun q z hz => ?_, fun q z j hz => ?_, rfl⟩
  · obtain ⟨c, hc⟩ := h.sinv.curTcb
    have e : σ.curThread ≠ p := fun e => by rw [e, hk] at hc; cases hc
    exact ⟨c, by show Function.update σ.kheap p _ σ.curThread = _; rw [Function.update_of_ne e]; exact hc⟩
  · have e : q ≠ p := fun e => by rw [e, hk] at hz; cases hz
    exact ⟨z, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne e]; exact hz, rfl, rfl⟩
  · show ∃ w, Function.update σ.kheap p _ q = some (.schedContext w j) ∧ _
    by_cases e : q = p
    · subst e
      rw [hk] at hz
      cases hz
      exact ⟨_, Function.update_self _ _ _, hf, hr⟩
    · exact ⟨z, by rw [Function.update_of_ne e]; exact hz, rfl, rfl⟩

theorem SPairA.deq {σ : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n) (t : ObjRef)
    {r : Unit × State Unit} (hr : r ∈ (tcbSchedAction (Z := Unit) tcbSchedDequeue t σ).1) : PStepA m n σ r.2 := by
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
  have sub : ∀ d' p y, y ∈ (if d' = d ∧ p = pr then tcbSchedDequeue t q else σ.readyQueues d' p) →
      y ∈ σ.readyQueues d' p := fun d' p y hy => by
    split_ifs at hy with hh
    · unfold tcbSchedDequeue at hy
      rw [hh.1, hh.2, ← eq]
      exact (List.mem_filter.1 hy).1
    · exact hy
  have H := h.hat.heapD (σ' := hatA { σ with readyQueues := fun d' p =>
      if d' = d ∧ p = pr then tcbSchedDequeue t q else σ.readyQueues d' p }) rfl sub (fun _ a => a)
    (NewScTcbA.of_kheap rfl) (fun _ => .same _)
  exact PStepA.of_kheap (SPairA.ofHat H h.sinv.curTcb (fun hs d' p c => h.sinv.ctQ hs d' p (sub _ _ _ c)))
    rfl rfl rfl rfl

theorem SPairA.releaseEnqueue {m : McState} {n : Nat} (t : ObjRef) {σ : State Unit} (h : SPairA σ m n)
    (ht : ∃ x, σ.kheap t = some (.tcb x) ∧ runnable x.tcbState = true ∧
      (x.tcbSchedContext = some σ.curSc → σ.consumedTime = 0)) {r : Unit × State Unit}
    (hr : r ∈ (tcbReleaseEnqueue (Z := Unit) t σ).1) : PStepA m n σ r.2 := by
  unfold tcbReleaseEnqueue at hr
  obtain ⟨qs, hqs, hr⟩ := eqPres_mem (PresR.gets _) hr
  have eqs : qs = σ.releaseQueue := congrArg Prod.fst (show (qs, σ) = (σ.releaseQueue, σ) from hqs)
  obtain ⟨u1, h1, hr⟩ := mem_bindA.1 hr
  unfold readyTimesAppend at h1
  obtain ⟨hσ1, hmem⟩ := orderedInsert_spec _ _ _ _ h1
  obtain ⟨u2, h2, hr⟩ := mem_bindA.1 hr
  have e2 : u2 = ((), { u1.2 with releaseQueue := u1.1 }) := h2
  have e3 : ∃ b, r.2 = { σ with releaseQueue := u1.1, reprogramTimer := b } := by
    unfold NonDet.when at hr
    split_ifs at hr
    · have : r = ((), { u2.2 with reprogramTimer := true }) := hr
      refine ⟨true, ?_⟩
      rw [this, e2]
      show ({ u1.2 with releaseQueue := u1.1, reprogramTimer := true } : State Unit) = _
      rw [hσ1]
    · have : r = u2 := hr
      refine ⟨σ.reprogramTimer, ?_⟩
      rw [this, e2]
      show ({ u1.2 with releaseQueue := u1.1 } : State Unit) = _
      rw [hσ1]
  obtain ⟨b, e3⟩ := e3
  have hq : ∀ y ∈ u1.1, y ∈ σ.releaseQueue ∨ ∃ x, σ.kheap y = some (.tcb x) ∧ runnable x.tcbState = true ∧
      (x.tcbSchedContext = some σ.curSc → σ.consumedTime = 0) := by
    intro y hy
    rcases hmem y hy with e | e
    · subst e; exact Or.inr ht
    · rw [eqs] at e
      exact Or.inl e
  rw [e3]
  have H := h.hat.relGrow (q := u1.1) (b := b) hq
  exact PStepA.of_kheap (SPairA.ofHat (σ := { σ with releaseQueue := u1.1, reprogramTimer := b }) H h.sinv.curTcb
    h.sinv.ctQ) rfl rfl rfl rfl

theorem SPairA.postpone {m : McState} {n : Nat} (p : ObjRef) {σ : State Unit} (h : SPairA σ m n)
    (hS : ∀ y k t', σ.kheap p = some (.schedContext y k) → y.scTcb = some t' → ∃ x, σ.kheap t' = some (.tcb x) ∧
      runnable x.tcbState = true ∧ (x.tcbSchedContext = some σ.curSc → σ.consumedTime = 0))
    {r : Unit × State Unit} (hr : r ∈ (postpone (Z := Unit) p σ).1) : PStepA m n σ r.2 := by
  unfold Fl4SpecA64.postpone at hr
  have hgp : PresR (@Eq (State Unit)) (getScObjRef (Z := Unit) SchedContext.scTcb p) := by
    unfold getScObjRef
    refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
    eqpres
  obtain ⟨tcbOpt, hg, hr⟩ := eqPres_mem hgp hr
  obtain ⟨tp, htp, hr⟩ := eqPres_mem (PresR.assertOpt tcbOpt) hr
  have etp : tcbOpt = some tp := by
    have : (tp, σ) ∈ (NonDet.assertOpt tcbOpt σ).1 := htp
    cases tcbOpt with
    | none => exact absurd this (Set.notMem_empty _)
    | some a => exact congrArg some (congrArg Prod.fst (show (tp, σ) = (a, σ) from this)).symm
  have hex : ∃ x, σ.kheap tp = some (.tcb x) ∧ runnable x.tcbState = true ∧
      (x.tcbSchedContext = some σ.curSc → σ.consumedTime = 0) := by
    unfold getScObjRef at hg
    obtain ⟨sc, hsc, hg'⟩ := eqPres_mem (getSchedContext_eqPres p) hg
    obtain ⟨-, k, hk⟩ := getSchedContext_mem hsc
    have e : tcbOpt = sc.scTcb := congrArg Prod.fst (show (tcbOpt, σ) = (sc.scTcb, σ) from hg')
    exact hS sc k tp hk (e.symm.trans etp)
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have A := h.deq tp ha
  obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
  obtain ⟨x, hx, hrun, hz⟩ := hex
  have rA := tcbSchedDeq_rlA tp ha
  have B := A.inv.releaseEnqueue tp ⟨x, by rw [rA.2.2.2]; exact hx, hrun, by rw [rA.2.2.1, rA.2.1]; exact hz⟩ hb
  have C : PStepA m n b.2 r.2 := by
    have er : r = ((), { b.2 with reprogramTimer := true }) := hr
    rw [er]
    exact PStepA.of_kheap (B.inv.refK ⟨rfl, fun _ => .same _, id⟩) rfl rfl rfl rfl
  exact A.trans (B.trans C)

/-- **`sched_context_resume`** (`schedContextResume_stepZA` without `SActA`). -/
theorem SPairA.resume {m : McState} {n : Nat} (p : ObjRef) {σ : State Unit} (h : SPairA σ m n)
    (hsuf : σ.consumedTime ≠ 0 → p = σ.curSc → ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) →
      scActive y = true → refillSufficient 0 (refillHd y) = true)
    (hsym : ∀ y k t', σ.kheap p = some (.schedContext y k) → y.scTcb = some t' →
      ∀ x, σ.kheap t' = some (.tcb x) → x.tcbSchedContext = some p)
    {r : Unit × State Unit} (hr : r ∈ (schedContextResume (Z := Unit) p σ).1) : PStepA m n σ r.2 := by
  unfold schedContextResume at hr
  obtain ⟨sc, hsc, hr⟩ := eqPres_mem (getSchedContext_eqPres p) hr
  obtain ⟨-, k, hk⟩ := getSchedContext_mem hsc
  obtain ⟨tp, htp, hr⟩ := eqPres_mem (PresR.assertOpt sc.scTcb) hr
  have etp : sc.scTcb = some tp := by
    have : (tp, σ) ∈ (NonDet.assertOpt sc.scTcb σ).1 := htp
    cases e : sc.scTcb with
    | none => rw [e] at this; exact absurd this (Set.notMem_empty _)
    | some a =>
      rw [e] at this
      exact congrArg some (congrArg Prod.fst (show (tp, σ) = (a, σ) from this)).symm
  obtain ⟨sched, hs, hr⟩ := eqPres_mem (PresR.gets _) hr
  have es : sched = schedulable tp σ := congrArg Prod.fst (show (sched, σ) = (schedulable tp σ, σ) from hs)
  have refl : r = ((), σ) → PStepA m n σ r.2 := fun e => by rw [e]; exact PStepA.refl h
  unfold NonDet.when at hr
  split_ifs at hr with hsch
  · obtain ⟨ts, -, hr⟩ := eqPres_mem (threadGet_eqPres _ tp) hr
    obtain ⟨ready, hrd, hr⟩ := eqPres_mem (getScRefillReady_eqPres p) hr
    obtain ⟨suff, hsf, hr⟩ := eqPres_mem (getScRefillSufficient_eqPres p 0) hr
    split_ifs at hr with hc
    · obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ tp) hr
      obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ tp) hr
      obtain ⟨q, -, hr⟩ := eqPres_mem (by unfold getTcbQueue; eqpres : PresR (@Eq (State Unit))
        (getTcbQueue (Z := Unit) d pr)) hr
      obtain ⟨-, -, hr⟩ := eqPres_mem (PresR.assert _) hr
      refine h.postpone p (fun y k' t' hy ht' => ?_) hr
      rw [hk] at hy
      cases hy
      rw [etp] at ht'
      cases ht'
      have hsch' : schedulable tp σ = true := by rw [← es]; exact hsch
      obtain ⟨x, hx⟩ := schedulable_tcbA hsch'
      refine ⟨x, hx, (Sched.schedulable_partsA hsch').1 x hx, fun hs => ?_⟩
      obtain ⟨-, hact, hnot⟩ := hc
      have hp : p = σ.curSc := by
        have := hsym sc k tp hk etp x hx
        rw [this] at hs
        exact Option.some.inj hs
      by_contra hne
      have hne0 : sc.scRefills ≠ [] := h.sinv.rpos p sc k hk hact
      have hrdy := h.sinv.curScReady hne sc k (by rw [← hp]; exact hk) hact
      have hsu := hsuf hne hp sc k (by rw [← hp]; exact hk) hact
      rw [getScRefillReady_eqA hk hne0] at hrd
      rw [getScRefillSufficient_eqA hk hne0] at hsf
      have e1 : ready = refillReady σ.curTime (refillHd sc) := congrArg Prod.fst (Set.mem_singleton_iff.1 hrd)
      have e2 : suff = refillSufficient 0 (refillHd sc) := congrArg Prod.fst (Set.mem_singleton_iff.1 hsf)
      exact hnot ⟨by rw [e1]; exact hrdy, by rw [e2]; exact hsu⟩
    · exact refl hr
  · exact refl hr

/-- **`maybe_donate_sc`** of a thread that is not idle, from a notification whose SC is not `idle_sc_ptr`. The current
SC's sufficiency is asked only when it is the notification's unbound SC. -/
theorem SPairA.maybeDonate {m : McState} {n : Nat} (t np : ObjRef) {σ : State Unit} (h : SPairA σ m n)
    (ht : t ≠ σ.idleThread) {y : Notification} (hkn : σ.kheap np = some (.notification y))
    (hsc : ∀ sc, y.ntfnSc = some sc → sc ≠ idleScPtr) (hnr : t ∉ σ.releaseQueue)
    (hsuf : y.ntfnSc = some σ.curSc → ∀ z k, σ.kheap σ.curSc = some (.schedContext z k) → z.scTcb = none →
      scActive z = true → refillSufficient 0 (refillHd z) = true)
    {r : Unit × State Unit} (hr : r ∈ (maybeDonateSc (Z := Unit) t np σ).1) : PStepA m n σ r.2 := by
  unfold maybeDonateSc at hr
  obtain ⟨scOpt, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have refl : r = ((), σ) → PStepA m n σ r.2 := fun e => by rw [e]; exact PStepA.refl h
  unfold NonDet.when at hr
  split_ifs at hr with h0
  swap
  · exact refl hr
  rw [nd_bind_one' (getNtfnObjRef_eqA hkn _)] at hr
  rcases e : y.ntfnSc with _ | p
  · rw [e] at hr
    exact refl hr
  rw [e] at hr
  have hp := hsc p e
  simp only [NonDet.maybeM] at hr
  have hgs : PresR (@Eq (State Unit)) (getScObjRef (Z := Unit) SchedContext.scTcb p) := by
    unfold getScObjRef
    refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
    eqpres
  obtain ⟨fo, hfo, hr⟩ := eqPres_mem hgs hr
  split_ifs at hr with h1
  swap
  · exact refl hr
  have val : ∀ fo', (fo', σ) ∈ (getScObjRef (Z := Unit) SchedContext.scTcb p σ).1 →
      ∃ z k, σ.kheap p = some (.schedContext z k) ∧ fo' = z.scTcb := fun fo' hf => by
    unfold getScObjRef at hf
    obtain ⟨z, hz, hf⟩ := eqPres_mem (getSchedContext_eqPres p) hf
    obtain ⟨-, k, hk⟩ := getSchedContext_mem hz
    exact ⟨z, k, hk, congrArg Prod.fst (show (fo', σ) = (z.scTcb, σ) from hf)⟩
  obtain ⟨z, k, hz, ez⟩ := val fo hfo
  have hnone : z.scTcb = none := by rw [← ez]; exact h1
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  -- the donation of an unbound SC: the two bindings
  unfold schedContextDonate at hu
  obtain ⟨fo2, hfo2, hu⟩ := eqPres_mem hgs hu
  obtain ⟨z2, k2, hz2, ez2⟩ := val fo2 hfo2
  have efo2 : fo2 = none := by
    rw [hz] at hz2
    cases hz2
    rw [ez2]; exact hnone
  obtain ⟨u0, hu0, hu⟩ := mem_bindA.1 hu
  have e0 : u0 = ((), σ) := by
    unfold NonDet.when at hu0
    rw [if_neg (fun c => c efo2)] at hu0
    exact hu0
  subst e0
  obtain ⟨v, hv, hu⟩ := mem_bindA.1 hu
  unfold setScObjRef at hv
  obtain ⟨x2, j2, hk2, ev⟩ := updateSchedContext_memA _ _ hv
  have S2 : PStepA m n σ v.2 := by
    rw [ev]
    exact h.updSc hk2 hp rfl rfl rfl (Or.inr fun c => ht (Option.some.inj c))
  have rel : v.2.releaseQueue = σ.releaseQueue := by rw [ev]
  unfold setTcbObjRef at hu
  obtain ⟨x, hx, eu⟩ := threadSet_memA _ _ hu
  have S3 : PStepA m n v.2 u.2 := by
    rw [eu]
    exact S2.inv.tcbSc hx (by rw [S2.idle]; exact ht) (some p) (fun _ hq => absurd (rel ▸ hq) hnr)
  have D := S2.trans S3
  have hpt : p ≠ t := fun c => by
    have h1 : v.2.kheap p = some (.schedContext { x2 with scTcb := some t } j2) := by
      rw [ev]; exact Function.update_self ..
    rw [c, hx] at h1
    cases h1
  have dt : ∃ xd, u.2.kheap t = some (.tcb xd) ∧ xd.tcbSchedContext = some p :=
    ⟨{ x with tcbSchedContext := some p }, by rw [eu]; exact Function.update_self .., rfl⟩
  have dsc : ∀ y' k', u.2.kheap p = some (.schedContext y' k') → y'.scTcb = some t := fun y' k' hy => by
    rw [eu] at hy
    change Function.update v.2.kheap t _ p = _ at hy
    rw [Function.update_of_ne hpt, ev] at hy
    change Function.update σ.kheap p _ p = _ at hy
    rw [Function.update_self] at hy
    have := Option.some.inj hy
    injection this with a b
    rw [← a]
    rfl
  refine D.trans (D.inv.resume p (fun _ hpc y' k' hy' a => ?_) (fun y' k' t' hy' hs' x' hx' => ?_) hr)
  · obtain ⟨c0, k0, hc0⟩ := h.sinv.curSc
    obtain ⟨y0, hy0, er, -⟩ := D.sc σ.curSc c0 k0 hc0
    rw [D.csc, hy0] at hy'
    have e12 := Option.some.inj hy'
    injection e12 with a1 a2
    subst a1
    have hpc' : p = σ.curSc := hpc.trans D.csc
    have c0z : c0 = z := by
      rw [← hpc', hz] at hc0
      injection (Option.some.inj hc0) with a _
      exact a.symm
    have mx : y0.scRefillMax = c0.scRefillMax := by
      obtain ⟨y1, hy1, -, mx⟩ := D.sc σ.curSc c0 k0 hc0
      rw [hy0] at hy1
      injection (Option.some.inj hy1) with a _
      rw [a]; exact mx
    have a0 : scActive c0 = true := by unfold scActive at a ⊢; rw [← mx]; exact a
    have := hsuf (by rw [e, hpc']) c0 k0 hc0 (by rw [c0z]; exact hnone) a0
    unfold refillHd at this ⊢
    rw [er]; exact this
  · obtain ⟨xd, hxd, hxs⟩ := dt
    rw [dsc y' k' hy'] at hs'
    have e := Option.some.inj hs'
    subst e
    rw [hxd] at hx'
    have := KernelObject.tcb.inj (Option.some.inj hx')
    subst this
    exact hxs

set_option maxHeartbeats 2000000 in
/-- **The two invariants across the spec's wake of a thread that is not runnable** (module docstring). -/
theorem SPairA.wake {σ1 : State Unit} {m : McState} {n : Nat} (h : SPairA σ1 m n) {np d : ObjRef}
    {y : Notification} {xd : Tcb} (hkn : σ1.kheap np = some (.notification y))
    (hsc : ∀ sc, y.ntfnSc = some sc → sc ≠ idleScPtr) (hkd : σ1.kheap d = some (.tcb xd))
    (hs : runnable xd.tcbState = false) (hfn : xd.tcbFault = none) (tidle : d ≠ σ1.idleThread)
    (tidles : ∀ c < n, m.idleThreadOf c ≠ d) (hdom : xd.tcbDomain = σ1.curDomain) (badge : Word)
    (hsuf : y.ntfnSc = some σ1.curSc → ∀ z k, σ1.kheap σ1.curSc = some (.schedContext z k) → z.scTcb = none →
      scActive z = true → refillSufficient 0 (refillHd z) = true)
    {r : Unit × State Unit} (hr : r ∈ (specWake d np badge σ1).1) : SPairA r.2 m n := by
  rw [specWake_eq hkd] at hr
  have h2 : SPairA (stUpdA σ1 d xd .running) m n :=
    ⟨h.sinv.restartA hkd tidle rfl (fun e => by cases e) hfn, h.sidle.stUpdA hkd tidles⟩
  have hx2 : (stUpdA σ1 d xd .running).kheap d = some (.tcb { xd with tcbState := .running }) :=
    Function.update_self _ _ _
  have eact : ∃ σ2, stsAct (updK σ1 d (.tcb { xd with tcbState := .running })) d = σ2 ∧ SPairA σ2 m n ∧
      σ2.kheap = (stUpdA σ1 d xd .running).kheap ∧ σ2.idleThread = σ1.idleThread ∧ σ2.curDomain = σ1.curDomain ∧
      σ2.curSc = σ1.curSc ∧ σ2.releaseQueue = σ1.releaseQueue := by
    refine ⟨_, rfl, ?_⟩
    unfold stsAct
    split_ifs
    · refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
      exact SPairA.ofHat (σ := { stUpdA σ1 d xd .running with schedulerAction := .chooseNewThread }) h2.hat
        h2.sinv.curTcb (fun e => by cases e)
    · exact ⟨h2, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨σ2, e2, I2, k2, i2, d2, c2, r2⟩ := eact
  rw [e2] at hr
  have hx2' : σ2.kheap d = some (.tcb { xd with tcbState := .running }) := by rw [k2]; exact hx2
  have R3 : RefK σ2 (updK σ2 d (.tcb (setReg { xd with tcbState := .running } badge_register badge))) := by
    refine ⟨rfl, fun q => ?_, fun g => g.updNs d _ fun _ _ e => by cases e⟩
    show RefObjA (σ2.kheap q) (Function.update σ2.kheap d _ q)
    by_cases e : q = d
    · subst e
      rw [Function.update_self, hx2']
      exact .tcb _ _ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · rw [Function.update_of_ne e]; exact .same _
  have h3 := I2.refK R3
  set σ3 := updK σ2 d (.tcb (setReg { xd with tcbState := .running } badge_register badge)) with hσ3
  have nd : np ≠ d := fun e => by rw [e, hkd] at hkn; cases hkn
  have k3 : ∀ q, q ≠ d → σ3.kheap q = σ1.kheap q := fun q e => by
    show Function.update σ2.kheap d _ q = _
    rw [Function.update_of_ne e, k2]
    exact Function.update_of_ne e _ _
  have hk3 : σ3.kheap np = some (.notification y) := by rw [k3 _ nd]; exact hkn
  have hkd3 : σ3.kheap d = some (.tcb (setReg { xd with tcbState := .running } badge_register badge)) :=
    Function.update_self _ _ _
  have idle3 : σ3.idleThread = σ1.idleThread := i2
  have dom3 : σ3.curDomain = σ1.curDomain := d2
  have csc3 : σ3.curSc = σ1.curSc := c2
  unfold specWakeTail at hr
  obtain ⟨u1, hu1, hr⟩ := mem_bindA.1 hr
  have hnr3 : d ∉ σ3.releaseQueue := fun hq => by
    obtain ⟨z, hz, hr0⟩ := h.sinv.rlsRun d (r2 ▸ hq)
    rw [hkd] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hs] at hr0
    cases hr0
  have hsuf3 : y.ntfnSc = some σ3.curSc → ∀ z k, σ3.kheap σ3.curSc = some (.schedContext z k) → z.scTcb = none →
      scActive z = true → refillSufficient 0 (refillHd z) = true := fun e z k hz hn a => by
    obtain ⟨x0, k0, hx0⟩ := h.sinv.curSc
    have ne : σ1.curSc ≠ d := fun e => by rw [e, hkd] at hx0; cases hx0
    rw [csc3] at e hz
    rw [k3 _ ne] at hz
    exact hsuf e z k hz hn a
  have D := h3.maybeDonate d np (by rw [idle3]; exact tidle) hk3 hsc hnr3 hsuf3 hu1
  obtain ⟨sched, hsd, hr⟩ := eqPres_mem (PresR.gets _) hr
  obtain ⟨u2, hu2, hr⟩ := mem_bindA.1 hr
  have K2 : SPairA u2.2 m n := by
    unfold NonDet.when at hu2
    split_ifs at hu2 with hsch
    · obtain ⟨x3, hx3, e3, ed3⟩ := D.tcb d _ hkd3
      exact (D.inv.possibleSwitch hx3 (by rw [e3]; rfl) (by rw [ed3, D.dom, dom3]; exact hdom) hu2).inv
    · have : u2 = ((), u1.2) := hu2
      rw [this]; exact D.inv
  obtain ⟨scopt, -, hr⟩ := eqPres_mem (threadGet_eqPres _ d) hr
  exact K2.refK (ifCondRefillUnblockCheck_refK _ _ _ _ r hr)

end

end Fl4ProofsA64.P3
