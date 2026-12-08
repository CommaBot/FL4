/-
P4 (DESIGN.md §9), confidentiality **C5 Slice D3a: the kernel entry `callKernel`**, part 1 (the exit relation and the stages).

`callKernel ev = (handleE (handleEvent ev) (withoutPreemption preemptionPath)) ; schedule ; activateThread`.
* `KernOut aag l s t` (l4v's kernel-exit relation): `SchedEq`, `AffectsEquiv`, and either the same `curThread` and `schedulerAction` or both current threads silent. It is **not** `ReadsEquiv`: after a switch into a hidden domain the two current threads differ.
  `KernOut.reads`: on the first branch `ReadsEquiv ∧ AffectsEquiv` are back (`SchedEq.reads`).
* `handleE_rr`: the exception handler combinator (equal results; the handler runs only on equal errors, from related states).
* `ActPre`: the facts `activateThread_rr` needs of the state after `schedule` (single-state per run; the readable-branch ones are guarded by the branch).
* `activate_stage`: `activateThread` after `schedule` gives `KernOut`.
Named premises: `ActPre` (after `schedule`), the handler's `hh` (guarded by the event's error outcome). No free `∀ σ` hook. No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfTopSys
import Fl4ProofsA64.P4.ConfSchedAct
import Fl4ProofsA64.P4.ConfSchedChk
import Fl4ProofsA64.P4.ConfSchedMain
import Fl4ProofsA64.P4.ConfPreempt2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-- The kernel-exit relation (module docstring). -/
def KernOut (aag : PASA L) (l : L) (s t : State DetExt) : Prop :=
  SchedEq aag s t ∧ AffectsEquiv aag l s t ∧
    ((s.curThread = t.curThread ∧ s.schedulerAction = t.schedulerAction) ∨ (Silent aag l s.curThread ∧ Silent aag l t.curThread))

/-- On the first branch the full `ReadsEquiv` is back. -/
theorem KernOut.reads {aag : PASA L} {l : L} {s t : State DetExt} (h : KernOut aag l s t)
    (hd : s.curThread = t.curThread ∧ s.schedulerAction = t.schedulerAction) : ReadsEquiv aag s t ∧ AffectsEquiv aag l s t :=
  ⟨h.1.reads hd.1 hd.2, h.2.1⟩

theorem KernOut.of_reads {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) : KernOut aag l s t :=
  ⟨hI.sched, hA, Or.inl ⟨hI.curThread, hI.schedulerAction⟩⟩

/-- **The exception handler combinator**: the body has equal results and related states; the handler runs on equal errors from related states. -/
theorem handleE_rr {α ε ε' : Type} (aag : PASA L) (l : L) {m : NonDetE (State DetExt) ε α} {h : ε → NonDetE (State DetExt) ε' α} {s t : State DetExt}
    (hm : ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    (hh : ∀ (e : ε) (s0 t0 : State DetExt), (Except.error e, s0) ∈ (m s).1 → (Except.error e, t0) ∈ (m t).1 → ReadsEquiv aag s0 t0 → AffectsEquiv aag l s0 t0 →
      ∀ x ∈ ((h e) s0).1, ∀ y ∈ ((h e) t0).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    ∀ x ∈ ((NonDetE.handleE m h : NonDetE (State DetExt) ε' α) s).1, ∀ y ∈ ((NonDetE.handleE m h : NonDetE (State DetExt) ε' α) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  unfold NonDetE.handleE at hx hy
  obtain ⟨⟨r, s0⟩, hr, h2⟩ := bind_mem hx
  obtain ⟨⟨r', t0⟩, hr', h2'⟩ := bind_mem hy
  obtain ⟨e1, hI, hA⟩ := hm _ hr _ hr'
  have e2 : r = r' := e1
  subst e2
  cases r with
  | ok b =>
    have ex : x = (Except.ok b, s0) := h2
    have ey : y = (Except.ok b, t0) := h2'
    rw [ex, ey]
    exact ⟨rfl, hI, hA⟩
  | error e => exact hh e s0 t0 hr hr' hI hA x h2 y h2'

/-- The single-state facts of `activateThread` on a state after `schedule`: the current thread has a TCB with no `yieldTo`, and a readable current thread has a readable scheduling context. -/
def ActOne (aag : PASA L) (s : State DetExt) : Prop :=
  ∃ x : Tcb, s.kheap s.curThread = some (.tcb x) ∧ x.tcbYieldTo = none ∧ (aag.canRead s.curThread → ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc)

/-- **`activateThread` after `schedule`** gives the exit relation (`hCt`, `hact`: the output of the scheduling step). -/
theorem activate_stage (aag : PASA L) (l : L) {s t : State DetExt} (hR : SchedEq aag s t) (hA : AffectsEquiv aag l s t)
    (hCt : CtOut aag l s.curThread t.curThread) (hact : s.schedulerAction = t.schedulerAction) (hs : ActOne aag s) (ht : ActOne aag t)
    {a b : Unit × State DetExt} (ha : a ∈ ((activateThread : SMonad DetExt Unit) s).1) (hb : b ∈ ((activateThread : SMonad DetExt Unit) t).1) :
    KernOut aag l a.2 b.2 := by
  obtain ⟨x, hxs, hxy, hxsc⟩ := hs
  obtain ⟨y, hyt, hyy, -⟩ := ht
  refine activateThread_rr aag l hR hA hxs hyt hxy hyy ?_ ha hb
  rcases hCt with ⟨heq, hrd | hsil⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨heq, hact, hrd, hxsc hrd⟩
  · exact Or.inr ⟨hsil, by rw [← heq]; exact hsil⟩
  · exact Or.inr ⟨h1, h2⟩

/-- The pre-scheduling relation from the event's output (`AwInv` single-state per run). -/
theorem awRel_of_reads {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : AwInv aag l s) (ht : AwInv aag l t) :
    AwRel aag l s t := ⟨hI.sched, hA, hI.curThread, Or.inl hI.schedulerAction, hs, ht⟩

/-- The premises of `preemptionPath_rr` on the two states reached by an event error (single-state per run; `hpreT`, `hM`: the pair ones of the interrupt path). -/
structure PathPre (aag : PASA L) (l : L) (s t : State DetExt) : Prop where
  hp : aag.canRead s.curSc
  hct : aag.canRead s.curThread
  hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n)
  hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt)
  hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc
  hsw : SwOk aag s
  hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc
  hpre : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) s).1, NoTimeoutPre true u.2 ∧ PostponePre aag l u.2
  hpreT : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) t).1, PostponePre aag l u.2
  hM : ∀ r ∈ ((ppPre : SMonad DetExt Unit) s).1, ∀ r' ∈ ((ppPre : SMonad DetExt Unit) t).1, MhiPre aag r.2 r'.2

/-- The event stage of `callKernel`: the event with the preemption path as its error handler. -/
def evStage (ev : Event) := ExceptT.run (NonDetE.handleE (handleEvent ev : PMonad DetExt Unit) (fun _ => (withoutPreemption preemptionPath : PMonad DetExt Unit)))

theorem callKernel_eq (ev : Event) : (callKernel ev : SMonad DetExt Unit) =
    (do let _ ← evStage ev; schedule; activateThread) := rfl

/-- **The event stage respects the equivalence**: the event (`hE`, from its arm's theorem), then on an error the preemption path under `PathPre` (guarded by the error outcome). -/
theorem evStage_rr (aag : PASA L) (l : L) (ev : Event) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hE : ERun aag l (handleEvent ev : PMonad DetExt Unit) s t)
    (hP : ∀ (e : Unit) (s0 t0 : State DetExt), (Except.error e, s0) ∈ ((handleEvent ev : PMonad DetExt Unit) s).1 →
      (Except.error e, t0) ∈ ((handleEvent ev : PMonad DetExt Unit) t).1 → ReadsEquiv aag s0 t0 → AffectsEquiv aag l s0 t0 → PathPre aag l s0 t0) :
    ∀ x ∈ ((evStage ev : SMonad DetExt _) s).1, ∀ y ∈ ((evStage ev : SMonad DetExt _) t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  obtain ⟨-, h1, h2⟩ := handleE_rr aag l hE (fun e s0 t0 g1 g2 hI0 hA0 x' hx' y' hy' => by
    obtain ⟨a, s1, k1, rfl⟩ := liftE_mem hx'
    obtain ⟨b, t1, k2, rfl⟩ := liftE_mem hy'
    have hp := hP e s0 t0 g1 g2 hI0 hA0
    obtain ⟨r1, r2⟩ := preemptionPath_rr aag l hI0 hA0 hp.hp hp.hct hp.hSc hp.hxt hp.hctsc hp.hsw hp.hscr hp.hpre hp.hpreT hp.hM k1 k2
    exact ⟨congrArg Except.ok (Subsingleton.elim a b), r1, r2⟩) x hx y hy
  exact ⟨h1, h2⟩

/-- **`callKernel` respects the equivalence** (l4v `call_kernel`; the scheduling step is `schedule_eq_rr`, the case of equal post-check actions): the exit relation `KernOut`.
Premises, all named and guarded by the outcome they speak about: `hE` (the event arm's theorem), `hP` (`PathPre`, on an event error), `hAw` (`AwInv` after the event stage), `hAct` (`ActOne` after `schedule`),
and the scheduler's own `hd` / `hcls` / `hChk` / `hArm` / `hSc` (`ConfSchedMain`). -/
theorem callKernel_rr (aag : PASA L) (l : L) (ev : Event) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hE : ERun aag l (handleEvent ev : PMonad DetExt Unit) s t)
    (hP : ∀ (e : Unit) (s0 t0 : State DetExt), (Except.error e, s0) ∈ ((handleEvent ev : PMonad DetExt Unit) s).1 →
      (Except.error e, t0) ∈ ((handleEvent ev : PMonad DetExt Unit) t).1 → ReadsEquiv aag s0 t0 → AffectsEquiv aag l s0 t0 → PathPre aag l s0 t0)
    (hAw : ∀ x ∈ ((evStage ev : SMonad DetExt _) s).1, AwInv aag l x.2) (hAwT : ∀ y ∈ ((evStage ev : SMonad DetExt _) t).1, AwInv aag l y.2)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hChk : ∀ u v, AwRel aag l u v → ChkPre aag l u v) (hArm : ∀ u v, SchedRel aag l u v → ArmPre aag l u v)
    (hSc : ∀ u v, SchedEq aag u v → AffectsEquiv aag l u v → CtOut aag l u.curThread v.curThread →
      u.schedulerAction = .resumeCurThread → v.schedulerAction = .resumeCurThread → ScPre aag l u v)
    (hAct : ∀ x ∈ ((evStage ev : SMonad DetExt _) s).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) x.2).1, ActOne aag z.2)
    (hActT : ∀ y ∈ ((evStage ev : SMonad DetExt _) t).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) y.2).1, ActOne aag z.2) :
    ∀ a ∈ ((callKernel ev : SMonad DetExt Unit) s).1, ∀ b ∈ ((callKernel ev : SMonad DetExt Unit) t).1, KernOut aag l a.2 b.2 := by
  rw [callKernel_eq]
  intro a ha b hb
  obtain ⟨x, hx, ha1⟩ := bind_mem ha
  obtain ⟨y, hy, hb1⟩ := bind_mem hb
  obtain ⟨z, hz, ha2⟩ := bind_mem ha1
  obtain ⟨w, hw, hb2⟩ := bind_mem hb1
  obtain ⟨hI1, hA1⟩ := evStage_rr aag l ev hI hA hE hP x hx y hy
  obtain ⟨hS, hAf, hc1, hc2, hCt⟩ := schedule_eq_rr aag l (awRel_of_reads hI1 hA1 (hAw x hx) (hAwT y hy)) hd hcls hChk hArm hSc hz hw
  exact activate_stage aag l hS hAf hCt (hc1.trans hc2.symm) (hAct x hx z hz) (hActT y hy w hw) ha2 hb2

end

end Fl4ProofsA64.P4
