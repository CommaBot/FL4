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

/-- The single-state facts of `activateThread` on the state after `schedule`, with the branch of the exit relation: the current thread has a TCB with no `yieldTo`
(`x`, `y`: the TCBs), and on the equal branch it is readable with a readable scheduling context. -/
def ActPre (aag : PASA L) (l : L) (s t : State DetExt) : Prop :=
  ∃ x y : Tcb, s.kheap s.curThread = some (.tcb x) ∧ t.kheap t.curThread = some (.tcb y) ∧ x.tcbYieldTo = none ∧ y.tcbYieldTo = none ∧
    ((s.curThread = t.curThread ∧ s.schedulerAction = t.schedulerAction ∧ aag.canRead s.curThread ∧
      ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc) ∨ (Silent aag l s.curThread ∧ Silent aag l t.curThread))

/-- **`activateThread` after `schedule`** gives the exit relation. -/
theorem activate_stage (aag : PASA L) (l : L) {s t : State DetExt} (hR : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hP : ActPre aag l s t)
    {a b : Unit × State DetExt} (ha : a ∈ ((activateThread : SMonad DetExt Unit) s).1) (hb : b ∈ ((activateThread : SMonad DetExt Unit) t).1) :
    KernOut aag l a.2 b.2 := by
  obtain ⟨x, y, hs, ht, hys, hyt, hcase⟩ := hP
  exact activateThread_rr aag l hR hA hs ht hys hyt hcase ha hb

end

end Fl4ProofsA64.P4
