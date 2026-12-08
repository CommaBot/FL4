/-
P4 (DESIGN.md §9), confidentiality **C5 Slice B2, budget charging at `Z = DetExt`**: `chargeBudget`, `checkBudget`, `checkBudgetRestart`
(`handleYield` and `preemptionPath` are in `ConfPreempt2`). Built on `ConfSchedCtx` (the refill steps are scheduling-context-local at the
current context, readable) and `ConfTime` (`endTimeslice_rr`, the `Agree` read-only prefixes).

Single-state premises only: the current context and thread are readable (`canRead`), the context exists, and the premises of `endTimeslice_rr`
(`NoTimeoutPre`, `ReadySuffPre` [S], removed by `ConfRelQueue`) hold in the state after the refill step (stated over the outcomes of
the deterministic prefix `chargeMid`, as `handleInterrupt`'s `IrqSigPre` is).
-/
import Fl4ProofsA64.P4.ConfTime

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- **The outcome of a scheduling-context-local monad on a readable context**: the same result, and both final states are the initial ones with the
same new context at `p` (`ScEx.rr` with the states spelled out). -/
theorem ScEx.outcome {α : Type} (aag : PASA L) (l : L) {p : ObjRef} {m : SMonad DetExt α} (h : ScEx p m) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hp : aag.canRead p) {sc : SchedContext} {n : Nat}
    (hs : s.kheap p = some (.schedContext sc n)) {x y : α × State DetExt} (hx : x ∈ (m s).1) (hy : y ∈ (m t).1) :
    ∃ sc', x.1 = y.1 ∧ x.2 = updK s p (.schedContext sc' n) ∧ y.2 = updK t p (.schedContext sc' n) := by
  obtain ⟨R, hR⟩ := h
  have ht : t.kheap p = some (.schedContext sc n) := by rw [← kheap_eq_of_obs hI hA (Or.inl hp)]; exact hs
  obtain ⟨a, ha, ex⟩ := hR.step s sc n hs x hx
  obtain ⟨b, hb, ey⟩ := hR.step t sc n ht y hy
  obtain ⟨e1, e2⟩ := hR.det _ _ _ _ _ ha hb
  exact ⟨a, e1, ex, by rw [ey, ← e2]⟩

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem consSet (h : StatesEquivFor P Q R S s t) (v v' : Ticks) :
    StatesEquivFor P Q R S { s with consumedTime := v } { t with consumedTime := v' } where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.consSet {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (v : Ticks) :
    ReadsEquiv aag { s with consumedTime := v } { t with consumedTime := v } :=
  { h with states := fun d hd => (h.states d hd).consSet v v, consumedTime := rfl }

theorem AffectsEquiv.consSet {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (v : Ticks) :
    AffectsEquiv aag l { s with consumedTime := v } { t with consumedTime := v } := fun hc => StatesEquivFor.consSet (h hc) v v

/-- The refill step of `chargeBudget` at the context `p` (`refillBudgetCheck` read at `p`, as the current context is `p`). -/
def chargeBody (p : ObjRef) (consumed : Ticks) : SMonad DetExt Unit := do
  let robin ← isRoundRobin p
  if robin then refillResetRr p else refillBudgetCheckAt p consumed
  updateSchedContext p (fun sc => { sc with scConsumed := sc.scConsumed + consumed })

macro_rules
  | `(tactic| scx_ext) => `(tactic| first | exact scEx_refillBudgetCheckAt _ _ | exact scEx_refillResetRr _)

theorem scEx_chargeBody (p : ObjRef) (c : Ticks) : ScEx p (chargeBody p c) := by
  unfold chargeBody isRoundRobin; scx

/-- The source's refill step, on a state whose current context is `σ.curSc`, is `chargeBody` there. -/
theorem chargeBody_of {σ : State DetExt} {c : Ticks} {x : Unit × State DetExt}
    (h : x ∈ ((do
      let robin ← isRoundRobin σ.curSc
      if robin then refillResetRr σ.curSc else refillBudgetCheck c
      updateSchedContext σ.curSc (fun sc => { sc with scConsumed := sc.scConsumed + c }) : SMonad DetExt Unit) σ).1) :
    x ∈ ((chargeBody σ.curSc c : SMonad DetExt Unit) σ).1 := by
  obtain ⟨y, hy, h1⟩ := bind_mem h
  obtain ⟨z, hz, h2⟩ := bind_mem h1
  have hys : y.2 = σ := (Agree.isRoundRobin (s := σ) (t := σ) rfl y hy y hy).2.1
  rw [hys] at hz h2
  refine bind_mem' ⟨y, hy, bind_mem' ⟨z, ?_, by rw [hys]; exact h2⟩⟩
  rw [hys]
  by_cases hr : y.1 = true
  · rw [if_pos hr] at hz ⊢; exact hz
  · rw [if_neg hr] at hz ⊢
    rw [refillBudgetCheck_eq] at hz
    obtain ⟨q, hq, hz2⟩ := bind_mem hz
    have eq : q = (σ.curSc, σ) := hq
    rw [eq] at hz2
    exact hz2

end

end Fl4ProofsA64.P4
