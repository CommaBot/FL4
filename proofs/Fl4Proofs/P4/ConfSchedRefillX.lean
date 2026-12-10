/-
P4 x86_64 confidentiality **X-C1, `refillBudgetCheck` and `refillResetRr` in two runs** (A64 `ConfSchedCtx` port, general:
no sporadic assumption). Built on the scheduling-context-local framework `ConfSchedScX`.
-/
import Fl4Proofs.P4.ConfSchedScX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem headRefillOverrun_eq {σ : State DetExt} {p : ObjRef} {sc : SchedContext} {n : Nat} (u : Ticks)
    (hk : σ.kheap p = some (.schedContext sc n)) :
    headRefillOverrun (Z := DetExt) p u σ =
      if sc.scRefills = [] then none else some (decide ((refillHd sc).rAmount ≤ u ∧ (refillHd sc).rTime < MAX_RELEASE_TIME)) := by
  unfold headRefillOverrun
  simp only [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq hk]
  by_cases hr : sc.scRefills = [] <;> simp [hr, Lookup.oreturn]

theorem refillHeadInsufficient_eq {σ : State DetExt} {p : ObjRef} {sc : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext sc n)) :
    refillHeadInsufficient (Z := DetExt) p σ = if sc.scRefills = [] then none else some (decide ((refillHd sc).rAmount < MIN_BUDGET)) := by
  unfold refillHeadInsufficient
  simp only [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq hk]
  by_cases hr : sc.scRefills = [] <;> simp [hr, Lookup.oreturn]

theorem scEx_refillPopHead (p : ObjRef) : ScEx p (refillPopHead p : SMonad DetExt Refill) := by
  unfold refillPopHead; scx

theorem scEx_updateRefillHd (p : ObjRef) (f : Refill → Refill) : ScEx p (updateRefillHd p f : SMonad DetExt Unit) := by
  unfold updateRefillHd; scx

theorem scEx_updateRefillTl (p : ObjRef) (f : Refill → Refill) : ScEx p (updateRefillTl p f : SMonad DetExt Unit) := by
  unfold updateRefillTl; scx

theorem scEx_mergeNonoverlappingHeadRefill (p : ObjRef) : ScEx p (mergeNonoverlappingHeadRefill p : SMonad DetExt Unit) := by
  unfold mergeNonoverlappingHeadRefill
  exact (scEx_refillPopHead p).bind fun _ => (scEx_updateRefillHd p _).bind fun _ => scEx_updateRefillHd p _

theorem scEx_headInsufficientLoop (p : ObjRef) : ScEx p (headInsufficientLoop p : SMonad DetExt Unit) := by
  unfold headInsufficientLoop
  refine ScEx.whileLoop (fun _ sc => the (if sc.scRefills = [] then none else some (decide ((refillHd sc).rAmount < MIN_BUDGET))) = true) ?_
    (fun _ => scEx_mergeNonoverlappingHeadRefill p) ()
  intro a σ sc n hk
  rw [refillHeadInsufficient_eq hk]

macro_rules
  | `(tactic| scx_ext) => `(tactic| first
    | exact scEx_updateRefillHd _ _ | exact scEx_updateRefillTl _ _ | exact scEx_refillPopHead _
    | exact scEx_headInsufficientLoop _ | exact scEx_mergeNonoverlappingHeadRefill _)

theorem scEx_scheduleUsed (p : ObjRef) (new : Refill) : ScEx p (scheduleUsed p new : SMonad DetExt Unit) := by
  unfold scheduleUsed refillFull refillAddTail getRefills; scx

macro_rules | `(tactic| scx_ext) => `(tactic| exact scEx_scheduleUsed _ _)

theorem scEx_chargeEntireHeadRefill (p : ObjRef) (u : Ticks) : ScEx p (chargeEntireHeadRefill p u : SMonad DetExt Ticks) := by
  unfold chargeEntireHeadRefill refillSingle refillSize getRefills; scx

macro_rules | `(tactic| scx_ext) => `(tactic| exact scEx_chargeEntireHeadRefill _ _)

theorem scEx_handleOverrun (p : ObjRef) (u : Ticks) : ScEx p (handleOverrun p u : SMonad DetExt Ticks) := by
  unfold handleOverrun
  refine ScEx.whileLoop (fun u sc => the (if sc.scRefills = [] then none else
    some (decide ((refillHd sc).rAmount ≤ u ∧ (refillHd sc).rTime < MAX_RELEASE_TIME))) = true) ?_ (fun a => scEx_chargeEntireHeadRefill p a) u
  intro a σ sc n hk
  rw [headRefillOverrun_eq a hk]

macro_rules | `(tactic| scx_ext) => `(tactic| exact scEx_handleOverrun _ _)

/-- The body of `refillBudgetCheck` after the current context pointer is read. -/
def refillBudgetCheckAt (scPtr : ObjRef) (usage : Ticks) : SMonad DetExt Unit := do
  let robin ← isRoundRobin scPtr
  NonDet.assert (¬robin)
  let usage' ← handleOverrun scPtr usage
  let head ← getRefillHead scPtr
  NonDet.when (usage' > 0 ∧ head.rTime < MAX_RELEASE_TIME) <| do
    let sc ← getSchedContext scPtr
    let used ← pure { rTime := head.rTime + sc.scPeriod, rAmount := usage' : Refill }
    updateRefillHd scPtr fun r => { r with rAmount := head.rAmount - usage' }
    updateRefillHd scPtr fun r => { r with rTime := head.rTime + usage' }
    scheduleUsed scPtr used
  headInsufficientLoop scPtr

theorem refillBudgetCheck_eq (usage : Ticks) :
    (refillBudgetCheck usage : SMonad DetExt Unit) = (NonDet.gets fun s : State DetExt => s.curSc) >>= fun p => refillBudgetCheckAt p usage := rfl

theorem scEx_refillBudgetCheckAt (p : ObjRef) (u : Ticks) : ScEx p (refillBudgetCheckAt p u) := by
  unfold refillBudgetCheckAt isRoundRobin; scx

theorem scEx_refillResetRr (p : ObjRef) : ScEx p (refillResetRr p : SMonad DetExt Unit) := by
  unfold refillResetRr; scx

/-- **A scheduling-context-local monad respects the equivalence** on a readable context that exists. -/
theorem ScEx.rrX {α : Type} (aag : PASX L) (l : L) {p : ObjRef} {m : SMonad DetExt α} (h : ScEx p m) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hp : aag.canRead p) (hs : ∃ sc n, s.kheap p = some (.schedContext sc n))
    {x y : α × State DetExt} (hx : x ∈ (m s).1) (hy : y ∈ (m t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨sc, n, hk⟩ := hs
  exact scRel_rr aag l hR hI hA hp hk hx hy

/-- **`refillBudgetCheck`** on the current scheduling context, readable: the same result and equivalent states. -/
theorem refillBudgetCheck_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hp : aag.canRead s.curSc) (hs : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n)) (usage : Ticks)
    {x y : Unit × State DetExt} (hx : x ∈ ((refillBudgetCheck usage : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((refillBudgetCheck usage : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  rw [refillBudgetCheck_eq] at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  have ea : a = (s.curSc, s) := ha
  have eb : b = (t.curSc, t) := hb
  subst ea eb
  dsimp only at hx1 hy1
  have hc : t.curSc = s.curSc := (hI.curSc (Or.inl hp)).symm
  rw [hc] at hy1
  have h := ScEx.rrX aag l (scEx_refillBudgetCheckAt s.curSc usage) hI hA hp hs hx1 hy1
  exact h.2

/-- **`refillResetRr`** on a readable scheduling context. -/
theorem refillResetRr_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {p : ObjRef}
    (hp : aag.canRead p) (hs : ∃ sc n, s.kheap p = some (.schedContext sc n))
    {x y : Unit × State DetExt} (hx : x ∈ ((refillResetRr p : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((refillResetRr p : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 :=
  (ScEx.rrX aag l (scEx_refillResetRr p) hI hA hp hs hx hy).2

end
end Fl4Proofs.P4
