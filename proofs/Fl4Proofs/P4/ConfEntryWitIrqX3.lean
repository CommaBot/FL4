/-
P4 (DESIGN.md §9), x86_64 confidentiality **W11 S4: the frame of the scheduling-context functions** (`ConfEntryWitIrqX3`, over `ConfEntryWitIrqX2`).

`Pr m` says every outcome of `m` keeps the current thread, the scheduler action, the release queue and every TCB (`cewx3_F`): a function built from the
scheduling-context accessors only rewrites scheduling contexts and non-queue fields. `Pr` is closed under the same combinators as `Rl`, so every such
function is `Pr` by unfolding (`pres`), and the facts about the root thread survive `commitTime`, `scAndTimer`, ...
Named premises: none. No [J]/[W].
-/
import Fl4Proofs.P4.ConfEntryWitIrqX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ
open Classical

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- What a scheduling-context function keeps (module docstring). -/
def cewx3_F (s s' : State Z) : Prop :=
  s'.curThread = s.curThread ∧ s'.schedulerAction = s.schedulerAction ∧ s'.releaseQueue = s.releaseQueue ∧
    (∀ q tc, s'.kheap q = some (.tcb tc) ↔ s.kheap q = some (.tcb tc)) ∧ s'.archState = s.archState

theorem cewx3_F.refl (s : State Z) : cewx3_F s s := ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, rfl⟩

theorem cewx3_F.trans {s s' s'' : State Z} (h : cewx3_F s s') (h' : cewx3_F s' s'') : cewx3_F s s'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, fun q tc => (h'.2.2.2.1 q tc).trans (h.2.2.2.1 q tc), h'.2.2.2.2.trans h.2.2.2.2⟩

/-- Every outcome of `m` keeps `cewx3_F`. -/
def Pr {α : Type} (m : SMonad Z α) : Prop := ∀ s, ∀ x ∈ (m s).1, cewx3_F s x.2

variable {α β : Type}

theorem Pr.pure' (a : α) : Pr (Pure.pure a : SMonad Z α) := fun s x hx => by
  obtain rfl := Set.mem_singleton_iff.1 hx; exact cewx3_F.refl _

theorem Pr.bind' {m : SMonad Z α} {f : α → SMonad Z β} (hm : Pr m) (hf : ∀ a, Pr (f a)) : Pr (m >>= f) := by
  rintro s x ⟨y, hy, hx⟩
  exact (hm s y hy).trans (hf y.1 y.2 x hx)

theorem Pr.gets' (f : State Z → α) : Pr (NonDet.gets f : SMonad Z α) := fun s x hx => by
  obtain rfl := Set.mem_singleton_iff.1 hx; exact cewx3_F.refl _

theorem Pr.getsThe' (f : State Z → Option α) : Pr (NonDet.getsThe f : SMonad Z α) := fun s x hx => by
  unfold NonDet.getsThe at hx
  cases h : f s with
  | none => rw [h] at hx; exact hx.elim
  | some a => rw [h] at hx; obtain rfl := Set.mem_singleton_iff.1 hx; exact cewx3_F.refl _

theorem Pr.modify' (g : State Z → State Z) (hg : ∀ s, cewx3_F s (g s)) : Pr (NonDet.modify g : SMonad Z Unit) :=
  fun s x hx => by obtain rfl := Set.mem_singleton_iff.1 hx; exact hg s

theorem Pr.assert' (c : Prop) : Pr (NonDet.assert c : SMonad Z Unit) := fun s x ⟨_, hx⟩ => by
  subst hx; exact cewx3_F.refl _

theorem Pr.fail' : Pr (NonDet.fail : SMonad Z α) := fun s x hx => hx.elim

theorem Pr.ite' (c : Prop) [Decidable c] {a b : SMonad Z α} (ha : Pr a) (hb : Pr b) : Pr (if c then a else b) := by
  by_cases h : c <;> simp [h, ha, hb]

theorem Pr.when' (c : Prop) [Decidable c] {m : SMonad Z Unit} (hm : Pr m) : Pr (NonDet.when c m) := by
  unfold NonDet.when; exact Pr.ite' c hm (Pr.pure' ())

theorem Pr.while' {C : α → State Z → Prop} {B : α → SMonad Z α} (hB : ∀ a, Pr (B a)) (r : α) :
    Pr (NonDet.whileLoop C B r) := by
  rintro s x hx
  have key : ∀ (s : State Z) (a : α) (x : α × State Z), NonDet.WhileResults C B a s x → cewx3_F s x.2 := by
    intro s a x hx
    induction hx with
    | done _ => exact cewx3_F.refl _
    | @step r s r' s' x hc hb hw ih => exact (hB r s (r', s') hb).trans ih
  exact key s r x hx

theorem Pr.assertOpt' (o : Option α) : Pr (NonDet.assertOpt o : SMonad Z α) := by
  cases o with
  | none => exact Pr.fail'
  | some a => exact Pr.pure' a

theorem Pr.maybeM' {f : α → SMonad Z Unit} (hf : ∀ a, Pr (f a)) (o : Option α) : Pr (NonDet.maybeM f o) := by
  cases o with
  | none => exact Pr.pure' ()
  | some a => exact hf a

theorem Pr.getSc (p : ObjRef) : Pr (getSchedContext p : SMonad Z SchedContext) := fun s x hx => by
  obtain ⟨n, hk, hx2⟩ := cewx2_getSc_mem hx
  rw [hx2]; exact cewx3_F.refl _

theorem Pr.updSc (p : ObjRef) (f : SchedContext → SchedContext) : Pr (updateSchedContext p f : SMonad Z Unit) := fun s x hx => by
  obtain ⟨sc, n, hk, hx2⟩ := cewx2_updSc_mem hx
  rw [hx2]
  refine ⟨rfl, rfl, rfl, fun q tc => ?_, rfl⟩
  by_cases e : q = p
  · subst e
    constructor
    · intro hq
      have h2 : Function.update s.kheap q (some (.schedContext (f sc) n)) q = some (.tcb tc) := hq
      rw [Function.update_self] at h2; cases h2
    · intro hq; rw [hk] at hq; cases hq
  · show Function.update s.kheap p _ q = _ ↔ _
    rw [Function.update_of_ne e]

theorem Pr.threadGet (f : Tcb → α) (p : ObjRef) : Pr (threadGet f p : SMonad Z α) := fun s x hx => by
  obtain ⟨tc, hk, hx2⟩ := cewx2_threadGet_mem hx
  rw [hx2]; exact cewx3_F.refl _

theorem Pr.dmo (mop : MachineMonad α) : Pr (doMachineOp mop : SMonad Z α) := fun s x hx => by
  obtain ⟨ms', hm, hx2⟩ := cewx2_dmo_mem hx
  rw [hx2]; exact ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, rfl⟩


/-! ## The `pres` tactic and the scheduling-context family -/

syntax "pres_leaf" : tactic
macro_rules | `(tactic| pres_leaf) => `(tactic| exact Pr.getSc _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact Pr.updSc _ _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact Pr.gets' _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact Pr.getsThe' _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact Pr.assert' _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact Pr.fail')
macro_rules | `(tactic| pres_leaf) => `(tactic| exact Pr.assertOpt' _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact Pr.threadGet _ _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact Pr.dmo _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact Pr.modify' _ (fun s => ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, rfl⟩))
macro_rules | `(tactic| pres_leaf) => `(tactic| (refine Pr.maybeM' (fun _ => ?_) _))
/-- Prove `Pr m` for a function built from the leaves (unfold the definitions first). -/
macro "pres" : tactic => `(tactic| repeat' (first | pres_leaf | refine Pr.bind' ?_ ?_ | refine Pr.ite' _ ?_ ?_ | refine Pr.when' _ ?_ | exact Pr.pure' _ | intro _))

section
variable {Z : Type} [StateExt Z]
attribute [local irreducible] getSchedContext updateSchedContext

theorem cewx3_isRR (p : ObjRef) : Pr (isRoundRobin p : SMonad Z Bool) := by unfold isRoundRobin; pres
theorem cewx3_popHead (p : ObjRef) : Pr (refillPopHead p : SMonad Z Refill) := by unfold refillPopHead; pres
theorem cewx3_updHd (p : ObjRef) (f : Refill → Refill) : Pr (updateRefillHd p f : SMonad Z Unit) := by unfold updateRefillHd; pres
theorem cewx3_updTl (p : ObjRef) (f : Refill → Refill) : Pr (updateRefillTl p f : SMonad Z Unit) := by unfold updateRefillTl; pres
theorem cewx3_addTail (p : ObjRef) (r : Refill) : Pr (refillAddTail p r : SMonad Z Unit) := by unfold refillAddTail; pres
attribute [local irreducible] isRoundRobin refillPopHead updateRefillHd updateRefillTl refillAddTail
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_isRR _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_popHead _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_updHd _ _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_updTl _ _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_addTail _ _)

theorem cewx3_merge (p : ObjRef) : Pr (mergeNonoverlappingHeadRefill p : SMonad Z Unit) := by
  unfold mergeNonoverlappingHeadRefill; pres
attribute [local irreducible] mergeNonoverlappingHeadRefill
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_merge _)
theorem cewx3_hiLoop (p : ObjRef) : Pr (headInsufficientLoop p : SMonad Z Unit) := by
  unfold headInsufficientLoop; exact Pr.while' (fun _ => cewx3_merge p) ()
attribute [local irreducible] headInsufficientLoop
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_hiLoop _)
theorem cewx3_mergeOv (p : ObjRef) : Pr (mergeOverlappingRefills p : SMonad Z Unit) := by unfold mergeOverlappingRefills; pres
attribute [local irreducible] mergeOverlappingRefills
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_mergeOv _)
theorem cewx3_ovLoop (p : ObjRef) : Pr (refillHeadOverlappingLoop p : SMonad Z Unit) := by
  unfold refillHeadOverlappingLoop; exact Pr.while' (fun _ => cewx3_mergeOv p) ()
attribute [local irreducible] refillHeadOverlappingLoop
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_ovLoop _)
theorem cewx3_unblock (p : ObjRef) : Pr (refillUnblockCheck p : SMonad Z Unit) := by unfold refillUnblockCheck; pres
attribute [local irreducible] refillUnblockCheck
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_unblock _)
theorem cewx3_ifCond (o : Option ObjRef) (a b : Option Bool) : Pr (ifCondRefillUnblockCheck o a b : SMonad Z Unit) := by
  unfold ifCondRefillUnblockCheck; pres
attribute [local irreducible] ifCondRefillUnblockCheck
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_ifCond _ _ _)

theorem cewx3_refills (p : ObjRef) : Pr (getRefills p : SMonad Z (List Refill)) := by unfold getRefills; pres
theorem cewx3_size (p : ObjRef) : Pr (refillSize p : SMonad Z Nat) := by unfold refillSize; pres
theorem cewx3_single (p : ObjRef) : Pr (refillSingle p : SMonad Z Bool) := by unfold refillSingle; pres
theorem cewx3_full (p : ObjRef) : Pr (refillFull p : SMonad Z Bool) := by unfold refillFull; pres
attribute [local irreducible] getRefills refillSize refillSingle refillFull
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_refills _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_size _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_single _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_full _)
theorem cewx3_used (p : ObjRef) (r : Refill) : Pr (scheduleUsed p r : SMonad Z Unit) := by unfold scheduleUsed; pres
attribute [local irreducible] scheduleUsed
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_used _ _)
theorem cewx3_chargeEntire (p : ObjRef) (u : Ticks) : Pr (chargeEntireHeadRefill p u : SMonad Z Ticks) := by
  unfold chargeEntireHeadRefill; pres
attribute [local irreducible] chargeEntireHeadRefill
theorem cewx3_overrun (p : ObjRef) (u : Ticks) : Pr (handleOverrun p u : SMonad Z Ticks) := by
  unfold handleOverrun; exact Pr.while' (fun u => cewx3_chargeEntire p u) u
attribute [local irreducible] handleOverrun
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_overrun _ _)
theorem cewx3_budgetCheck (u : Ticks) : Pr (refillBudgetCheck u : SMonad Z Unit) := by unfold refillBudgetCheck; pres
theorem cewx3_budgetRR (u : Ticks) : Pr (refillBudgetCheckRoundRobin u : SMonad Z Unit) := by
  unfold refillBudgetCheckRoundRobin; pres
attribute [local irreducible] refillBudgetCheck refillBudgetCheckRoundRobin
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_budgetCheck _)
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_budgetRR _)
theorem cewx3_commit : Pr (commitTime : SMonad Z Unit) := by unfold commitTime; pres
attribute [local irreducible] commitTime
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_commit)
theorem cewx3_setNext : Pr (setNextInterrupt : SMonad Z Unit) := by unfold setNextInterrupt; pres
attribute [local irreducible] setNextInterrupt
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_setNext)
theorem cewx3_switch : Pr (switchSchedContext : SMonad Z Unit) := by unfold switchSchedContext; pres
attribute [local irreducible] switchSchedContext
macro_rules | `(tactic| pres_leaf) => `(tactic| exact cewx3_switch)
theorem cewx3_scAndTimer : Pr (scAndTimer : SMonad Z Unit) := by unfold scAndTimer; pres

end
end

end

end Fl4Proofs.P4
