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
    ∀ q tc, s.kheap q = some (.tcb tc) → s'.kheap q = some (.tcb tc)

theorem cewx3_F.refl (s : State Z) : cewx3_F s s := ⟨rfl, rfl, rfl, fun _ _ h => h⟩

theorem cewx3_F.trans {s s' s'' : State Z} (h : cewx3_F s s') (h' : cewx3_F s' s'') : cewx3_F s s'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, fun q tc hq => h'.2.2.2 q tc (h.2.2.2 q tc hq)⟩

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
  refine ⟨rfl, rfl, rfl, fun q tc hq => ?_⟩
  by_cases e : q = p
  · subst e; rw [hk] at hq; cases hq
  · show Function.update s.kheap p _ q = _
    rw [Function.update_of_ne e]; exact hq

theorem Pr.threadGet (f : Tcb → α) (p : ObjRef) : Pr (threadGet f p : SMonad Z α) := fun s x hx => by
  obtain ⟨tc, hk, hx2⟩ := cewx2_threadGet_mem hx
  rw [hx2]; exact cewx3_F.refl _

theorem Pr.dmo (mop : MachineMonad α) : Pr (doMachineOp mop : SMonad Z α) := fun s x hx => by
  obtain ⟨ms', hm, hx2⟩ := cewx2_dmo_mem hx
  rw [hx2]; exact ⟨rfl, rfl, rfl, fun _ _ h => h⟩

end

end

end Fl4Proofs.P4
