/-
P4 (DESIGN.md §9), S1, AArch64: **`IsFC` instances: the scheduler's leaf and library functions are charge frames.**
`IsFC m` is `FCOp m` as a type class, with instances for the monad combinators and leaves, so each scheduler function is
certified by `unfold f; infer_instance` (plus `split` for a `match`). This module: loops, lists, reads, the queue and
scheduler-action operations. The refill library and the schedule itself are in `P4/AcSched`.
No premises.
-/
import Fl4Proofs.P4.AcFCOps

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type}  {aag : PASX L}
variable {ioAbs : Fl4Spec.IoPort → L}

/-- `FCOp` as a type class. -/
class IsFC {α : Type} (m : SMonad Z α) : Prop where
  fc : FCOp m

section
variable {α β : Type}

instance instPure (a : α) : IsFC (Pure.pure a : SMonad Z α) := ⟨FCOp.pure a⟩
instance instGets (f : State Z → α) : IsFC (NonDet.gets f : SMonad Z α) := ⟨FCOp.gets f⟩
instance instGetsThe (f : State Z → Option α) : IsFC (NonDet.getsThe f : SMonad Z α) := ⟨FCOp.getsThe f⟩
instance instFail : IsFC (NonDet.fail : SMonad Z α) := ⟨FCOp.fail⟩
instance instAssert (P : Prop) : IsFC (NonDet.assert P : SMonad Z Unit) := ⟨FCOp.assert P⟩
instance instAssertOpt (o : Option α) : IsFC (NonDet.assertOpt o : SMonad Z α) := ⟨FCOp.assertOpt o⟩
instance instGet : IsFC (NonDet.get : SMonad Z (State Z)) := ⟨FCOp.get⟩
instance instBind (m : SMonad Z α) (f : α → SMonad Z β) [h1 : IsFC m] [h2 : ∀ a, IsFC (f a)] :
    IsFC (m >>= f) := ⟨FCOp.bind h1.fc fun a => (h2 a).fc⟩
instance instIte (c : Prop) (d : Decidable c) (m1 m2 : SMonad Z α) [h1 : IsFC m1] [h2 : IsFC m2] :
    IsFC (@ite _ c d m1 m2) := ⟨by letI := d; exact FCOp.ite c h1.fc h2.fc⟩
instance instWhen (c : Prop) (d : Decidable c) (m : SMonad Z Unit) [h : IsFC m] : IsFC (@NonDet.when _ c d m) :=
  ⟨by letI := d; exact FCOp.when c h.fc⟩
instance instUnless (c : Prop) (d : Decidable c) (m : SMonad Z Unit) [h : IsFC m] : IsFC (@NonDet.unless _ c d m) :=
  ⟨by letI := d; exact FCOp.unless c h.fc⟩
instance instDoMachineOp (mop : NonDet MachineState α) [h : Fact (KeepOp mop)] : IsFC (doMachineOp mop : SMonad Z α) :=
  ⟨FCOp.doMachineOp mop h.out⟩

/-- A scheduler-field update. -/
theorem IsFC.modifyFields (f : State Z → State Z) (hk : ∀ s, (f s).kheap = s.kheap) (hc : ∀ s, (f s).cdt = s.cdt)
    (ho : ∀ s, (f s).isOriginalCap = s.isOriginalCap) (hn : ∀ s, (f s).interruptIrqNode = s.interruptIrqNode)
    (hs : ∀ s, (f s).interruptStates = s.interruptStates) (hm : ∀ s, MachineKeep s.machineState (f s).machineState)
    (ha : ∀ s, (f s).archState = s.archState) : IsFC (NonDet.modify f : SMonad Z Unit) :=
  ⟨FCOp.modifyFields f hk hc ho hn hs hm ha⟩

/-- `whileLoop` with a charge-frame body. -/
theorem FCOp.whileLoop {C : α → State Z → Prop} {B : α → SMonad Z α} (h : ∀ r, FCOp (B r)) (r : α) :
    FCOp (NonDet.whileLoop C B r) := by
  intro s x hx
  have key : ∀ r s x, NonDet.WhileResults C B r s x → FrameC s x.2 := by
    intro r s x hw
    induction hw with
    | done _ => exact FrameC.refl _
    | step _ hb _ ih => exact (h _ _ _ hb).trans ih
  exact key r s x hx

instance instWhileLoop (C : α → State Z → Prop) (B : α → SMonad Z α) (r : α) [h : ∀ r, IsFC (B r)] :
    IsFC (NonDet.whileLoop C B r) := ⟨FCOp.whileLoop (fun r => (h r).fc) r⟩

/-- `mapM` with charge-frame bodies. -/
theorem FCOp.mapM {γ : Type} (f : γ → SMonad Z β) (h : ∀ c, FCOp (f c)) (l : List γ) :
    FCOp (NonDet.mapM f l) := by
  induction l with
  | nil => exact FCOp.pure _
  | cons a as ih =>
    unfold NonDet.mapM
    exact FCOp.bind (h a) fun b => FCOp.bind ih fun bs => FCOp.pure _

instance instMapM {γ : Type} (f : γ → SMonad Z β) (l : List γ) [h : ∀ c, IsFC (f c)] :
    IsFC (NonDet.mapM f l) := ⟨FCOp.mapM f (fun c => (h c).fc) l⟩

end

/-! ### Machine-operation facts -/

instance : Fact (KeepOp ackDeadlineIRQ) := ⟨KeepOp.ackDeadline⟩
instance (irq : Irq) : Fact (KeepOp (ackInterrupt irq)) := ⟨KeepOp.ack irq⟩

end

end Fl4Proofs.P4
