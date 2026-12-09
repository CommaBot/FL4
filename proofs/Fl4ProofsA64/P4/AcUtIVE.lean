/-
P4 (DESIGN.md §9), S2b, AArch64: **an exception-monad `PasRefined` triple** and `preemptionPoint`.

`PIV m` / `PIVE m` say: from a `PasRefined` state every outcome of `m` (error outcomes included) keeps `Integrity`
and `PasRefined`. They are `AcHoare.IV` specialised to `Q := PasRefined`, extended to `NonDetE` (`bindE`, `whenE`,
`mapMEx`, `liftE`), which `resetUntypedCap`'s `PMonad` needs. `preemptionPoint` (exst, time and machine counters only)
satisfies it. No premises.
-/
import Fl4ProofsA64.P4.AcCsLookup
import Fl4ProofsA64.P4.AcUtMach

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem PasRefined.of_same {σ σ' : State Z} (hp : PasRefined aag σ) (hk : σ'.kheap = σ.kheap)
    (hc : σ'.cdt = σ.cdt) (hi : σ'.interruptIrqNode = σ.interruptIrqNode)
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) : PasRefined aag σ' :=
  PasRefined.of_sameHeap hp hk hi ha (fun s s' h => by
    rw [hc] at h
    exact ⟨hp.objs _ _ _ (.cdt s s' h), hp.objs _ _ _ (.cdtDel s s' h)⟩)

theorem PasRefined.of_frameU {σ σ' : State Z} (hp : PasRefined aag σ) (h : Frame σ σ') : PasRefined aag σ' :=
  PasRefined.of_same hp h.kheap h.cdt h.irqNode (by rw [h.arch])

/-- `m` keeps `Integrity` and `PasRefined` from every `PasRefined` state. -/
abbrev PIV (aag : PASA L) {α : Type} (m : SMonad Z α) : Prop :=
  IV aag (PasRefined aag) m (fun _ s => PasRefined aag s)

theorem PIV.bind {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (h1 : PIV aag m) (h2 : ∀ a, PIV aag (f a)) :
    PIV aag (m >>= f) :=
  IV.bind (Q' := fun _ s => PasRefined aag s) h1 h2

theorem PIV.pure {α : Type} (a : α) : PIV aag (Pure.pure a : SMonad Z α) := IV.pure a fun _ h => h

theorem PIV.gets {α : Type} (f : State Z → α) : PIV aag (NonDet.gets f : SMonad Z α) := IV.gets f fun _ h => h

theorem PIV.modify (f : State Z → State Z) (hF : ∀ s, PasRefined aag s → Frame s (f s)) :
    PIV aag (NonDet.modify f : SMonad Z Unit) :=
  IV.modify_frame f hF fun s hs => hs.of_frameU (hF s hs)

theorem PIV.ite {α : Type} (c : Prop) [Decidable c] {m1 m2 : SMonad Z α} (h1 : c → PIV aag m1)
    (h2 : ¬ c → PIV aag m2) : PIV aag (if c then m1 else m2) := IV.ite c h1 h2

theorem PIV.when (c : Prop) [Decidable c] {m : SMonad Z Unit} (h : c → PIV aag m) :
    PIV aag (NonDet.when c m) := IV.when c h fun _ hs _ => hs

theorem PIV.selectF {α : Type} (S : Set α × Prop) : PIV aag (NonDet.selectF S : SMonad Z α) :=
  IV.selectF S fun _ _ _ hs => hs

theorem PIV.getsThe {α : Type} (f : State Z → Option α) : PIV aag (NonDet.getsThe f : SMonad Z α) := by
  intro s hs x hx
  unfold NonDet.getsThe at hx
  cases hf : f s with
  | none => simp [hf, NonDet.assertOpt, NonDet.fail] at hx
  | some a =>
    simp [hf, NonDet.assertOpt, NonDet.pure] at hx
    subst hx
    exact ⟨Integrity.refl _ _, hs⟩

theorem PIV.doExtendedOp (eop : DetExtMonad Unit) : PIV aag (doExtendedOp eop : SMonad Z Unit) := by
  intro s hs x hx
  obtain ⟨I, P, -⟩ := doExtendedOp_step hs hx
  exact ⟨I, P⟩

theorem MachineKeep.transU {m1 m2 m3 : MachineState} (h1 : MachineKeep m1 m2) (h2 : MachineKeep m2 m3) :
    MachineKeep m1 m3 := ⟨h2.mem.trans h1.mem, h2.dev.trans h1.dev, h2.vcpu.trans h1.vcpu, h2.fpu.trans h1.fpu⟩

/-- A machine operation that keeps the integrity-visible machine state. -/
def MKp {α : Type} (m : NonDet MachineState α) : Prop :=
  ∀ ms y, y ∈ (m ms).1 → MachineKeep ms y.2

theorem MKp.bind {α β : Type} {m : NonDet MachineState α} {f : α → NonDet MachineState β} (h1 : MKp m)
    (h2 : ∀ a, MKp (f a)) : MKp (m >>= f) := by
  intro ms y hy
  obtain ⟨z, hz, hy'⟩ := nbind_mem hy
  exact MachineKeep.transU (h1 ms z hz) (h2 z.1 z.2 y hy')

theorem MKp.pure {α : Type} (a : α) : MKp (Pure.pure a : NonDet MachineState α) := by
  intro ms y hy
  have : y = (a, ms) := hy
  subst this
  exact MachineKeep.refl _

theorem MKp.gets {α : Type} (f : MachineState → α) : MKp (NonDet.gets f) := by
  intro ms y hy
  have : y = (f ms, ms) := hy
  subst this
  exact MachineKeep.refl _

theorem MKp.modify (f : MachineState → MachineState) (h : ∀ s, MachineKeep s (f s)) : MKp (NonDet.modify f) := by
  intro ms y hy
  have : y = ((), f ms) := hy
  subst this
  exact h ms

theorem MKp.ite {α : Type} (c : Prop) [Decidable c] {m1 m2 : NonDet MachineState α} (h1 : MKp m1) (h2 : MKp m2) :
    MKp (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1
  · rw [if_neg hc]; exact h2

theorem getActiveIRQ_keepU (b : Bool) : MKp (getActiveIRQ b) := by
  unfold getActiveIRQ
  refine MKp.bind (MKp.gets _) fun _ => MKp.bind (MKp.modify _ fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ =>
    MKp.bind (MKp.gets _) fun _ => MKp.ite _ (MKp.pure _) (MKp.pure _)

theorem getCurrentTime_keep : MKp getCurrentTime := by
  unfold getCurrentTime
  refine MKp.bind (MKp.modify _ fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ => MKp.bind (MKp.gets _) fun _ =>
    MKp.bind (MKp.gets _) fun _ => MKp.bind (MKp.pure _) fun _ => MKp.bind (MKp.pure _) fun _ =>
    MKp.bind (MKp.modify _ fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ => MKp.pure _

theorem PIV.doMachineOp {α : Type} {mop : NonDet MachineState α} (hk : MKp mop) :
    PIV aag (doMachineOp mop : SMonad Z α) :=
  IV.doMachineOp mop (fun ms a ms' h => hk ms (a, ms') h) fun _ s _ hs _ => hs.of_same rfl rfl rfl rfl

theorem updateTimeStamp_piv : PIV aag (updateTimeStamp : SMonad Z Unit) := by
  unfold updateTimeStamp
  refine PIV.bind (PIV.gets _) fun _ => PIV.bind (PIV.doMachineOp getCurrentTime_keep) fun _ =>
    PIV.bind (PIV.pure _) fun _ => PIV.bind (PIV.modify _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩)
      fun _ => PIV.bind (PIV.modify _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩) fun _ =>
    PIV.bind (PIV.gets _) fun _ => PIV.when _ fun _ => PIV.ite _
      (fun _ => PIV.modify _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩)
      (fun _ => PIV.modify _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩)

/-! ### The exception-monad triple -/

/-- `m` keeps `Integrity` and `PasRefined` from every `PasRefined` state, on every outcome. -/
def PIVE (aag : PASA L) {ε α : Type} (m : NonDetE (State Z) ε α) : Prop :=
  ∀ σ, PasRefined aag σ → ∀ y ∈ (m σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2

theorem PIVE.liftE {ε α : Type} {m : SMonad Z α} (h : PIV aag m) : PIVE aag (NonDetE.liftE m : NonDetE (State Z) ε α) := by
  intro s hs y hy
  obtain ⟨a, s', ha, rfl⟩ := liftE_mem hy
  exact h s hs (a, s') ha

theorem PIVE.returnOk {ε α : Type} (a : α) : PIVE aag (NonDetE.returnOk a : NonDetE (State Z) ε α) := by
  intro s hs y hy
  have := returnOkE_mem hy
  subst this
  exact ⟨Integrity.refl _ _, hs⟩

theorem PIVE.throwError {ε α : Type} (e : ε) : PIVE aag (NonDetE.throwError e : NonDetE (State Z) ε α) := by
  intro s hs y hy
  have := throwE_mem hy
  subst this
  exact ⟨Integrity.refl _ _, hs⟩

theorem PIVE.bind {ε α β : Type} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε β} (h1 : PIVE aag m)
    (h2 : ∀ a, PIVE aag (f a)) : PIVE aag (m >>= f) := by
  intro s hs y hy
  rcases bindE_mem hy with ⟨a, s', h1', h2'⟩ | ⟨e, s', h1', h2'⟩
  · obtain ⟨i1, p1⟩ := h1 s hs _ h1'
    obtain ⟨i2, p2⟩ := h2 a s' p1 y h2'
    exact ⟨Integrity.trans i1 i2, p2⟩
  · subst h2'
    exact h1 s hs _ h1'

theorem PIVE.ite {ε α : Type} (c : Prop) [Decidable c] {m1 m2 : NonDetE (State Z) ε α} (h1 : c → PIVE aag m1)
    (h2 : ¬ c → PIVE aag m2) : PIVE aag (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

theorem PIVE.whenE {ε : Type} (c : Prop) [Decidable c] {m : NonDetE (State Z) ε Unit} (h : c → PIVE aag m) :
    PIVE aag (NonDetE.whenE c m) := by
  unfold NonDetE.whenE
  exact PIVE.ite c h fun _ => PIVE.returnOk _

theorem PIVE.mapMEx {ε α β : Type} {f : α → NonDetE (State Z) ε β} :
    ∀ l : List α, (∀ a ∈ l, PIVE aag (f a)) → PIVE aag (NonDetE.mapMEx f l)
  | [], _ => PIVE.returnOk _
  | a :: l, h => PIVE.bind (h a (List.mem_cons_self ..)) fun _ =>
      PIVE.mapMEx l fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem PIVE.orChoice {ε α : Type} {c : DetExtMonad Bool} {f g : NonDetE (State Z) ε α} (hf : PIVE aag f)
    (hg : PIVE aag g) : PIVE aag (Fl4SpecA64.orChoiceE c f g) := by
  unfold Fl4SpecA64.orChoiceE
  refine PIVE.bind (PIVE.liftE (PIV.gets id)) fun ex => PIVE.bind (PIVE.liftE (PIV.selectF _)) fun p => ?_
  obtain ⟨rv, _⟩ := p
  exact PIVE.ite rv (fun _ => hf) (fun _ => hg)

theorem preemptionPoint_pive : PIVE aag (preemptionPoint : PMonad Z Unit) := by
  unfold preemptionPoint
  refine PIVE.bind (PIVE.liftE (PIV.doExtendedOp _)) fun _ => PIVE.orChoice ?_ (PIVE.returnOk _)
  refine PIVE.bind (PIVE.liftE (PIV.doExtendedOp _)) fun _ => PIVE.bind (PIVE.liftE updateTimeStamp_piv) fun _ =>
    PIVE.bind (PIVE.liftE (PIV.doMachineOp (getActiveIRQ_keepU _))) fun _ =>
    PIVE.bind (PIVE.liftE (PIV.gets _)) fun _ => PIVE.bind (PIVE.liftE (PIV.gets _)) fun _ =>
    PIVE.bind (PIVE.liftE (PIV.gets _)) fun _ => PIVE.bind (PIVE.liftE (PIV.getsThe _)) fun _ =>
    PIVE.bind (PIVE.liftE (PIV.gets _)) fun _ => PIVE.whenE _ fun _ => PIVE.throwError _

end

end Fl4ProofsA64.P4
