/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8, queue item 3): **the idle thread's TCB keeps `idleThreadState` across the
tail of `schedule`** (`awaken`, `checkDomainTime`, `fl4SelectThread`, `fl4ScAndTimer`), for `exit_spec`'s `hidle`.

`TcbCellsEq σ σ'`: the idle thread and every TCB object are kept (the queues, the action and the current thread are not
constrained). `KPresInst m`: every result state of `m` is `TcbCellsEq`-related to its start. The leaves already proved for
`ActKeepA` (`APresInst`: reads, SC writes, `reprogramTimer` / `curSc` writes, `doMachineOp`, `doExtendedOp`) carry over by a
generic instance (`ActKeepA` keeps every TCB cell and the idle thread); the new leaves write only queues, the scheduler
action, the current thread and the domain (`modify`), so they keep every TCB cell by `rfl`.

* `schedTail_cells`: the four tail steps are `TcbCellsEq`.
* `fl4Schedule_idleSt`: from `IdleSt` at every post-fire state, `IdleSt` after `fl4Schedule`. The fire part
  (`sendSignal` never wakes the idle thread) is queue item 1's induction.

No premise; new module.
-/
import Fl4ProofsA64.P3.Stage3SchedExitFieldsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Classical

noncomputable section

/-- The idle thread and every TCB object are kept. -/
def TcbCellsEq (σ σ' : State Unit) : Prop :=
  σ'.idleThread = σ.idleThread ∧ ∀ p x, σ.kheap p = some (.tcb x) ↔ σ'.kheap p = some (.tcb x)

instance : PreO TcbCellsEq where
  refl _ := ⟨rfl, fun _ _ => Iff.rfl⟩
  trans h1 h2 := ⟨h2.1.trans h1.1, fun p x => (h1.2 p x).trans (h2.2 p x)⟩

theorem TcbCellsEq.ofAct {σ σ' : State Unit} (h : ActKeepA σ σ') : TcbCellsEq σ σ' :=
  ⟨h.2.2.2.2.2.1, fun p x => (h.2.2.2.1 p x).symm⟩

/-- The idle thread's TCB, if any, is in `idleThreadState`. -/
def IdleSt (σ : State Unit) : Prop :=
  ∀ x, σ.kheap σ.idleThread = some (.tcb x) → x.tcbState = .idleThreadState

theorem IdleSt.ofCells {σ σ' : State Unit} (h : IdleSt σ) (c : TcbCellsEq σ σ') : IdleSt σ' := fun x hx => by
  rw [c.1] at hx
  exact h x ((c.2 _ x).2 hx)

class KPresInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : PresR TcbCellsEq m

instance (priority := 10) {α : Type} {m : SMonad Unit α} [h : APresInst m] : KPresInst m :=
  ⟨fun s x hx => TcbCellsEq.ofAct (h.pres s x hx)⟩

instance (priority := 900) {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : KPresInst m]
    [hf : ∀ a, KPresInst (f a)] : KPresInst (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩
instance (priority := 900) {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : KPresInst m] :
    KPresInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩
instance (priority := 900) {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : KPresInst a]
    [hb : KPresInst b] : KPresInst (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩
instance (priority := 900) {α : Type} {C : α → State Unit → Prop} {B : α → SMonad Unit α}
    [hB : ∀ a, KPresInst (B a)] (r : α) : KPresInst (NonDet.whileLoop C B r) :=
  ⟨PresR.whileLoop (fun a => (hB a).pres) r⟩

macro "kpres" : tactic => `(tactic|
  repeat' (first
    | exact KPresInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.ite' ?_ ?_
    | (refine PresR.modify _ (fun _ => ⟨rfl, fun _ _ => Iff.rfl⟩))
    | dsimp only
    | split))

instance (f : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : KPresInst (tcbSchedAction (Z := Unit) f t) :=
  ⟨by unfold tcbSchedAction setTcbQueue; kpres⟩
instance (a : SchedulerAction) : KPresInst (setSchedulerAction (Z := Unit) a) :=
  ⟨by unfold setSchedulerAction; kpres⟩
instance : KPresInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; kpres⟩
instance (t : ObjRef) : KPresInst (tcbReleaseRemove (Z := Unit) t) := ⟨by unfold tcbReleaseRemove; kpres⟩
instance (t : ObjRef) : KPresInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; kpres⟩
instance : KPresInst (tcbReleaseDequeue (Z := Unit)) := ⟨by unfold tcbReleaseDequeue; kpres⟩
instance : KPresInst (awaken (Z := Unit)) := ⟨by unfold awaken; kpres⟩
instance : KPresInst (checkDomainTime (Z := Unit)) := ⟨by unfold checkDomainTime; kpres⟩
instance (limit : Nat) : KPresInst (fl4NextDomain (Z := Unit) limit) := ⟨by unfold fl4NextDomain; kpres⟩
instance (t : ObjRef) : KPresInst (fl4SwitchToThread (Z := Unit) t) := ⟨by unfold fl4SwitchToThread; kpres⟩
instance : KPresInst (fl4ChooseThread (Z := Unit)) := ⟨by unfold fl4ChooseThread; kpres⟩
instance (limit : Nat) : KPresInst (fl4ChooseNewThread (Z := Unit) limit) :=
  ⟨by unfold fl4ChooseNewThread; kpres⟩
instance (limit : Nat) (c cur idle : ObjRef) (d : Domain) (w : Bool) :
    KPresInst (fl4SelectCandidate (Z := Unit) limit c cur idle d w) := ⟨by unfold fl4SelectCandidate; kpres⟩
instance (limit : Nat) : KPresInst (fl4SelectAction (Z := Unit) limit) := ⟨by unfold fl4SelectAction; kpres⟩
instance (limit : Nat) : KPresInst (fl4SelectThread (Z := Unit) limit) := ⟨by unfold fl4SelectThread; kpres⟩

/-- **The tail of `schedule` keeps the idle thread and every TCB object.** -/
theorem schedTail_cells (limit : Nat) (timer : State Unit → Fl4TimerView) :
    PresR TcbCellsEq (do awaken (Z := Unit)
                         checkDomainTime
                         fl4SelectThread limit
                         fl4ScAndTimer timer) := by
  kpres

/-- **`IdleSt` across `fl4Schedule`**, from `IdleSt` at every post-fire state. -/
theorem fl4Schedule_idleSt (limit : Nat) (timer : State Unit → Fl4TimerView) {σ0 τ1 : State Unit}
    (hf : ∀ σ1, fl4TimerFires σ0 σ1 → IdleSt σ1) (h : ((), τ1) ∈ (fl4Schedule (Z := Unit) limit timer σ0).1) :
    IdleSt τ1 := by
  unfold fl4Schedule at h
  obtain ⟨⟨u, σ1⟩, h1, h2⟩ := mem_bindA.1 h
  exact (hf σ1 (mem_fl4Awaken.1 h1)).ofCells (schedTail_cells limit timer σ1 _ h2)

end

end Fl4ProofsA64.P3.Sched
