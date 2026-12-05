/-
P3 (aarch64, A64-P3 Lift 1b, Plan B merge): **the body-end facts (`BodyOKA`) of the Lift 1 arms**, building blocks.

* `BodyKeepA.ofMach`, `BodyKeepA.ofSlotL`: a machine-state step / a cap-slot step that keeps `lastMachineTime`
  (`getCurrentTime` is the only spec operation that writes it; every other machine operation goes through
  `machineOpLift`, which writes `machineStateRest` only).
* `JSyscallA.curRunA`: the caller's TCB, as the syscall-entry record has it, is running or restarting.
* `JSyscallA.bodyOKA`: `BodyOKA σ m` at the syscall entry itself (an arm that changes nothing: a decoder `Err`).
* `RqActA σ σ'`: `σ'` is `σ` with other ready queues and, optionally, `choose_new_thread` (the `set_domain` steps).
  `BodyOKA.ofRqAct`: the body-end facts after `Restart` and such a step.

Named premises: none.
-/
import Fl4ProofsA64.P3.Stage3BodyOKA
import Fl4ProofsA64.P3.Stage3SyscallA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3DispBaseA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec

noncomputable section

theorem Sched.BodyKeepA.ofMach (σ : State Unit) (ms : MachineState)
    (hl : ms.lastMachineTime = σ.machineState.lastMachineTime) :
    Sched.BodyKeepA σ { σ with machineState := ms } :=
  ⟨rfl, rfl, hl, rfl, rfl, rfl, rfl, fun _ _ _ h => h, fun _ x h => ⟨x, h, rfl⟩⟩

theorem Sched.BodyKeepA.ofSlotL {σ σ' : State Unit} (H : SpecSlotA σ σ')
    (hl : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime) : Sched.BodyKeepA σ σ' := by
  have K := Sched.BodyKeepA.ofSlot (σ := σ) (σ' := { σ' with machineState := σ.machineState }) (H := by
    refine ⟨⟨H.cur, H.idle, H.csc, H.act, H.time, H.irqS, H.irqN, H.rq, H.rls, H.cons, H.repr, H.dom, H.domT,
      H.asid, H.vcur, ⟨H.domk.index, H.domk.start, H.domk.table, H.domk.gvs⟩⟩, H.kh⟩) rfl
  exact ⟨K.act, K.time, hl, K.cur, K.csc, K.cons, K.rel, K.sc, K.tcb⟩

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}

/-- **The caller's TCB at a syscall entry is running or restarting.** -/
theorem JSyscallA.curRunA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hx : σ.kheap σ.curThread = some (.tcb x)) : x.tcbState = .running ∨ x.tcbState = .restart := by
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hk : σ.kheap (specPtr (L.curW s)) = some (.tcb x) := ct ▸ hx
  have code : (L.mem s (stA (L.curW s))).val = tsCodeA x.tcbState := (J.ep.at_tcb htZ hk).st
  have hr := (runnable_iffA code).1 J.running
  have nvm := J.toJStage3EntryA.curNotVmA
  have h8 : (sched.TS_RUNNING_VM : U64).val = 8 := by unfold sched.TS_RUNNING_VM; rfl
  cases e : x.tcbState with
  | running => exact Or.inl rfl
  | restart => exact Or.inr rfl
  | ext q =>
    cases q
    rw [e] at code
    exact absurd (UScalar.eq_of_val_eq (code.trans h8.symm)) nvm
  | _ => rw [e] at hr; cases hr

/-- **The body-end facts at the syscall entry** (an arm that changes no spec state). -/
theorem JSyscallA.bodyOKA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    Sched.BodyOKA σ m :=
  Sched.BodyOKA.ofEntry J (Or.inl rfl) rfl rfl rfl rfl rfl rfl (fun y' k h => ⟨y', h, rfl, rfl, rfl⟩)
    (fun _ _ hx => J.curRunA hx)

end

/-- `σ'` is `σ` with other ready queues and, optionally, the scheduler action `choose_new_thread`. -/
def RqActA (σ σ' : State Unit) : Prop :=
  ∃ f, σ' = { σ with readyQueues := f } ∨ σ' = { σ with readyQueues := f, schedulerAction := .chooseNewThread }

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}

/-- **The body-end facts after `Restart` and a ready-queue step** (module docstring). -/
theorem Sched.BodyOKA.ofRqAct (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (h : RqActA (stUpdA σ σ.curThread x .restart) σ') :
    Sched.BodyOKA σ' m := by
  obtain ⟨f, h | h⟩ := h
  · subst h
    exact Sched.BodyOKA.ofKeep J hk ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ h => h, fun _ x h => ⟨x, h, rfl⟩⟩
  · subst h
    refine Sched.BodyOKA.ofEntry J (Or.inr rfl) rfl rfl rfl rfl rfl rfl (fun y' k hy => ?_) (fun e => by cases e)
    have ne : σ.curSc ≠ σ.curThread := fun e => by
      have h1 := J.curInv.sc
      obtain ⟨y, j, hy'⟩ := h1
      rw [e, hk] at hy'; cases hy'
    simp only [stUpdA, setObjA, Function.update_of_ne ne] at hy
    exact ⟨y', hy, rfl, rfl, rfl⟩

/-- **The `CUR_THREAD` word at a body's end** from the spec's current thread. -/
theorem A64RelS3.curW_eq {S A : Type} {st : machine.Store S} [L : LawfulStore st] {AR : A → HwRootA → Prop}
    {ar : machine.Arch A} {nA : U64} {n : Nat} {Cs : Set U64} {s s' : S} {a a' : A} {σ σ' : State Unit}
    {m : McState} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    (R : A64RelS3 st AR ar nA n Cs s' a' σ' m)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (h : σ'.curThread = σ.curThread) : L.curW s' = L.curW s := by
  obtain ⟨Z', H', OS', U', Ac', Pp', Tb', Lv', ia', ie', N', E', Rp', Bf', stack', κ', -, J', -⟩ := R
  exact Sched.curW_keptA J J' h

/-- The caller's TCB after a one-word reply: its context replaced and its state `Running`. -/
def replyTcbA (x : Tcb) (uc : UserContext) : Tcb :=
  { x with tcbArch := { x.tcbArch with tcbContext := uc }, tcbState := .running }

/-- The caller's state after a one-word reply: its TCB is `replyTcbA`. -/
def ReplyShapeA (σ0 σ' : State Unit) (x : Tcb) : Prop :=
  ∃ uc, σ' = setObjA σ0 σ0.curThread (.tcb (replyTcbA x uc))

/-- **The body-end facts after a one-word reply** of the caller (running or restarting at the entry). -/
theorem Sched.BodyOKA.ofReply (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {uc : UserContext}
    (h : σ' = setObjA σ σ.curThread (.tcb (replyTcbA x uc))) : Sched.BodyOKA σ' m := by
  subst h
  refine Sched.BodyOKA.ofEntry J (Or.inl rfl) rfl rfl rfl rfl rfl rfl (fun y' k hy => ?_) (fun _ x' hx' => ?_)
  · have ne : σ.curSc ≠ σ.curThread := fun e => by
      obtain ⟨y, j, hy'⟩ := J.curInv.sc
      rw [e, hk] at hy'; cases hy'
    simp only [setObjA, Function.update_of_ne ne] at hy
    exact ⟨y', hy, rfl, rfl, rfl⟩
  · simp only [setObjA, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq, replyTcbA] at hx'
    subst hx'
    exact Or.inl rfl

end

end

end Fl4ProofsA64.P3
