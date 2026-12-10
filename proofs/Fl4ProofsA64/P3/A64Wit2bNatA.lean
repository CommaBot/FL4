/-
P3 (aarch64, A64-P3 non-vacuity witness 2b): **"no thread runs a guest" is kept by `schedule` and `activate_thread`**.

The tops no longer take the [S4] premise `hNat` (after `schedule` and `activate_thread` the current thread is not
`runningVM`); this module is the infrastructure that derived it from `NoVmA` at the body's end, kept as witness facts:

* `NoVmA σ`: no TCB of `σ` is `runningVM`;
* `sendSignal_vm` / `noVm_timerFires`: a signal and the fires loop keep `NoVmA`; the rest of `schedule` keeps every TCB
  object (`schedTail_cells`);
* `noVm_activate`: so does `activate_thread`.

New module.
-/
import Fl4ProofsA64.P3.Stage3SysTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Classical

noncomputable section

/-- No thread is running a guest. -/
def NoVmA (σ : State Unit) : Prop := ∀ p x, σ.kheap p = some (.tcb x) → x.tcbState ≠ .ext .runningVM

/-- Every `runningVM` thread of `σ'` was one of `σ`. -/
def VmKA (σ σ' : State Unit) : Prop :=
  ∀ p y, σ'.kheap p = some (.tcb y) → y.tcbState = .ext .runningVM →
    ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbState = .ext .runningVM

instance : PreO VmKA where
  refl _ := fun _ y h v => ⟨y, h, v⟩
  trans h1 h2 := fun p z h v => by
    obtain ⟨y, hy, vy⟩ := h2 p z h v
    exact h1 p y hy vy

theorem NoVmA.of_vm {σ σ' : State Unit} (h : NoVmA σ) (k : VmKA σ σ') : NoVmA σ' := fun p y hy v => by
  obtain ⟨x, hx, vx⟩ := k p y hy v
  exact h p x hx vx

class VPresInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : PresR VmKA m

instance (priority := 20) {α : Type} {m : SMonad Unit α} [h : TPresInst m] : VPresInst m :=
  ⟨fun s x hx p y hy v => by
    obtain ⟨-, -, -, -, -, kb, -⟩ := h.pres s x hx
    obtain ⟨z, hz, -, e⟩ := kb p y hy
    exact ⟨z, hz, e ▸ v⟩⟩

instance (priority := 10) {α : Type} {m : SMonad Unit α} [h : KPresInst m] : VPresInst m :=
  ⟨fun s x hx p y hy v => ⟨y, ((h.pres s x hx).2 p y).2 hy, v⟩⟩

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : VPresInst m]
    [hf : ∀ a, VPresInst (f a)] : VPresInst (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩
instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : VPresInst m] :
    VPresInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩

macro "vmpres" : tactic => `(tactic|
  repeat' (first
    | exact VPresInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.ite' ?_ ?_
    | (refine PresR.modify _ (fun _ p y hy v => ⟨y, hy, v⟩))
    | dsimp only
    | split))

/-- A TCB update that sets no `runningVM` state. -/
theorem threadSet_vm (f : Tcb → Tcb)
    (hf : ∀ x, (f x).tcbState = .ext .runningVM → x.tcbState = .ext .runningVM) (t : ObjRef) :
    PresR VmKA (threadSet (Z := Unit) f t) := by
  intro σ r hr p y hy v
  obtain ⟨x0, h0, e⟩ := threadSet_spec hr
  rw [e] at hy
  change Function.update σ.kheap t (some (.tcb (f x0))) p = some (.tcb y) at hy
  by_cases c : p = t
  · subst c
    rw [Function.update_self] at hy
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
    exact ⟨x0, h0, hf _ v⟩
  · rw [Function.update_of_ne c] at hy
    exact ⟨y, hy, v⟩

theorem setThreadState_vm (t : ObjRef) (ts : ThreadState) (h : ts ≠ .ext .runningVM) :
    PresR VmKA (setThreadState (Z := Unit) t ts) := by
  unfold setThreadState setThreadStateAct setSchedulerAction
  refine PresR.bind (threadSet_vm (fun x => { x with tcbState := ts }) (fun _ v => (h v).elim) t) (fun _ => ?_)
  refine PresR.bind VPresInst.pres (fun _ => ?_)
  refine PresR.bind VPresInst.pres (fun _ => ?_)
  refine PresR.bind VPresInst.pres (fun _ => ?_)
  exact PresR.when (PresR.modify _ fun _ p y hy v => ⟨y, hy, v⟩)

instance (t : ObjRef) : VPresInst (setThreadState (Z := Unit) t .running) :=
  ⟨setThreadState_vm t _ (by intro h; cases h)⟩
instance (t : ObjRef) : VPresInst (setThreadState (Z := Unit) t .inactive) :=
  ⟨setThreadState_vm t _ (by intro h; cases h)⟩
instance (t : ObjRef) : VPresInst (setThreadState (Z := Unit) t .restart) :=
  ⟨setThreadState_vm t _ (by intro h; cases h)⟩

theorem setTcbSc_vm (t : ObjRef) (v : Option ObjRef) :
    PresR VmKA (setTcbObjRef (Z := Unit) tcbSchedContextUpdate t v) := by
  unfold setTcbObjRef
  exact threadSet_vm (tcbSchedContextUpdate fun _ => v) (fun _ h => h) t

instance (t : ObjRef) (v : Option ObjRef) : VPresInst (setTcbObjRef (Z := Unit) tcbSchedContextUpdate t v) :=
  ⟨setTcbSc_vm t v⟩

instance (t : ObjRef) : VPresInst (testReschedule (Z := Unit) t) :=
  ⟨by unfold testReschedule; vmpres⟩

instance (sc t : ObjRef) : VPresInst (schedContextDonate (Z := Unit) sc t) :=
  ⟨by unfold schedContextDonate; vmpres⟩

instance (t r : ObjRef) : VPresInst (replyUnlinkTcb (Z := Unit) t r) :=
  ⟨by unfold replyUnlinkTcb setReplyObjRef updateSkObjRef; vmpres⟩

instance (t r : ObjRef) : VPresInst (replyRemoveTcb (Z := Unit) t r) :=
  ⟨by unfold replyRemoveTcb setReplyObjRef getReplyObjRef updateSkObjRef getSkObjRef; vmpres⟩

instance (t : ObjRef) : VPresInst (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) t) :=
  ⟨threadSet_vm (fun tcb => { tcb with tcbFault := none }) (fun _ h => h) t⟩

instance (t : ObjRef) : VPresInst (cancelIpc (Z := Unit) t) :=
  ⟨by unfold cancelIpc blockedCancelIpc cancelSignal getBlockingObject tcbEpDequeue tcbNtfnDequeue; vmpres⟩

instance (sc : ObjRef) : VPresInst (schedContextResume (Z := Unit) sc) :=
  ⟨by unfold schedContextResume postpone tcbReleaseEnqueue setReleaseQueue; vmpres⟩

instance (t n : ObjRef) : VPresInst (maybeDonateSc (Z := Unit) t n) := ⟨by
  unfold maybeDonateSc getNtfnObjRef getSkObjRef
  refine PresR.bind VPresInst.pres (fun _ => ?_)
  refine PresR.when (PresR.bind VPresInst.pres (fun o => ?_))
  cases o with
  | none => exact PresR.pure _
  | some sc => vmpres⟩

theorem sendSignal_vm (n : ObjRef) (b : Badge) : PresR VmKA (sendSignal (Z := Unit) n b) := by
  unfold sendSignal updateWaitingNtfn
  vmpres

theorem noVm_timerFires {σ σ' : State Unit} (h : fl4TimerFires σ σ') (nv : NoVmA σ) : NoVmA σ' := by
  induction h with
  | refl => exact nv
  | tail _ step ih =>
    obtain ⟨σ1, c, rfl⟩ := step
    change NoVmA σ1
    rcases c with rfl | ⟨_, _, n, b, _, _, e⟩
    · exact ih
    · refine ih.of_vm (sendSignal_vm n b _ ((), σ1) ?_)
      rw [e]; exact Set.mem_singleton _

/-- `fl4Schedule` creates no `runningVM` thread. -/
theorem noVm_schedule (limit : Nat) (timer : State Unit → Fl4TimerView) {σ τ : State Unit} (nv : NoVmA σ)
    (h : ((), τ) ∈ (fl4Schedule (Z := Unit) limit timer σ).1) : NoVmA τ := by
  unfold fl4Schedule at h
  obtain ⟨⟨u, σ1⟩, h1, h2⟩ := mem_bindA.1 h
  have K := schedTail_cells limit timer σ1 _ h2
  have n1 := noVm_timerFires (mem_fl4Awaken.1 h1) nv
  exact fun p x hx => n1 p x ((K.2 p x).2 hx)

/-- `activate_thread` creates no `runningVM` thread. -/
theorem noVm_activate {σ τ : State Unit} (nv : NoVmA σ)
    (h : ((), τ) ∈ (fl4ActivateThread (Z := Unit) σ).1) : NoVmA τ := by
  have P : PresR VmKA (fl4ActivateThread (Z := Unit)) := by
    unfold fl4ActivateThread fl4ActivateState getTcbObjRef
    vmpres
  exact nv.of_vm (P σ ((), τ) h)


end

end Fl4ProofsA64.P3.Sched
