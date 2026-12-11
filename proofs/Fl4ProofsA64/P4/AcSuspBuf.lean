/-
P4 (DESIGN.md §9), S2f-follow, AArch64: **`SuspBuf`, `TcbHooks.rr`**: `suspend` (and `fl4CancelRun`) keep the current thread
and every TCB's IPC buffer fields (`tcbIpcBuffer`, `tcbIpcframe`), hence the register read of `fl4InvokeTcb` keeps the current
thread and its `BufFactsA`. A class `IsTB` with the combinators and leaves `suspend` is built from (writes of non-TCB objects,
`threadSet` of a buffer-keeping update, scheduler-state `modify`s); read-only and `IsTK` steps are `IsTB` for free. New module.
-/
import Fl4ProofsA64.P4.AcArmRestMech
import Fl4ProofsA64.P4.AcArmRestSched
import Fl4ProofsA64.P4.AcArmRestS3b

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

/-- Every outcome of `m` keeps the current thread and the IPC buffer fields of every TCB. -/
class IsTB {α : Type} (m : SMonad Unit α) : Prop where
  tb : ∀ τ : State Unit, ∀ x ∈ (m τ).1, x.2.curThread = τ.curThread ∧
    ∀ q tc, τ.kheap q = some (.tcb tc) → ∃ tc', x.2.kheap q = some (.tcb tc') ∧
      tc'.tcbIpcBuffer = tc.tcbIpcBuffer ∧ tc'.tcbIpcframe = tc.tcbIpcframe

/-- A TCB update that keeps the buffer fields. -/
class BK (f : Tcb → Tcb) : Prop where
  bk : ∀ t, (f t).tcbIpcBuffer = t.tcbIpcBuffer ∧ (f t).tcbIpcframe = t.tcbIpcframe

/-- A kernel object that is no TCB. -/
class NT (ko : KernelObject) : Prop where
  nt : ∀ tc, ko ≠ .tcb tc

section
variable {α β : Type}

instance (priority := 100) tbOfTK (m : SMonad Unit α) [h : IsTK m] : IsTB m :=
  ⟨fun s x hx => by
    obtain ⟨c, k⟩ := h.tk s x hx
    exact ⟨c, fun q tc hq => ⟨tc, k q tc hq, rfl, rfl⟩⟩⟩

instance (priority := 100) tbOfRO (m : SMonad Unit α) [h : IsRO m] : IsTB m :=
  ⟨fun s x hx => by
    rw [h.ro s x hx]
    exact ⟨rfl, fun q tc hq => ⟨tc, hq, rfl, rfl⟩⟩⟩

instance tbBind (m : SMonad Unit α) (f : α → SMonad Unit β) [h1 : IsTB m] [h2 : ∀ a, IsTB (f a)] :
    IsTB (m >>= f) :=
  ⟨fun s x hx => by
    obtain ⟨y, hy, hx'⟩ := hx
    obtain ⟨c1, k1⟩ := h1.tb s y hy
    obtain ⟨c2, k2⟩ := (h2 y.1).tb y.2 x hx'
    refine ⟨c2.trans c1, fun q tc hq => ?_⟩
    obtain ⟨t1, e1, b1, f1⟩ := k1 q tc hq
    obtain ⟨t2, e2, b2, f2⟩ := k2 q t1 e1
    exact ⟨t2, e2, b2.trans b1, f2.trans f1⟩⟩

instance tbIte (c : Prop) (d : Decidable c) (m1 m2 : SMonad Unit α) [h1 : IsTB m1] [h2 : IsTB m2] :
    IsTB (@ite _ c d m1 m2) := ⟨by
  intro s x hx
  by_cases hc : c
  · rw [if_pos hc] at hx; exact h1.tb s x hx
  · rw [if_neg hc] at hx; exact h2.tb s x hx⟩

instance tbWhen (c : Prop) (d : Decidable c) (m : SMonad Unit Unit) [h : IsTB m] : IsTB (@NonDet.when _ c d m) := by
  unfold NonDet.when; infer_instance

instance tbMaybeM (f : α → SMonad Unit Unit) (o : Option α) [h : ∀ a, IsTB (f a)] : IsTB (NonDet.maybeM f o) := by
  unfold NonDet.maybeM; cases o <;> infer_instance
end

theorem setObject_aType {σ : State Unit} {p : ObjRef} {ko : KernelObject} {x : Unit × State Unit}
    (h : x ∈ ((setObject p ko : SMonad Unit Unit) σ).1) :
    ∃ old, σ.kheap p = some old ∧ aType old = aType ko ∧ x = ((), updHeap σ p ko) := by
  unfold setObject at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  obtain ⟨old, hk, rfl⟩ := getObject_memC hy
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have hP := hy2.1
  have hy2' : y2 = ((), σ) := hy2.2
  subst hy2'
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have hy3' : y3 = (σ, σ) := hy3
  subst hy3'
  exact ⟨old, hk, hP, h3⟩

theorem aType_tcb_inv {tc : Tcb} {ko : KernelObject} (h : aType (.tcb tc) = aType ko) : ∃ tc', ko = .tcb tc' := by
  cases ko with
  | tcb t => exact ⟨t, rfl⟩
  | cnode sz cs =>
    unfold aType at h
    by_cases hw : wellFormedCnodeN sz cs <;> simp [hw] at h
  | schedContext sc n =>
    unfold aType at h
    by_cases hw : validSchedContextSize n <;> simp [hw] at h
  | _ => simp [aType] at h

/-- A write of a non-TCB object keeps every TCB. -/
instance tbSetObject (p : ObjRef) (ko : KernelObject) [N : NT ko] : IsTB (setObject p ko : SMonad Unit Unit) :=
  ⟨fun s x hx => by
    obtain ⟨old, hk, ha, e⟩ := setObject_aType hx
    subst e
    refine ⟨rfl, fun q tc hq => ⟨tc, ?_, rfl, rfl⟩⟩
    by_cases hqp : q = p
    · subst hqp
      rw [hk] at hq
      cases hq
      obtain ⟨tc', e'⟩ := aType_tcb_inv ha
      exact absurd e' (N.nt _)
    · simpa [updHeap, Function.update_of_ne hqp] using hq⟩

instance tbThreadSet (f : Tcb → Tcb) (t : ObjRef) [B : BK f] : IsTB (threadSet f t : SMonad Unit Unit) :=
  ⟨fun s x hx => by
    obtain ⟨x0, hk, e⟩ := threadSet_memT hx
    subst e
    refine ⟨rfl, fun q tc hq => ?_⟩
    by_cases hqt : q = t
    · subst hqt
      rw [hk] at hq
      cases hq
      exact ⟨f x0, by simp [updHeap], B.bk x0⟩
    · exact ⟨tc, by simpa [updHeap, Function.update_of_ne hqt] using hq, rfl, rfl⟩⟩

instance : NT (.endpoint e) := ⟨fun _ h => by cases h⟩
instance : NT (.notification n) := ⟨fun _ h => by cases h⟩
instance : NT (.reply r) := ⟨fun _ h => by cases h⟩
instance : NT (.schedContext s n) := ⟨fun _ h => by cases h⟩

instance (g) : BK (tcbSchedContextUpdate g) := ⟨fun _ => ⟨rfl, rfl⟩⟩
instance (g) : BK (tcbYieldToUpdate g) := ⟨fun _ => ⟨rfl, rfl⟩⟩
instance (v : ThreadState) : BK (fun tcb : Tcb => { tcb with tcbState := v }) := ⟨fun _ => ⟨rfl, rfl⟩⟩
instance : BK (fun tcb : Tcb => { tcb with tcbFault := none }) := ⟨fun _ => ⟨rfl, rfl⟩⟩
instance (v : Option ObjRef) : BK (fun tcb : Tcb => { tcb with tcbExt := { tcb.tcbExt with tcbRunVcpu := v } }) :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

/-! ## The steps `suspend` is built from -/

theorem tb_of_kheap_eq {α : Type} {m : SMonad Unit α}
    (h : ∀ τ x, x ∈ (m τ).1 → x.2.kheap = τ.kheap ∧ x.2.curThread = τ.curThread) : IsTB m :=
  ⟨fun s x hx => by
    obtain ⟨a, b⟩ := h s x hx
    exact ⟨b, fun q tc hq => ⟨tc, by rw [a]; exact hq, rfl, rfl⟩⟩⟩

instance tbSetSchedAction (a : SchedulerAction) : IsTB (setSchedulerAction a : SMonad Unit Unit) := by
  unfold setSchedulerAction
  exact tb_of_kheap_eq fun τ x hx => by have : x = ((), _) := hx; subst this; exact ⟨rfl, rfl⟩

instance tbGetsThe {α : Type} (f : State Unit → Option α) : IsTB (NonDet.getsThe f : SMonad Unit α) :=
  tb_of_kheap_eq fun τ x hx => by obtain ⟨-, e⟩ := getsThe_mem' hx; rw [e]; exact ⟨rfl, rfl⟩

instance tbAssert (P : Prop) : IsTB (NonDet.assert P : SMonad Unit Unit) :=
  tb_of_kheap_eq fun τ x hx => by have := hx.2; rw [this]; exact ⟨rfl, rfl⟩

instance tbAssertOpt {α : Type} (o : Option α) : IsTB (NonDet.assertOpt o : SMonad Unit α) :=
  tb_of_kheap_eq fun τ x hx => by
    cases o with
    | none => simp [NonDet.assertOpt, NonDet.fail] at hx
    | some a => simp [NonDet.assertOpt, NonDet.pure] at hx; subst hx; exact ⟨rfl, rfl⟩

instance tbGetObject (p : ObjRef) : IsTB (getObject p : SMonad Unit KernelObject) := by
  unfold getObject; infer_instance

instance tbThreadGet {α : Type} (f : Tcb → α) (p : ObjRef) : IsTB (threadGet f p : SMonad Unit α) := by
  unfold threadGet; infer_instance

instance tbGetSimpleKo {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) : IsTB (getSimpleKo C p : SMonad Unit α) := by
  unfold getSimpleKo
  refine tbBind _ _ (h2 := fun kobj => ?_)
  refine tbBind _ _ (h2 := fun _ => ?_)
  split <;> infer_instance

instance tbSetSimpleKo {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) (a : α) [NT (C a)] :
    IsTB (setSimpleKo C p a : SMonad Unit Unit) := by
  unfold setSimpleKo; infer_instance

instance tbUpdateSkObjRef {α : Type} [Nonempty α] (C : α → KernelObject) (f : (Option ObjRef → Option ObjRef) → α → α)
    (p : ObjRef) (v : Option ObjRef) [∀ a, NT (C a)] : IsTB (updateSkObjRef C f p v : SMonad Unit Unit) := by
  unfold updateSkObjRef; infer_instance

instance tbGetSkObjRef {α : Type} [Nonempty α] (C : α → KernelObject) (f : α → Option ObjRef) (p : ObjRef) :
    IsTB (getSkObjRef C f p : SMonad Unit (Option ObjRef)) := by
  unfold getSkObjRef; infer_instance

instance tbGetSchedContext (p : ObjRef) : IsTB (getSchedContext p : SMonad Unit SchedContext) := by
  unfold getSchedContext
  refine tbBind _ _ (h2 := fun obj => ?_)
  cases obj <;> infer_instance

instance (p : ObjRef) : IsTB (getRefills p : SMonad Unit (List Refill)) := by unfold getRefills; infer_instance
instance (p : ObjRef) : IsTB (getScRefillReady p : SMonad Unit Bool) := by unfold getScRefillReady; infer_instance
instance (p : ObjRef) (u : Ticks) : IsTB (getScRefillSufficient p u : SMonad Unit Bool) := by
  unfold getScRefillSufficient; infer_instance
instance (d : Domain) (p : Priority) : IsTB (getTcbQueue d p : SMonad Unit ReadyQueue) := by
  unfold getTcbQueue; infer_instance

instance tbSetTcbQueue (d : Domain) (p : Priority) (q : ReadyQueue) : IsTB (setTcbQueue d p q : SMonad Unit Unit) := by
  unfold setTcbQueue
  exact tb_of_kheap_eq fun τ x hx => by have : x = ((), _) := hx; subst this; exact ⟨rfl, rfl⟩

instance tbSetReleaseQueue (q : List ObjRef) : IsTB (setReleaseQueue q : SMonad Unit Unit) := by
  unfold setReleaseQueue
  exact tb_of_kheap_eq fun τ x hx => by have : x = ((), _) := hx; subst this; exact ⟨rfl, rfl⟩

instance (v : State Unit → Bool) :
    IsTB (NonDet.modify (fun s : State Unit => { s with reprogramTimer := v s }) : SMonad Unit Unit) :=
  tb_of_kheap_eq fun τ x hx => by have : x = ((), _) := hx; subst this; exact ⟨rfl, rfl⟩

instance tbSetThreadStateAct (t : ObjRef) : IsTB (setThreadStateAct t : SMonad Unit Unit) := by
  unfold setThreadStateAct; infer_instance

instance tbSetThreadState (t : ObjRef) (ts : ThreadState) : IsTB (setThreadState t ts : SMonad Unit Unit) := by
  unfold setThreadState; infer_instance

instance tbTcbSchedAction (act : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) :
    IsTB (tcbSchedAction act t : SMonad Unit Unit) := by unfold tcbSchedAction; infer_instance

instance tbTcbReleaseRemove (t : ObjRef) : IsTB (tcbReleaseRemove t : SMonad Unit Unit) := by
  unfold tcbReleaseRemove; infer_instance

macro "tbs" : tactic => `(tactic|
  repeat' (first
    | infer_instance
    | refine tbBind _ _ (h2 := fun _ => ?_)
    | simp only [letFun]
    | split))

instance tbRescheduleRequired : IsTB (rescheduleRequired : SMonad Unit Unit) := by
  unfold rescheduleRequired; tbs

instance tbTestReschedule (t : ObjRef) : IsTB (testReschedule t : SMonad Unit Unit) := by
  unfold testReschedule; infer_instance

instance tbSetEndpoint (p : ObjRef) (e : Endpoint) : IsTB (setEndpoint p e : SMonad Unit Unit) := by
  unfold setEndpoint; infer_instance

instance tbSetNotification (p : ObjRef) (n : Notification) : IsTB (setNotification p n : SMonad Unit Unit) := by
  unfold setNotification; infer_instance

instance tbSetSchedContext (p : ObjRef) (sc : SchedContext) (n : Nat) : IsTB (setSchedContext p sc n : SMonad Unit Unit) := by
  unfold setSchedContext; infer_instance

instance tbUpdateSc (p : ObjRef) (f : SchedContext → SchedContext) : IsTB (updateSchedContext p f : SMonad Unit Unit) := by
  unfold updateSchedContext
  refine tbBind _ _ (h2 := fun obj => ?_)
  cases obj <;> infer_instance

instance tbSetReplyObjRef (f : (Option ObjRef → Option ObjRef) → Reply → Reply) (p : ObjRef) (v : Option ObjRef) :
    IsTB (setReplyObjRef f p v : SMonad Unit Unit) := by
  unfold setReplyObjRef; infer_instance

instance tbSetScObjRef (f : (Option ObjRef → Option ObjRef) → SchedContext → SchedContext) (p : ObjRef) (v : Option ObjRef) :
    IsTB (setScObjRef f p v : SMonad Unit Unit) := by
  unfold setScObjRef; infer_instance

instance tbSetTcbObjRef (f : (Option ObjRef → Option ObjRef) → Tcb → Tcb) (p : ObjRef) (v : Option ObjRef) [∀ g, BK (f g)] :
    IsTB (setTcbObjRef f p v : SMonad Unit Unit) := by
  unfold setTcbObjRef; infer_instance

instance tbTcbEpDequeue (t e : ObjRef) : IsTB (tcbEpDequeue t e : SMonad Unit Unit) := by
  unfold tcbEpDequeue; infer_instance

instance tbTcbNtfnDequeue (t n : ObjRef) : IsTB (tcbNtfnDequeue t n : SMonad Unit Unit) := by
  unfold tcbNtfnDequeue; infer_instance

instance tbSchedContextDonate (sc t : ObjRef) : IsTB (schedContextDonate sc t : SMonad Unit Unit) := by
  unfold schedContextDonate; infer_instance

instance tbReplyUnlinkTcb (t r : ObjRef) : IsTB (replyUnlinkTcb t r : SMonad Unit Unit) := by
  unfold replyUnlinkTcb; infer_instance

instance tbReplyRemoveTcb (t r : ObjRef) : IsTB (replyRemoveTcb t r : SMonad Unit Unit) := by
  unfold replyRemoveTcb; tbs

instance tbGetBlockingObject (st : ThreadState) : IsTB (getBlockingObject st : SMonad Unit ObjRef) := by
  unfold getBlockingObject; infer_instance

instance tbBlockedCancelIpc (st : ThreadState) (t : ObjRef) (r : Option ObjRef) :
    IsTB (blockedCancelIpc st t r : SMonad Unit Unit) := by
  unfold blockedCancelIpc; tbs

instance tbCancelSignal (t n : ObjRef) : IsTB (cancelSignal t n : SMonad Unit Unit) := by
  unfold cancelSignal; infer_instance

instance tbCancelIpc (t : ObjRef) : IsTB (cancelIpc t : SMonad Unit Unit) := by
  unfold cancelIpc
  refine tbBind _ _ (h2 := fun st => ?_)
  refine tbBind _ _ (h2 := fun _ => ?_)
  cases st <;> infer_instance

instance tbSchedContextCancelYieldTo (t : ObjRef) : IsTB (schedContextCancelYieldTo t : SMonad Unit Unit) := by
  unfold schedContextCancelYieldTo; infer_instance

instance tbAsUser {γ : Type} (t : ObjRef) (f : UserMonad γ) : IsTB (asUser t f : SMonad Unit γ) :=
  ⟨fun s x hx => by
    obtain ⟨x0, uc', hk, e⟩ := asUser_mem hx
    have e3 : x.2.curThread = s.curThread := by rw [e]
    refine ⟨e3, fun q tc hq => ?_⟩
    by_cases hqt : q = t
    · subst hqt
      rw [hk] at hq
      cases hq
      refine ⟨{ x0 with tcbArch := archTcbContextSet uc' x0.tcbArch }, ?_, rfl, rfl⟩
      rw [e]; simp [updHeap]
    · refine ⟨tc, ?_, rfl, rfl⟩
      rw [e]; simpa [updHeap, Function.update_of_ne hqt] using hq⟩

instance tbUpdateRestartPc (t : ObjRef) : IsTB (updateRestartPc t : SMonad Unit Unit) := by
  unfold updateRestartPc; infer_instance

instance tbSuspend (t : ObjRef) : IsTB (suspend t : SMonad Unit Unit) := by
  unfold suspend; infer_instance

instance tbFl4VcpuExtUpdate (vc : ObjRef) (f : ExtVcpu → ExtVcpu) : IsTB (fl4VcpuExtUpdate vc f : SMonad Unit Unit) := by
  unfold fl4VcpuExtUpdate; infer_instance

instance tbSetRunVcpu (t : ObjRef) (v : Option ObjRef) : IsTB (setRunVcpu t v : SMonad Unit Unit) := by
  unfold setRunVcpu; infer_instance

instance tbFl4CancelRun (t : ObjRef) : IsTB (fl4CancelRun t : SMonad Unit Unit) := by
  unfold fl4CancelRun; unfold getRunVcpu; tbs

/-- **`SuspBuf`**: `suspend` keeps the current thread and the buffer fields of every TCB. -/
theorem suspend_tb (t : ObjRef) (τ : State Unit) (y : Unit × State Unit) (h : y ∈ ((suspend t : SMonad Unit Unit) τ).1) :
    y.2.curThread = τ.curThread ∧ ∀ q tc, τ.kheap q = some (.tcb tc) →
      ∃ tc', y.2.kheap q = some (.tcb tc') ∧ tc'.tcbIpcBuffer = tc.tcbIpcBuffer ∧ tc'.tcbIpcframe = tc.tcbIpcframe :=
  (inferInstance : IsTB (suspend t : SMonad Unit Unit)).tb τ y h

/-- **`TcbHooks.rr`**: the register read keeps the current thread and its buffer facts. -/
theorem rr_hook (σp : State Unit) (t : ObjRef) (sS : Bool) (n : Word) (arch : ArchCopyRegisterSets)
    (hb : BufFactsA σp σp.curThread) (y : Except Unit (List Data) × State Unit)
    (hy : y ∈ ((fl4InvokeTcb (.readRegisters t sS n arch) : PMonad Unit (List Data)) σp).1) :
    y.2.curThread = σp.curThread ∧ BufFactsA y.2 σp.curThread := by
  unfold fl4InvokeTcb at hy
  obtain ⟨a, s2, ha, hy2⟩ := bindE_liftE hy
  unfold invokeTcb at hy2
  obtain ⟨a2, s3, h3, e3⟩ := liftE_mem hy2
  obtain ⟨c1, k1⟩ := IsTB.tb (self := by infer_instance) σp (a, s2) ha
  obtain ⟨c2, k2⟩ := IsTB.tb (self := by infer_instance) s2 (a2, s3) h3
  have e : y.2 = s3 := (Prod.mk.inj e3).2
  rw [e]
  refine ⟨c2.trans c1, ?_⟩
  obtain ⟨x, hx, hal, hfr⟩ := hb
  obtain ⟨t1, e1, b1, f1⟩ := k1 _ x hx
  obtain ⟨t2, e2, b2, f2⟩ := k2 _ t1 e1
  refine ⟨t2, e2, ?_, fun p R sz dev md h => hfr p R sz dev md ?_⟩
  · rw [b2, b1]; exact hal
  · rw [← f1, ← f2]; exact h

end

end Fl4ProofsA64.P4
