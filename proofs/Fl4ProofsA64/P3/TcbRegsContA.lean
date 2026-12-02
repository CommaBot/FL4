/-
P3 (AArch64): the scheduler continuations of the register invocations (WriteRegisters,
CopyRegisters) over the merged relation.

* **`TcbRestartReadyA`** / **`TcbSuspendReadyA`**: the caller-side facts of `restart_refinesA` /
  `suspend_refinesA` at one state.
* **`tcbRestartIf_contA`**, **`tcbSuspendIf_contA`**: the optional restart / suspend.
* **`tcbRescheduleIf_contA`**: the current-destination reschedule.

[S]: the facts in `TcbRestartReadyA`, `hidle`. [P]: the platform premises of `restart_refinesA`.
No [J]. The user-memory frame of `rescheduleRequired` is a local copy of `IpcScGlueA`'s private one.
-/
import Fl4ProofsA64.P3.TcbResumeLocalA
import Fl4ProofsA64.P3.ScSwitchA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section UserMemory
open Fl4Spec

/-- All successful results of an operation keep the specification's user memory. -/
private def KeepsUserMemory {α : Type} (op : SMonad Unit α) : Prop :=
  ∀ σ σ' a, (a, σ') ∈ (op σ).1 → σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory

private theorem KeepsUserMemory.bind {α β : Type} {op : SMonad Unit α} {next : α → SMonad Unit β}
    (h : KeepsUserMemory op) (hn : ∀ a, KeepsUserMemory (next a)) : KeepsUserMemory (op >>= next) := by
  intro σ σ' b hb
  obtain ⟨⟨a, σ₁⟩, ha, hnext⟩ := hb
  exact (hn a σ₁ σ' b hnext).trans (h σ σ₁ a ha)

private theorem KeepsUserMemory.singleton {α : Type} {op : SMonad Unit α} (f : State Unit → α × State Unit)
    (he : ∀ σ, (op σ).1 = {f σ})
    (hm : ∀ σ, (f σ).2.machineState.underlyingMemory = σ.machineState.underlyingMemory) :
    KeepsUserMemory op := by
  intro σ σ' a ha
  rw [he, Set.mem_singleton_iff] at ha
  exact (congrArg (fun p : α × State Unit => p.2.machineState.underlyingMemory) ha).trans (hm σ)

private theorem KeepsUserMemory.pure {α : Type} (a : α) : KeepsUserMemory (pure a) :=
  KeepsUserMemory.singleton (fun σ => (a, σ)) (fun _ => rfl) fun _ => rfl

private theorem KeepsUserMemory.gets {α : Type} (f : State Unit → α) : KeepsUserMemory (NonDet.gets f) :=
  KeepsUserMemory.singleton (fun σ => (f σ, σ)) (fun _ => rfl) fun _ => rfl

private theorem KeepsUserMemory.modify {f : State Unit → State Unit}
    (h : ∀ σ, (f σ).machineState.underlyingMemory = σ.machineState.underlyingMemory) :
    KeepsUserMemory (NonDet.modify f) :=
  KeepsUserMemory.singleton (fun σ => ((), f σ)) (fun _ => rfl) h

private theorem KeepsUserMemory.fail {α : Type} : KeepsUserMemory (NonDet.fail : SMonad Unit α) := by
  intro σ σ' a h
  exact (Set.notMem_empty _ h).elim

private theorem KeepsUserMemory.assert (P : Prop) : KeepsUserMemory (NonDet.assert P) := by
  intro σ σ' a h
  have e : (a, σ') = ((), σ) := h.2
  cases e
  rfl

private theorem KeepsUserMemory.assertOpt {α : Type} (x : Option α) : KeepsUserMemory (NonDet.assertOpt x) := by
  cases x with
  | none => exact KeepsUserMemory.fail
  | some a => exact KeepsUserMemory.pure a

private theorem KeepsUserMemory.getsThe {α : Type} (f : State Unit → Option α) :
    KeepsUserMemory (NonDet.getsThe f) :=
  fun σ => KeepsUserMemory.assertOpt (f σ) σ

private theorem KeepsUserMemory.when {P : Prop} {d : Decidable P} {op : SMonad Unit Unit}
    (h : KeepsUserMemory op) : KeepsUserMemory (@NonDet.when _ P d op) := by
  unfold NonDet.when
  split_ifs
  · exact h
  · exact KeepsUserMemory.pure ()

private theorem KeepsUserMemory.maybeM {α : Type} {f : α → SMonad Unit Unit} (hf : ∀ x, KeepsUserMemory (f x))
    (o : Option α) : KeepsUserMemory (NonDet.maybeM f o) := by
  cases o with
  | none => exact KeepsUserMemory.pure ()
  | some x => exact hf x

private theorem KeepsUserMemory.loop {α : Type} {cond : α → State Unit → Prop} {body : α → SMonad Unit α}
    (h : ∀ a, KeepsUserMemory (body a)) (a : α) : KeepsUserMemory (NonDet.whileLoop cond body a) := by
  intro σ σ' b hb
  change NonDet.WhileResults cond body a σ (b, σ') at hb
  suffices aux : ∀ a σ res, NonDet.WhileResults cond body a σ res →
      res.2.machineState.underlyingMemory = σ.machineState.underlyingMemory from aux a σ _ hb
  intro a σ res hw
  induction hw with
  | done _ => rfl
  | step _ hm _ ih => exact ih.trans (h _ _ _ _ hm)

private theorem KeepsUserMemory.mapM {α β : Type} {f : α → SMonad Unit β} (h : ∀ a, KeepsUserMemory (f a))
    (xs : List α) : KeepsUserMemory (NonDet.mapM f xs) := by
  induction xs with
  | nil => exact KeepsUserMemory.pure []
  | cons x xs hi => exact KeepsUserMemory.bind (h x) fun y =>
      KeepsUserMemory.bind hi fun ys => KeepsUserMemory.pure (y :: ys)

private theorem KeepsUserMemory.setObject (p : ObjRef) (obj : KernelObject) :
    KeepsUserMemory (setObject (Z := Unit) p obj) := by
  unfold Fl4SpecA64.setObject getObject
  refine KeepsUserMemory.bind (KeepsUserMemory.getsThe _) fun old => ?_
  refine KeepsUserMemory.bind (KeepsUserMemory.assert _) fun _ => ?_
  refine KeepsUserMemory.singleton (fun σ => ((), updKSc σ p obj)) (fun σ => ?_) fun _ => rfl
  rw [Notif.nd_bind_one (show NonDet.get σ = ({(σ, σ)}, False) from rfl)]
  rfl

private theorem KeepsUserMemory.updateSc (p : ObjRef) (f : SchedContext → SchedContext) :
    KeepsUserMemory (updateSchedContext (Z := Unit) p f) := by
  unfold updateSchedContext getObject
  refine KeepsUserMemory.bind (KeepsUserMemory.getsThe _) fun old => ?_
  cases old <;> first | exact KeepsUserMemory.setObject _ _ | exact KeepsUserMemory.fail

private theorem KeepsUserMemory.getSc (p : ObjRef) : KeepsUserMemory (getSchedContext (Z := Unit) p) := by
  unfold getSchedContext getObject
  refine KeepsUserMemory.bind (KeepsUserMemory.getsThe _) fun old => ?_
  cases old <;> first | exact KeepsUserMemory.pure _ | exact KeepsUserMemory.fail

private theorem KeepsUserMemory.getSimpleKo {α : Type} [Nonempty α] (tag : α → KernelObject) (p : ObjRef) :
    KeepsUserMemory (Fl4SpecA64.getSimpleKo (Z := Unit) tag p) := by
  unfold Fl4SpecA64.getSimpleKo getObject
  refine KeepsUserMemory.bind (KeepsUserMemory.getsThe _) fun old =>
    KeepsUserMemory.bind (KeepsUserMemory.assert _) fun _ => ?_
  split
  · apply KeepsUserMemory.pure
  · exact KeepsUserMemory.fail

-- Apply the frame rules to successive commands in an unfolded spec operation.
local macro "keep_user_memory" : tactic => `(tactic|
  repeat' first
    | assumption
    | apply KeepsUserMemory.pure
    | apply KeepsUserMemory.getsThe
    | apply KeepsUserMemory.gets
    | apply KeepsUserMemory.assertOpt
    | apply KeepsUserMemory.assert
    | apply KeepsUserMemory.fail
    | exact KeepsUserMemory.modify (fun _ => rfl)
    | apply KeepsUserMemory.setObject
    | apply KeepsUserMemory.updateSc
    | apply KeepsUserMemory.getSc
    | apply KeepsUserMemory.getSimpleKo
    | apply KeepsUserMemory.when
    | (apply KeepsUserMemory.maybeM; intro)
    | (apply KeepsUserMemory.loop; intro)
    | (apply KeepsUserMemory.mapM; intro)
    | refine KeepsUserMemory.bind ?_ (fun _ => ?_))

private theorem rescheduleKeepsUserMemory : KeepsUserMemory (rescheduleRequired (Z := Unit)) := by
  unfold rescheduleRequired
  refine KeepsUserMemory.bind (KeepsUserMemory.gets _) fun act => ?_
  cases act <;>
    simp only [tcbSchedAction, getTcbQueue, setTcbQueue, threadGet, getScRefillSufficient, getScRefillReady,
      setSchedulerAction] <;>
    keep_user_memory


/-- `rescheduleRequired` keeps the user memory. -/
theorem rescheduleUserMemoryA {σ σ' : State Unit} (h : ((), σ') ∈ (rescheduleRequired (Z := Unit) σ).1) :
    σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory :=
  rescheduleKeepsUserMemory σ σ' () h

end UserMemory

section
open Fl4Spec
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The caller-side facts of `restart_refinesA` at `(s, σ)`. -/
structure TcbRestartReadyA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState)
    (κ : U64 → U64) (N E R : Set U64) (s : S) (σ : State Unit) (t : U64) (x : Tcb) : Prop where
  tcb : σ.kheap (specPtr t) = some (.tcb x)
  reply : ∀ r', x.tcbState = .blockedOnReply r' → ∃ r ∈ R, specPtr r = r' ∧
    ∃ xr, σ.kheap r' = some (.reply xr) ∧ xr.replyTcb = some (specPtr t) ∧ ScReplyCovA Z.C m σ r'
  ep : ∀ e', epBlocked x.tcbState = some e' → L.mem s (tBlockA t) ∈ E ∧
    ∃ z, σ.kheap e' = some (.endpoint z) ∧ specPtr t ∈ z.epQueue
  ntfn : ∀ n', x.tcbState = .blockedOnNotification n' → L.mem s (tBlockA t) ∈ N ∧
    ∃ z, σ.kheap n' = some (.notification z) ∧ specPtr t ∈ z.ntfnObj.ntfnQueue
  rep : RepOKA σ (specPtr t)
  on : L.mem s (affA t) = L.cpu s
  tail : ∀ (s2 : S) (σ2 : State Unit) (Q : U64 → U64 → List U64) (RR : U64 → List U64),
    SchedSRB st { Z with Q := Q, R := RR } m κ s2 σ2 (specPtr t) →
    (∃ y, σ2.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .restart) →
    (∀ sc y n, L.mem s2 (scA t) = sc → sc ≠ 0#u64 →
      σ2.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true) ∧
    (L.mem s2 (scA t) ≠ 0#u64 → L.mem s2 (scCoreA (L.mem s2 (scA t))) = L.cpu s2)

/-- The caller-side facts of `suspend_refinesA` at `(s, σ)`. -/
structure TcbSuspendReadyA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState)
    (N E R : Set U64) (s : S) (σ : State Unit) (t : U64) (x : Tcb) : Prop where
  tcb : σ.kheap (specPtr t) = some (.tcb x)
  reply : ∀ r', x.tcbState = .blockedOnReply r' → ∃ r ∈ R, specPtr r = r' ∧
    ∃ xr, σ.kheap r' = some (.reply xr) ∧ xr.replyTcb = some (specPtr t) ∧ ScReplyCovA Z.C m σ r'
  ep : ∀ e', epBlocked x.tcbState = some e' → L.mem s (tBlockA t) ∈ E ∧
    ∃ z, σ.kheap e' = some (.endpoint z) ∧ specPtr t ∈ z.epQueue
  ntfn : ∀ n', x.tcbState = .blockedOnNotification n' → L.mem s (tBlockA t) ∈ N ∧
    ∃ z, σ.kheap n' = some (.notification z) ∧ specPtr t ∈ z.ntfnObj.ntfnQueue
  rep : RepOKA σ (specPtr t)
  runW : L.mem s (runVcpuA t) = 0#u64
  runS : x.tcbExt.tcbRunVcpu = none
  on : L.mem s (affA t) = L.cpu s

/-- The relations at two states of one `Z` have the same current thread. -/
theorem IpcSchedRelA.curThread_eq {s s' : S} {σ σ' : State Unit} (H : IpcSchedRelA st Z m κ s σ)
    (H' : IpcSchedRelA st Z m κ s' σ') : σ'.curThread = σ.curThread := by
  obtain ⟨Q, RR, H⟩ := H
  obtain ⟨Q', RR', H'⟩ := H'
  rw [← H.sch.cur, ← H'.sch.cur]

theorem IpcSchedRelA.curThread_curW {s : S} {σ : State Unit} (H : IpcSchedRelA st Z m κ s σ) :
    σ.curThread = specPtr (L.curW s) := by
  obtain ⟨Q, RR, H⟩ := H
  exact H.sch.curThread

/-- The optional restart of a register invocation. -/
theorem tcbRestartIf_contA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmbF : ∀ a, Fl4MinBudgetAgreeA ar a)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {s : S} {a : A} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {t : U64} (ht : t ∈ Z.T) (resume : Bool)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (ready : resume = true → ∃ x, TcbRestartReadyA st Z m κ N E R s σ t x) :
    (if resume then sched.restart st ar s a t else ok (s, a)) ⦃ r => r.2 = a ∧ ∃ σ' stack',
      (Fl4Spec.NonDet.when resume (fl4TcbRestart (Z := Unit) (specPtr t))) σ = ({((), σ')}, False) ∧
      TcbIpcViewsA st Z m κ N E R Bf stack' r.1 σ' ⦄ := by
  cases resume with
  | false =>
    rw [if_neg (by simp), WP.spec_ok]
    refine ⟨rfl, σ, stack, ?_, V⟩
    unfold Fl4Spec.NonDet.when
    rw [if_neg (by simp)]
    rfl
  | true =>
    obtain ⟨x, X⟩ := ready rfl
    rw [if_pos rfl]
    refine WP.spec_mono (restart_refinesA hP P hc hmb hmbF hmax htu s a σ V.rel V.ntfn V.ep V.stk V.mcp V.yld
      hC0 ht X.tcb X.reply X.ep X.ntfn X.rep X.on hidle X.tail) ?_
    rintro r ⟨ha, σ', stk', hspec, RN, H, HE, HS, M, Y, -, -⟩
    refine ⟨ha, σ', stk', ?_, ⟨H, RN, HE, HS, M, Y⟩⟩
    unfold Fl4Spec.NonDet.when
    rw [if_pos rfl]
    exact hspec

/-- The optional suspension of a register invocation (`fl4CancelRun; suspend`). -/
theorem tcbSuspendIf_contA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {s : S} {a : A} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {t : U64} (ht : t ∈ Z.T) (susp : Bool)
    (ready : susp = true → ∃ x, TcbSuspendReadyA st Z m N E R s σ t x) :
    (if susp then sched.suspend st ar s a t else ok (s, a)) ⦃ r => r.2 = a ∧ ∃ σ' stack',
      (Fl4Spec.NonDet.when susp (fl4CancelRun (Z := Unit) (specPtr t) >>= fun _ =>
        Fl4SpecA64.suspend (specPtr t))) σ = ({((), σ')}, False) ∧
      TcbIpcViewsA st Z m κ N E R Bf stack' r.1 σ' ⦄ := by
  cases susp with
  | false =>
    rw [if_neg (by simp), WP.spec_ok]
    refine ⟨rfl, σ, stack, ?_, V⟩
    unfold Fl4Spec.NonDet.when
    rw [if_neg (by simp)]
    rfl
  | true =>
    obtain ⟨x, X⟩ := ready rfl
    rw [if_pos rfl]
    refine WP.spec_mono (suspend_refinesA hP P hc hmb hmax htu s a σ V.rel V.ntfn V.ep V.stk V.mcp V.yld
      hC0 ht X.tcb X.reply X.ep X.ntfn X.rep X.runW X.runS X.on) ?_
    rintro r ⟨ha, σ', stk', hspec, RN, H, HE, HS, M, Y, -, -⟩
    refine ⟨ha, σ', stk', ?_, ⟨H, RN, HE, HS, M, Y⟩⟩
    unfold Fl4Spec.NonDet.when
    rw [if_pos rfl]
    exact hspec

/-- `sched.reschedule_required` keeps every merged view. -/
theorem tcbReschedule_viewsA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ) :
    sched.reschedule_required st s ⦃ s' => ∃ σ',
      rescheduleRequired (Z := Unit) σ = ({((), σ')}, False) ∧
      TcbIpcViewsA st Z m κ N E R Bf stack s' σ' ⦄ := by
  obtain ⟨Q0, R0, H0⟩ := id V.rel
  have T0 : StEqA Z.T (L.mem s) σ := fun u hu y hy => (V.ep.at_tcb hu hy).st
  refine WP.spec_mono (reschedule_required_refinesA (Z := { Z with Q := Q0, R := R0 }) H0 T0) ?_
  rintro s' ⟨σ', Q', hspec, hk, -, hw, H'⟩
  have hmem : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory :=
    rescheduleUserMemoryA (by rw [hspec]; exact Set.mem_singleton _)
  obtain ⟨RN, HE, HS, M, Y, -⟩ := mcsStepFramesA (Z := { Z with Q := Q0, R := R0 }) hP P H0.toSchedSRN
    (MFrA.of_sw hk hw) hmem (fun q y n h => ⟨y, by rw [hk]; exact h, rfl, rfl⟩) V.ntfn V.ep V.stk V.mcp V.yld
  exact ⟨σ', hspec, ⟨⟨Q', R0, H'⟩, RN, HE, HS, M, Y⟩⟩

/-- The current-destination test and reschedule that end a register invocation. -/
theorem tcbRescheduleIf_contA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {a : A} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ) (dest : U64) :
    (if dest = L.curW s then do
      let s' ← sched.reschedule_required st s
      ok (s', a)
    else ok (s, a)) ⦃ r => r.2 = a ∧ ∃ σ',
      (Fl4Spec.NonDet.when (specPtr dest = σ.curThread) (rescheduleRequired (Z := Unit))) σ =
        ({((), σ')}, False) ∧
      TcbIpcViewsA st Z m κ N E R Bf stack r.1 σ' ⦄ := by
  have hcur := V.rel.curThread_curW
  by_cases h : dest = L.curW s
  · have hs : specPtr dest = σ.curThread := by rw [hcur, h]
    rw [if_pos h]
    refine WP.spec_bind (tcbReschedule_viewsA hP P V) ?_
    rintro s' ⟨σ', hspec, V'⟩
    rw [WP.spec_ok]
    refine ⟨rfl, σ', ?_, V'⟩
    unfold Fl4Spec.NonDet.when
    rw [if_pos hs]
    exact hspec
  · have hs : specPtr dest ≠ σ.curThread := by
      rw [hcur]; exact fun e => h (specPtr_inj e)
    rw [if_neg h, WP.spec_ok]
    refine ⟨rfl, σ, ?_, V⟩
    unfold Fl4Spec.NonDet.when
    rw [if_neg hs]
    rfl

end
end
end Fl4ProofsA64.P3.Endp
