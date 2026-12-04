/-
P3 (AArch64): the scheduler interfaces at the IPC and MCS join.

A timeout-faulted sender cannot be any core's idle thread. Its SC therefore has its native spec name.
The timeout caller supplies the non-idle witness. The update touches only the SC's consumed word.

The active notification completion supplies a local endpoint frame. IPC footprints are separated
using the existing typed heap placement. No named premises. The time conversion laws are those of
`update_consumed_tcbA`.
-/
import Fl4ProofsA64.P3.EpFaultTmoA
import Fl4ProofsA64.P3.ScIdleA
import Fl4ProofsA64.P3.ScConsA
import Fl4ProofsA64.P3.ScFrameA
import Fl4ProofsA64.P3.ScGlueA
import Fl4ProofsA64.P3.ScTailEA
import Fl4ProofsA64.P3.EpRecvBndA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched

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

theorem switchKeepsUserMemory (t : ObjRef) : KeepsUserMemory (possibleSwitchTo (Z := Unit) t) := by
  unfold possibleSwitchTo getTcbObjRef
  simp only [threadGet]
  keep_user_memory
  split_ifs with hd ha
  · simp only [tcbSchedAction, getTcbQueue, setTcbQueue, threadGet]
    keep_user_memory
  · refine KeepsUserMemory.bind rescheduleKeepsUserMemory fun _ => ?_
    simp only [tcbSchedAction, getTcbQueue, setTcbQueue, threadGet]
    keep_user_memory
  · exact KeepsUserMemory.modify fun _ => rfl

private theorem donateKeepsUserMemory (t n : ObjRef) : KeepsUserMemory (maybeDonateSc (Z := Unit) t n) := by
  have hReschedule := rescheduleKeepsUserMemory
  unfold maybeDonateSc
  simp only [getTcbObjRef, threadGet, getNtfnObjRef, getSkObjRef, getScObjRef, schedContextDonate,
    schedContextResume, tcbSchedAction, getTcbQueue, setTcbQueue, tcbReleaseRemove, getScRefillReady,
    getScRefillSufficient, postpone, tcbReleaseEnqueue, readyTimesAppend, orderedInsert, threadSet,
    threadGet, testReschedule]
  keep_user_memory

private theorem refillKeepsUserMemory (p : ObjRef) : KeepsUserMemory (refillUnblockCheck (Z := Unit) p) := by
  unfold refillUnblockCheck
  simp only [isRoundRobin, getScRefillReady, updateRefillHd, refillHeadOverlappingLoop, mergeOverlappingRefills,
    refillPopHead, getRefillHead]
  keep_user_memory

private theorem condRefillKeepsUserMemory (p : Option ObjRef) (active test : Option Bool) :
    KeepsUserMemory (ifCondRefillUnblockCheck (Z := Unit) p active test) := by
  unfold ifCondRefillUnblockCheck
  keep_user_memory

private theorem completeTailKeepsUserMemory (t n : ObjRef) : KeepsUserMemory (Notif.specCompleteTail t n) := by
  unfold Notif.specCompleteTail
  refine KeepsUserMemory.bind (donateKeepsUserMemory t n) fun _ => ?_
  simp only [getTcbObjRef, getNtfnObjRef, getSkObjRef, threadGet]
  keep_user_memory

/-- The scheduler context donation updates only heap and scheduler fields. -/
theorem schedContextDonateKeepsUserMemory (sc t : ObjRef) :
    ∀ σ σ' : State Unit, ((), σ') ∈ (schedContextDonate (Z := Unit) sc t σ).1 →
      σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory := by
  have h : KeepsUserMemory (schedContextDonate (Z := Unit) sc t) := by
    have hReschedule := rescheduleKeepsUserMemory
    unfold schedContextDonate
    simp only [getScObjRef, getTcbObjRef, getSkObjRef, threadGet, tcbSchedAction, getTcbQueue,
      setTcbQueue, tcbReleaseRemove, threadSet, testReschedule]
    keep_user_memory
  exact fun σ σ' => h σ σ' ()

private theorem maybeReturnKeepsUserMemory (n t : ObjRef) :
    KeepsUserMemory (maybeReturnSc (Z := Unit) n t) := by
  have hReschedule := rescheduleKeepsUserMemory
  unfold maybeReturnSc
  simp only [getTcbObjRef, getNtfnObjRef, getSkObjRef, threadGet, setTcbObjRef, threadSet]
  keep_user_memory

end UserMemory


/-- IPC changes only the heap objects the scheduler permits to vary, with the queue and action fields kept. -/
private theorem schedStepOfIpc {σ σ' : State Unit}
    (hfix : SFixA σ σ') (hact : σ'.schedulerAction = σ.schedulerAction)
    (hready : σ'.readyQueues = σ.readyQueues) (hrelease : σ'.releaseQueue = σ.releaseQueue)
    (heap : ∀ p, σ'.kheap p = σ.kheap p ∨
      (∃ x y, σ.kheap p = some (.tcb x) ∧ σ'.kheap p = some (.tcb y) ∧
        y = { x with tcbState := y.tcbState, tcbArch := y.tcbArch, tcbFault := y.tcbFault }) ∨
      (∃ x y, σ.kheap p = some (.notification x) ∧ σ'.kheap p = some (.notification y) ∧ y.ntfnSc = x.ntfnSc) ∨
      (∃ x y, σ.kheap p = some (.endpoint x) ∧ σ'.kheap p = some (.endpoint y)) ∨
      (∃ x y, σ.kheap p = some (.reply x) ∧ σ'.kheap p = some (.reply y))) : SStepA σ σ' := by
  refine ⟨hfix, hact, hready, hrelease, ?_, ?_, ?_, ?_, ?_⟩
  · intro p sc n hsc
    rcases heap p with h | ⟨_, _, e, -, -⟩ | ⟨_, _, e, -, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩
    · exact h
    all_goals rw [e] at hsc; cases hsc
  · intro p t ht
    rcases heap p with h | ⟨x, y, e, e', hy⟩ | ⟨_, _, e, -, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩
    · exact ⟨t, h.trans ht, rfl, rfl, rfl⟩
    · rw [e] at ht
      cases ht
      exact ⟨y, e', by rw [hy], by rw [hy], by rw [hy]⟩
    all_goals rw [e] at ht; cases ht
  · intro p sc n hsc
    rcases heap p with h | ⟨_, _, -, e, -⟩ | ⟨_, _, -, e, -⟩ | ⟨_, _, -, e⟩ | ⟨_, _, -, e⟩
    · exact h.symm
    all_goals rw [e] at hsc; cases hsc
  · intro p t ht
    rcases heap p with h | ⟨x, _, e, -, -⟩ | ⟨_, _, -, e, -⟩ | ⟨_, _, -, e⟩ | ⟨_, _, -, e⟩
    · exact ⟨t, h.symm.trans ht⟩
    · exact ⟨x, e⟩
    all_goals rw [e] at ht; cases ht
  · intro p n hn
    rcases heap p with h | ⟨_, _, -, e, -⟩ | ⟨x, y, e, e', hy⟩ | ⟨_, _, -, e⟩ | ⟨_, _, -, e⟩
    · exact ⟨n, h.symm.trans hn, rfl⟩
    · rw [e] at hn; cases hn
    · rw [e'] at hn; cases hn
      exact ⟨x, e, hy⟩
    all_goals rw [e] at hn; cases hn

private theorem schedFixOfAbs {σ σ' : State Unit} {k : ObjRef → Option KernelObject} {um : Word → Word8}
    (he : σ'.toAbstractState = withKM σ.toAbstractState k um) : SFixA σ σ' :=
  ⟨(by simpa only [withKM] using congrArg AbstractState.curThread he),
    (by simpa only [withKM] using congrArg AbstractState.curSc he),
    (by simpa only [withKM] using congrArg AbstractState.idleThread he),
    (by simpa only [withKM] using congrArg AbstractState.curTime he),
    (by simpa only [withKM] using congrArg AbstractState.consumedTime he),
    (by simpa only [withKM] using congrArg AbstractState.reprogramTimer he),
    (by simpa only [withKM] using congrArg AbstractState.curDomain he),
    (by simpa only [withKM] using congrArg AbstractState.domainTime he)⟩

theorem endpSchedStep {σ σ' : State Unit} (h : EpStep σ σ') : SStepA σ σ' := by
  have e := h.2.1
  refine schedStepOfIpc (schedFixOfAbs e) (by simpa only [withKM] using congrArg AbstractState.schedulerAction e)
    (by simpa only [withKM] using congrArg AbstractState.readyQueues e) (by simpa only [withKM] using congrArg AbstractState.releaseQueue e) ?_
  intro p
  rcases h.2.2 p with he | ⟨x, y, h0, h1⟩ | ⟨x, y, h0, h1, -⟩ | hT
  · exact Or.inl he
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, h0, h1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, y, h0, h1⟩)))
  · exact Or.inr (Or.inl hT)

private theorem notifSchedStep {σ σ' : State Unit} (h : Notif.NtfnStep σ σ') : SStepA σ σ' := by
  have e := h.2.1
  refine schedStepOfIpc ⟨(by simpa only [withKM] using congrArg AbstractState.curThread e),
    (by simpa only [withKM] using congrArg AbstractState.curSc e),
    (by simpa only [withKM] using congrArg AbstractState.idleThread e),
    (by simpa only [withKM] using congrArg AbstractState.curTime e),
    (by simpa only [withKM] using congrArg AbstractState.consumedTime e),
    (by simpa only [withKM] using congrArg AbstractState.reprogramTimer e),
    (by simpa only [withKM] using congrArg AbstractState.curDomain e),
    (by simpa only [withKM] using congrArg AbstractState.domainTime e)⟩
    (by simpa only [withKM] using congrArg AbstractState.schedulerAction e) (by simpa only [withKM] using congrArg AbstractState.readyQueues e)
    (by simpa only [withKM] using congrArg AbstractState.releaseQueue e) ?_
  intro p
  rcases h.2.2 p with he | ⟨x, y, h0, h1, -, hsc⟩ | hT
  · exact Or.inl he
  · exact Or.inr (Or.inr (Or.inl ⟨x, y, h0, h1, hsc⟩))
  · exact Or.inr (Or.inl hT)


section Placement
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

/-- The IPC objects and buffer words in the scheduler's typed heap. -/
structure IpcSchedPlacementA (th : TypedHeapA) (N E R : Set U64) (Bf : Set (U64 × Word)) : Prop where
  notification : ∀ n ∈ N, th n = some (.other 64)
  endpoint : ∀ e ∈ E, th e = some (.other 16)
  reply : ∀ r ∈ R, th r = some (.other 32)
  buffer : ∀ b, BufW Bf b → ∃ p len, th p = some (.other len) ∧ p.val ≤ b.val ∧ b.val < p.val + len

variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}

private theorem typedWordOffStateBlock (H : SchedSRN st Z m κ s σ) {p b : U64} {k : ObjKindA}
    (hp : Z.th p = some k) (hne : k ≠ .cnode 0) (hlo : p.val ≤ b.val) (hhi : b.val < p.val + k.size) :
    b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val := by
  have h := H.place.ks p k hp (fun irq => hne (H.place.irqK hp irq))
  omega

private theorem typedWordOffSc (H : SchedSRN st Z m κ s σ) {p b : U64} {k : ObjKindA}
    (hp : Z.th p = some k) (hlo : p.val ≤ b.val) (hhi : b.val < p.val + k.size) :
    ¬ ScFootA Z.C m σ b := by
  intro h
  have hd := H.scp.th_out h hp
  omega

private theorem schedReadOff (H : SchedSRN st Z m κ s σ) {b : U64}
    (hK : b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val)
    (hS : ¬ ScFootA Z.C m σ b)
    (hT : ∀ u ∈ Z.T, ∀ off : U64, off.val < 4096 →
      (off = 3520#u64 ∨ off = 3448#u64 ∨ off = 3432#u64 ∨ off = 3464#u64 ∨
        off = 3592#u64 ∨ off = 3480#u64 ∨ off = 3488#u64) → b ≠ wa u off) :
    ¬ SReadA st Z m s σ b := by
  have hk (off : U64) (ho : off.val < ksSizeA) : b ≠ wa (L.ksb s) off := by
    intro eq
    have hfit := H.ksFit
    have hv : (wa (L.ksb s) off).val = (L.ksb s).val + off.val := by rw [wa_valm]; omega
    rw [eq, hv] at hK
    omega
  rintro (⟨c, hc, off, ho, rfl⟩ | e | e | ⟨u, hu, off, hoff, e⟩ | h)
  · have he := H.node_in hc ho
    omega
  · exact hk 8#u64 (by decide) e
  · exact hk 16#u64 (by decide) e
  · apply hT u hu off _ hoff e
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact hS h

private theorem otherWordOffSched (H : SchedSRN st Z m κ s σ) {p b : U64} {len : Nat}
    (hp : Z.th p = some (.other len)) (hlo : p.val ≤ b.val) (hhi : b.val < p.val + len) :
    (¬ SReadA st Z m s σ b) ∧ (¬ MWrA (st := st) Z m σ s b) := by
  have hK := typedWordOffStateBlock H hp (by intro e; cases e) hlo hhi
  have hS := typedWordOffSc H hp hlo hhi
  have hT : ∀ t ∈ Z.T, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
    intro t ht
    have hty := (H.thT t).2 ht
    have hne : p ≠ t := by
      rintro rfl
      rw [hty] at hp
      cases hp
    have h := H.place.apart p t (.other len) .tcb hp hty hne
    change p.val + len ≤ t.val ∨ t.val + 4096 ≤ p.val at h
    omega
  refine ⟨schedReadOff H hK hS ?_, H.not_mwr hS hT hK⟩
  intro t ht off hof _ eq
  have h := hT t ht
  rw [eq, Notif.tfield_val (H.core.tcbs t ht) hof] at h
  omega

private theorem tcbFieldOffDistinct (H : SchedSRN st Z m κ s σ) {t b : U64} (ht : t ∈ Z.T)
    (hlo : t.val ≤ b.val) (hhi : b.val < t.val + 4096) {u off : U64} (hu : u ∈ Z.T)
    (hof : off.val < 4096) (hd : b.val - t.val ≠ off.val) : b ≠ wa u off := by
  intro eq
  have hev := congrArg UScalar.val eq
  rw [Notif.tfield_val (H.core.tcbs u hu) hof] at hev
  by_cases htu : t = u
  · subst u
    omega
  · have h := H.place.apart t u .tcb .tcb ((H.thT t).2 ht) ((H.thT u).2 hu) htu
    change t.val + 4096 ≤ u.val ∨ u.val + 4096 ≤ t.val at h
    omega

private theorem tcbFieldOffRead (H : SchedSRN st Z m κ s σ) {t b : U64} (ht : t ∈ Z.T)
    (hlo : t.val ≤ b.val) (hhi : b.val < t.val + 4096)
    (hoff : ∀ k : Nat, k = 3520 ∨ k = 3448 ∨ k = 3432 ∨ k = 3464 ∨ k = 3592 ∨ k = 3480 ∨ k = 3488 →
      b.val - t.val ≠ k) : ¬ SReadA st Z m s σ b := by
  have hty := (H.thT t).2 ht
  refine schedReadOff H (typedWordOffStateBlock H hty (by decide) hlo hhi) (typedWordOffSc H hty hlo hhi) ?_
  intro u hu off ho hd
  apply tcbFieldOffDistinct H ht hlo hhi hu ho
  apply hoff
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem tcbFieldOffWrite (H : SchedSRN st Z m κ s σ) {t b : U64} (ht : t ∈ Z.T)
    (hlo : t.val ≤ b.val) (hhi : b.val < t.val + 4096)
    (hoff : ∀ k : Nat, k = 3464 ∨ k = 3480 ∨ k = 3488 ∨ k = 3592 → b.val - t.val ≠ k) :
    ¬ MWrA (st := st) Z m σ s b := by
  have hty := (H.thT t).2 ht
  refine not_mwrA (typedWordOffSc H hty hlo hhi) ?_ (typedWordOffStateBlock H hty (by decide) hlo hhi)
  intro u hu
  exact ⟨tcbFieldOffDistinct H ht hlo hhi hu (off := 3464#u64) (by decide) (hoff _ (by decide)),
    tcbFieldOffDistinct H ht hlo hhi hu (off := 3480#u64) (by decide) (hoff _ (by decide)),
    tcbFieldOffDistinct H ht hlo hhi hu (off := 3488#u64) (by decide) (hoff _ (by decide)),
    tcbFieldOffDistinct H ht hlo hhi hu (off := 3592#u64) (by decide) (hoff _ (by decide))⟩

/-- Scheduler writes leave the bound VCPU word untouched. -/
theorem vcpuWordOffMcsA (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) :
    ¬ MWrA (st := st) Z m σ s (wa t 3664#u64) := by
  have hv : (wa t 3664#u64).val = t.val + 3664 :=
    Notif.tfield_val (H.core.tcbs t ht) (K := 3664#u64) (by decide)
  exact tcbFieldOffWrite H ht (by rw [hv]; omega) (by rw [hv]; omega) (by rw [hv]; omega)

private theorem notifFootOffWrite {N : Set U64} (H : SchedSRN st Z m κ s σ)
    (hN : ∀ n ∈ N, Z.th n = some (.other 64)) {b : U64} (hb : Notif.NFoot N Z.T b) :
    ¬ MWrA (st := st) Z m σ s b := by
  rcases hb with ⟨n, hn, hlo, hhi⟩ | ⟨t, ht, h⟩
  · exact (otherWordOffSched H (hN n hn) hlo (by omega)).2
  have hval : b.val = t.val + 3328 ∨ b.val = t.val + 3336 ∨ b.val = t.val + 256 ∨
      b.val = t.val + 3448 ∨ b.val = t.val + 3496 ∨ b.val = t.val + 3504 := by
    rcases h with h | h | h | h | h | h <;>
      rw [h] <;>
      simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
        Notif.prevEp_eq] <;>
      rw [Notif.tfield_val (H.core.tcbs t ht)] <;> simp
  exact tcbFieldOffWrite H ht (by omega) (by omega) (by intro k hk; omega)

private theorem notifWriteOffRead {N : Set U64} (H : SchedSRN st Z m κ s σ)
    (hN : ∀ n ∈ N, Z.th n = some (.other 64)) {b : U64} (hb : Notif.NWrite N Z.T b) :
    ¬ SReadA st Z m s σ b := by
  rcases hb with ⟨n, hn, hlo, hhi⟩ | ⟨t, ht, h⟩
  · exact (otherWordOffSched H (hN n hn) hlo (by omega)).1
  have hval : b.val = t.val + 3328 ∨ b.val = t.val + 3336 ∨ b.val = t.val + 256 ∨
      b.val = t.val + 3496 ∨ b.val = t.val + 3504 ∨ b.val = t.val + 3376 := by
    rcases h with h | h | h | h | h | h <;>
      rw [h] <;>
      (try simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.nextEp_eq, Notif.prevEp_eq]) <;>
      rw [Notif.tfield_val (H.core.tcbs t ht)] <;> simp
  exact tcbFieldOffRead H ht (by omega) (by omega) (by intro k hk; omega)

theorem endpFootOffWrite {N E R : Set U64} {Bf : Set (U64 × Word)} (H : SchedSRN st Z m κ s σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) {b : U64} (hb : EFoot Z.T E R Bf b) :
    ¬ MWrA (st := st) Z m σ s b := by
  rcases hb with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨t, ht, h | h⟩ | h
  · exact (otherWordOffSched H (P.endpoint e he) (by omega) (by omega)).2
  · exact (otherWordOffSched H (P.reply r hr) (by omega) (by omega)).2
  · obtain ⟨hlo, hoff⟩ := h
    unfold TOffN at hoff
    exact tcbFieldOffWrite H ht hlo (by omega) (by intro k hk; omega)
  · unfold TL at h
    exact tcbFieldOffWrite H ht (by omega) (by omega) (by intro k hk; omega)
  · obtain ⟨p, len, hp, hlo, hhi⟩ := P.buffer b h
    exact (otherWordOffSched H hp hlo hhi).2

theorem endpWriteOffRead {N E R : Set U64} {Bf : Set (U64 × Word)} (H : SchedSRN st Z m κ s σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) {b : U64} (hb : EWrite Z.T E R Bf b) :
    ¬ SReadA st Z m s σ b := by
  rcases hb with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨t, ht, h | h⟩ | h
  · exact (otherWordOffSched H (P.endpoint e he) (by omega) (by omega)).1
  · exact (otherWordOffSched H (P.reply r hr) (by omega) (by omega)).1
  · obtain ⟨hlo, hoff⟩ := h
    unfold TWOffN at hoff
    exact tcbFieldOffRead H ht hlo (by omega) (by intro k hk; omega)
  · unfold TL at h
    exact tcbFieldOffRead H ht (by omega) (by omega) (by intro k hk; omega)
  · obtain ⟨p, len, hp, hlo, hhi⟩ := P.buffer b h
    exact (otherWordOffSched H hp hlo hhi).1

/-- A word in a placed reply object is separate from scheduler reads and writes. -/
theorem replyWordOffSchedA {N E R : Set U64} {Bf : Set (U64 × Word)} (H : SchedSRN st Z m κ s σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) {r b : U64} (hr : r ∈ R)
    (hlo : r.val ≤ b.val) (hhi : b.val < r.val + 32) :
    (¬ SReadA st Z m s σ b) ∧ (¬ MWrA (st := st) Z m σ s b) :=
  otherWordOffSched H (P.reply r hr) hlo hhi

end Placement

section Scheduler
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- IPC scheduler steps can change the ready and release queue ghosts. -/
abbrev IpcSchedRelA (st : machine.Store S) [LawfulStore st] (Z : XSetsA) (m : McState) (κ : U64 → U64)
    (s : S) (σ : State Unit) : Prop :=
  ∃ Q R, SchedSRA st { Z with Q := Q, R := R } m κ s σ

private theorem notifStateWords {N T : Set U64} {s : S} {σ : State Unit}
    (h : Notif.NtfnStateRel N T (L.mem s) σ) : StEqA T (L.mem s) σ :=
  fun _ ht _ hx => (h.at_tcb ht hx).st

private theorem endpStateWords {T E R : Set U64} {Bf : Set (U64 × Word)} {s : S} {σ : State Unit}
    (h : EpStateRel T E R Bf (L.mem s) σ) : StEqA T (L.mem s) σ :=
  fun _ ht _ hx => (h.at_tcb ht hx).st

theorem notifScWord {N T : Set U64} {m : McState} {s : S} {σ : State Unit}
    {n : U64} (hn : n ∈ N) (h : Notif.NtfnStateRel N T (L.mem s) σ)
    (hI : ScInvA m σ) (hc : m.curCore < fl4A64Platform.numNodes) : NtfnScEqA m n (L.mem s) σ := by
  obtain ⟨x, hx, hrel⟩ := h.ntfn n hn
  refine ⟨x, hx, ?_⟩
  have h := hrel.sc
  change x.ntfnSc = Notif.optRef (L.mem s (nScSc n)) at h
  by_cases h0 : L.mem s (nScSc n) = 0#u64
  · simpa [optScA, h0, Notif.optRef] using h
  · have hnIdle : specPtr (L.mem s (nScSc n)) ≠ m.idleScOf m.curCore := by
      intro e
      exact hI.ntfnIdleOf _ _ hx _ hc (h.trans (by simp [Notif.optRef, h0, e]))
    simpa [optScA, scRenA, Notif.optRef, h0, hnIdle] using h

private theorem notifKView {σ σ' : State Unit} (h : SKeepA σ σ') : Notif.KView σ σ' := by
  refine ⟨fun p x hx => h.obj p _ hx (by intro _ _ e; cases e) (by intro _ e; cases e), ?_⟩
  intro p x hx
  obtain ⟨y, hy, sc, rfl⟩ := h.tcb p x hx
  exact ⟨_, hy, rfl, rfl, rfl⟩

private theorem endpKView {σ σ' : State Unit} (h : SKeepA σ σ')
    (hmem : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) : KView σ σ' := by
  refine ⟨fun p x hx => h.obj p _ hx (by intro _ _ e; cases e) (by intro _ e; cases e), ?_, ?_, hmem⟩
  · intro p x hx
    exact ⟨x, h.obj p _ hx (by intro _ _ e; cases e) (by intro _ e; cases e), rfl⟩
  · intro p x hx
    obtain ⟨y, hy, sc, rfl⟩ := h.tcb p x hx
    exact ⟨_, hy, rfl, rfl, rfl, rfl, rfl⟩

/-- The concrete and spec frames on an MCS step preserve the endpoint relation. -/
theorem epFrameOfMcsA {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64}
    {Bf : Set (U64 × Word)} {s s' : S} {σ σ' : State Unit}
    (H : SchedSRN st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf)
    (F : MFrA (st := st) Z m s s' σ σ') (hm : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) :
    FootEq Z.T E R Bf (L.mem s) (L.mem s') ∧ KView σ σ' :=
  ⟨fun b ha hb => F.wr.mem_eq ha (endpFootOffWrite H P hb), endpKView F.keep hm⟩

/-- An unqueued receiver may return its bound notification's SC before endpoint dispatch. -/
theorem maybeReturnIpcA {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64}
    {Bf : Set (U64 × Word)} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf)
    (PE : EPlaced Z.T E R Bf) (PN : Notif.NPlaced Z.T N) (hc : m.curCore < fl4A64Platform.numNodes)
    (HN : Notif.NtfnStateRel N Z.T (L.mem s) σ) (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    {n t : U64} (hn : n ∈ N) (ht : t ∈ Z.T) (hq : specPtr t ∉ σ.releaseQueue) :
    notification.maybe_return_sched_context st s n t ⦃ s' => ∃ σ' Q,
      maybeReturnSc (Z := Unit) (specPtr n) (specPtr t) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q } m κ s' σ' ∧
      Notif.NtfnStateRel N Z.T (L.mem s') σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
      MFrA (st := st) Z m s s' σ σ' ⦄ := by
  refine WP.spec_mono (maybe_return_unqueuedA H (endpStateWords HE) ht (notifScWord hn HN H.inv hc) hq) ?_
  rintro s' ⟨σ', Q, h, H', F⟩
  have hm := maybeReturnKeepsUserMemory (specPtr n) (specPtr t) σ σ' () (by rw [h]; exact Set.mem_singleton _)
  have frames := epFrameOfMcsA H.toSchedSRN P F hm
  have fn : Notif.FootEq N Z.T (L.mem s) (L.mem s') := fun b ha hb =>
    F.wr.mem_eq ha (notifFootOffWrite H.toSchedSRN P.notification hb)
  exact ⟨σ', Q, h, H', HN.frame PN fn (notifKView F.keep), HE.frame PE frames.1 frames.2, F⟩

theorem completeTailFromSched {Z : XSetsA} {m : McState} {κ : U64 → U64} {N : Set U64}
    {s : S} {σ : State Unit} {t n : U64} (H : SchedSRA st Z m κ s σ) (a : A)
    (hP : Notif.NPlaced Z.T N) (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hRN : Notif.NtfnStateRel N Z.T (L.mem s) σ) (ht : t ∈ Z.T) (hn : n ∈ N) (hN : Z.th n = some (.other 64))
    (hq : Notif.NotQueued σ (specPtr t)) (hr : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → runnable x.tcbState = true)
    (hon : L.mem s (affA t) = L.cpu s) (hd : DonLocalA (st := st) Z.C s n) :
    Notif.rustCompleteTail st ar s a t n ⦃ r => r.2 = a ∧ ∃ σ' R',
      Notif.specCompleteTail (specPtr t) (specPtr n) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with R := R' } m κ r.1 σ' ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  have ha := hP.ntfn n hn
  have hfield : (nScSc n).val = n.val + 32 := by
    unfold nScSc layout.ntfn.SC
    exact Notif.nfield_val ha (by decide)
  have hal : Aligned (nScSc n) := by unfold Aligned; rw [hfield]; have := ha.align; omega
  have hS : ¬ ScFootA Z.C m σ (nScSc n) := fun h => by
    have e := H.scp.th_out h hN
    change (nScSc n).val < n.val ∨ n.val + 64 ≤ (nScSc n).val at e
    omega
  have hT : ∀ u ∈ Z.T, (nScSc n).val < u.val ∨ u.val + 4096 ≤ (nScSc n).val := by
    intro u hu
    have e := hP.disj n hn u hu
    omega
  have hK : (nScSc n).val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ (nScSc n).val := by
    have irq : ¬ IrqNodeA (L.ksb s) n := fun h => by
      have he := H.place.irqK hN h
      cases he
    have e := H.place.ks n (.other 64) hN irq
    change n.val + 64 ≤ (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ n.val at e
    omega
  exact complete_tail_frameA H a hmb ht hon (notifScWord hn hRN H.inv hc)
    (notifStateWords hRN) hq.1 hq.2 hr hd hal hS hT hK

/-- Carry both IPC frames through the concrete MCS completion tail at the scheduler relation. -/
theorem completeTailFrameA_of_sched {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64}
    {Bf : Set (U64 × Word)} (hP : IPlacedA N Z.T E R Bf) (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hN : ∀ n ∈ N, Z.th n = some (.other 64))
    (hnf : ∀ Q R s σ, SchedSRA st { Z with Q := Q, R := R } m κ s σ →
      ∀ b, Notif.NFoot N Z.T b → ¬ MWrA (st := st) Z m σ s b)
    (hef : ∀ Q R' s σ, SchedSRA st { Z with Q := Q, R := R' } m κ s σ →
      ∀ b, EFoot Z.T E R Bf b → ¬ MWrA (st := st) Z m σ s b) :
    Notif.CompleteTailFrameA st ar N Z.T (IpcSchedRelA st Z m κ) (DonLocalA (st := st) Z.C)
      (fun s σ => EpStateRel Z.T E R Bf (L.mem s) σ) := by
  rintro s a σ t n hRN ⟨Q, R', H⟩ ht hn hq hr hon hd hRE
  refine WP.spec_mono (completeTailFromSched H a hP.n hc (hmb a) hRN ht hn (hN n hn) hq hr hon hd) ?_
  rintro r ⟨_, σ', R'', hstep, H', F⟩
  have hm : ((), σ') ∈ (Notif.specCompleteTail (specPtr t) (specPtr n) σ).1 := by
    rw [hstep]
    exact Set.mem_singleton _
  have hNf : Notif.FootEq N Z.T (L.mem s) (L.mem r.1) := fun b ha hb =>
    F.wr.mem_eq ha (hnf Q R' s σ H b hb)
  have hEf : FootEq Z.T E R Bf (L.mem s) (L.mem r.1) := fun b ha hb =>
    F.wr.mem_eq ha (hef Q R' s σ H b hb)
  exact ⟨by rw [hstep]; simp, σ', hm, hNf, notifKView F.keep, ⟨Q, R'', H'⟩,
    hRE.frame hP.e hEf (endpKView F.keep (completeTailKeepsUserMemory _ _ σ σ' () hm))⟩


/-- The notification stability and blocking laws are the scheduler's own invariant laws. -/
theorem schedHypsA_of_sched {Z : XSetsA} {m : McState} {κ : U64 → U64} {N : Set U64}
    (hOff : ∀ Q R s σ, SchedSRA st { Z with Q := Q, R := R } m κ s σ →
      ∀ b, Notif.NWrite N Z.T b → ¬ SReadA st Z m s σ b) :
    Notif.SchedHypsA st N Z.T (IpcSchedRelA st Z m κ) := by
  constructor
  · rintro s s' σ σ' ⟨Q, R, H⟩ hw hs hb
    exact ⟨Q, R, H.stable hw (hOff Q R s σ H) (notifSchedStep hs) hb⟩
  · rintro s σ t x ⟨Q, R, H⟩ hk hb
    exact H.notQueued hk hb
  · rintro s s' σ σ' t ⟨Q, R, H⟩ hnq hrib _ _ hw hs hk
    exact ⟨Q, R, H.block hw (hOff Q R s σ H) (notifSchedStep hs) hnq hrib hk⟩

theorem swAction {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) :
    MWrA (st := st) Z m σ s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :=
  Or.inr (Or.inl (H.node_sks H.sch.cpuCs (by simp [layout.node.SCHED_ACTION])))

private theorem notifTailResult {Z : XSetsA} {m : McState} {κ : U64 → U64} {N : Set U64}
    {s s' : S} {σ σ' : State Unit} {op : SMonad Unit Unit}
    (hs : op σ = ({((), σ')}, False)) (hSR : IpcSchedRelA st Z m κ s' σ')
    (hw : WritesIn st s s' (MWrA (st := st) Z m σ s)) (keep : SKeepA σ σ') (hOff : ∀ b, Notif.NFoot N Z.T b → ¬ MWrA (st := st) Z m σ s b) :
    ¬ (op σ).2 ∧ ∃ σ₁, ((), σ₁) ∈ (op σ).1 ∧ Notif.FootEq N Z.T (L.mem s) (L.mem s') ∧
      Notif.KView σ σ₁ ∧ IpcSchedRelA st Z m κ s' σ₁ := by
  rw [hs]
  exact ⟨by simp, σ', Set.mem_singleton _, fun b ha hb => hw.mem_eq ha (hOff b hb),
    notifKView keep, hSR⟩

private theorem endpTailResult {Z : XSetsA} {m : McState} {κ : U64 → U64} {E R : Set U64}
    {Bf : Set (U64 × Word)} {s s' : S} {σ σ' : State Unit} {op : SMonad Unit Unit}
    (hs : op σ = ({((), σ')}, False)) (hSR : IpcSchedRelA st Z m κ s' σ')
    (hw : WritesIn st s s' (MWrA (st := st) Z m σ s)) (keep : SKeepA σ σ') (hOff : ∀ b, EFoot Z.T E R Bf b → ¬ MWrA (st := st) Z m σ s b)
    (hm : KeepsUserMemory op) :
    ¬ (op σ).2 ∧ ∃ σ₁, ((), σ₁) ∈ (op σ).1 ∧ FootEq Z.T E R Bf (L.mem s) (L.mem s') ∧
      KView σ σ₁ ∧ IpcSchedRelA st Z m κ s' σ₁ := by
  have hres : ((), σ') ∈ (op σ).1 := by rw [hs]; exact Set.mem_singleton _
  refine ⟨by rw [hs]; simp, σ', hres, fun b ha hb => hw.mem_eq ha (hOff b hb),
    endpKView keep (hm σ σ' () hres), hSR⟩

private theorem restartKeepsUserMemory (t : ObjRef) : KeepsUserMemory (specRestartTail t) := by
  unfold specRestartTail
  refine KeepsUserMemory.bind ?_ fun _ =>
    KeepsUserMemory.bind (condRefillKeepsUserMemory _ _ _) fun _ => switchKeepsUserMemory t
  unfold getTcbObjRef threadGet
  exact KeepsUserMemory.bind (KeepsUserMemory.getsThe _) fun _ => KeepsUserMemory.pure _

/-- The scheduler operations at the endpoint interface. -/
theorem schedOpsEA_of_sched {Z : XSetsA} {m : McState} {κ : U64 → U64} {E R : Set U64} {Bf : Set (U64 × Word)}
    (hRead : ∀ Q R' s σ, SchedSRA st { Z with Q := Q, R := R' } m κ s σ →
      ∀ b, EWrite Z.T E R Bf b → ¬ SReadA st Z m s σ b)
    (hWrite : ∀ Q R' s σ, SchedSRA st { Z with Q := Q, R := R' } m κ s σ →
      ∀ b, EFoot Z.T E R Bf b → ¬ MWrA (st := st) Z m σ s b) :
    SchedOpsEA st Z.T E R Bf (IpcSchedRelA st Z m κ) := by
  constructor
  · rintro s s' σ σ' ⟨Q, R', H⟩ hw hs hb
    exact ⟨Q, R', H.stable hw (hRead Q R' s σ H) (endpSchedStep hs) hb⟩
  · rintro s σ t hRel ⟨Q, R', H⟩ _
    refine WP.spec_mono (schedule_tcb_refinesA H t (endpStateWords hRel)) ?_
    rintro s' ⟨hw, H'⟩
    exact ⟨fun b hb hf => hw.mem_eq hb (fun eq => hWrite Q R' s σ H b hf (eq.symm ▸ swAction (Z := { Z with Q := Q, R := R' }) H)),
      ⟨Q, R', H'⟩⟩
  · rintro s σ t x hRel ⟨Q, R', H⟩ ht hk hr _ hon hq
    refine WP.spec_mono (restart_tail_localA H ht hk hr hon (endpStateWords hRel) hq.2) ?_
    rintro s' ⟨σ', Q', hs, H', F⟩
    exact endpTailResult hs ⟨Q', R', H'⟩ F.wr F.keep (hWrite Q R' s σ H) (restartKeepsUserMemory _)
  · rintro s σ hRel ⟨Q, R', H⟩
    refine WP.spec_mono (reschedule_required_refinesA H (endpStateWords hRel)) ?_
    rintro s' ⟨σ', Q', hs, hk, _, hw, H'⟩
    exact endpTailResult hs ⟨Q', R', H'⟩ (hw.mono (fun _ e => Or.inr e)) (SKeepA.of_kheap hk) (hWrite Q R' s σ H) rescheduleKeepsUserMemory
  · rintro s σ t x ⟨Q, R', H⟩ hk hr
    exact H.rd t x hk hr
  · rintro s s' σ σ' ⟨Q, R', H⟩ ⟨Q', R'', H'⟩
    exact H.coreKeepA H' rfl
  · rintro s σ t x ⟨Q, R', H⟩ hk hr
    exact H.notQueued hk hr
  · rintro s s' σ σ' t ⟨Q, R', H⟩ hnq hrib _ _ hw hs hk
    exact ⟨Q, R', H.block hw (hRead Q R' s σ H) (endpSchedStep hs) hnq hrib hk⟩
  · rintro s σ t x _ ⟨Q, R', H⟩ ht hk hr _
    refine WP.spec_mono (unblock_sporadic_blockedA H ht hk hr) ?_
    rintro s' ⟨σ', hs, H', F⟩
    have hm : ((), σ') ∈ (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ).1 := by
      rw [hs]
      exact Set.mem_singleton _
    exact ⟨σ', hs, fun b hb hf => F.wr.mem_eq hb (hWrite Q R' s σ H b hf),
      endpKView F.keep (condRefillKeepsUserMemory _ _ _ _ _ _ hm), ⟨Q, R', H'⟩⟩
  · rintro s σ t x hRel ⟨Q, R', H⟩ ht hk hr _ hon _
    refine WP.spec_mono (switch_to_runA H ht hk hr hon (endpStateWords hRel)) ?_
    rintro s' ⟨σ', Q', hs, H', F⟩
    exact endpTailResult hs ⟨Q', R', H'⟩ F.wr F.keep (hWrite Q R' s σ H) (switchKeepsUserMemory _)


/-- The notification scheduler interface using the same scheduler relation as the endpoint interface. -/
theorem schedOpsA_of_sched {Z : XSetsA} {m : McState} {κ : U64 → U64} {N : Set U64}
    (hP : Notif.NPlaced Z.T N) (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hN : ∀ n ∈ N, Z.th n = some (.other 64))
    (hWrite : ∀ Q R s σ, SchedSRA st { Z with Q := Q, R := R } m κ s σ →
      ∀ b, Notif.NFoot N Z.T b → ¬ MWrA (st := st) Z m σ s b) :
    Notif.SchedOpsA st ar N Z.T (IpcSchedRelA st Z m κ) (DonLocalA (st := st) Z.C) := by
  constructor
  · rintro s σ t hRel ⟨Q, R, H⟩ _
    refine WP.spec_mono (schedule_tcb_refinesA H t (notifStateWords hRel)) ?_
    rintro s' ⟨hw, H'⟩
    exact ⟨fun b hb hf => hw.mem_eq hb (fun eq => hWrite Q R s σ H b hf (eq.symm ▸ swAction (Z := { Z with Q := Q, R := R }) H)),
      ⟨Q, R, H'⟩⟩
  · rintro s a σ t n x hRel ⟨Q, R, H⟩ ht hn hk hrun hq hon hd
    have hr : ∀ y, σ.kheap (specPtr t) = some (.tcb y) → runnable y.tcbState = true := by
      intro y hy
      rw [hk] at hy
      cases hy
      rw [hrun]
      rfl
    refine WP.spec_mono (wake_tail_frameA H a (hmb a) ht hon (notifScWord hn hRel H.inv hc)
      (notifStateWords hRel) hq.1 hq.2 hr hd) ?_
    rintro r ⟨_, σ', Q', R', hs, H', F⟩
    exact notifTailResult hs ⟨Q', R', H'⟩ F.wr F.keep (hWrite Q R s σ H)
  · rintro s a σ t n hRel ⟨Q, R, H⟩ ht hn hq hr hon hd
    refine WP.spec_mono (recv_tail_frameA H a (hmb a) ht hon (notifScWord hn hRel H.inv hc)
      (notifStateWords hRel) hq.1 hq.2 hr hd) ?_
    rintro r ⟨_, σ', R', hs, H', F⟩
    exact notifTailResult hs ⟨Q, R', H'⟩ F.wr F.keep (hWrite Q R s σ H)
  · rintro s a σ t n hRel ⟨Q, R, H⟩ ht hn hq hr hon hd
    refine WP.spec_mono (completeTailFromSched H a hP hc (hmb a) hRel ht hn (hN n hn) hq hr hon hd) ?_
    rintro r ⟨_, σ', R', hs, H', F⟩
    exact notifTailResult hs ⟨Q, R', H'⟩ F.wr F.keep (hWrite Q R s σ H)
  · rintro s _ σ t n hRel ⟨Q, R, H⟩ ht hn _ hb _
    obtain ⟨_, y, _, hy, _, hnr⟩ := hb.2.2.2.2.2
    have hrun : ∀ z, σ.kheap (specPtr t) = some (.tcb z) → runnable z.tcbState = false := by
      intro z hz
      rw [hy] at hz
      cases hz
      exact hnr
    refine WP.spec_mono (maybe_return_frameA H (notifStateWords hRel) ht (notifScWord hn hRel H.inv hc) hrun) ?_
    rintro s' ⟨σ', Q', hs, H', hw, hk, _⟩
    exact notifTailResult hs ⟨Q', R, H'⟩ hw hk (hWrite Q R s σ H)
  · rintro s σ t x hRel ⟨Q, R, H⟩ ht hk hr _ hon hq
    have hrun : ∀ z, σ.kheap (specPtr t) = some (.tcb z) → runnable z.tcbState = true := by
      intro z hz
      rw [hk] at hz
      cases hz
      rw [hr]
      rfl
    refine WP.spec_mono (restart_tail_frameA H ht hon hrun (notifStateWords hRel) hq.2) ?_
    rintro s' ⟨σ', Q', hs, H', F⟩
    exact notifTailResult hs ⟨Q', R, H'⟩ F.wr F.keep (hWrite Q R s σ H)
  · rintro s σ hRel ⟨Q, R, H⟩
    refine WP.spec_mono (reschedule_required_refinesA H (notifStateWords hRel)) ?_
    rintro s' ⟨σ', Q', hs, hk, _, hw, H'⟩
    exact notifTailResult hs ⟨Q', R, H'⟩ (hw.mono (fun _ e => Or.inr e)) (SKeepA.of_kheap hk) (hWrite Q R s σ H)
  · rintro s s' σ σ' ⟨Q, R, H⟩ ⟨Q', R', H'⟩
    exact H.coreKeepA H' rfl
  · rintro s s' σ σ' n _ _ _ ⟨Q, R, H⟩ ⟨Q', R', H'⟩ hn hd
    exact H.donLocalKeepA H' rfl hn hd

end Scheduler

/-- The idle TCBs on every platform core exist and have no fault. -/
def IdleNoFaultA (m : McState) (σ : State Unit) : Prop :=
  ∀ c < fl4A64Platform.numNodes, ∃ x, σ.kheap (m.idleThreadOf c) = some (.tcb x) ∧ x.tcbFault = none

theorem IdleNoFaultA.notIdle {m : McState} {σ : State Unit} (hi : IdleNoFaultA m σ)
    {t : ObjRef} {x : Tcb} {b : Word} (hk : σ.kheap t = some (.tcb x)) (hf : x.tcbFault = some (.timeout b)) :
    ∀ c < fl4A64Platform.numNodes, t ≠ m.idleThreadOf c := by
  intro c hc e
  obtain ⟨xi, hki, hfi⟩ := hi c hc
  rw [e, hki] at hk
  cases hk
  rw [hfi] at hf
  cases hf

/-- The MCS heap frame keeps every idle TCB's fault field. -/
theorem IdleNoFaultA.of_skeep {m : McState} {σ σ' : State Unit} (hi : IdleNoFaultA m σ)
    (hkeep : SKeepA σ σ') : IdleNoFaultA m σ' := by
  intro c hc
  obtain ⟨x, hx, hf⟩ := hi c hc
  obtain ⟨y, hy, sc, rfl⟩ := hkeep.tcb _ x hx
  exact ⟨_, hy, hf⟩

/-- The timeout-update field at the scheduler relation, with the non-idle fact supplied by its caller. -/
theorem timeoutScOpA_of_sched {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {E R : Set U64} {Bf : Set (U64 × Word)}
    (hscOut : ∀ s σ, SchedSRA st Z m κ s σ → ∀ a, EFoot Z.T E R Bf a → ¬ ScFootA Z.C m σ a)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    TimeoutScOpA st ar Z.T E R Bf (SchedSRA st Z m κ)
      (fun t => ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c) := by
  constructor
  intro s a σ t _ H ht hni h0
  have hname := H.scName_of_notIdle ht h0 hni
  obtain ⟨_, hup⟩ := update_consumed_tcbA H a ht h0 hmax (htu a)
  refine WP.spec_mono hup ?_
  rintro r ⟨y, n, v, hky, hspec, _, hw, H'⟩
  have hwk : ∀ y2 n2, σ.kheap (specPtr (L.mem s (scA t))) = some (.schedContext y2 n2) → WritesIn st s r.2
      (fun b => (L.mem s (scA t)).val ≤ b.val ∧ b.val < (L.mem s (scA t)).val + 2 ^ (n2 + minSchedContextBits)) := by
    intro y2 n2 h2
    rw [← hname, hky] at h2
    cases h2
    exact hw
  let p := scNameA m (L.mem s (scA t))
  let σ' := updKSc σ p (.schedContext { y with scConsumed := v.bv } n)
  have hkeep : ∀ q o, σ.kheap q = some o → (∀ z k, o ≠ .schedContext z k) → σ'.kheap q = some o := by
    intro q o hq ho
    have hne : q ≠ p := by
      intro eq
      change σ.kheap p = _ at hky
      rw [eq, hky] at hq
      cases hq
      exact ho y n rfl
    simp [σ', updKSc, hne, hq]
  have hview : KView σ σ' := by
    refine ⟨?_, ?_, ?_, rfl⟩
    · exact fun q z hz => hkeep q _ hz (by intro z k e; cases e)
    · exact fun q z hz => ⟨z, hkeep q _ hz (by intro z k e; cases e), rfl⟩
    · exact fun q z hz => ⟨z, hkeep q _ hz (by intro z k e; cases e), rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨σ', ?_, ?_, hview, H', hwk⟩
  · rw [← hname]; exact hspec
  · intro w hwA hwE
    exact hw.2.2 w hwA (fun hwSc => hscOut s σ H w hwE ⟨_, H.rest.scMem t ht h0, y, n, hky, hwSc⟩)

/-- The timeout update on the scheduler relation with existential ready and release queues. -/
theorem timeoutScOpA_of_ipcSched {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {E R : Set U64} {Bf : Set (U64 × Word)}
    (hscOut : ∀ Q R' s σ, SchedSRA st { Z with Q := Q, R := R' } m κ s σ →
      ∀ a, EFoot Z.T E R Bf a → ¬ ScFootA Z.C m σ a)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    TimeoutScOpA st ar Z.T E R Bf (IpcSchedRelA st Z m κ)
      (fun t => ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c) := by
  constructor
  rintro s a σ t x ⟨Q, R', H⟩ ht hni h0
  have hop := timeoutScOpA_of_sched (st := st) (ar := ar) (Z := { Z with Q := Q, R := R' })
    (hscOut Q R') hmax htu
  refine WP.spec_mono (hop.upd s a σ t x H ht hni h0) ?_
  rintro r ⟨σ', hm, hf, hv, H', hw⟩
  exact ⟨σ', hm, hf, hv, ⟨Q, R', H'⟩, hw⟩

/-- The IPC scheduler interfaces and the active-receive frame from placed IPC objects and `SchedSRA`. -/
theorem ipcSchedOpsA {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}
    (hP : IPlacedA N Z.T E R Bf) (hp : IpcSchedPlacementA Z.th N E R Bf)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    Notif.SchedHypsA st N Z.T (IpcSchedRelA st Z m κ) ∧
    Notif.SchedOpsA st ar N Z.T (IpcSchedRelA st Z m κ) (DonLocalA (st := st) Z.C) ∧
    SchedOpsEA st Z.T E R Bf (IpcSchedRelA st Z m κ) ∧
    TimeoutScOpA st ar Z.T E R Bf (IpcSchedRelA st Z m κ)
      (fun t => ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c) ∧
    Notif.CompleteTailFrameA st ar N Z.T (IpcSchedRelA st Z m κ) (DonLocalA (st := st) Z.C)
      (fun s σ => EpStateRel Z.T E R Bf (L.mem s) σ) := by
  have hn := fun Q R s σ (H : SchedSRA st { Z with Q := Q, R := R } m κ s σ) b hb =>
    notifFootOffWrite H.toSchedSRN hp.notification (b := b) hb
  have he := fun Q R s σ (H : SchedSRA st { Z with Q := Q, R := R } m κ s σ) b hb =>
    endpFootOffWrite H.toSchedSRN hp (b := b) hb
  exact ⟨schedHypsA_of_sched (fun _ _ _ _ H _ hb => notifWriteOffRead H.toSchedSRN hp.notification hb),
    schedOpsA_of_sched hP.n hc hmb hp.notification hn,
    schedOpsEA_of_sched (fun _ _ _ _ H _ hb => endpWriteOffRead H.toSchedSRN hp hb) he,
    timeoutScOpA_of_ipcSched (fun Q R s σ H b hb hf => he Q R s σ H b hb (Or.inl hf)) hmax htu,
    completeTailFrameA_of_sched hP hc hmb hp.notification hn he⟩

/-- The concrete timeout transfer changes only the receiver's registers and the SC in the heap. -/
theorem IdleNoFaultA.of_timeout_transfer {m : McState} {σ σ' : State Unit} (hi : IdleNoFaultA m σ)
    {rcv sc : ObjRef} {xr xr' : Tcb} {y : SchedContext} {n : Nat}
    (hr : σ.kheap rcv = some (.tcb xr)) (hsc : σ.kheap sc = some (.schedContext y n))
    (hkeep : ∀ p, p ≠ rcv → p ≠ sc → σ'.kheap p = σ.kheap p)
    (hr' : σ'.kheap rcv = some (.tcb xr')) (hxr' : xr' = { xr with tcbArch := xr'.tcbArch }) :
    IdleNoFaultA m σ' := by
  intro c hc
  obtain ⟨x, hx, hf⟩ := hi c hc
  by_cases he : m.idleThreadOf c = rcv
  · rw [he, hr] at hx
    cases hx
    exact ⟨xr', he.symm ▸ hr', by rw [hxr']; exact hf⟩
  · have hs : m.idleThreadOf c ≠ sc := by
      intro eq
      rw [eq, hsc] at hx
      cases hx
    exact ⟨x, (hkeep _ he hs).trans hx, hf⟩

/-- The specification's `w0` TCBs start without faults. -/
theorem w0_idleNoFaultA {kb ib now mt : U64} {nc : Nat} (hL : BootLayA ib nc)
    (hnn : fl4A64Platform.numNodes ≤ nc) : IdleNoFaultA (bootMA ib nc) (bootSA kb ib nc now mt) := by
  intro c hc
  have hcn := lt_of_lt_of_le hc hnn
  exact ⟨_, bootKA_tcb (now := now) (mt := mt) hL hcn, rfl⟩

/-- The specification's `w1` retains the idle TCBs and their empty faults. -/
theorem w1_idleNoFaultA {kb ib now mt sl : U64} {nc : Nat} (hL : BootLayA ib nc)
    (P : Fl4ProofsA64.P1.W7.R.ST.BootWit.BootLay1 kb ib nc) (hnn : fl4A64Platform.numNodes ≤ nc) :
    IdleNoFaultA (w1MA ib nc) (w1SA kb ib nc now mt sl) := by
  intro c hc
  have hcn := lt_of_lt_of_le hc hnn
  exact ⟨_, w1KA_idle (now := now) (mt := mt) (sl := sl) hL P hcn, rfl⟩

end
end Fl4ProofsA64.P3.Endp
