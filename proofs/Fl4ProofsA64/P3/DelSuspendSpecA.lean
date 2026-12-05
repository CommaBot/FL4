/-
P3 (AArch64, delete hooks, slice "record-level `sched.suspend`"): **the spec-side post-state facts of l4v
`suspend`**, over every outcome.

* `SStepA`: the idle thread is kept; a TCB stays a TCB with its IPC buffer, and a fault-free one stays fault-free;
  an SC keeps its size and its reply list only shrinks. `suspend_sstepA`: `suspend` is an `SStepA` step.
* `suspend_invA`: `SInvXA ∧ SIdleA ∧ SActA` and "no pending switch" across `suspend`.
* `SStepA.utBufAlA`, `SStepA.idleNoFaultA`, `SStepA.stackSubA`: the record facts read off `SStepA`.

Hypotheses of `suspend_invA`: the suspended thread is not the idle thread of any core (`hti`, `hidles`; suspending
an idle thread would falsify `SIdleA`), and it is in no ready queue AFTER `suspend` (`hnq`; `SInvXA` does not say
that a thread is queued only at its own domain and priority, so this is read from the post-state heap relation).

No named premise. New module.
-/
import Fl4ProofsA64.P3.ReplyRemoveInvA
import Fl4ProofsA64.P3.DelScSpecA
import Fl4ProofsA64.P3.ReplyCancelFootA
import Fl4ProofsA64.P3.DelEpLoopA
import Fl4ProofsA64.P3.Stage3TcbSuspFrA
import Fl4ProofsA64.P3.TcbRegsContA
import Fl4ProofsA64.P3.Stage3D1bA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.EpReplyStackA

namespace Fl4ProofsA64.P3
open Aeneas Aeneas.Std Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp

noncomputable section

/-! ## The object step -/

/-- What `suspend` keeps of TCBs and SCs (module docstring). -/
structure SStepA (σ σ' : State Unit) : Prop where
  idle : σ'.idleThread = σ.idleThread
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ (y.tcbIpcBuffer = x.tcbIpcBuffer ∧ y.tcbIpcframe = x.tcbIpcframe) ∧
    (x.tcbFault = none → y.tcbFault = none)
  sc : ∀ p x n, σ.kheap p = some (.schedContext x n) → ∃ y, σ'.kheap p = some (.schedContext y n) ∧
    ∀ r ∈ y.scReplies, r ∈ x.scReplies

theorem SStepA.of_kheap {σ σ' : State Unit} (hi : σ'.idleThread = σ.idleThread) (hk : σ'.kheap = σ.kheap) :
    SStepA σ σ' :=
  ⟨hi, fun _ x h => ⟨x, by rw [hk]; exact h, ⟨rfl, rfl⟩, id⟩, fun _ x _ h => ⟨x, by rw [hk]; exact h, fun _ a => a⟩⟩

instance : PreO SStepA :=
  ⟨fun _ => SStepA.of_kheap rfl rfl, fun {a b c} h1 h2 => by
    refine ⟨h2.idle.trans h1.idle, fun p x h => ?_, fun p x n h => ?_⟩
    · obtain ⟨y, hy, e, f⟩ := h1.tcb p x h
      obtain ⟨z, hz, e', f'⟩ := h2.tcb p y hy
      exact ⟨z, hz, ⟨e'.1.trans e.1, e'.2.trans e.2⟩, fun g => f' (f g)⟩
    · obtain ⟨y, hy, s⟩ := h1.sc p x n h
      obtain ⟨z, hz, s'⟩ := h2.sc p y n hy
      exact ⟨z, hz, fun r hr => s r (s' r hr)⟩⟩

theorem SStepA.updTcb {σ : State Unit} {p : ObjRef} {x y : Tcb} (hk : σ.kheap p = some (.tcb x))
    (hb : y.tcbIpcBuffer = x.tcbIpcBuffer ∧ y.tcbIpcframe = x.tcbIpcframe) (hf : x.tcbFault = none → y.tcbFault = none) :
    SStepA σ { σ with kheap := Function.update σ.kheap p (some (.tcb y)) } := by
  refine ⟨rfl, fun q z h => ?_, fun q z n h => ?_⟩
  · by_cases e : q = p
    · subst e
      rw [hk] at h; cases h
      exact ⟨y, Function.update_self _ _ _, hb, hf⟩
    · exact ⟨z, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne e]; exact h, ⟨rfl, rfl⟩, id⟩
  · have e : q ≠ p := fun e => by rw [e, hk] at h; cases h
    exact ⟨z, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne e]; exact h, fun _ a => a⟩

theorem SStepA.updSc {σ : State Unit} {p : ObjRef} {x y : SchedContext} {k : Nat}
    (hk : σ.kheap p = some (.schedContext x k)) (hs : ∀ r ∈ y.scReplies, r ∈ x.scReplies) :
    SStepA σ { σ with kheap := Function.update σ.kheap p (some (.schedContext y k)) } := by
  refine ⟨rfl, fun q z h => ?_, fun q z n h => ?_⟩
  · have e : q ≠ p := fun e => by rw [e, hk] at h; cases h
    exact ⟨z, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne e]; exact h, ⟨rfl, rfl⟩, id⟩
  · by_cases e : q = p
    · subst e
      rw [hk] at h; cases h
      exact ⟨y, Function.update_self _ _ _, hs⟩
    · exact ⟨z, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne e]; exact h, fun _ a => a⟩

theorem SStepA.updOther {σ : State Unit} {p : ObjRef} {o o' : KernelObject} (hk : σ.kheap p = some o)
    (ht : ∀ x, o ≠ .tcb x) (hs : ∀ x n, o ≠ .schedContext x n) :
    SStepA σ { σ with kheap := Function.update σ.kheap p (some o') } := by
  refine ⟨rfl, fun q z h => ?_, fun q z n h => ?_⟩
  · have e : q ≠ p := fun e => by rw [e, hk] at h; exact ht z (Option.some.inj h)
    exact ⟨z, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne e]; exact h, ⟨rfl, rfl⟩, id⟩
  · have e : q ≠ p := fun e => by rw [e, hk] at h; exact hs z n (Option.some.inj h)
    exact ⟨z, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne e]; exact h, fun _ a => a⟩

/-! ## The primitives -/

theorem eq_sstepA {α : Type} {m : NonDet (State Unit) α} (h : PresR (@Eq (State Unit)) m) : PresR SStepA m :=
  fun σ r hr => by rw [← h σ r hr]; exact PreO.refl σ

theorem threadSet_sstepA (f : Tcb → Tcb) (t : ObjRef)
    (hf : ∀ x, ((f x).tcbIpcBuffer = x.tcbIpcBuffer ∧ (f x).tcbIpcframe = x.tcbIpcframe) ∧
      (x.tcbFault = none → (f x).tcbFault = none)) :
    PresR SStepA (threadSet (Z := Unit) f t) := fun σ r hr => by
  obtain ⟨x, hx, e⟩ := threadSet_memA f t hr
  rw [e]
  exact SStepA.updTcb hx (hf x).1 (hf x).2

theorem updateSchedContext_sstepA (p : ObjRef) (f : SchedContext → SchedContext)
    (hf : ∀ x, ∀ r ∈ (f x).scReplies, r ∈ x.scReplies) : PresR SStepA (updateSchedContext (Z := Unit) p f) :=
  fun σ r hr => by
  obtain ⟨y, n, hy, e⟩ := updateSchedContext_memA p f hr
  rw [e]
  exact SStepA.updSc hy (hf y)

theorem setSimpleKo_sstepA {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) (v : α)
    (ht : ∀ a x, C a ≠ .tcb x) (hs : ∀ a x n, C a ≠ .schedContext x n) :
    PresR SStepA (setSimpleKo (Z := Unit) C p v) := fun σ r hr => by
  unfold setSimpleKo at hr
  obtain ⟨o, ho, hr⟩ := eqPres_mem (getObject_eqPres p) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨_, hpi, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨ko, -, e⟩ := setObject_memA hr
  have hgo : σ.kheap p = some o := by
    have ho' : (o, σ) ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := ho
    cases hk : σ.kheap p with
    | none => rw [hk] at ho'; exact absurd ho' (Set.notMem_empty _)
    | some o' =>
      rw [hk] at ho'
      have := congrArg Prod.fst (show (o, σ) = (o', σ) from ho')
      exact congrArg some this.symm
  have hn : ∃ a, C a = o := by
    have h1 := hpi.1
    unfold partialInv at h1
    split_ifs at h1 with hu
    · obtain ⟨a, ha, -⟩ := hu
      exact ⟨a, ha⟩
    · exact absurd rfl h1
  obtain ⟨a, ea⟩ := hn
  rw [e]
  exact SStepA.updOther hgo (fun x h => ht a x (ea.trans h)) (fun x n h => hs a x n (ea.trans h))

theorem getSimpleKo_sstepA {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) :
    PresR SStepA (getSimpleKo (Z := Unit) C p) := by
  refine eq_sstepA ?_
  unfold getSimpleKo
  refine PresR.bind (getObject_eqPres p) (fun _ => ?_)
  eqpres

theorem getThreadState_sstepA (t : ObjRef) : PresR SStepA (getThreadState (Z := Unit) t) := by
  unfold getThreadState
  exact eq_sstepA (threadGet_eqPres _ t)

theorem setThreadState_sstepA (t : ObjRef) (ts : ThreadState) :
    PresR SStepA (setThreadState (Z := Unit) t ts) := by
  unfold setThreadState
  refine PresR.bind (threadSet_sstepA _ t fun _ => ⟨⟨rfl, rfl⟩, id⟩) (fun _ σ r hr => ?_)
  rw [setThreadStateAct_eq] at hr
  have e : r = ((), stsAct σ t) := hr
  rw [e]
  exact SStepA.of_kheap (by unfold stsAct; split_ifs <;> rfl) (stsAct_kheap σ t)

theorem replyUnlinkTcb_sstepA (t rp : ObjRef) : PresR SStepA (replyUnlinkTcb (Z := Unit) t rp) := by
  unfold replyUnlinkTcb
  refine PresR.bind (eq_sstepA (getReply_eqPres rp)) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.assert _)) (fun _ => ?_)
  refine PresR.bind (getThreadState_sstepA t) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.assert _)) (fun _ => ?_)
  refine PresR.bind ?_ (fun _ => setThreadState_sstepA _ _)
  unfold setReplyObjRef updateSkObjRef
  exact PresR.bind (getSimpleKo_sstepA _ _) (fun _ =>
    setSimpleKo_sstepA _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h))

theorem tcbEpDequeue_sstepA (t p : ObjRef) : PresR SStepA (tcbEpDequeue (Z := Unit) t p) := by
  unfold tcbEpDequeue
  refine PresR.bind (getSimpleKo_sstepA _ _) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.pure _)) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.assert _)) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.pure _)) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.pure _)) (fun _ => ?_)
  exact setSimpleKo_sstepA _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)

theorem tcbNtfnDequeue_sstepA (t p : ObjRef) : PresR SStepA (tcbNtfnDequeue (Z := Unit) t p) := by
  unfold tcbNtfnDequeue
  refine PresR.bind (getSimpleKo_sstepA _ _) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.pure _)) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.assert _)) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.pure _)) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.pure _)) (fun _ => ?_)
  exact setSimpleKo_sstepA _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)

theorem replyRemoveTcb_sstepA (t rp : ObjRef) : PresR SStepA (replyRemoveTcb (Z := Unit) t rp) := by
  unfold replyRemoveTcb
  refine PresR.bind (getThreadState_sstepA t) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.assert _)) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.gets _)) (fun so => ?_)
  cases so with
  | none => exact replyUnlinkTcb_sstepA _ _
  | some p =>
    dsimp only
    refine PresR.bind (eq_sstepA ?_) (fun _ => ?_)
    · unfold NonDet.liftM
      refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
      eqpres
    refine PresR.bind (eq_sstepA ?_) (fun _ => ?_)
    · unfold getReplyObjRef getSkObjRef getSimpleKo
      refine PresR.bind (PresR.bind (getObject_eqPres _) (fun _ => by eqpres)) (fun _ => ?_)
      eqpres
    refine PresR.bind (eq_sstepA (PresR.assert _)) (fun _ => ?_)
    refine PresR.bind (updateSchedContext_sstepA _ _ fun x r hr => ?_) (fun _ => ?_)
    · exact (List.takeWhile_sublist _).subset hr
    refine PresR.bind ?_ (fun _ => replyUnlinkTcb_sstepA _ _)
    unfold setReplyObjRef updateSkObjRef
    exact PresR.bind (getSimpleKo_sstepA _ _) (fun _ =>
      setSimpleKo_sstepA _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h))

theorem cancelIpc_sstepA (t : ObjRef) : PresR SStepA (cancelIpc (Z := Unit) t) := by
  have blk : ∀ (ts : ThreadState) (ro : Option ObjRef), PresR SStepA (blockedCancelIpc (Z := Unit) ts t ro) := by
    intro ts ro
    unfold blockedCancelIpc getBlockingObject
    refine PresR.bind (eq_sstepA (PresR.assertOpt _)) (fun _ => ?_)
    refine PresR.bind (tcbEpDequeue_sstepA _ _) (fun _ => ?_)
    cases ro with
    | none =>
      show PresR SStepA (setThreadState t .inactive)
      exact setThreadState_sstepA _ _
    | some r =>
      show PresR SStepA (replyUnlinkTcb t r >>= fun _ => setThreadState t .inactive)
      exact PresR.bind (replyUnlinkTcb_sstepA _ _) (fun _ => setThreadState_sstepA _ _)
  unfold cancelIpc
  refine PresR.bind (getThreadState_sstepA t) (fun ts => ?_)
  refine PresR.bind (threadSet_sstepA _ t fun _ => ⟨⟨rfl, rfl⟩, fun _ => rfl⟩) (fun _ => ?_)
  cases ts <;> dsimp only <;> try exact PresR.pure _
  all_goals first
    | exact blk _ _
    | exact replyRemoveTcb_sstepA _ _
    | exact PresR.bind (tcbNtfnDequeue_sstepA _ _) (fun _ => setThreadState_sstepA _ _)

theorem asUser_memA {α : Type} (t : ObjRef) (f : UserMonad α) {σ : State Unit} {r : α × State Unit}
    (hr : r ∈ (asUser (Z := Unit) t f σ).1) :
    ∃ x uc, σ.kheap t = some (.tcb x) ∧ r.2 = { σ with kheap := (Function.update σ.kheap t
      (some (.tcb { x with tcbArch := archTcbContextSet uc x.tcbArch }))) } := by
  unfold asUser at hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨uc, huc, hr⟩ := eqPres_mem (PresR.pure _) hr
    obtain ⟨w, hw, hr⟩ := mem_bindA.1 hr
    have ew : w.2 = σ := hw.2
    rw [ew] at hr
    obtain ⟨nt, hnt, hr⟩ := eqPres_mem (PresR.pure _) hr
    have en : nt = { x with tcbArch := archTcbContextSet w.1.2 x.tcbArch } := congrArg Prod.fst hnt
    obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
    obtain ⟨ko, -, ez⟩ := setObject_memA hz
    have er : r.2 = z.2 := congrArg Prod.snd (show r = (w.1.1, z.2) from hr)
    exact ⟨x, w.1.2, getTcb_kheapA hg, by rw [er, ez, en]⟩

theorem updateRestartPc_sstepA (t : ObjRef) : PresR SStepA (updateRestartPc (Z := Unit) t) := fun σ r hr => by
  unfold updateRestartPc at hr
  obtain ⟨x, uc, hx, e⟩ := asUser_memA t _ hr
  rw [e]
  exact SStepA.updTcb hx ⟨rfl, rfl⟩ id

theorem updateRestartPc_refKA (t : ObjRef) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (updateRestartPc (Z := Unit) t σ).1) : RefK σ r.2 := by
  unfold updateRestartPc at hr
  obtain ⟨x, uc, hx, e⟩ := asUser_memA t _ hr
  rw [e]
  refine ⟨rfl, fun q => ?_, fun g => g.updNs t _ fun _ _ e => by cases e⟩
  show RefObjA (σ.kheap q) (Function.update σ.kheap t _ q)
  by_cases e : q = t
  · subst e; rw [Function.update_self, hx]; exact .tcb _ _ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · rw [Function.update_of_ne e]; exact .same _

theorem tcbSchedAction_sstepA (f : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) :
    PresR SStepA (tcbSchedAction (Z := Unit) f t) := by
  unfold tcbSchedAction
  refine PresR.bind (eq_sstepA (threadGet_eqPres _ t)) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (threadGet_eqPres _ t)) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (by unfold getTcbQueue; eqpres)) (fun _ => ?_)
  refine PresR.bind (eq_sstepA (PresR.pure _)) (fun _ σ r hr => ?_)
  have e : r = ((), _) := hr
  rw [e]
  exact SStepA.of_kheap rfl rfl

theorem tcbReleaseRemove_sstepA (t : ObjRef) : PresR SStepA (tcbReleaseRemove (Z := Unit) t) := by
  unfold tcbReleaseRemove
  refine PresR.bind (eq_sstepA (PresR.gets _)) (fun _ => ?_)
  refine PresR.bind (fun σ r hr => ?_) (fun _ => ?_)
  · unfold NonDet.when at hr
    split_ifs at hr
    · have e : r = ((), { σ with reprogramTimer := true }) := hr
      rw [e]; exact SStepA.of_kheap rfl rfl
    · have e : r = ((), σ) := hr
      rw [e]; exact PreO.refl σ
  refine PresR.bind (eq_sstepA (PresR.pure _)) (fun _ σ r hr => ?_)
  have e : r = ((), _) := hr
  rw [e]
  exact SStepA.of_kheap rfl rfl

theorem cancelYieldTo_sstepA (t : ObjRef) : PresR SStepA (schedContextCancelYieldTo (Z := Unit) t) := by
  unfold schedContextCancelYieldTo
  refine PresR.bind (eq_sstepA (by unfold getTcbObjRef; exact threadGet_eqPres _ t)) (fun yt => ?_)
  cases yt with
  | none => exact PresR.pure _
  | some p =>
    show PresR SStepA (setScObjRef scYieldFromUpdate p none >>= fun _ => setTcbObjRef tcbYieldToUpdate t none)
    refine PresR.bind ?_ (fun _ => ?_)
    · unfold setScObjRef
      exact updateSchedContext_sstepA _ _ fun _ _ h => h
    · unfold setTcbObjRef
      exact threadSet_sstepA _ t fun _ => ⟨⟨rfl, rfl⟩, id⟩

/-- **`suspend` is an `SStepA` step**, at every outcome. -/
theorem suspend_sstepA (t : ObjRef) : PresR SStepA (Fl4SpecA64.suspend (Z := Unit) t) := by
  unfold Fl4SpecA64.suspend
  refine PresR.bind (cancelIpc_sstepA t) (fun _ => ?_)
  refine PresR.bind (getThreadState_sstepA t) (fun _ => ?_)
  refine PresR.bind (fun σ r hr => ?_) (fun _ => ?_)
  · unfold NonDet.when at hr
    split_ifs at hr
    · exact updateRestartPc_sstepA t σ r hr
    · have e : r = ((), σ) := hr
      rw [e]; exact PreO.refl σ
  refine PresR.bind (tcbSchedAction_sstepA _ t) (fun _ => ?_)
  refine PresR.bind (tcbReleaseRemove_sstepA t) (fun _ => ?_)
  exact PresR.bind (cancelYieldTo_sstepA t) (fun _ => setThreadState_sstepA t _)

/-! ## What `suspend` keeps of the other threads' queueing -/

/-- Every TCB other than `t` keeps its state, and stays queued on the endpoints and notifications it was queued on. -/
structure BlkOthA (t : ObjRef) (σ σ' : State Unit) : Prop where
  tcb : ∀ u x, u ≠ t → σ.kheap u = some (.tcb x) → ∃ y, σ'.kheap u = some (.tcb y) ∧ y.tcbState = x.tcbState
  /-- (tcbregr) Every TCB other than `t` is unchanged. -/
  tcbEq : ∀ u x, u ≠ t → σ.kheap u = some (.tcb x) → σ'.kheap u = some (.tcb x)
  ep : ∀ r y u, u ≠ t → σ.kheap r = some (.endpoint y) → u ∈ y.epQueue →
    ∃ y', σ'.kheap r = some (.endpoint y') ∧ u ∈ y'.epQueue
  ntfn : ∀ r y q u, u ≠ t → σ.kheap r = some (.notification y) → y.ntfnObj = .waitingNtfn q → u ∈ q →
    ∃ y' q', σ'.kheap r = some (.notification y') ∧ y'.ntfnObj = .waitingNtfn q' ∧ u ∈ q'

theorem BlkOthA.of_kheap {t : ObjRef} {σ σ' : State Unit} (hk : σ'.kheap = σ.kheap) : BlkOthA t σ σ' :=
  ⟨fun _ x _ h => ⟨x, by rw [hk]; exact h, rfl⟩, fun _ x _ h => by rw [hk]; exact h, fun _ y _ _ h m => ⟨y, by rw [hk]; exact h, m⟩,
    fun _ y q _ _ h e m => ⟨y, q, by rw [hk]; exact h, e, m⟩⟩

instance (t : ObjRef) : PreO (BlkOthA t) :=
  ⟨fun _ => BlkOthA.of_kheap rfl, fun {a b c} h1 h2 => by
    refine ⟨fun u x ne h => ?_, fun u x ne h => h2.tcbEq u x ne (h1.tcbEq u x ne h), fun r y u ne h m => ?_,
      fun r y q u ne h e m => ?_⟩
    · obtain ⟨y, hy, e⟩ := h1.tcb u x ne h
      obtain ⟨z, hz, e'⟩ := h2.tcb u y ne hy
      exact ⟨z, hz, e'.trans e⟩
    · obtain ⟨y1, hy1, m1⟩ := h1.ep r y u ne h m
      exact h2.ep r y1 u ne hy1 m1
    · obtain ⟨y1, q1, hy1, e1, m1⟩ := h1.ntfn r y q u ne h e m
      exact h2.ntfn r y1 q1 u ne hy1 e1 m1⟩

/-- One object replaced. -/
theorem BlkOthA.updA {t p : ObjRef} {σ : State Unit} {o0 o : KernelObject} (hp : σ.kheap p = some o0)
    (ht : ∀ x, o0 = .tcb x → p = t)
    (he : ∀ y, o0 = .endpoint y → ∃ y', o = .endpoint y' ∧ ∀ u, u ≠ t → u ∈ y.epQueue → u ∈ y'.epQueue)
    (hn : ∀ y, o0 = .notification y → ∃ y', o = .notification y' ∧ ∀ q u, u ≠ t → y.ntfnObj = .waitingNtfn q →
      u ∈ q → ∃ q', y'.ntfnObj = .waitingNtfn q' ∧ u ∈ q') :
    BlkOthA t σ { σ with kheap := Function.update σ.kheap p (some o) } := by
  have hT : ∀ u x, u ≠ t → σ.kheap u = some (.tcb x) →
      { σ with kheap := Function.update σ.kheap p (some o) }.kheap u = some (.tcb x) := fun u x ne h => by
    have c : u ≠ p := fun c => ne (c.trans (ht x (Option.some.inj ((c ▸ hp).symm.trans h))))
    exact (Function.update_of_ne c _ _).trans h
  refine ⟨fun u x ne h => ?_, hT, fun r y u ne h m => ?_, fun r y q u ne h e m => ?_⟩
  · exact ⟨x, hT u x ne h, rfl⟩
  · by_cases c : r = p
    · subst c
      obtain ⟨y', rfl, f⟩ := he y (Option.some.inj (hp.symm.trans h))
      exact ⟨y', Function.update_self _ _ _, f u ne m⟩
    · exact ⟨y, (Function.update_of_ne c _ _).trans h, m⟩
  · by_cases c : r = p
    · subst c
      obtain ⟨y', rfl, f⟩ := hn y (Option.some.inj (hp.symm.trans h))
      obtain ⟨q', e', m'⟩ := f q u ne e m
      exact ⟨y', q', Function.update_self _ _ _, e', m'⟩
    · exact ⟨y, q, (Function.update_of_ne c _ _).trans h, e, m⟩

theorem eq_blkOthA {t : ObjRef} {α : Type} {m : NonDet (State Unit) α} (h : PresR (@Eq (State Unit)) m) :
    PresR (BlkOthA t) m := fun σ r hr => by rw [← h σ r hr]; exact PreO.refl σ

theorem threadSet_blkOthA (t : ObjRef) (f : Tcb → Tcb) : PresR (BlkOthA t) (threadSet (Z := Unit) f t) :=
  fun σ r hr => by
  obtain ⟨x, hx, e⟩ := threadSet_memA f t hr
  rw [e]
  exact BlkOthA.updA hx (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)

theorem setThreadState_blkOthA (t : ObjRef) (ts : ThreadState) :
    PresR (BlkOthA t) (setThreadState (Z := Unit) t ts) := by
  unfold setThreadState
  refine PresR.bind (threadSet_blkOthA t _) (fun _ σ r hr => ?_)
  rw [setThreadStateAct_eq] at hr
  have e : r = ((), stsAct σ t) := hr
  rw [e]
  exact BlkOthA.of_kheap (stsAct_kheap σ t)

theorem setReply_blkOthA (t p : ObjRef) (z : Reply) :
    PresR (BlkOthA t) (setSimpleKo (Z := Unit) KernelObject.reply p z) := fun σ r hr => by
  obtain ⟨y, hy, e⟩ := setSimpleKo_memA _ _ _ hr
  rw [e]
  exact BlkOthA.updA hy (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)

theorem updateSchedContext_blkOthA (t p : ObjRef) (f : SchedContext → SchedContext) :
    PresR (BlkOthA t) (updateSchedContext (Z := Unit) p f) := fun σ r hr => by
  obtain ⟨y, n, hy, e⟩ := updateSchedContext_memA p f hr
  rw [e]
  exact BlkOthA.updA hy (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)

theorem setReplyObjRef_blkOthA (t rp : ObjRef) (f : (Option ObjRef → Option ObjRef) → Reply → Reply)
    (o : Option ObjRef) : PresR (BlkOthA t) (setReplyObjRef (Z := Unit) f rp o) := by
  unfold setReplyObjRef updateSkObjRef
  refine PresR.bind (eq_blkOthA ?_) (fun _ => setReply_blkOthA _ _ _)
  unfold getSimpleKo
  refine PresR.bind (getObject_eqPres _) (fun _ => ?_)
  eqpres

theorem replyUnlinkTcb_blkOthA (t rp : ObjRef) : PresR (BlkOthA t) (replyUnlinkTcb (Z := Unit) t rp) := by
  unfold replyUnlinkTcb
  refine PresR.bind (eq_blkOthA (getReply_eqPres rp)) (fun _ => ?_)
  refine PresR.bind (eq_blkOthA (PresR.assert _)) (fun _ => ?_)
  refine PresR.bind (eq_blkOthA (by unfold getThreadState; exact threadGet_eqPres _ t)) (fun _ => ?_)
  refine PresR.bind (eq_blkOthA (PresR.assert _)) (fun _ => ?_)
  exact PresR.bind (setReplyObjRef_blkOthA _ _ _ _) (fun _ => setThreadState_blkOthA _ _)

theorem replyRemoveTcb_blkOthA (t rp : ObjRef) : PresR (BlkOthA t) (replyRemoveTcb (Z := Unit) t rp) := by
  unfold replyRemoveTcb
  refine PresR.bind (eq_blkOthA (by unfold getThreadState; exact threadGet_eqPres _ t)) (fun _ => ?_)
  refine PresR.bind (eq_blkOthA (PresR.assert _)) (fun _ => ?_)
  refine PresR.bind (eq_blkOthA (PresR.gets _)) (fun so => ?_)
  cases so with
  | none => exact replyUnlinkTcb_blkOthA _ _
  | some p =>
    dsimp only
    refine PresR.bind (eq_blkOthA ?_) (fun _ => ?_)
    · unfold NonDet.liftM
      refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
      eqpres
    refine PresR.bind (eq_blkOthA ?_) (fun _ => ?_)
    · unfold getReplyObjRef getSkObjRef getSimpleKo
      refine PresR.bind (PresR.bind (getObject_eqPres _) (fun _ => by eqpres)) (fun _ => ?_)
      eqpres
    refine PresR.bind (eq_blkOthA (PresR.assert _)) (fun _ => ?_)
    refine PresR.bind (updateSchedContext_blkOthA _ _ _) (fun _ => ?_)
    exact PresR.bind (setReplyObjRef_blkOthA _ _ _ _) (fun _ => replyUnlinkTcb_blkOthA _ _)

theorem cancelIpc_blkOthA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hE : ∀ e', epBlocked x.tcbState = some e' → ∃ z, σ.kheap e' = some (.endpoint z) ∧ t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' → ∃ z, σ.kheap n' = some (.notification z))
    {r : Unit × State Unit} (hr : r ∈ (cancelIpc (Z := Unit) t σ).1) : BlkOthA t σ r.2 := by
  have hf : BlkOthA t σ (updK σ t (.tcb { x with tcbFault := none })) :=
    BlkOthA.updA hk (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
  unfold cancelIpc at hr
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)] at hr
  have far : ∀ q, q ≠ t → (updK σ t (.tcb { x with tcbFault := none })).kheap q = σ.kheap q := fun q c => by
    rw [updK_kheap, Function.update_of_ne c]
  generalize updK σ t (.tcb { x with tcbFault := none }) = σ1 at hr hf far
  refine PreO.trans hf ?_
  have ep : ∀ e (ts : ThreadState) (ro : Option ObjRef), epBlocked x.tcbState = some e →
      (∀ y, y ∈ (getBlockingObject (Z := Unit) ts σ1).1 → y = (e, σ1)) →
      r ∈ (blockedCancelIpc (Z := Unit) ts t ro σ1).1 → BlkOthA t σ1 r.2 := by
    intro e ts ro hb hg h
    obtain ⟨z, hz, hq⟩ := hE e hb
    have het : e ≠ t := fun c => by rw [c, hk] at hz; cases hz
    have hz1 : σ1.kheap e = some (.endpoint z) := (far e het).trans hz
    unfold blockedCancelIpc at h
    obtain ⟨y1, hy1, h⟩ := mem_bindA.1 h
    have e1 := hg y1 hy1
    subst e1
    obtain ⟨y2, hy2, h⟩ := mem_bindA.1 h
    rw [tcbEpDequeue_eq (Z := Unit) hz1 hq] at hy2
    have e2 : y2 = ((), updK σ1 e (.endpoint (epDeq z t))) := hy2
    subst e2
    have d : BlkOthA t σ1 (updK σ1 e (.endpoint (epDeq z t))) :=
      BlkOthA.updA hz1 (fun _ h => by cases h) (fun y h => by
        cases h
        refine ⟨_, rfl, fun u ne m => ?_⟩
        rw [epDeq_queue]
        unfold removeAll
        exact List.mem_filter.2 ⟨m, decide_eq_true (Ne.symm ne)⟩) (fun _ h => by cases h)
    refine PreO.trans d ?_
    cases ro with
    | none => exact setThreadState_blkOthA t _ _ _ h
    | some rp => exact (PresR.bind (replyUnlinkTcb_blkOthA t rp) fun _ => setThreadState_blkOthA t _) _ _ h
  cases hs : x.tcbState with
  | blockedOnSend e d =>
    rw [hs] at hr
    dsimp only at hr
    exact ep e (.blockedOnSend e d) none (by rw [hs]; rfl) (fun _ h => h) hr
  | blockedOnReceive e ro d =>
    rw [hs] at hr
    dsimp only at hr
    exact ep e (.blockedOnReceive e ro d) ro (by rw [hs]; rfl) (fun _ h => h) hr
  | blockedOnNotification p =>
    rw [hs] at hr
    change r ∈ (cancelSignal (Z := Unit) t p σ1).1 at hr
    unfold cancelSignal at hr
    obtain ⟨d, hd, hr⟩ := mem_bindA.1 hr
    obtain ⟨z, hz⟩ := hN p hs
    have pt : p ≠ t := fun c => by rw [c, hk] at hz; cases hz
    have hz1 : σ1.kheap p = some (.notification z) := (far p pt).trans hz
    refine PreO.trans ?_ (setThreadState_blkOthA t _ _ _ hr)
    unfold tcbNtfnDequeue at hd
    rw [Notif.nd_bind_one (Notif.getNotification_eq hz1)] at hd
    obtain ⟨q, hq, hd⟩ := mem_bindA.1 hd
    have eq : q = (ntfnQueueOf z, σ1) := hq
    subst eq
    obtain ⟨_, -, hd⟩ := eqPres_mem (PresR.assert _) hd
    obtain ⟨q', hq', hd⟩ := mem_bindA.1 hd
    have eq' : q' = (removeAll t (ntfnQueueOf z), σ1) := hq'
    subst eq'
    obtain ⟨n', hn', hd⟩ := mem_bindA.1 hd
    have en : n' = (ntfnObjUpdate (fun _ => match removeAll t (ntfnQueueOf z) with
        | [] => Ntfn.idleNtfn
        | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf z))) z, σ1) := hn'
    subst en
    obtain ⟨y0, -, e⟩ := setSimpleKo_memA _ _ _ hd
    rw [e]
    refine BlkOthA.updA hz1 (fun _ h => by cases h) (fun _ h => by cases h) (fun y h => ?_)
    cases h
    refine ⟨_, rfl, fun q u ne hw m => ?_⟩
    have eq : ntfnQueueOf z = q := by unfold ntfnQueueOf; rw [hw]; rfl
    have mm : u ∈ removeAll t (ntfnQueueOf z) := by
      rw [eq]; unfold removeAll
      exact List.mem_filter.2 ⟨m, decide_eq_true (Ne.symm ne)⟩
    refine ⟨removeAll t (ntfnQueueOf z), ?_, mm⟩
    show (match removeAll t (ntfnQueueOf z) with
      | [] => Ntfn.idleNtfn
      | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf z))) = _
    split
    · next c => rw [c] at mm; cases mm
    · rfl
  | blockedOnReply rp =>
    rw [hs] at hr
    exact replyRemoveTcb_blkOthA t rp _ _ hr
  | _ =>
    rw [hs] at hr
    have er : r = ((), σ1) := hr
    rw [er]; exact PreO.refl σ1

/-- The steps of `suspend` after `cancel_ipc`. -/
def suspendTailA (t : ObjRef) : SMonad Unit Unit := do
  let state ← getThreadState (Z := Unit) t
  NonDet.when (state = .running) (updateRestartPc t)
  tcbSchedAction Fl4SpecA64.tcbSchedDequeue t
  tcbReleaseRemove t
  schedContextCancelYieldTo t
  setThreadState t .inactive

theorem suspend_tailEqA (t : ObjRef) :
    Fl4SpecA64.suspend (Z := Unit) t = (cancelIpc t >>= fun _ => suspendTailA t) := rfl

theorem suspendTail_sstepA (t : ObjRef) : PresR SStepA (suspendTailA t) := by
  unfold suspendTailA
  refine PresR.bind (getThreadState_sstepA t) (fun _ => ?_)
  refine PresR.bind (fun σ r hr => ?_) (fun _ => ?_)
  · unfold NonDet.when at hr
    split_ifs at hr
    · exact updateRestartPc_sstepA t σ r hr
    · have e : r = ((), σ) := hr
      rw [e]; exact PreO.refl σ
  refine PresR.bind (tcbSchedAction_sstepA _ t) (fun _ => ?_)
  refine PresR.bind (tcbReleaseRemove_sstepA t) (fun _ => ?_)
  exact PresR.bind (cancelYieldTo_sstepA t) (fun _ => setThreadState_sstepA t _)

theorem suspendTail_blkOthA (t : ObjRef) : PresR (BlkOthA t) (suspendTailA t) := by
  unfold suspendTailA
  refine PresR.bind (eq_blkOthA (by unfold getThreadState; exact threadGet_eqPres _ t)) (fun _ => ?_)
  refine PresR.bind (fun σ r hr => ?_) (fun _ => ?_)
  · unfold NonDet.when at hr
    split_ifs at hr
    · unfold updateRestartPc at hr
      obtain ⟨x, uc, hx, e⟩ := asUser_memA t _ hr
      rw [e]
      exact BlkOthA.updA hx (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
    · have e : r = ((), σ) := hr
      rw [e]; exact PreO.refl σ
  refine PresR.bind ?_ (fun _ => ?_)
  · show PresR (BlkOthA t) (tcbSchedAction (Z := Unit) _ t)
    unfold tcbSchedAction
    refine PresR.bind (eq_blkOthA (threadGet_eqPres _ t)) (fun _ => ?_)
    refine PresR.bind (eq_blkOthA (threadGet_eqPres _ t)) (fun _ => ?_)
    refine PresR.bind (eq_blkOthA (by unfold getTcbQueue; eqpres)) (fun _ => ?_)
    refine PresR.bind (eq_blkOthA (PresR.pure _)) (fun _ σ r hr => ?_)
    have e : r = ((), _) := hr
    rw [e]
    exact BlkOthA.of_kheap rfl
  refine PresR.bind ?_ (fun _ => ?_)
  · unfold tcbReleaseRemove
    refine PresR.bind (eq_blkOthA (PresR.gets _)) (fun _ => ?_)
    refine PresR.bind (fun σ r hr => ?_) (fun _ => ?_)
    · unfold NonDet.when at hr
      split_ifs at hr
      · have e : r = ((), { σ with reprogramTimer := true }) := hr
        rw [e]; exact BlkOthA.of_kheap rfl
      · have e : r = ((), σ) := hr
        rw [e]; exact PreO.refl σ
    refine PresR.bind (eq_blkOthA (PresR.pure _)) (fun _ σ r hr => ?_)
    have e : r = ((), _) := hr
    rw [e]
    exact BlkOthA.of_kheap rfl
  refine PresR.bind ?_ (fun _ => setThreadState_blkOthA t _)
  unfold schedContextCancelYieldTo
  refine PresR.bind (eq_blkOthA (by unfold getTcbObjRef; exact threadGet_eqPres _ t)) (fun yt => ?_)
  cases yt with
  | none => exact PresR.pure _
  | some p =>
    show PresR (BlkOthA t) (setScObjRef scYieldFromUpdate p none >>= fun _ => setTcbObjRef tcbYieldToUpdate t none)
    refine PresR.bind ?_ (fun _ => ?_)
    · unfold setScObjRef
      exact updateSchedContext_blkOthA _ _ _
    · unfold setTcbObjRef
      exact threadSet_blkOthA t _

theorem suspend_blkOthA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hE : ∀ e', epBlocked x.tcbState = some e' → ∃ z, σ.kheap e' = some (.endpoint z) ∧ t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' → ∃ z, σ.kheap n' = some (.notification z))
    {r : Unit × State Unit} (hr : r ∈ (Fl4SpecA64.suspend (Z := Unit) t σ).1) : BlkOthA t σ r.2 := by
  rw [suspend_tailEqA] at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  exact PreO.trans (cancelIpc_blkOthA hk hE hN ha) (suspendTail_blkOthA t _ _ hr)

/-- **The reply of a thread blocked on reply is off its SC's reply list after `suspend`** (`p` the SC
`sc_with_reply` finds). -/
theorem suspend_unlinkedA {σ : State Unit} {t rp p : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbState = .blockedOnReply rp) {y : SchedContext} {n : Nat}
    (hp : σ.kheap p = some (.schedContext y n)) (hsw : scWithReply rp σ = some p)
    {r : Unit × State Unit} (hr : r ∈ (Fl4SpecA64.suspend (Z := Unit) t σ).1) :
    ∀ y' k, r.2.kheap p = some (.schedContext y' k) → rp ∉ y'.scReplies := by
  rw [suspend_tailEqA] at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have K := suspendTail_sstepA t _ _ hr
  have pt : p ≠ t := fun c => by rw [c, hk] at hp; cases hp
  unfold cancelIpc at ha
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)] at ha
  have hk1 : (updK σ t (.tcb { x with tcbFault := none })).kheap t = some (.tcb { x with tcbFault := none }) := by
    rw [updK_kheap, Function.update_self]
  have hsw1 : scWithReply rp (updK σ t (.tcb { x with tcbFault := none })) = some p := by
    have e : ∀ q (z : SchedContext) k, (updK σ t (.tcb { x with tcbFault := none })).kheap q =
        some (.schedContext z k) ↔ σ.kheap q = some (.schedContext z k) := fun q z k => by
      by_cases c : q = t
      · subst c
        rw [hk1, hk]
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      · rw [updK_kheap, Function.update_of_ne c]
    rw [← hsw]
    exact congrArg (fun f => partialInv f true) (funext fun q => decide_eq_decide.2
      (exists_congr fun z => exists_congr fun k => and_congr_left' (e q z k)))
  generalize updK σ t (.tcb { x with tcbFault := none }) = σ1 at ha hk1 hsw1
  rw [hs] at ha
  change a ∈ (replyRemoveTcb (Z := Unit) t rp σ1).1 at ha
  have hs1 : ({ x with tcbFault := none } : Tcb).tcbState = .blockedOnReply rp := hs
  unfold replyRemoveTcb at ha
  rw [nd_bind_one (getThreadState_eq hk1)] at ha
  obtain ⟨_, -, ha⟩ := eqPres_mem (PresR.assert _) ha
  obtain ⟨so, hso, ha⟩ := mem_bindA.1 ha
  have eso : so = (scWithReply rp σ1, σ1) := hso
  subst eso
  rw [hsw1] at ha
  dsimp only at ha
  obtain ⟨l, -, ha⟩ := eqPres_mem (show PresR (@Eq (State Unit))
      (NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) p)) by
    unfold NonDet.liftM
    refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
    eqpres) ha
  obtain ⟨rs, -, ha⟩ := eqPres_mem (show PresR (@Eq (State Unit))
      (getReplyObjRef (Z := Unit) Reply.replySc rp) by
    unfold getReplyObjRef getSkObjRef getSimpleKo
    refine PresR.bind (PresR.bind (getObject_eqPres _) (fun _ => by eqpres)) (fun _ => ?_)
    eqpres) ha
  obtain ⟨_, -, ha⟩ := eqPres_mem (PresR.assert _) ha
  obtain ⟨b, hb, ha⟩ := mem_bindA.1 ha
  obtain ⟨z, k, -, eb⟩ := updateSchedContext_memA _ _ hb
  have K2 : SStepA b.2 a.2 := by
    refine (PresR.bind ?_ fun _ => replyUnlinkTcb_sstepA t rp) _ _ ha
    unfold setReplyObjRef updateSkObjRef
    exact PresR.bind (getSimpleKo_sstepA _ _) (fun _ =>
      setSimpleKo_sstepA _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h))
  have K3 : SStepA b.2 r.2 := PreO.trans K2 K
  have hb2 : b.2.kheap p = some (.schedContext
      (scRepliesUpdate (List.takeWhile fun d => decide (d ≠ rp)) z) k) := by
    rw [eb]; exact Function.update_self _ _ _
  obtain ⟨w, hw, sub⟩ := K3.sc _ _ _ hb2
  intro y' k' hy' hm
  rw [hw] at hy'
  cases hy'
  have h2 : rp ∈ List.takeWhile (fun d => decide (d ≠ rp)) z.scReplies := sub _ hm
  have h3 := List.mem_takeWhile_imp h2
  simp at h3

/-! ## The record facts read off the step -/

theorem SStepA.utBufAlA {σ σ' : State Unit} (K : SStepA σ σ') {T : Set U64} (h : UtBufAlA T σ)
    (htcb : ∀ t ∈ T, ∃ x, σ.kheap (specPtr t) = some (.tcb x)) : UtBufAlA T σ' := fun t ht y hy => by
  obtain ⟨x, hx⟩ := htcb t ht
  obtain ⟨y', hy', e, -⟩ := K.tcb _ _ hx
  rw [hy] at hy'; cases hy'
  rw [e.1]; exact h t ht x hx

theorem SStepA.idleNoFaultA {σ σ' : State Unit} (K : SStepA σ σ') {m : McState} (h : IdleNoFaultA m σ) :
    IdleNoFaultA m σ' := fun c hc => by
  obtain ⟨x, hx, hf⟩ := h c hc
  obtain ⟨y, hy, -, g⟩ := K.tcb _ _ hx
  exact ⟨y, hy, g hf⟩

/-- The new reply stacks are sub-lists of the old. -/
theorem SStepA.stackSubA {σ σ' : State Unit} (K : SStepA σ σ') {mem mem' : U64 → U64} {R C : Set U64}
    {scRef : U64 → ObjRef} {stack stack' : U64 → List U64} (h : ReplyStackRelA mem R C σ scRef stack)
    (h' : ReplyStackRelA mem' R C σ' scRef stack') : ∀ c ∈ C, ∀ r ∈ stack' c, r ∈ stack c := fun c hc r hr => by
  obtain ⟨⟨x, n, hx, ex⟩, -⟩ := h.stackRel c hc
  obtain ⟨⟨y, k, hy, ey⟩, -⟩ := h'.stackRel c hc
  obtain ⟨y', hy', sub⟩ := K.sc _ _ _ hx
  rw [hy] at hy'; cases hy'
  have := sub (specPtr r) (by rw [ey]; exact List.mem_map_of_mem hr)
  rw [ex] at this
  obtain ⟨r0, h0, e⟩ := List.mem_map.1 this
  rw [← specPtr_inj e]; exact h0

/-! ## The three invariants and no pending switch -/

/-- The invariants and "no pending switch", from one state to another. -/
def InvStepA (m : McState) (n : Nat) (σ σ' : State Unit) : Prop :=
  LoopInvA σ m n → NoSwA σ → LoopInvA σ' m n ∧ NoSwA σ'

theorem RStepA.invStepA {m : McState} {n : Nat} {σ σ' : State Unit} (S : RStepA m n σ σ') (ns : NoSwA σ) :
    LoopInvA σ' m n ∧ NoSwA σ' := ⟨S.inv, S.ns ns⟩

theorem RefK.noSwA {σ σ' : State Unit} (R : RefK σ σ') (ns : NoSwA σ) : NoSwA σ' := fun u => by
  have e : σ'.schedulerAction = σ.schedulerAction := by rw [R.1]
  rw [e]; exact ns u

/-- Setting a thread that is not idle and in no ready queue `Inactive`. -/
theorem setInactive_invA {σ : State Unit} {m : McState} {n : Nat} {t : ObjRef} {x : Tcb}
    (h : LoopInvA σ m n) (ns : NoSwA σ) (hk : σ.kheap t = some (.tcb x)) (hti : t ≠ σ.idleThread)
    (hidles : ∀ c < n, m.idleThreadOf c ≠ t) (hnq : ∀ d p, t ∉ σ.readyQueues d p) (hnr : t ∉ σ.releaseQueue) :
    ∃ σ', setThreadState (Z := Unit) t .inactive σ = ({((), σ')}, False) ∧ LoopInvA σ' m n ∧ NoSwA σ' := by
  refine ⟨_, setThreadState_eq _ hk, ?_⟩
  have h1 : LoopInvA (stUpdA σ t x .inactive) m n :=
    { sinv := h.sinv.stateA hk hti (Or.inr hnq) (Or.inr hnr) (fun e => by cases e) (fun _ => Or.inr (Or.inr rfl))
      sidle := h.sidle.stUpdA hk hidles
      sact :=
        { f1 := fun u e => h.sact.f1 u e
          f2 := by
            by_cases e : σ.curThread = t
            · refine ⟨{ x with tcbState := .inactive }, ?_, Or.inr (Or.inr (Or.inl rfl))⟩
              show Function.update σ.kheap t _ σ.curThread = _
              rw [e, Function.update_self]
            · obtain ⟨z, hz, hz'⟩ := h.sact.f2
              exact ⟨z, (Function.update_of_ne e _ _).trans hz, hz'⟩ } }
  have e0 : updK σ t (.tcb { x with tcbState := .inactive }) = stUpdA σ t x .inactive := rfl
  rw [e0]
  unfold stsAct
  split_ifs
  · refine ⟨h1.queueE (P := fun _ => False) ⟨rfl, fun _ _ _ a => Or.inl a⟩ (fun _ f => f.elim)
      (fun _ e => by cases e) (fun ha => by cases ha), fun _ e => by cases e⟩
  · exact ⟨h1, ns⟩

/-- A thread in a blocked state is neither current nor idle. -/
theorem LoopInvA.offBlockedA {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x))
    (hb : x.tcbState ≠ .running ∧ x.tcbState ≠ .restart ∧ x.tcbState ≠ .inactive ∧
      x.tcbState ≠ .idleThreadState) : OffCurA σ m n t := by
  refine ⟨fun e => ?_, fun e => ?_, fun c hc e => ?_⟩
  · obtain ⟨z, hz, hz'⟩ := h.sact.f2
    rw [← e, hk] at hz
    cases hz
    rcases hz' with a | a | a | a
    · exact hb.1 a
    · exact hb.2.1 a
    · exact hb.2.2.1 a
    · exact hb.2.2.2 a
  · obtain ⟨z, hz, hz'⟩ := h.sinv.idleTcb
    rw [← e, hk] at hz
    cases hz
    exact hb.2.2.2 hz'
  · obtain ⟨z, hz, hz'⟩ := h.sidle.f3 c hc
    rw [e, hk] at hz
    cases hz
    exact hb.2.2.2 hz'

/-- **`reply_remove_tcb`** keeps the invariants. -/
theorem replyRemoveTcb_invA {σ : State Unit} {m : McState} {n : Nat} {t rp : ObjRef} {x : Tcb}
    (h : LoopInvA σ m n) (hk : σ.kheap t = some (.tcb x)) (hst : x.tcbState = .blockedOnReply rp)
    {r : Unit × State Unit} (hr : r ∈ (replyRemoveTcb (Z := Unit) t rp σ).1) (ns : NoSwA σ) :
    LoopInvA r.2 m n ∧ NoSwA r.2 := by
  have off : OffCurA σ m n t := h.offBlockedA hk (by rw [hst]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e; cases e))
  unfold replyRemoveTcb at hr
  obtain ⟨ts, -, hr⟩ := eqPres_mem (by unfold getThreadState; exact threadGet_eqPres _ t) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨so, hso, hr⟩ := eqPres_mem (PresR.gets _) hr
  have eso : so = scWithReply rp σ := congrArg Prod.fst (show (so, σ) = (scWithReply rp σ, σ) from hso)
  have fin : ∀ τ : State Unit, RStepA m n σ τ → ∀ w ∈ (replyUnlinkTcb (Z := Unit) t rp τ).1,
      LoopInvA w.2 m n ∧ NoSwA w.2 := by
    intro τ S w hw
    obtain ⟨y, hy, es⟩ := S.st _ _ hk
    have oy : OffCurA τ m n t := ⟨by rw [S.cur]; exact off.cur, by rw [S.idle]; exact off.idle, off.idles⟩
    obtain ⟨I, -, -, -, -, nsw⟩ := replyUnlinkTcb_stepA S.inv hy (by rw [es, hst]; rfl) oy hw
    exact ⟨I, nsw (S.ns ns)⟩
  cases so with
  | none => exact fin σ (RStepA.refl h) r hr
  | some p =>
    dsimp only at hr
    have hp : p ≠ idleScPtr := by
      intro ep
      have hw := eso.symm
      unfold scWithReply partialInv at hw
      split_ifs at hw with hun
      have hsp := (Classical.choose_spec hun).1
      have eThe := Option.some.inj hw
      unfold The at eThe
      rw [dif_pos hun] at eThe
      have hsat : ∃ sc k, σ.kheap p = some (.schedContext sc k) ∧ rp ∈ sc.scReplies := by
        rw [← eThe]
        simpa only [decide_eq_true_eq] using hsp
      obtain ⟨sc, k, hsc, hm⟩ := hsat
      rw [ep] at hsc
      rw [h.sidle.f4 sc k hsc] at hm
      cases hm
    have hg : PresR (@Eq (State Unit))
        (NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) p)) := by
      unfold NonDet.liftM
      refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
      eqpres
    obtain ⟨l, -, hr⟩ := eqPres_mem hg hr
    have hg2 : PresR (@Eq (State Unit)) (getReplyObjRef (Z := Unit) Reply.replySc rp) := by
      unfold getReplyObjRef getSkObjRef getSimpleKo
      refine PresR.bind (PresR.bind (getObject_eqPres _) (fun _ => by eqpres)) (fun _ => ?_)
      eqpres
    obtain ⟨rs, -, hr⟩ := eqPres_mem hg2 hr
    obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
    obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
    obtain ⟨y, k, hy, ea⟩ := updateSchedContext_memA _ _ ha
    have A : RStepA m n σ a.2 := by
      rw [ea]
      exact RStepA.updSc h hy hp rfl rfl rfl (Or.inl rfl)
    obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
    have B := setReplyObjRef_stepA _ _ _ A.inv hb
    exact fin b.2 (A.trans B) r hr

/-- **`cancel_ipc`** keeps the invariants and starts no switch, in every thread state. -/
theorem cancelIpc_invA {σ : State Unit} {m : McState} {n : Nat} {t : ObjRef} {x : Tcb}
    (h : LoopInvA σ m n) (ns : NoSwA σ) (hk : σ.kheap t = some (.tcb x))
    (hE : ∀ e', epBlocked x.tcbState = some e' → ∃ z, σ.kheap e' = some (.endpoint z) ∧ t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' → ∃ z, σ.kheap n' = some (.notification z))
    (hrep : RepOKA σ t)
    {r : Unit × State Unit} (hr : r ∈ (cancelIpc (Z := Unit) t σ).1) : LoopInvA r.2 m n ∧ NoSwA r.2 := by
  let σ1 := updK σ t (.tcb { x with tcbFault := none })
  have hk1 : σ1.kheap t = some (.tcb { x with tcbFault := none }) := by
    simp only [σ1, updK_kheap, Function.update_self]
  have R1 : RefK σ σ1 := by
    refine ⟨rfl, fun q => ?_, fun g => g.updNs t _ fun _ _ e => by cases e⟩
    show RefObjA (σ.kheap q) (Function.update σ.kheap t (some (.tcb { x with tcbFault := none })) q)
    by_cases e : q = t
    · subst e; rw [Function.update_self, hk]; exact .tcb _ _ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
    · rw [Function.update_of_ne e]; exact .same _
  have h1 := h.refK R1
  have ns1 : NoSwA σ1 := ns
  have ep_arm : ∀ e, epBlocked x.tcbState = some e →
      (x.tcbState ≠ .running ∧ x.tcbState ≠ .restart ∧ x.tcbState ≠ .inactive ∧ x.tcbState ≠ .idleThreadState ∧
        runnable x.tcbState = false) →
      ∀ ro : Option ObjRef, ((∃ e d, x.tcbState = .blockedOnSend e d ∧ ro = none) ∨
        (∃ e d, x.tcbState = .blockedOnReceive e ro d)) → ro = none → LoopInvA r.2 m n ∧ NoSwA r.2 := by
    intro e hb hs ro hcase hro
    obtain ⟨z, hkz, hq⟩ := hE e hb
    have het : e ≠ t := by intro c; rw [c, hk] at hkz; cases hkz
    have hkz1 : σ1.kheap e = some (.endpoint z) := by
      simp only [σ1, updK_kheap, Function.update_of_ne het]; exact hkz
    have hdq := tcbEpDequeue_eq (Z := Unit) hkz1 hq
    let σ2 := updK σ1 e (.endpoint (epDeq z t))
    have hk2 : σ2.kheap t = some (.tcb { x with tcbFault := none }) := by
      simp only [σ2, updK_kheap, Function.update_of_ne het.symm]; exact hk1
    have h2 : LoopInvA σ2 m n := h1.updEp hkz1
    have o2 : OffCurA σ2 m n t := h2.offBlockedA hk2 ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
    have eq := cancelIpc_blocked hk ro hcase (by rw [hro]; exact bci_none hb hdq hk2)
    rw [eq] at hr
    have er : r = ((), _) := hr
    rw [er]
    refine ⟨h2.setBlk hk2 hs.2.2.2.2 o2 (Or.inr rfl) (fun e => by cases e), ?_⟩
    show NoSwA (stsAct _ t)
    unfold stsAct
    rw [if_neg (fun c => o2.cur c.1)]
    exact ns
  cases hs : x.tcbState with
  | blockedOnSend e d =>
    exact ep_arm e (by rw [hs]; rfl) (by rw [hs]; refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> (intro c; cases c))
      none (Or.inl ⟨e, d, hs, rfl⟩) rfl
  | blockedOnReceive e ro d =>
    cases ro with
    | none =>
      exact ep_arm e (by rw [hs]; rfl) (by rw [hs]; refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> (intro c; cases c))
        none (Or.inr ⟨e, d, hs⟩) rfl
    | some rp =>
      obtain ⟨z, hkz, hq⟩ := hE e (by rw [hs]; rfl)
      obtain ⟨xr, hkr, hback⟩ := hrep x hk e rp d hs
      obtain ⟨σ', hsp, -, -, hinv, hns⟩ := cancelRecv_specA hk hkz hq hkr hback hs
      rw [hsp] at hr
      have er : r = ((), σ') := hr
      rw [er]
      have o1 : OffCurA σ1 m n t := h1.offBlockedA hk1
        (by show x.tcbState ≠ _ ∧ x.tcbState ≠ _ ∧ x.tcbState ≠ _ ∧ x.tcbState ≠ _
            rw [hs]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro c; cases c))
      exact ⟨hinv m n h1 o1, hns ns⟩
  | blockedOnNotification p =>
    unfold cancelIpc at hr
    rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk),
      show updK σ t (.tcb { x with tcbFault := none }) = σ1 from rfl, hs] at hr
    change r ∈ (cancelSignal (Z := Unit) t p σ1).1 at hr
    unfold cancelSignal at hr
    obtain ⟨d, hd, hr⟩ := mem_bindA.1 hr
    have o1 : OffCurA σ1 m n t := h1.offBlockedA hk1
      (by show x.tcbState ≠ _ ∧ x.tcbState ≠ _ ∧ x.tcbState ≠ _ ∧ x.tcbState ≠ _
          rw [hs]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro c; cases c))
    obtain ⟨y, hy0⟩ := hN p hs
    have pt : p ≠ t := fun c => by rw [c, hk] at hy0; cases hy0
    have hy : σ1.kheap p = some (.notification y) := by
      simp only [σ1, updK_kheap, Function.update_of_ne pt]; exact hy0
    obtain ⟨y', e1⟩ := tcbNtfnDequeue_memA hy hd
    have R2 : RefK σ1 d.2 := by
      rw [e1]
      refine ⟨rfl, fun q => ?_, fun g => g.updNs p _ fun _ _ e => by cases e⟩
      show RefObjA (σ1.kheap q) (Function.update σ1.kheap p (some (.notification y')) q)
      by_cases c : q = p
      · subst c; rw [Function.update_self, hy]; exact .ntfn _ _
      · rw [Function.update_of_ne c]; exact .same _
    have h2 := h1.refK R2
    have hk2 : d.2.kheap t = some (.tcb { x with tcbFault := none }) := by
      rw [e1]; exact (Function.update_of_ne pt.symm _ _).trans hk1
    have o2 : OffCurA d.2 m n t :=
      ⟨by rw [R2.1]; exact o1.cur, by rw [R2.1]; exact o1.idle, o1.idles⟩
    rw [setThreadState_eq _ hk2] at hr
    have er : r = ((), stsAct (updK d.2 t (.tcb { x with tcbFault := none, tcbState := .inactive })) t) := hr
    rw [er]
    refine ⟨h2.setBlk hk2 (by show runnable x.tcbState = false; rw [hs]; rfl) o2 (Or.inr rfl) (fun e => by cases e), ?_⟩
    show NoSwA (stsAct _ t)
    unfold stsAct
    rw [if_neg (fun c => o2.cur c.1)]
    exact R2.noSwA ns1
  | blockedOnReply rp =>
    unfold cancelIpc at hr
    rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk),
      show updK σ t (.tcb { x with tcbFault := none }) = σ1 from rfl, hs] at hr
    exact replyRemoveTcb_invA h1 hk1 hs hr ns1
  | _ =>
    unfold cancelIpc at hr
    rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk),
      show updK σ t (.tcb { x with tcbFault := none }) = σ1 from rfl, hs] at hr
    have er : r = ((), σ1) := hr
    rw [er]; exact ⟨h1, ns1⟩

/-- **`SInvXA ∧ SIdleA ∧ SActA` and no pending switch across `suspend`**, at every outcome. -/
theorem suspend_invA {σ : State Unit} {m : McState} {n : Nat} {t : ObjRef} {x : Tcb}
    (h : LoopInvA σ m n) (ns : NoSwA σ) (hk : σ.kheap t = some (.tcb x))
    (hE : ∀ e', epBlocked x.tcbState = some e' → ∃ z, σ.kheap e' = some (.endpoint z) ∧ t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' → ∃ z, σ.kheap n' = some (.notification z))
    (hrep : RepOKA σ t) (hti : t ≠ σ.idleThread) (hidles : ∀ c < n, m.idleThreadOf c ≠ t)
    {r : Unit × State Unit} (hr : r ∈ (Fl4SpecA64.suspend (Z := Unit) t σ).1)
    (hnq : ∀ d p, t ∉ r.2.readyQueues d p) : LoopInvA r.2 m n ∧ NoSwA r.2 := by
  unfold Fl4SpecA64.suspend at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have I1 := cancelIpc_invA h ns hk hE hN hrep ha
  have K1 := cancelIpc_sstepA t σ a ha
  obtain ⟨st, -, hr⟩ := eqPres_mem (by unfold getThreadState; exact threadGet_eqPres _ t) hr
  obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
  have W : (LoopInvA b.2 m n ∧ NoSwA b.2) ∧ SStepA a.2 b.2 := by
    unfold NonDet.when at hb
    split_ifs at hb
    · have R := updateRestartPc_refKA t hb
      exact ⟨⟨I1.1.refK R, R.noSwA I1.2⟩, updateRestartPc_sstepA t _ _ hb⟩
    · have e : b = ((), a.2) := hb
      rw [e]; exact ⟨I1, PreO.refl _⟩
  obtain ⟨c, hc, hr⟩ := mem_bindA.1 hr
  have I3 := (tcbSchedDeq_stepA t W.1.1 hc).invStepA W.1.2
  have K3 := tcbSchedAction_sstepA _ t _ _ hc
  obtain ⟨d, hd, hr⟩ := mem_bindA.1 hr
  have I4 := (tcbReleaseRemove_stepA t I3.1 hd).invStepA I3.2
  have K4 := tcbReleaseRemove_sstepA t _ _ hd
  obtain ⟨e, he, hr⟩ := mem_bindA.1 hr
  have R5 := cancelYieldTo_refKA t he
  have K5 := cancelYieldTo_sstepA t _ _ he
  have I5 := I4.1.refK R5
  have ns5 := R5.noSwA I4.2
  have K : SStepA σ e.2 := PreO.trans K1 (PreO.trans W.2 (PreO.trans K3 (PreO.trans K4 K5)))
  obtain ⟨y, hy, -⟩ := K.tcb _ _ hk
  have eq := setThreadState_eq (Z := Unit) .inactive hy
  have hq : r.2.readyQueues = e.2.readyQueues := by
    rw [eq] at hr
    have er : r = ((), _) := hr
    rw [er]
    show (stsAct _ t).readyQueues = _
    unfold stsAct
    split_ifs <;> rfl
  obtain ⟨σ', e', I6, ns6⟩ := setInactive_invA I5 ns5 hy (by rw [K.idle]; exact hti) hidles
    (fun d p => by rw [← hq]; exact hnq d p) (by
      obtain ⟨bb, hbb⟩ := tcbReleaseRemove_memA t hd
      have e5 : e.2.releaseQueue = d.2.releaseQueue := by rw [R5.1]
      rw [e5, hbb]
      show t ∉ tcbSchedDequeue t _
      unfold tcbSchedDequeue
      simp)
  rw [e'] at hr
  have er : r = ((), σ') := hr
  rw [er]
  exact ⟨I6, ns6⟩

end

end Fl4ProofsA64.P3
