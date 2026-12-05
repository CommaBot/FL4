/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2): **the spec keeps across `send_ipc` to a waiting receiver.**

* **`SIKA i M N don`**: a preorder on spec states. Only the heap, the ready / release queues, the scheduler action, the
  timer flag and the machine state change. Objects keep their kind (`ObjIpcA`): TCBs keep fault, IPC frame and buffer,
  `mcp`, yield link and caps, their state changes only in `M` (never to idle), their SC only with `don` and off `i`;
  SCs keep `yield_from`, `refill_max` and non-empty refills, `idle_sc_ptr` keeps its thread and replies, and a thread
  link changes only with `don` and never to `i`. New ready-queue members are in `N` or the pending switch target.
* **`sendIpc_recv_sikA`**: every outcome of `send_ipc` to a waiting receiver (no fault, no extra caps) is `SIKA`.
* **`SIKA.ipcKeep`** (`IpcKeepA`), **`SIKA.sinv`** (`SInvXA`), **`SIKA.sidle`** (`SIdleA`).
* **`sendIpc_recv_runningA`**: the receiver ends `Running`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3SendSpecFrA
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.DelSuspendSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-! ## The relation -/

structure TcbIpcA (i : ObjRef) (M : ObjRef → Prop) (don : Bool) (p : ObjRef) (x y : Tcb) : Prop where
  fault : y.tcbFault = x.tcbFault
  frame : y.tcbIpcframe = x.tcbIpcframe
  buf : y.tcbIpcBuffer = x.tcbIpcBuffer
  mcp : y.tcbMcpriority = x.tcbMcpriority
  yt : y.tcbYieldTo = x.tcbYieldTo
  caps : tcbCnodeMap y = tcbCnodeMap x
  st : y.tcbState = x.tcbState ∨ (M p ∧ y.tcbState ≠ .idleThreadState)
  /-- (ruling 14:18Z item 2) A binding changes only with donation, off `i`, and either at a mover or to `none` (only
  a mover gains a binding). -/
  sc : y.tcbSchedContext = x.tcbSchedContext ∨ (don = true ∧ p ≠ i ∧ (M p ∨ y.tcbSchedContext = none))
  vcpu : y.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu
  /-- (item 11) The TCB flags are kept. -/
  flags : y.tcbFlags = x.tcbFlags

structure ScIpcA (i : ObjRef) (don : Bool) (p : ObjRef) (x y : SchedContext) : Prop where
  yf : y.scYieldFrom = x.scYieldFrom
  rm : y.scRefillMax = x.scRefillMax
  ne : x.scRefills ≠ [] → y.scRefills ≠ []
  idle : p = idleScPtr → y.scTcb = x.scTcb ∧ y.scReplies = x.scReplies
  th : y.scTcb = x.scTcb ∨ (don = true ∧ y.scTcb ≠ some i)
  reps : don = false → y.scReplies = x.scReplies

inductive ObjIpcA (i : ObjRef) (M : ObjRef → Prop) (don : Bool) (p : ObjRef) :
    Option KernelObject → Option KernelObject → Prop
  | same (o : Option KernelObject) : ObjIpcA i M don p o o
  | tcb (x y : Tcb) (h : TcbIpcA i M don p x y) : ObjIpcA i M don p (some (.tcb x)) (some (.tcb y))
  | sc (x y : SchedContext) (k : Nat) (h : ScIpcA i don p x y) :
      ObjIpcA i M don p (some (.schedContext x k)) (some (.schedContext y k))
  | ep (a b : Endpoint) (h : ∀ u ∈ a.epQueue, ¬ M u → u ∈ b.epQueue) :
      ObjIpcA i M don p (some (.endpoint a)) (some (.endpoint b))
  | reply (a b : Reply) (h : don = false → b.replySc = a.replySc) :
      ObjIpcA i M don p (some (.reply a)) (some (.reply b))

structure SIKA (i : ObjRef) (M N : ObjRef → Prop) (don : Bool) (σ σ' : State Unit) : Prop where
  frame : σ' = { σ with kheap := σ'.kheap, readyQueues := σ'.readyQueues, releaseQueue := σ'.releaseQueue,
                        schedulerAction := σ'.schedulerAction, reprogramTimer := σ'.reprogramTimer,
                        machineState := σ'.machineState }
  obj : ∀ p, ObjIpcA i M don p (σ.kheap p) (σ'.kheap p)
  rq : ∀ d p y, y ∈ σ'.readyQueues d p → y ∈ σ.readyQueues d p ∨ N y ∨ σ.schedulerAction = .switchThread y
  rls : ∀ y ∈ σ'.releaseQueue, y ∈ σ.releaseQueue
  act : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread ∨
    ∃ y, N y ∧ σ'.schedulerAction = .switchThread y
  /-- (record edit #8b, item 11) A ready `idle_sc_ptr` head and a ready current-SC head stay ready (`RdyA`). -/
  rdy : RdyA σ → RdyA σ'

section
variable {i : ObjRef} {M N : ObjRef → Prop} {don : Bool}

theorem ObjIpcA.trans {p : ObjRef} {a b c : Option KernelObject} (h1 : ObjIpcA i M don p a b)
    (h2 : ObjIpcA i M don p b c) : ObjIpcA i M don p a c := by
  cases h1 with
  | same => exact h2
  | tcb x y h =>
    cases h2 with
    | same => exact .tcb _ _ h
    | tcb _ z h' =>
      refine .tcb _ _ ⟨h'.fault.trans h.fault, h'.frame.trans h.frame, h'.buf.trans h.buf, h'.mcp.trans h.mcp,
        h'.yt.trans h.yt, h'.caps.trans h.caps, ?_, ?_, h'.vcpu.trans h.vcpu, h'.flags.trans h.flags⟩
      · rcases h'.st with e | e
        · rw [e]; exact h.st
        · exact Or.inr e
      · rcases h'.sc with e | e
        · rw [e]; exact h.sc
        · exact Or.inr e
  | sc x y k h =>
    cases h2 with
    | same => exact .sc _ _ _ h
    | sc _ z _ h' =>
      refine .sc _ _ _ ⟨h'.yf.trans h.yf, h'.rm.trans h.rm, fun e => h'.ne (h.ne e),
        fun e => ⟨(h'.idle e).1.trans (h.idle e).1, (h'.idle e).2.trans (h.idle e).2⟩, ?_,
        fun e => (h'.reps e).trans (h.reps e)⟩
      rcases h'.th with e | e
      · rw [e]; exact h.th
      · exact Or.inr e
  | ep a b h =>
    cases h2 with
    | same => exact .ep _ _ h
    | ep _ z h' => exact .ep _ _ fun u hu n => h' u (h u hu n) n
  | reply a b h =>
    cases h2 with
    | same => exact .reply _ _ h
    | reply _ z h' => exact .reply _ _ fun e => (h' e).trans (h e)

theorem SIKA.refl (σ : State Unit) : SIKA i M N don σ σ :=
  ⟨rfl, fun _ => .same _, fun _ _ _ h => Or.inl h, fun _ h => h, Or.inl rfl, id⟩

theorem SIKA.trans {σ1 σ2 σ3 : State Unit} (h1 : SIKA i M N don σ1 σ2) (h2 : SIKA i M N don σ2 σ3) :
    SIKA i M N don σ1 σ3 := by
  refine ⟨?_, fun p => (h1.obj p).trans (h2.obj p), fun d p y hy => ?_, fun y hy => h1.rls y (h2.rls y hy), ?_, fun g => h2.rdy (h1.rdy g)⟩
  · have a := h1.frame
    have b := h2.frame
    rw [a] at b
    exact b
  · rcases h2.rq d p y hy with h | h | h
    · exact h1.rq d p y h
    · exact Or.inr (Or.inl h)
    · rcases h1.act with e | e | ⟨z, hz, e⟩
      · exact Or.inr (Or.inr (e ▸ h))
      · rw [e] at h; cases h
      · rw [e] at h; cases h; exact Or.inr (Or.inl hz)
  · rcases h2.act with e | e | e
    · rw [e]; exact h1.act
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)

instance : PreO (SIKA i M N don) := ⟨SIKA.refl, SIKA.trans⟩

theorem SIKA.up {σ σ' : State Unit} (h : SIKA i M N false σ σ') : SIKA i M N true σ σ' := by
  refine ⟨h.frame, fun p => ?_, h.rq, h.rls, h.act, h.rdy⟩
  have o := h.obj p
  generalize σ.kheap p = a at o ⊢
  generalize σ'.kheap p = b at o ⊢
  cases o with
  | same => exact .same _
  | tcb x y h =>
    exact .tcb _ _ ⟨h.fault, h.frame, h.buf, h.mcp, h.yt, h.caps, h.st,
      h.sc.imp id (fun e => (by cases e.1)), h.vcpu, h.flags⟩
  | sc x y k h => exact .sc _ _ _ ⟨h.yf, h.rm, h.ne, h.idle, h.th.imp id fun e => (by cases e.1), fun e => by cases e⟩
  | ep a b h => exact .ep _ _ h
  | reply a b h => exact .reply _ _ fun e => by cases e

theorem SIKA.upTo {σ σ' : State Unit} (h : SIKA i M N false σ σ') : SIKA i M N don σ σ' := by
  cases don
  · exact h
  · exact h.up

/-! ## State leaves -/

theorem idleRdy_nscA {σ : State Unit} {p : ObjRef} {o : KernelObject} (h : ∀ y n, o ≠ .schedContext y n) :
    RdyA σ → RdyA { σ with kheap := Function.update σ.kheap p (some o) } :=
  fun g => g.updNs p o h

theorem idleRdy_scA {σ : State Unit} {p : ObjRef} {x y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (h : y.scRefills = x.scRefills)
    (hm : y.scRefillMax = x.scRefillMax) :
    RdyA σ → RdyA { σ with kheap := Function.update σ.kheap p (some (.schedContext y n)) } := fun g =>
  g.updSc hk hm fun hr => by
    unfold refillHd at hr ⊢
    rw [h]; exact hr

/-- One object replaced. -/
theorem SIKA.upd {σ : State Unit} {p : ObjRef} {o o' : KernelObject} (h : σ.kheap p = some o)
    (ho : ObjIpcA i M don p (some o) (some o'))
    (hr : RdyA σ → RdyA { σ with kheap := Function.update σ.kheap p (some o') }) :
    SIKA i M N don σ { σ with kheap := Function.update σ.kheap p (some o') } := by
  refine ⟨rfl, fun q => ?_, fun _ _ _ a => Or.inl a, fun _ a => a, Or.inl rfl, hr⟩
  show ObjIpcA i M don q (σ.kheap q) (Function.update σ.kheap p (some o') q)
  by_cases e : q = p
  · subst e; rw [Function.update_self, h]; exact ho
  · rw [Function.update_of_ne e]; exact .same _

theorem SIKA.ofQueueE {P : ObjRef → Prop} {σ σ' : State Unit} (Q : QueueE P σ σ')
    (hP : ∀ y, P y → N y ∨ σ.schedulerAction = .switchThread y)
    (hA : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread ∨
      ∃ y, N y ∧ σ'.schedulerAction = .switchThread y) : SIKA i M N don σ σ' := by
  have e := Q.1
  have hk : σ'.kheap = σ.kheap := by rw [e]
  refine ⟨by rw [e], fun p => by rw [hk]; exact .same _, fun d p y hy => ?_, fun y hy => by rw [e] at hy; exact hy,
    hA, fun g => RdyA.ofFrameA hk (by rw [e]) (by rw [e]) (by rw [e]) g⟩
  rcases Q.2 d p y hy with h | h
  · exact Or.inl h
  · exact Or.inr (hP y h)

/-! ## Primitive computations -/

theorem eqPres_sikA {α : Type} {m : SMonad Unit α} (h : PresR (@Eq (State Unit)) m) : PresR (SIKA i M N don) m :=
  fun s x hx => by rw [← h s x hx]; exact SIKA.refl s

theorem getSimpleKo_eqPres {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) :
    PresR (@Eq (State Unit)) (getSimpleKo (Z := Unit) C p) := by
  unfold getSimpleKo
  exact PresR.bind (getObject_eqPres p) (fun _ => by eqpres)

theorem getReplyKo_memA {σ : State Unit} {p : ObjRef} {r : Reply × State Unit}
    (h : r ∈ (getSimpleKo (Z := Unit) KernelObject.reply p σ).1) : σ.kheap p = some (.reply r.1) := by
  unfold getSimpleKo at h
  obtain ⟨y1, hy1, h1⟩ := mem_bindA.1 h
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, h2⟩ := mem_bindA.1 h1
    obtain ⟨hP2, rfl⟩ := hy2
    cases hp : partialInv KernelObject.reply ko with
    | none => rw [hp] at h2; exact absurd h2 (Set.notMem_empty _)
    | some e =>
      rw [hp] at h2
      have e2 : r = (e, σ) := h2
      subst e2
      unfold partialInv at hp
      by_cases hu : ∃! y, KernelObject.reply y = ko
      · rw [if_pos hu] at hp
        have := Option.some.inj hp
        unfold The at this
        rw [dif_pos hu] at this
        rw [← this]; exact congrArg some (Classical.choose_spec hu).1.symm
      · rw [if_neg hu] at hp; cases hp

theorem setReplyObjRef_sikA (f : (Option ObjRef → Option ObjRef) → Reply → Reply) (p : ObjRef) (v : Option ObjRef)
    (hf : don = false → ∀ g a, (f g a).replySc = a.replySc) :
    PresR (SIKA i M N don) (setReplyObjRef (Z := Unit) f p v) := by
  intro σ r hr
  unfold setReplyObjRef updateSkObjRef at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have ex : σ = x.2 := getSimpleKo_eqPres _ p σ x hx
  rw [← ex] at hr
  have hk := getReplyKo_memA hx
  obtain ⟨-, -, hr2⟩ := setSimpleKo_memA _ _ _ hr
  rw [hr2]
  exact SIKA.upd hk (.reply _ _ fun e => hf e _ _) (idleRdy_nscA (by intro _ _ c; cases c))

theorem asUser_sikA {α : Type} (t : ObjRef) (f : UserMonad α) : PresR (SIKA i M N don) (asUser (Z := Unit) t f) := by
  intro σ r hr
  obtain ⟨x, uc, hk, e⟩ := asUser_memA t f hr
  rw [e]
  exact SIKA.upd hk (.tcb _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩)
    (idleRdy_nscA (by intro _ _ c; cases c))

theorem doMachineOp_sikA {α : Type} (mop : NonDet MachineState α) :
    PresR (SIKA i M N don) (doMachineOp (Z := Unit) mop) := by
  intro σ r hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have e1 : y1 = (σ.machineState, σ) := hy1
  subst e1
  obtain ⟨⟨⟨a, ms'⟩, s2⟩, hy2, hr⟩ := hr
  have e2 : s2 = σ := hy2.2
  subst e2
  obtain ⟨y3, hy3, hr⟩ := hr
  have e3 : y3 = ((), { s2 with machineState := ms' }) := hy3
  subst e3
  have e4 : r = (a, { s2 with machineState := ms' }) := hr
  rw [e4]
  exact ⟨rfl, fun _ => .same _, fun _ _ _ a => Or.inl a, fun _ a => a, Or.inl rfl, id⟩

theorem threadSetSt_sikA (t : ObjRef) (hM : M t) (ts : ThreadState) (hts : ts ≠ .idleThreadState) :
    PresR (SIKA i M N don) (threadSet (Z := Unit) (fun tcb => { tcb with tcbState := ts }) t) := by
  intro σ r hr
  obtain ⟨x, hk, e⟩ := threadSet_memA _ t hr
  rw [e]
  exact SIKA.upd hk (.tcb _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hM, hts⟩, Or.inl rfl, rfl, rfl⟩)
    (idleRdy_nscA (by intro _ _ c; cases c))

theorem setThreadState_sikA (t : ObjRef) (hM : M t) (ts : ThreadState) (hts : ts ≠ .idleThreadState) :
    PresR (SIKA i M N don) (setThreadState (Z := Unit) t ts) := by
  unfold Fl4SpecA64.setThreadState
  refine PresR.bind (threadSetSt_sikA t hM ts hts) (fun _ => fun σ r hr => ?_)
  rw [setThreadStateAct_eq] at hr
  have : r = ((), stsAct σ t) := hr
  rw [this]
  unfold stsAct
  split_ifs
  · exact SIKA.ofQueueE (P := fun _ => False) ⟨rfl, fun _ _ _ a => Or.inl a⟩ (fun _ f => f.elim)
      (Or.inr (Or.inl rfl))
  · exact SIKA.refl σ

theorem threadSetSc_sikA (t : ObjRef) (ht : t ≠ i) (v : Option ObjRef) (hv : M t ∨ v = none) :
    PresR (SIKA i M N true) (setTcbObjRef (Z := Unit) tcbSchedContextUpdate t v) := by
  intro σ r hr
  obtain ⟨x, hk, e⟩ := threadSet_memA _ t hr
  rw [e]
  exact SIKA.upd hk (.tcb _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr ⟨rfl, ht, hv⟩, rfl, rfl⟩)
    (idleRdy_nscA (by intro _ _ c; cases c))

theorem updateSc_sikA (p : ObjRef) (f : SchedContext → SchedContext) (hf : ∀ x, ScIpcA i don p x (f x))
    (hrf : ∀ x, (f x).scRefills = x.scRefills) :
    PresR (SIKA i M N don) (updateSchedContext (Z := Unit) p f) := by
  intro σ r hr
  obtain ⟨y, n, hk, e⟩ := updateSchedContext_memA p f hr
  rw [e]
  exact SIKA.upd hk (.sc _ _ _ (hf y)) (idleRdy_scA hk (hrf y) (hf y).rm)

theorem tcbSchedDeq_sikA (t : ObjRef) : PresR (SIKA i M N don) (tcbSchedAction (Z := Unit) tcbSchedDequeue t) := by
  intro σ r hr
  unfold tcbSchedAction at hr
  obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have hq : PresR (@Eq (State Unit)) (getTcbQueue (Z := Unit) d pr) := by unfold getTcbQueue; eqpres
  obtain ⟨q, hq', hr⟩ := eqPres_mem hq hr
  have eq : q = σ.readyQueues d pr := by
    unfold getTcbQueue at hq'
    obtain ⟨z, hz, hq'⟩ := mem_bindA.1 hq'
    have ez : z = (σ.readyQueues, σ) := hz
    subst ez
    exact congrArg Prod.fst (show (q, σ) = (σ.readyQueues d pr, σ) from hq')
  obtain ⟨q', hq'', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (tcbSchedDequeue t q, σ) := hq''
  subst eq'
  have er : r = ((), { σ with readyQueues := fun d' p =>
      if d' = d ∧ p = pr then tcbSchedDequeue t q else σ.readyQueues d' p }) := hr
  rw [er]
  refine SIKA.ofQueueE (P := fun _ => False) ⟨rfl, fun d' p y hy => Or.inl ?_⟩ (fun _ f => f.elim) (Or.inl rfl)
  simp only at hy
  split_ifs at hy with h
  · rw [h.1, h.2, ← eq]; exact (List.mem_filter.1 hy).1
  · exact hy

theorem tcbReleaseRemove_sikA (t : ObjRef) : PresR (SIKA i M N don) (tcbReleaseRemove (Z := Unit) t) := by
  unfold tcbReleaseRemove
  intro σ r hr
  obtain ⟨qs, hqs, hr⟩ := mem_bindA.1 hr
  have e : qs = (σ.releaseQueue, σ) := hqs
  subst e
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have hu' : u.2.releaseQueue = σ.releaseQueue ∧ SIKA i M N don σ u.2 := by
    unfold NonDet.when at hu
    split_ifs at hu
    · have : u = ((), { σ with reprogramTimer := true }) := hu
      rw [this]
      exact ⟨rfl, rfl, fun _ => .same _, fun _ _ _ a => Or.inl a, fun _ a => a, Or.inl rfl, id⟩
    · have : u = ((), σ) := hu
      rw [this]; exact ⟨rfl, SIKA.refl σ⟩
  obtain ⟨q', hq', hr⟩ := mem_bindA.1 hr
  have eq : q' = (tcbSchedDequeue t σ.releaseQueue, u.2) := hq'
  subst eq
  have er : r = ((), { u.2 with releaseQueue := tcbSchedDequeue t σ.releaseQueue }) := hr
  rw [er]
  refine hu'.2.trans ⟨rfl, fun _ => .same _, fun _ _ _ a => Or.inl a, fun y hy => ?_, Or.inl rfl, id⟩
  rw [hu'.1]; exact (List.mem_filter.1 hy).1

theorem rescheduleRequired_sikA : PresR (SIKA i M N don) (rescheduleRequired (Z := Unit)) := fun σ r hr => by
  obtain ⟨q, e⟩ := rescheduleRequired_memA hr
  exact SIKA.ofQueueE q (fun _ h => Or.inr h.1) (Or.inr (Or.inl e))

theorem possibleSwitchTo_sikA (t : ObjRef) (ht : N t) : PresR (SIKA i M N don) (possibleSwitchTo (Z := Unit) t) :=
  fun σ r hr => by
    obtain ⟨q, e⟩ := possibleSwitchTo_memA t hr
    refine SIKA.ofQueueE q (fun y h => ?_) ?_
    · rcases h with h | h
      · exact Or.inl (h ▸ ht)
      · exact Or.inr h.1
    · rcases e with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨t, ht, e⟩)

theorem testReschedule_sikA (t : ObjRef) : PresR (SIKA i M N don) (testReschedule (Z := Unit) t) := by
  unfold testReschedule
  refine PresR.bind (PresR.gets _) (fun _ => PresR.bind (PresR.gets _) (fun _ => ?_))
  exact PresR.bind (PresR.pure _) (fun _ => PresR.when rescheduleRequired_sikA)

theorem tcbEpDequeue_sikA (t e : ObjRef) (hM : M t) : PresR (SIKA i M N don) (tcbEpDequeue (Z := Unit) t e) := by
  intro σ r hr
  unfold tcbEpDequeue at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨hk, hs⟩ := getEndpoint_mem hx
  rw [hs] at hr
  obtain ⟨q, hq, hr⟩ := eqPres_mem (PresR.pure _) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨q', hq', hr⟩ := eqPres_mem (PresR.pure _) hr
  obtain ⟨ep', hep, hr⟩ := eqPres_mem (PresR.pure _) hr
  have e1 : q = x.1.epQueue := congrArg Prod.fst hq
  have e2 : q' = removeAll t q := congrArg Prod.fst hq'
  have e3 := congrArg Prod.fst hep
  dsimp only at e3
  obtain ⟨y, hy, hr2⟩ := setSimpleKo_memA KernelObject.endpoint e ep' hr
  have ey : x.1 = y := by
    rw [hk] at hy
    exact KernelObject.endpoint.inj (Option.some.inj hy)
  rw [hr2]
  refine SIKA.upd hy (.ep _ _ fun u hu hn => ?_) (idleRdy_nscA (by intro _ _ c; cases c))
  have hu' : u ∈ q' := by
    rw [e2, e1, ey]
    unfold removeAll
    exact List.mem_filter.2 ⟨hu, decide_eq_true fun (c : t = u) => hn (c ▸ hM)⟩
  rw [e3, ey]
  cases q' with
  | nil => cases hu'
  | cons a l =>
    dsimp only
    cases y with
    | idleEP => cases hu
    | sendEP _ => exact hu'
    | recvEP _ => exact hu'

theorem replyUnlinkTcb_sikA (t r : ObjRef) (hM : M t) : PresR (SIKA i M N don) (replyUnlinkTcb (Z := Unit) t r) := by
  unfold replyUnlinkTcb
  refine PresR.bind (eqPres_sikA (getReply_eqPres r)) (fun _ => PresR.bind (PresR.assert _) (fun _ => ?_))
  refine PresR.bind (eqPres_sikA ?_) (fun _ => PresR.bind (PresR.assert _) (fun _ => ?_))
  · unfold getThreadState; exact threadGet_eqPres _ _
  exact PresR.bind (setReplyObjRef_sikA _ _ _ fun _ _ _ => rfl) (fun _ => setThreadState_sikA t hM _ (by intro h; cases h))

/-! ## The refill check -/

/-- A refill-list rewrite of one SC that keeps non-emptiness and a ready head. -/
theorem SIKA.updRef {σ : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (l : List Refill) (hne : y.scRefills ≠ [] → l ≠ [])
    (hr : (refillHd y).rTime ≤ σ.curTime → (refillHd { y with scRefills := l }).rTime ≤ σ.curTime) :
    SIKA i M N don σ { σ with kheap := Function.update σ.kheap p (some (.schedContext { y with scRefills := l } n)) } :=
  SIKA.upd hk (.sc _ _ _ ⟨rfl, rfl, hne, fun _ => ⟨rfl, rfl⟩, Or.inl rfl, fun _ => rfl⟩)
    (fun g => g.updSc hk rfl hr)

theorem updateRefillHd_sikA (p : ObjRef) (f : Refill → Refill) {σ : State Unit}
    (hf : ∀ x : Refill, x.rTime ≤ σ.curTime → (f x).rTime ≤ σ.curTime) {r : Unit × State Unit}
    (hr : r ∈ (updateRefillHd (Z := Unit) p f σ).1) : SIKA i M N don σ r.2 := by
  unfold updateRefillHd at hr
  obtain ⟨y, n, hk, e⟩ := updateSchedContext_memA p _ hr
  rw [e]
  exact SIKA.updRef hk _ (fun _ => List.cons_ne_nil _ _) (hf _)

theorem mergeOverlappingRefills_sikA (p : ObjRef) : PresR (SIKA i M N don) (mergeOverlappingRefills (Z := Unit) p) := by
  intro σ r hr
  unfold mergeOverlappingRefills refillPopHead at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨hd, hhd, hx⟩ := mem_bindA.1 hx
  have ehd : σ = hd.2 := by
    have : PresR (@Eq (State Unit)) (getRefillHead (Z := Unit) p) := by
      unfold getRefillHead; exact PresR.getsThe _
    exact this σ hd hhd
  rw [← ehd] at hx
  obtain ⟨u, hu, hx⟩ := mem_bindA.1 hx
  have ex : x.2 = u.2 := by
    have : x = (hd.1, u.2) := hx
    rw [this]
  obtain ⟨y, n, hk, e1⟩ := updateSchedContext_memA p _ hu
  rw [ex] at hr
  unfold updateRefillHd at hr
  obtain ⟨y', n', hk', e2⟩ := updateSchedContext_memA p _ hr
  rw [e1] at hk' e2
  simp only [Function.update_self] at hk'
  injection hk' with hk'
  injection hk' with hy hn
  subst hn
  rw [e2]
  simp only [Function.update_idem]
  rw [← hy]
  have ehv : hd.1 = refillHd y := by
    by_cases ne : y.scRefills = []
    · exfalso
      have rn : readRefillHead (Z := Unit) p σ = none := by
        show Option.bind (readSchedContext p σ) (fun sc => Option.bind (Fl4Spec.Lookup.oassert (sc.scRefills ≠ []) σ)
          (fun _ => Fl4Spec.Lookup.oreturn (refillHd sc) σ)) = _
        rw [Sched.readSchedContext_eqA hk]
        simp [Fl4Spec.Lookup.oassert, ne, Fl4Spec.Lookup.ofail]
      have g := hhd
      simp [getRefillHead, Fl4Spec.NonDet.getsThe, rn, Fl4Spec.NonDet.assertOpt, Fl4Spec.NonDet.fail] at g
    · have g := hhd
      rw [Sched.getRefillHead_eqA hk ne] at g
      exact congrArg Prod.fst g
  have ex1 : x.1 = hd.1 := by
    have t : x = (hd.1, u.2) := hx
    rw [t]
  refine SIKA.updRef hk _ (fun _ => List.cons_ne_nil _ _) (fun g => ?_)
  show x.1.rTime ≤ σ.curTime
  rw [ex1, ehv]; exact g

theorem refillCheck_sikA (o : Option ObjRef) :
    PresR (SIKA i M N don) (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) o) := by
  have ruc : ∀ p, PresR (SIKA i M N don) (refillUnblockCheck (Z := Unit) p) := fun p => by
    unfold refillUnblockCheck
    refine PresR.bind (eqPres_sikA ?_) (fun _ => PresR.bind (eqPres_sikA (getScRefillReady_eqPres p)) (fun _ => ?_))
    · unfold isRoundRobin
      exact PresR.bind (getSchedContext_eqPres p) (fun _ => PresR.pure _)
    refine PresR.when ?_
    intro σ r hr
    obtain ⟨ct, hct, hr⟩ := eqPres_mem (PresR.gets _) hr
    have ect : ct = σ.curTime := congrArg Prod.fst (show (ct, σ) = (σ.curTime, σ) from hct)
    obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
    have R1 : SIKA i M N don σ u.2 := updateRefillHd_sikA _ _ (fun _ _ => by rw [ect]; exact BitVec.le_refl _) hu
    have rest : PresR (SIKA i M N don) (NonDet.modify (fun s : State Unit => { s with reprogramTimer := true }) >>= fun _ =>
        refillHeadOverlappingLoop (Z := Unit) p) := by
      refine PresR.bind (PresR.modify _ (fun σ => ?_)) (fun _ => ?_)
      · exact ⟨rfl, fun _ => .same _, fun _ _ _ a => Or.inl a, fun _ a => a, Or.inl rfl, id⟩
      · unfold refillHeadOverlappingLoop
        exact PresR.whileLoop (fun _ => mergeOverlappingRefills_sikA p) _
    exact R1.trans (rest u.2 r hr)
  unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck
  cases o with
  | none => exact PresR.pure _
  | some p =>
    show PresR _ (_ >>= _)
    refine PresR.bind (eqPres_sikA (getSchedContext_eqPres p)) (fun _ => ?_)
    refine PresR.bind (PresR.gets _) (fun _ => PresR.bind (PresR.pure _) (fun _ => ?_))
    exact PresR.when (PresR.when (ruc p))

/-! ## Donation and the reply push -/

/-- `sched_context_donate` of an SC bound to `t` (not `idle_sc_ptr`) to `d`. -/
theorem schedContextDonate_sikA (sc d t : ObjRef) (hsc : sc ≠ idleScPtr) (hd : d ≠ i) (ht : t ≠ i) (hMd : M d) :
    PresRC (SIKA i M N true) (fun s => ∀ y k, s.kheap sc = some (.schedContext y k) → y.scTcb = some t)
      (schedContextDonate (Z := Unit) sc d) := by
  intro σ hσ r hr
  unfold schedContextDonate at hr
  obtain ⟨⟨f, s1⟩, h1, hr⟩ := mem_bindA.1 hr
  obtain ⟨hs, y, k, hk, hv⟩ := getScObjRef_mem h1
  simp only at hs hv hr
  subst hs
  have ef : f = some t := hv.trans (hσ y k hk)
  subst ef
  have tail : PresR (SIKA i M N true) (do
      setScObjRef scTcbUpdate sc (some d)
      setTcbObjRef (Z := Unit) tcbSchedContextUpdate d (some sc)) := by
    refine PresR.bind ?_ (fun _ => threadSetSc_sikA d hd _ (Or.inl hMd))
    exact updateSc_sikA sc _ (fun _ => ⟨rfl, rfl, id, fun e => absurd e hsc,
      Or.inr ⟨rfl, fun e => hd (Option.some.inj e)⟩, fun e => by cases e⟩)
      (fun _ => rfl)
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  refine SIKA.trans ?_ (tail _ _ hr)
  unfold NonDet.when at hu
  rw [if_pos (by simp)] at hu
  have body : PresR (SIKA i M N true) (do
      tcbSchedAction (Z := Unit) tcbSchedDequeue t
      tcbReleaseRemove t
      setTcbObjRef tcbSchedContextUpdate t none
      testReschedule t) :=
    PresR.bind (tcbSchedDeq_sikA _) fun _ => PresR.bind (tcbReleaseRemove_sikA _) fun _ =>
      PresR.bind (threadSetSc_sikA _ ht _ (Or.inr rfl)) fun _ => testReschedule_sikA _
  exact PresR.bind_pure t _ body s1 u hu

/-- SC thread links are kept (backwards). -/
def ScThA (σ σ' : State Unit) : Prop :=
  ∀ p y k, σ'.kheap p = some (.schedContext y k) → ∃ x, σ.kheap p = some (.schedContext x k) ∧ y.scTcb = x.scTcb

instance : PreO ScThA :=
  ⟨fun _ _ y _ h => ⟨y, h, rfl⟩, fun h1 h2 p y k h => by
    obtain ⟨x, hx, e⟩ := h2 p y k h
    obtain ⟨w, hw, e'⟩ := h1 p x k hx
    exact ⟨w, hw, e.trans e'⟩⟩

theorem bindScReply_sikA (sc r : ObjRef) (hsc : sc ≠ idleScPtr) :
    PresR (SIKA i M N true) (bindScReply (Z := Unit) sc r) := by
  unfold bindScReply
  refine PresR.bind (eqPres_sikA ?_) (fun l => ?_)
  · show PresR (@Eq (State Unit)) (NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) sc))
    unfold NonDet.liftM
    exact PresR.bind (getSchedContext_eqPres sc) (fun _ => PresR.pure _)
  have rest : PresR (SIKA i M N true) (do
      setScObjRef scRepliesUpdate sc (r :: l)
      setReplyObjRef (Z := Unit) replyScUpdate r (some sc)) := by
    refine PresR.bind ?_ (fun _ => setReplyObjRef_sikA _ _ _ fun e => by cases e)
    exact updateSc_sikA sc _ (fun _ => ⟨rfl, rfl, id, fun e => absurd e hsc, Or.inl rfl, fun e => by cases e⟩)
      (fun _ => rfl)
  cases l with
  | nil => exact rest
  | cons a l => exact PresR.bind (setReplyObjRef_sikA _ _ _ fun e => by cases e) (fun _ => rest)

theorem setReplyObjRef_scThA (f : (Option ObjRef → Option ObjRef) → Reply → Reply) (p : ObjRef) (v : Option ObjRef) :
    PresR ScThA (setReplyObjRef (Z := Unit) f p v) := by
  unfold setReplyObjRef updateSkObjRef
  refine PresR.bind (fun s x hx => ?_) (fun _ => fun s x hx => ?_)
  · rw [← getSimpleKo_eqPres _ p s x hx]; exact PreO.refl s
  · obtain ⟨y, hk, e⟩ := setSimpleKo_memA _ _ _ hx
    intro q z k hz
    rw [e] at hz
    change Function.update s.kheap p _ q = _ at hz
    by_cases c : q = p
    · rw [c, Function.update_self] at hz; cases hz
    · rw [Function.update_of_ne c] at hz; exact ⟨z, hz, rfl⟩

theorem bindScReply_scThA (sc r : ObjRef) : PresR ScThA (bindScReply (Z := Unit) sc r) := by
  have ro : ∀ {α : Type} {m : SMonad Unit α}, PresR (@Eq (State Unit)) m → PresR ScThA m :=
    fun h s x hx => by rw [← h s x hx]; exact PreO.refl s
  unfold bindScReply
  refine PresR.bind (ro ?_) (fun l => ?_)
  · show PresR (@Eq (State Unit)) (NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) sc))
    unfold NonDet.liftM
    exact PresR.bind (getSchedContext_eqPres sc) (fun _ => PresR.pure _)
  have rest : PresR ScThA (do
      setScObjRef scRepliesUpdate sc (r :: l)
      setReplyObjRef (Z := Unit) replyScUpdate r (some sc)) := by
    refine PresR.bind (fun s x hx => ?_) (fun _ => setReplyObjRef_scThA _ _ _)
    obtain ⟨y, n, hk, e⟩ := updateSchedContext_memA sc _ hx
    intro q z k hz
    rw [e] at hz
    change Function.update s.kheap sc _ q = _ at hz
    by_cases c : q = sc
    · subst c
      rw [Function.update_self] at hz
      cases hz
      exact ⟨y, hk, rfl⟩
    · rw [Function.update_of_ne c] at hz; exact ⟨z, hz, rfl⟩
  cases l with
  | nil => exact rest
  | cons a l => exact PresR.bind (setReplyObjRef_scThA _ _ _) (fun _ => rest)

/-- A step of the donation-free prefix, along "reached from `σ0` without donation". -/
theorem PresRC.sik_stepA {α β : Type} {σ0 : State Unit} {m : SMonad Unit α} {f : α → SMonad Unit β}
    (hm : PresR (SIKA i M N false) m) (hf : ∀ a, PresRC (SIKA i M N don) (SIKA i M N false σ0) (f a)) :
    PresRC (SIKA i M N don) (SIKA i M N false σ0) (NonDet.bind m f) :=
  PresRC.bind_inv (fun s hs x hx => ⟨(hm s x hx).upTo, hs.trans (hm s x hx)⟩) hf

theorem PresRC.bind_valA {σ α β : Type} {R : σ → σ → Prop} [PreO R] {P : σ → Prop} {Q : α → Prop} {m : NonDet σ α}
    {f : α → NonDet σ β} (hm : ∀ s, P s → ∀ x ∈ (m s).1, R s x.2 ∧ P x.2 ∧ Q x.1) (hf : ∀ a, Q a → PresRC R P (f a)) :
    PresRC R P (NonDet.bind m f) := fun s hs x hx => by
  obtain ⟨y, hy, hx'⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hm s hs y hy
  exact PreO.trans h1 (hf y.1 h3 y.2 h2 x hx')

theorem SIKA.tcbF {σ σ' : State Unit} (R : SIKA i M N don σ σ') {p : ObjRef} {x : Tcb} (h : σ.kheap p = some (.tcb x)) :
    ∃ y, σ'.kheap p = some (.tcb y) ∧ TcbIpcA i M don p x y := by
  have o := R.obj p
  rw [h] at o
  generalize eb : σ'.kheap p = b at o
  cases o with
  | same => exact ⟨x, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩
  | tcb _ y g => exact ⟨y, rfl, g⟩

/-- The facts a donation of `t`'s SC needs at the start state. -/
def DonA (σ : State Unit) (t : ObjRef) (x : Tcb) : Prop :=
  ∀ sc, x.tcbSchedContext = some sc → sc ≠ idleScPtr ∧
    ∀ y k, σ.kheap sc = some (.schedContext y k) → y.scTcb = some t

theorem DonA.keep {σ s : State Unit} {t sc : ObjRef} {x : Tcb} (h : DonA σ t x) (hs : x.tcbSchedContext = some sc)
    (R : SIKA i M N false σ s) : ∀ y k, s.kheap sc = some (.schedContext y k) → y.scTcb = some t := by
  intro y k e
  have o := R.obj sc
  rw [e] at o
  generalize ea : σ.kheap sc = a at o
  cases o with
  | same => exact (h sc hs).2 y k ea
  | sc x0 _ _ g =>
    rcases g.th with g | g
    · rw [g]; exact (h sc hs).2 x0 k ea
    · cases g.1

theorem SIKA.tcbScA {σ s : State Unit} {t : ObjRef} {x : Tcb} (R : SIKA i M N false σ s)
    (h : σ.kheap t = some (.tcb x)) : ∃ y, s.kheap t = some (.tcb y) ∧ y.tcbSchedContext = x.tcbSchedContext := by
  have o := R.obj t
  rw [h] at o
  generalize eb : s.kheap t = b at o
  cases o with
  | same => exact ⟨x, rfl, rfl⟩
  | tcb _ y g =>
    rcases g.sc with e | e
    · exact ⟨y, rfl, e⟩
    · cases e.1

theorem replyPush_sikA {σ : State Unit} {t d r : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hD : DonA σ t x) (hM : M t) (hMd : M d) (hti : t ≠ i) (hdi : d ≠ i) (cd : Bool) :
    PresRC (SIKA i M N true) (SIKA i M N false σ) (replyPush (Z := Unit) t d r cd) := by
  unfold replyPush
  intro s hs z hz
  obtain ⟨⟨c, s1⟩, h1, hz⟩ := mem_bindA.1 hz
  unfold getTcbObjRef at h1
  obtain ⟨y, hy, ey⟩ := SIKA.tcbScA hs hk
  have e1 := threadGet_valA Tcb.tcbSchedContext hy h1
  obtain ⟨ec, es⟩ := Prod.mk.inj e1
  subst es
  rw [ey] at ec
  subst ec
  refine PresRC.sik_stepA (σ0 := σ) (eqPres_sikA (threadGet_eqPres _ d)) (fun cc => ?_) s1 hs z hz
  refine PresRC.sik_stepA (setReplyObjRef_sikA _ _ _ fun _ _ _ => rfl) (fun _ => ?_)
  refine PresRC.sik_stepA (setThreadState_sikA t hM _ (by intro h; cases h)) (fun _ => ?_)
  intro s2 hs2 w hw
  unfold NonDet.when at hw
  split_ifs at hw with hg
  swap
  · have : w = ((), s2) := hw
    rw [this]; exact SIKA.refl _
  cases hsc : x.tcbSchedContext with
  | none => exact absurd hsc hg.1
  | some sc =>
    rw [hsc] at hw
    obtain ⟨u, hu, hw⟩ := mem_bindA.1 hw
    refine (bindScReply_sikA sc r (hD sc hsc).1 s2 u hu).trans
      (schedContextDonate_sikA sc d t (hD sc hsc).1 hdi hti hMd u.2 (fun y k e => ?_) w hw)
    obtain ⟨x0, e0, th⟩ := bindScReply_scThA sc r s2 u hu sc y k e
    rw [th]; exact hD.keep hsc hs2 x0 k e0

/-! ## `send_ipc` -/

/-- The user-memory frame together with `SIKA`. -/
def UKA (B : Word → Prop) (i : ObjRef) (M N : ObjRef → Prop) (σ σ' : State Unit) : Prop :=
  UFrA B σ σ' ∧ SIKA i M N false σ σ'

instance (B : Word → Prop) : PreO (UKA B i M N) :=
  ⟨fun s => ⟨PreO.refl s, SIKA.refl s⟩, fun h1 h2 => ⟨PreO.trans h1.1 h2.1, h1.2.trans h2.2⟩⟩

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `do_ipc_transfer` (no fault, no extra caps) is `SIKA`. -/
theorem doIpcTransfer_sikA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {snd rcv : U64}
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) (hf : xs.tcbFault = none)
    (hal : ∀ rb, ipcBufOfA true xr = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) :
    PresRC (SIKA i M N false) (· = σ) (doIpcTransfer (Z := Unit) (specPtr snd) ep badge grant (specPtr rcv)) := by
  intro s hs x hx
  refine (doIpcTransfer_genA (R := UKA (BufBytesA (ipcBufOfA true xr)) i M N) (B := BufBytesA (ipcBufOfA true xr))
    (fun _ _ h => h.1) (fun t f s y hy => ⟨UFrA.of_fr (asUser_presA t f s y hy), asUser_sikA t f s y hy⟩)
    (fun a s y hy => ⟨UFrA.of_fr (doMachineOp_presA _ (loadWord_keepA a) s y hy), doMachineOp_sikA _ s y hy⟩)
    (rbo := ipcBufOfA true xr) (fun rb e k hk v s y hy => ⟨e ▸ storeWordOffs_ufrA rb hk v s y hy, ?_⟩)
    hPl sf hR hV htr hks hkr rfl hf hal ep badge grant hcaps s hs x hx).2
  unfold storeWordOffs at hy
  exact (PresR.bind (R := SIKA i M N false) PresR.get fun _ => PresR.bind (PresR.assert _) fun _ =>
    doMachineOp_sikA _) s y hy

/-- **Every outcome of `send_ipc` to a waiting receiver `d` is `SIKA`** (module docstring). -/
theorem sendIpc_recv_sikA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hf : xt.tcbFault = none) (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool)
    (hcaps : g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (hMt : M (specPtr t)) (hMd : M (specPtr d)) (hNd : N (specPtr d))
    (hti : specPtr t ≠ i) (hdi : specPtr d ≠ i) (hD : DonA σ (specPtr t) xt)
    (hcd : cd = true → xt.tcbSchedContext ≠ none) {don : Bool}
    (hdon : don = false → cd = false ∧ (call = false ∨ (g = false ∧ gr = false) ∨
      ∀ e' r dd, xd.tcbState ≠ .blockedOnReceive e' (some r) dd)) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1, SIKA i M N don σ x.2 := by
  suffices H : PresRC (SIKA i M N don) (· = σ)
      (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e) from fun x hx => H σ rfl x hx
  unfold sendIpc
  refine PresRC.bind_oneA (getEndpoint_eq hk) ?_
  refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s)
    (fun s h => h ▸ ⟨fun _ _ h => h, PreO.refl s, SIKA.refl s⟩) ?_
  cases blk <;> dsimp only
  all_goals
    refine PresRC.bind_inv (fun s hs x hx => ?_) (fun _ => ?_)
    · have h1 := tcbEpDequeue_sikA (i := i) (M := M) (N := N) (don := false) _ e hMd s x hx
      have h2 : SchedFrameA s x.2 := SPresInst.pres s x hx
      exact ⟨h1.upTo, PreO.trans hs.1 (TKInst.pres s x hx), PreO.trans hs.2.1 h2, hs.2.2.trans h1⟩
    refine PresRC.bind_valA (P := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s)
      (Q := fun rs => rs = xd.tcbState) (fun s hs x hx => ?_) (fun recvState hrs => ?_)
    · have hz : x = (xd.tcbState, s) := by
        unfold getThreadState at hx
        exact threadGet_valA _ (hs.1 _ _ hkd) hx
      subst hz; exact ⟨SIKA.refl s, hs, rfl⟩
    cases recvState
    case blockedOnReceive a r dd =>
      dsimp only
      refine PresRC.bind_pureA r ?_
      refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s) (fun _ h => h) ?_
      intro s hs x hx
      obtain ⟨y, hy, hx⟩ := hx
      have hT : SIKA i M N false s y.2 :=
        doIpcTransfer_sikA hPl sf (hR.specSchedA hs.2.1.1) hV htr (hs.1 _ _ hkt) (hs.1 _ _ hkd) hf hal _ _ _ hcaps
          s rfl y hy
      refine SIKA.trans hT.upTo ?_
      refine (?_ : PresRC (SIKA i M N don) (SIKA i M N false σ) _) y.2 (hs.2.2.trans hT) x hx
      refine PresRC.sik_stepA ?_ (fun _ => ?_)
      · cases r with
        | none => exact PresR.pure _
        | some r => exact replyUnlinkTcb_sikA _ _ hMd
      refine PresRC.sik_stepA (eqPres_sikA (threadGet_eqPres _ _)) (fun scOpt => ?_)
      refine PresRC.bind_valA (Q := fun fault => fault = none) (fun s hs x hx => ?_) (fun fault hfault => ?_)
      · obtain ⟨y, hy, g⟩ := SIKA.tcbF hs hkt
        have hz := threadGet_valA Tcb.tcbFault hy hx
        subst hz
        exact ⟨SIKA.refl s, hs, g.fault.trans hf⟩
      have tail : PresR (SIKA i M N don) (do
          setThreadState (specPtr d) .running
          let destSc ← getTcbObjRef Tcb.tcbSchedContext (specPtr d)
          ifSporadicCurScTestRefillUnblockCheck destSc
          possibleSwitchTo (Z := Unit) (specPtr d)) :=
        PresR.bind (setThreadState_sikA _ hMd _ (by intro h; cases h)) fun _ =>
          PresR.bind (eqPres_sikA (threadGet_eqPres _ _)) fun _ =>
            PresR.bind (refillCheck_sikA _) fun _ => possibleSwitchTo_sikA _ hNd
      have inact : PresRC (SIKA i M N don) (SIKA i M N false σ) (setThreadState (Z := Unit) (specPtr t) .inactive) :=
        PresRC.of_pres fun s x hx => (setThreadState_sikA (don := false) _ hMt _ (by intro h; cases h) s x hx).upTo
      split_ifs with c1 c2
      · refine PresRC.bind_last ?_ (fun _ => tail)
        cases r with
        | none => exact absurd rfl c2.2
        | some r =>
          cases don with
          | true => exact replyPush_sikA hkt hD hMt hMd hti hdi _
          | false =>
            rcases (hdon rfl).2 with rfl | ⟨rfl, rfl⟩ | hr
            · exact absurd c1 (by simp [hfault])
            · exact absurd c2.1 (by simp)
            · exact absurd hrs.symm (hr _ _ _)
      · exact PresRC.bind_last inact (fun _ => tail)
      · refine PresRC.bind_last ?_ (fun _ => tail)
        intro s hs x hx
        unfold NonDet.when at hx
        split_ifs at hx with hg
        swap
        · have : x = ((), s) := hx
          rw [this]; exact SIKA.refl _
        cases don with
        | false => rw [(hdon rfl).1] at hg; exact absurd hg.1 (by simp)
        | true =>
          obtain ⟨⟨c, s1⟩, h1, hx⟩ := mem_bindA.1 hx
          unfold getTcbObjRef at h1
          obtain ⟨y, hy, ey⟩ := SIKA.tcbScA hs hkt
          obtain ⟨ec, es⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbSchedContext hy h1)
          subst es
          rw [ey] at ec
          subst ec
          cases hsc : xt.tcbSchedContext with
          | none => exact absurd hsc (hcd hg.1)
          | some sc =>
            rw [hsc] at hx
            exact schedContextDonate_sikA sc (specPtr d) (specPtr t) (hD sc hsc).1 hdi hti hMd s1 (hD.keep hsc hs) x hx
    all_goals (dsimp only; exact PresRC.bind_fail)

end

/-- **The receiver ends `Running`** in every outcome of `send_ipc` to it. -/
theorem sendIpc_recv_runningA {σ : State Unit} {t d e : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.recvEP (d :: q)))) (blk call : Bool) (badge : Badge) (g gr cd : Bool) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd t e σ).1, StIs d .running x.2 := by
  have skip : ∀ {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} {Q : β → State Unit → Prop},
      (∀ a, HT (fun _ => True) (f a) Q) → HT (fun _ => True) (m >>= f) Q :=
    fun h => HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) h
  have tail : HT (fun _ => True) (do
      setThreadState (Z := Unit) d .running
      let destSc ← getTcbObjRef Tcb.tcbSchedContext d
      ifSporadicCurScTestRefillUnblockCheck destSc
      possibleSwitchTo d) (fun _ σ => StIs d .running σ) := by
    refine HT.bind (Q := fun _ σ => StIs d .running σ) ?_ fun _ => ?_
    · unfold Fl4SpecA64.setThreadState
      refine HT.bind (Q := fun _ σ => StIs d .running σ) (fun σ _ r hr y hy => ?_) fun _ σ h r hr => ?_
      · obtain ⟨x, -, e⟩ := threadSet_memA _ d hr
        rw [e] at hy
        have : ({ x with tcbState := .running } : Tcb) = y := by simpa using hy
        rw [← this]
      · rw [setThreadStateAct_eq] at hr
        have e : r = ((), stsAct σ d) := hr
        rw [e]
        exact fun y hy => h y (by rwa [stsAct_kheap] at hy)
    refine HT.bind (Q := fun _ σ => StIs d .running σ) (fun σ h r hr => by
      have e : r.2 = σ := ((threadGet_eqPres _ _) σ r hr).symm
      rw [e]; exact h) fun sc => ?_
    refine HT.bind (Q := fun _ σ => StIs d .running σ) (fun σ h r hr =>
      (StIs.frame d .running).keep σ _ ((by unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres :
        TPres (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) sc)) σ r hr) h) fun _ => ?_
    intro σ h r hr y hy
    exact h y (((KPresInst.pres : PresR TcbCellsEq (possibleSwitchTo (Z := Unit) d)) σ r hr).2 _ _ |>.2 hy)
  suffices H : HT (fun s => s = σ) (sendIpc (Z := Unit) blk call badge g gr cd t e) (fun _ s => StIs d .running s) from
    fun x hx => H σ rfl x hx
  unfold sendIpc
  intro s hs x hx
  subst hs
  obtain ⟨y, hy, hx'⟩ := mem_bindA.1 hx
  clear hx
  rw [getEndpoint_eq hk] at hy
  have ey : y = (.recvEP (d :: q), s) := hy
  subst ey
  revert x hx'
  cases blk <;> dsimp only
  all_goals
    intro x hx
    refine (?_ : HT (fun _ => True) _ (fun _ s => StIs d .running s)) s trivial x hx
    refine skip fun _ => skip fun rs => ?_
    cases rs
    case blockedOnReceive a r dd =>
      dsimp only
      refine skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun fault => ?_
      split_ifs
      · exact skip fun _ => tail
      · exact skip fun _ => tail
      · exact skip fun _ => tail
    all_goals
      dsimp only
      intro s _ r hr
      obtain ⟨z, hz, -⟩ := mem_bindA.1 hr
      exact absurd hz (Set.notMem_empty _)

/-! ## Transports -/

theorem SIKA.tcbB {σ σ' : State Unit} (R : SIKA i M N don σ σ') {p : ObjRef} {y : Tcb} (h : σ'.kheap p = some (.tcb y)) :
    ∃ x, σ.kheap p = some (.tcb x) ∧ TcbIpcA i M don p x y := by
  have o := R.obj p
  rw [h] at o
  generalize ea : σ.kheap p = a at o
  cases o with
  | same => exact ⟨y, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩
  | tcb x _ g => exact ⟨x, rfl, g⟩

theorem SIKA.scF {σ σ' : State Unit} (R : SIKA i M N don σ σ') {p : ObjRef} {x : SchedContext} {k : Nat}
    (h : σ.kheap p = some (.schedContext x k)) :
    ∃ y, σ'.kheap p = some (.schedContext y k) ∧ ScIpcA i don p x y := by
  have o := R.obj p
  rw [h] at o
  generalize eb : σ'.kheap p = b at o
  cases o with
  | same => exact ⟨x, rfl, rfl, rfl, id, fun _ => ⟨rfl, rfl⟩, Or.inl rfl, fun _ => rfl⟩
  | sc _ y _ g => exact ⟨y, rfl, g⟩

theorem SIKA.scB {σ σ' : State Unit} (R : SIKA i M N don σ σ') {p : ObjRef} {y : SchedContext} {k : Nat}
    (h : σ'.kheap p = some (.schedContext y k)) :
    ∃ x, σ.kheap p = some (.schedContext x k) ∧ ScIpcA i don p x y := by
  have o := R.obj p
  rw [h] at o
  generalize ea : σ.kheap p = a at o
  cases o with
  | same => exact ⟨y, rfl, rfl, rfl, id, fun _ => ⟨rfl, rfl⟩, Or.inl rfl, fun _ => rfl⟩
  | sc x _ _ g => exact ⟨x, rfl, g⟩

theorem SIKA.ipcKeep {σ σ' : State Unit} (R : SIKA i M N don σ σ') : IpcKeepA σ σ' :=
  ⟨fun _ _ h => by
      obtain ⟨y, e, g⟩ := R.tcbF h
      exact ⟨y, e, g.fault, g.frame, g.buf, g.mcp, g.yt, g.flags⟩,
   fun _ _ _ h => by
      obtain ⟨y, e, g⟩ := R.scF h
      exact ⟨y, _, e, g.yf⟩,
   fun _ _ _ h => by
      obtain ⟨x, e, g⟩ := R.scB h
      exact ⟨x, _, e, g.yf⟩⟩

theorem SIKA.ntfnF {σ σ' : State Unit} (R : SIKA i M N don σ σ') {p : ObjRef} {x : Notification}
    (h : σ.kheap p = some (.notification x)) : σ'.kheap p = some (.notification x) := by
  have o := R.obj p
  rw [h] at o
  generalize eb : σ'.kheap p = b at o
  cases o with
  | same => rfl

theorem SIKA.epF {σ σ' : State Unit} (R : SIKA i M N don σ σ') {p : ObjRef} {x : Endpoint}
    (h : σ.kheap p = some (.endpoint x)) :
    ∃ y, σ'.kheap p = some (.endpoint y) ∧ ∀ u ∈ x.epQueue, ¬ M u → u ∈ y.epQueue := by
  have o := R.obj p
  rw [h] at o
  generalize eb : σ'.kheap p = b at o
  cases o with
  | same => exact ⟨x, rfl, fun _ h _ => h⟩
  | ep _ y g => exact ⟨y, rfl, g⟩

theorem SIKA.replyB {σ σ' : State Unit} (R : SIKA i M N false σ σ') {p : ObjRef} {y : Reply}
    (h : σ'.kheap p = some (.reply y)) : ∃ x, σ.kheap p = some (.reply x) ∧ y.replySc = x.replySc := by
  have o := R.obj p
  rw [h] at o
  generalize ea : σ.kheap p = a at o
  cases o with
  | same => exact ⟨y, rfl, rfl⟩
  | reply x _ g => exact ⟨x, rfl, g rfl⟩

/-- A cap of an object of the new state is a cap of the old object. -/
theorem SIKA.capOfA {σ σ' : State Unit} (R : SIKA i M N don σ σ') (p : ObjRef) (b : CnodeIndex) :
    (σ'.kheap p).bind (fun o => capOf o b) = (σ.kheap p).bind (fun o => capOf o b) := by
  have o := R.obj p
  generalize σ.kheap p = a at o ⊢
  generalize σ'.kheap p = c at o ⊢
  cases o with
  | same => rfl
  | tcb x y g => simp [capOf, g.caps]
  | sc => rfl
  | ep => rfl
  | reply => rfl

theorem SIKA.specCap {σ σ' : State Unit} (R : SIKA i M N don σ σ') (sl : CslotPtr) :
    specCapAtA σ' sl = specCapAtA σ sl := by
  have o := R.obj sl.1
  unfold specCapAtA
  generalize σ.kheap sl.1 = a at o ⊢
  generalize σ'.kheap sl.1 = c at o ⊢
  cases o with
  | same => rfl
  | tcb x y g => simp only [g.caps]
  | sc => rfl
  | ep => rfl
  | reply => rfl

theorem SIKA.irqA {σ σ' : State Unit} (R : SIKA i M N don σ σ') (h : SpecIrqA σ) : SpecIrqA σ' := by
  have hnode : σ'.interruptIrqNode = σ.interruptIrqNode := by rw [R.frame]
  have hct : ∀ k p, capTableAt k p σ' ↔ capTableAt k p σ := fun k p => by
    have o := R.obj p
    unfold capTableAt
    generalize σ.kheap p = a at o ⊢
    generalize σ'.kheap p = c at o ⊢
    cases o <;> simp
  have capB : ∀ p o' b c, σ'.kheap p = some o' → capOf o' b = some c →
      ∃ o, σ.kheap p = some o ∧ capOf o b = some c := fun p o' b c hp hc => by
    have e := R.capOfA p b
    rw [hp] at e
    cases hk : σ.kheap p with
    | none => rw [hk] at e; simp [hc] at e
    | some o => rw [hk] at e; exact ⟨o, rfl, e.symm.trans hc⟩
  obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := h
  refine ⟨⟨⟨?_, fun irq hi => ?_⟩, fun irq hi k hk => ?_⟩, fun irq hi o b c ho hc => ?_, fun p o b c ho hc => ?_⟩
  · rw [hnode]; exact hinj
  · rw [hnode]; exact (hct _ _).2 (hcn irq hi)
  · rw [hnode] at hk; exact hdom irq hi k ((hct _ _).1 hk)
  · rw [hnode] at ho
    obtain ⟨o0, h0, hc0⟩ := capB _ _ _ _ ho hc
    exact hsl irq hi o0 b c h0 hc0
  · rw [hnode]
    obtain ⟨o0, h0, hc0⟩ := capB _ _ _ _ ho hc
    exact href p o0 b c h0 hc0

/-- **`SInvXA`** across an `SIKA` step: the movers are no idle thread, the new queue members are neither current nor
idle and end runnable, no queued thread moves, and no switch is pending. -/
theorem SIKA.sinv {σ σ' : State Unit} {m : McState} {n : Nat} (R : SIKA σ.idleThread M N don σ σ')
    (h : SInvXA σ m n) (hMi : ∀ c < n, ¬ M (m.idleThreadOf c)) (hMI : ¬ M σ.idleThread)
    (hMq : ∀ y, M y → ∀ d p, y ∉ σ.readyQueues d p)
    (hN : ∀ y, N y → y ≠ σ.curThread ∧ y ≠ σ.idleThread ∧ (∀ c < n, m.idleThreadOf c ≠ y) ∧
      ∀ z, σ'.kheap y = some (.tcb z) → runnable z.tcbState = true)
    (hN' : ∀ y, N y → ∃ z, σ.kheap y = some (.tcb z))
    (hsw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hMrls : ∀ y, M y → y ∉ σ.releaseQueue)
    (hRdy : RdyA σ)
    (hMf : ∀ p, M p → ∀ x y, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb y) → y.tcbFault ≠ none →
      FaultStA y.tcbState) : SInvXA σ' m n := by
  have e := R.frame
  have hcons : σ'.consumedTime = σ.consumedTime := by rw [e]
  have hcur : σ'.curThread = σ.curThread := by rw [e]
  have hidle : σ'.idleThread = σ.idleThread := by rw [e]
  have hcsc : σ'.curSc = σ.curSc := by rw [e]
  have newq : ∀ d p y, y ∈ σ'.readyQueues d p → y ∈ σ.readyQueues d p ∨ N y := fun d p y hy => by
    rcases R.rq d p y hy with a | a | a
    · exact Or.inl a
    · exact Or.inr a
    · exact absurd a (hsw y)
  refine
    { mc := h.mc
      view := by unfold McView; rw [hidle]; exact h.view
      curTcb := by
        obtain ⟨x, hx⟩ := h.curTcb
        obtain ⟨y, hy, -⟩ := R.tcbF hx
        exact ⟨y, by rw [hcur]; exact hy⟩
      idleTcb := by
        obtain ⟨x, hx, hs⟩ := h.idleTcb
        obtain ⟨y, hy, g⟩ := R.tcbF hx
        exact ⟨y, by rw [hidle]; exact hy, (g.st.resolve_right fun a => hMI a.1).trans hs⟩
      onlyIdle := fun t y hy hs => by
        obtain ⟨x, hx, g⟩ := R.tcbB hy
        rcases g.st with a | a
        · exact h.onlyIdle t x hx (a.symm.trans hs)
        · exact absurd hs a.2
      idleSc := by
        obtain ⟨x, y, k, h1, h2, h3, h4⟩ := h.idleSc
        obtain ⟨x', h1', gx⟩ := R.tcbF h1
        obtain ⟨y', h3', gy⟩ := R.scF h3
        refine ⟨x', y', k, by rw [hidle]; exact h1', ?_, h3', by rw [hidle]; exact (gy.idle rfl).1.trans h4⟩
        exact (gx.sc.resolve_right fun a => a.2.1 rfl).trans h2
      curSc := by
        obtain ⟨y, k, hy⟩ := h.curSc
        obtain ⟨y', h', -⟩ := R.scF hy
        exact ⟨y', k, by rw [hcsc]; exact h'⟩
      ctQ := fun ha d p hm => by
        rw [hcur] at hm
        have ha0 : σ.schedulerAction = .resumeCurThread := by
          rcases R.act with e | e | ⟨y, -, e⟩
          · rw [← e]; exact ha
          · rw [e] at ha; cases ha
          · rw [e] at ha; cases ha
        rcases newq d p _ hm with a | a
        · exact h.ctQ ha0 d p a
        · exact (hN _ a).1 rfl
      idleQ := fun d p c hc hm => by
        rcases newq d p _ hm with a | a
        · exact h.idleQ d p c hc a
        · exact (hN _ a).2.2.1 c hc rfl
      rq := fun d p t ht => by
        rcases newq d p t ht with a | a
        · obtain ⟨x, hx, hr⟩ := h.rq d p t a
          obtain ⟨y, hy, g⟩ := R.tcbF hx
          exact ⟨y, hy, by rw [g.st.resolve_right fun b => hMq t b.1 d p a]; exact hr⟩
        · obtain ⟨x, hx⟩ := hN' t a
          obtain ⟨y, hy, -⟩ := R.tcbF hx
          exact ⟨y, hy, (hN t a).2.2.2 y hy⟩
      rls := fun t ht => by
        obtain ⟨x, hx⟩ := h.rls t (R.rls t ht)
        obtain ⟨y, hy, -⟩ := R.tcbF hx
        exact ⟨y, hy⟩
      rpos := fun p y k hy a => by
        obtain ⟨x, hx, g⟩ := R.scB hy
        exact g.ne (h.rpos p x k hx (by unfold scActive at a ⊢; rw [← g.rm]; exact a))
      irqN := R.irqA h.irqN
      zc := fun t x' hx e' hr => by
        obtain ⟨x, hx0, g⟩ := R.tcbB hx
        have hr0 := R.rls t hr
        have es : x.tcbSchedContext = x'.tcbSchedContext :=
          g.sc.elim (fun a => a.symm) (fun d => d.2.2.elim (fun hm => absurd hr0 (hMrls t hm))
            (fun hn => absurd (hn.symm.trans e') (Option.some_ne_none _).symm))
        rw [hcons]
        exact h.zc t x hx0 (by rw [es, e', hcsc]) hr0
      rlsRun := fun t ht => by
        have hr0 := R.rls t ht
        obtain ⟨x, hx, hr⟩ := h.rlsRun t hr0
        obtain ⟨y, hy, g⟩ := R.tcbF hx
        exact ⟨y, hy, by rw [g.st.resolve_right fun b => hMrls t b.1 hr0]; exact hr⟩
      curScReady := (R.rdy hRdy).2
      faultSt := fun p y hy hf => by
        obtain ⟨x, hx, g⟩ := R.tcbB hy
        by_cases hM : M p
        · exact hMf p hM x y hx hy hf
        · have h0 := h.faultSt p x hx (fun e => hf (g.fault.trans e))
          rw [g.st.resolve_right fun b => hM b.1]
          exact h0 }

/-- (item 11) `SIKA.sinv`'s `hMf` when no mover starts in a `FaultStA` state: `SIKA` keeps faults, and
`FaultStOkA` gives such a mover none. -/
theorem SIKA.mfA {σ σ' : State Unit} {m : McState} {n : Nat} {i : ObjRef} (R : SIKA i M N don σ σ')
    (h : SInvXA σ m n) (hM : ∀ p, M p → ∀ x, σ.kheap p = some (.tcb x) → ¬ FaultStA x.tcbState) :
    ∀ p, M p → ∀ x y, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb y) → y.tcbFault ≠ none →
      FaultStA y.tcbState := fun p hp x y hx hy hf => by
  obtain ⟨x0, hx0, g⟩ := R.tcbB hy
  rw [hx] at hx0; cases hx0
  exact absurd (g.fault.trans (FaultStOkA.none h.faultSt hx (hM p hp x hx))) hf

/-- **`SIdleA`** across an `SIKA` step. -/
theorem SIKA.sidle {σ σ' : State Unit} {m : McState} {n : Nat} (R : SIKA σ.idleThread M N don σ σ')
    (h : SIdleA σ m n) (hMi : ∀ c < n, ¬ M (m.idleThreadOf c)) (hRdy : RdyA σ) : SIdleA σ' m n := by
  have hidle : σ'.idleThread = σ.idleThread := by rw [R.frame]
  have htime : σ'.curTime = σ.curTime := by rw [R.frame]
  have vt : ∀ c < n, vtCapA σ' (m.idleThreadOf c) = some .nullCap ∧ vcpuOfA σ' (m.idleThreadOf c) = none := by
    intro c hc
    obtain ⟨x, hx, -⟩ := h.f3 c hc
    obtain ⟨y, hy, g⟩ := R.tcbF hx
    have one : ∀ z : Tcb, tcbCnodeMap z (tcbCnodeIndex 1) = some z.tcbVtable := fun z => by
      simp [tcbCnodeMap, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]
    have ev : y.tcbVtable = x.tcbVtable :=
      Option.some.inj ((one y).symm.trans ((congrFun g.caps (tcbCnodeIndex 1)).trans (one x)))
    exact idleVtKeepA hx hy ev g.vcpu (h.idleSlot c hc) (h.idleBound c hc)
  refine ⟨fun c hc => ?_, fun y k hy => ?_, fun p y k hy ht => ?_, h.f6.of_eq R.specCap, fun y k hy => ?_,
    fun c hc => (vt c hc).1, fun c hc => (vt c hc).2⟩
  rotate_left 3
  · obtain ⟨x, hx, g⟩ := R.scB hy
    refine ⟨?_, (R.rdy hRdy).1 y k hy⟩
    have a := (h.f7 x k hx).1
    unfold scActive at a ⊢; rw [g.rm]; exact a
  · obtain ⟨x, hx, hs⟩ := h.f3 c hc
    obtain ⟨y, hy, g⟩ := R.tcbF hx
    exact ⟨y, hy, (g.st.resolve_right fun a => hMi c hc a.1).trans hs⟩
  · obtain ⟨x, hx, g⟩ := R.scB hy
    rw [(g.idle rfl).2]; exact h.f4 x k hx
  · rw [hidle] at ht
    obtain ⟨x, hx, g⟩ := R.scB hy
    rcases g.th with a | a
    · exact h.f5 p x k hx (a.symm.trans ht)
    · exact absurd ht a.2

end

end

end Fl4ProofsA64.P3.Sched
