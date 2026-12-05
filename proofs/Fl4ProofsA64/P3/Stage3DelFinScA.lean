/-
P3 (AArch64, A64-P3 DelBodyA slice 2): **the spec finaliser's body frame, SchedContext** (`finBodySpec_scA`), and the
frame `RsA` the SchedContext and Thread finalisers share.

`RsA` is the reply frame `RvA` with a second way for the current SC: it may be deactivated (`sched_context_set_inactive`
zeroes `scRefills` and `scRefillMax`; a non-idle current SC only). It is a preorder, so the walks of
`Stage3DelFinReplyA` (`PresR`) lift to it: a `RvA` / `DSkA` / `DlA` step is an `RsA` step.

The side condition of the SchedContext kind (`ScPrA`) reads the cap: it names no idle SC (`sched_context_set_inactive`
is not guarded; the idle SC has no cap, `JSyscallA`'s `ciSc` / `scOff`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3DelFinReplyA
import Fl4ProofsA64.P3.Stage3DelFinIrqA
import Fl4ProofsA64.P3.Stage3DelFinVcpuA
import Fl4ProofsA64.P3.Stage3ChPrimA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

/-- **The SchedContext / Thread frame** (module docstring). -/
structure RsA (σ σ' : State Unit) : Prop where
  time : σ'.curTime = σ.curTime
  last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  cur : σ'.curThread = σ.curThread
  csc : σ'.curSc = σ.curSc
  cons : σ'.consumedTime = σ.consumedTime
  rel : ∀ t ∈ σ'.releaseQueue, t ∈ σ.releaseQueue
  sc : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → ∃ y', σ'.kheap σ.curSc = some (.schedContext y' k) ∧
    ((y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧
        (y'.scTcb = y.scTcb ∨ ∀ o, y'.scTcb = some o → o ∉ σ'.releaseQueue)) ∨
      (σ.curSc ≠ idleScPtr ∧ scActive y' = false))
  act : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread
  st : σ'.schedulerAction = .resumeCurThread → ∀ x', σ'.kheap σ.curThread = some (.tcb x') →
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧ x'.tcbState = x.tcbState
  off : CtOffA σ.curThread σ → CtOffA σ.curThread σ'
  ctSc : CtScKA σ.curThread σ σ'
  /-- (chg) the frame that keeps the current SC chargeable. -/
  ch : ChKA σ σ'

theorem scActive_ofMax {u v : SchedContext} (e : u.scRefillMax = v.scRefillMax) : scActive u = scActive v := by
  unfold scActive; rw [e]

instance : PreO RsA where
  refl σ := ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h,
    fun y k h => ⟨y, h, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩, Or.inl rfl, fun _ x h => ⟨x, h, rfl⟩, id, CtScKA.refl _ _, ChKA.refl _⟩
  trans {a b c} h1 h2 := by
    refine ⟨h2.time.trans h1.time, h2.last.trans h1.last, h2.cur.trans h1.cur, h2.csc.trans h1.csc,
      h2.cons.trans h1.cons, fun t h => h1.rel _ (h2.rel _ h), fun y k hy => ?_, ?_, fun e x hx => ?_,
      CtOffA.trans h1.cur h1.off h2.off, h1.ctSc.trans (h1.cur ▸ h2.ctSc), ChKA.trans h1.ch h2.ch⟩
    · obtain ⟨y1, k1, c1⟩ := h1.sc y k hy
      obtain ⟨y2, k2, c2⟩ := h2.sc y1 k (by rw [h1.csc]; exact k1)
      rw [h1.csc] at k2 c2
      refine ⟨y2, k2, ?_⟩
      rcases c1 with ⟨e1, e2, e3⟩ | ⟨hn, hf⟩
      · rcases c2 with ⟨f1, f2, f3⟩ | ⟨hn2, hf2⟩
        · refine Or.inl ⟨f1.trans e1, f2.trans e2, ?_⟩
          rcases f3 with f3 | f3
          · rcases e3 with e3 | e3
            · exact Or.inl (f3.trans e3)
            · exact Or.inr fun o ho hm => e3 o (f3 ▸ ho) (h2.rel _ hm)
          · exact Or.inr f3
        · exact Or.inr ⟨hn2, hf2⟩
      · rcases c2 with ⟨f1, f2, f3⟩ | ⟨hn2, hf2⟩
        · exact Or.inr ⟨hn, by rw [scActive_ofMax f2]; exact hf⟩
        · exact Or.inr ⟨hn, hf2⟩
    · rcases h2.act with f | f
      · rw [f]; exact h1.act
      · exact Or.inr f
    · have eb : b.schedulerAction = .resumeCurThread := by
        rcases h2.act with f | f
        · exact f.symm.trans e
        · rw [f] at e; cases e
      obtain ⟨x1, hx1, s1⟩ := h2.st e x (by rw [h1.cur]; exact hx)
      rw [h1.cur] at hx1
      obtain ⟨x0, hx0, s0⟩ := h1.st eb x1 hx1
      exact ⟨x0, hx0, s1.trans s0⟩

/-- A reply-frame step is an `RsA` step. -/
theorem RvA.rs {σ σ' : State Unit} (h : RvA σ σ') (ch : ChKA σ σ') : RsA σ σ' :=
  ⟨h.time, h.last, h.cur, h.csc, h.cons, h.rel, fun y k hy => by
    obtain ⟨y', a, b, c, d⟩ := h.sc y k hy
    exact ⟨y', a, Or.inl ⟨b, c, d⟩⟩, h.act, h.st, h.off, h.ctSc, ch⟩

theorem _root_.Fl4ProofsA64.P3.DlA.rs {σ σ' : State Unit} (h : DlA σ σ') : RsA σ σ' :=
  ⟨h.time, h.last, h.cur, h.csc, h.cons, fun t ht => h.rel ▸ ht, fun y k hy =>
    ⟨y, h.scf _ _ _ hy, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩, Or.inl h.act, fun _ x hx => h.tcb _ _ hx, h.off, h.ctSc, h.ch⟩

theorem _root_.Fl4ProofsA64.P3.DcA.rs {σ σ' : State Unit} (h : DcA σ σ') : RsA σ σ' :=
  ⟨h.time, h.last, h.cur, h.csc, h.cons, fun t ht => h.rel ▸ ht, fun y k hy =>
    ⟨y, h.scf _ _ _ hy, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩, Or.inl h.act, fun _ x hx => h.ct x hx, h.off, h.ctSc, h.ch⟩

/-- An `RsA` step is a `DelStepA` step (the current SC is an SC). -/
theorem RsA.step {σ σ' : State Unit} (h : CurScA σ) (K : RsA σ σ') : DelStepCA σ σ' := by
  refine ⟨⟨K.cur, K.time, K.last, K.csc, K.cons, K.rel, fun y' k hy => ?_, K.act, K.st, K.off, K.ctSc⟩, K.ch⟩
  obtain ⟨y, j, hyj⟩ := h
  obtain ⟨y2, h2, c⟩ := K.sc y j hyj
  rw [h2] at hy
  obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hy)
  refine ⟨y, hyj, ?_⟩
  rcases c with ⟨e1, e2, e3⟩ | hd
  · rcases e3 with e3 | e3
    · exact Or.inl ⟨e1, e2, e3⟩
    · exact Or.inr (Or.inr ⟨e1, e2, e3⟩)
  · exact Or.inr (Or.inl hd)

theorem rs_of {α : Type} {m : SMonad Unit α} (h : RPresA m) (c : PresR ChKA m) : PresR RsA m :=
  fun σ r hr => RvA.rs (h σ r hr) (c σ r hr)

theorem rs_ofSk {α : Type} {m : SMonad Unit α} (h : PresR DSkA m) : PresR RsA m :=
  rs_of (rv_ofSk h) fun σ r hr => (h σ r hr).ch

theorem rs_ofEq {α : Type} {m : SMonad Unit α} (h : PresR (@Eq (State Unit)) m) : PresR RsA m := PresR.ofEq' h

theorem rs_ofDl {α : Type} {m : SMonad Unit α} (h : NdDlA m) : PresR RsA m := fun σ r hr => (h σ r hr).rs

/-- `update_sched_context` of the current SC keeps refills / max, and the thread unless it becomes `none`. -/
theorem updateSchedContext_memA {p : ObjRef} {f : SchedContext → SchedContext} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (updateSchedContext (Z := Unit) p f σ).1) :
    ∃ y n, σ.kheap p = some (.schedContext y n) ∧
      r.2 = { σ with kheap := Function.update σ.kheap p (some (.schedContext (f y) n)) } := by
  obtain ⟨y1, hy1, h⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    cases ko with
    | schedContext sc n =>
      obtain ⟨ko', hko, hr2⟩ := setObject_memA h
      exact ⟨sc, n, rfl, hr2⟩
    | _ => exact absurd h (Set.notMem_empty _)

/-- (chg) One SC object replaced, keeping its thread or dropping it, keeps `ChKA`. -/
theorem _root_.Fl4ProofsA64.P3.ChKA.ofScUpd {σ : State Unit} {p : ObjRef} {y Y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (hT : Y.scTcb = y.scTcb ∨ Y.scTcb = none) :
    ChKA σ { σ with kheap := Function.update σ.kheap p (some (.schedContext Y n)) } := by
  refine ⟨rfl, rfl, fun q x' hq => ?_, fun y' n' o hy ho => ?_⟩
  · change Function.update σ.kheap p _ q = _ at hq
    by_cases e : q = p
    · subst e; rw [Function.update_self] at hq; exact absurd (Option.some.inj hq) (by intro h; cases h)
    · rw [Function.update_of_ne e] at hq; exact ⟨x', hq, id, id⟩
  · change Function.update σ.kheap p _ σ.curSc = _ at hy
    by_cases e : σ.curSc = p
    · rw [e, Function.update_self] at hy
      obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hy)
      rcases hT with h | h
      · exact Or.inl ⟨y, n, by rw [e]; exact hk, by rw [← h]; exact ho⟩
      · rw [h] at ho; cases ho
    · rw [Function.update_of_ne e] at hy
      exact Or.inl ⟨y', n', hy, ho⟩

/-- One SC object replaced at `p` (the heap otherwise kept) is an `RsA` step when the new object keeps refills / max and
drops or keeps the thread, or (a non-idle SC) is deactivated. -/
theorem RsA.ofUpd {σ : State Unit} {p : ObjRef} {y Y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n))
    (hR : (Y.scRefills = y.scRefills ∧ Y.scRefillMax = y.scRefillMax ∧ (Y.scTcb = y.scTcb ∨ Y.scTcb = none)) ∨
      (p ≠ idleScPtr ∧ scActive Y = false))
    (hT : Y.scTcb = y.scTcb ∨ Y.scTcb = none) :
    RsA σ { σ with kheap := Function.update σ.kheap p (some (.schedContext Y n)) } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun z k hz => ?_, Or.inl rfl, fun _ x' hx' => ?_, id,
    CtScKA.ofUpd (p := p) rfl (fun x' e _ => by cases e), ChKA.ofScUpd hk hT⟩
  · by_cases e : σ.curSc = p
    · rw [e, hk] at hz
      obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      refine ⟨Y, by show Function.update σ.kheap p _ σ.curSc = _; rw [e, Function.update_self], ?_⟩
      rcases hR with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨h1, h2, ?_⟩
        rcases h3 with h | h
        · exact Or.inl h
        · exact Or.inr fun o ho => by rw [h] at ho; cases ho
      · exact Or.inr ⟨e ▸ h1, h2⟩
    · exact ⟨z, by show Function.update σ.kheap p _ σ.curSc = _; rw [Function.update_of_ne e]; exact hz,
        Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩
  · change Function.update σ.kheap p _ σ.curThread = _ at hx'
    by_cases e : σ.curThread = p
    · rw [e, Function.update_self] at hx'; cases hx'
    · rw [Function.update_of_ne e] at hx'; exact ⟨x', hx', rfl⟩

theorem updateSchedContext_rsA (p : ObjRef) (f : SchedContext → SchedContext)
    (hf : ∀ sc, (f sc).scRefills = sc.scRefills ∧ (f sc).scRefillMax = sc.scRefillMax ∧
      ((f sc).scTcb = sc.scTcb ∨ (f sc).scTcb = none)) :
    PresR RsA (updateSchedContext (Z := Unit) p f) := by
  intro σ r hr
  obtain ⟨sc, n, hk, hr2⟩ := updateSchedContext_memA hr
  rw [hr2]
  exact RsA.ofUpd hk (Or.inl (hf sc)) (hf sc).2.2

/-- `sched_context_set_inactive` of a non-idle SC (a single unit: the intermediate states keep refills but not their
maximum). -/
theorem schedContextSetInactive_rsA (p : ObjRef) (hni : p ≠ idleScPtr) :
    PresR RsA (schedContextSetInactive (Z := Unit) p) := by
  intro σ r hr
  unfold schedContextSetInactive at hr
  obtain ⟨a1, h1, hr⟩ := mem_bindA.1 hr
  obtain ⟨a2, h2, hr⟩ := mem_bindA.1 hr
  obtain ⟨a3, h3, hr⟩ := mem_bindA.1 hr
  obtain ⟨y1, n1, k1, e1⟩ := updateSchedContext_memA h1
  obtain ⟨y2, n2, k2, e2⟩ := updateSchedContext_memA h2
  obtain ⟨y3, n3, k3, e3⟩ := updateSchedContext_memA h3
  obtain ⟨y4, n4, k4, e4⟩ := updateSchedContext_memA hr
  rw [e1] at k2
  change Function.update σ.kheap p _ p = _ at k2
  rw [Function.update_self] at k2
  obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj k2)
  rw [e2] at k3
  change Function.update _ p _ p = _ at k3
  rw [Function.update_self] at k3
  obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj k3)
  rw [e3] at k4
  change Function.update _ p _ p = _ at k4
  rw [Function.update_self] at k4
  obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj k4)
  have hr2 : r.2 = { σ with kheap := Function.update σ.kheap p (some (.schedContext
      (scSporadicUpdate (fun _ => false) (scBudgetUpdate (fun _ => 0)
        (scRefillMaxUpdate (fun _ => 0) (scRefillsUpdate (fun _ => []) y1)))) n1)) } := by
    rw [e4, e3, e2, e1]
    simp only [Function.update_idem]
  rw [hr2]
  exact RsA.ofUpd k1 (Or.inr ⟨hni, rfl⟩) (Or.inl rfl)

/-! ## `reply_from_kernel` and the thread ops in the `DlA` calculus -/

theorem NdDlA.zipWithMx' {α β γ : Type} {f : α → β → NonDet (State Unit) γ} (h : ∀ a b, NdDlA (f a b)) :
    ∀ (l : List α) (l' : List β), NdDlA (NonDet.zipWithMx f l l')
  | a :: l, b :: l' => NdDlA.nbind (h a b) fun _ => NdDlA.zipWithMx' h l l'
  | [], _ => by unfold NonDet.zipWithMx; exact NdDlA.npure _
  | _ :: _, [] => by unfold NonDet.zipWithMx; exact NdDlA.npure _

theorem setMrs_dlA (t : ObjRef) (buf : Option ObjRef) (msgs : List Message) : NdDlA (setMrs (Z := Unit) t buf msgs) := by
  unfold setMrs
  intro σ r hr
  obtain ⟨y1, hy1, hr⟩ := mem_bindA.1 hr
  change y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 at hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1; exact absurd hy1 (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1
    obtain rfl : y1 = (x, σ) := hy1
    obtain ⟨y2, hy2, hr⟩ := mem_bindA.1 hr
    obtain rfl : y2 = (_, σ) := hy2
    obtain ⟨y3, hy3, hr⟩ := mem_bindA.1 hr
    obtain rfl : y3 = (_, σ) := hy3
    obtain ⟨y4, hy4, hr⟩ := mem_bindA.1 hr
    obtain ⟨ko, hko, e4⟩ := Sched.setObject_memA hy4
    have k4 : DlA σ y4.2 := by rw [e4]; exact dlA_updTcbA (Sched.getTcb_kheapA hg) rfl rfl rfl
    refine dlA_trans k4 ?_
    refine (NdDlA.bind (NdDlA.pure _) (fun _ => ?_) : NdDlA _) y4.2 r hr
    cases buf with
    | none => exact NdDlA.npure _
    | some pptr =>
      exact NdDlA.nbind (NdDlA.zipWithMx' (fun _ _ => storeWordOffs_dlA _ _ _) _ _) fun _ => NdDlA.npure _

theorem lookupIpcBuffer_dlA (b : Bool) (t : ObjRef) : NdDlA (lookupIpcBuffer (Z := Unit) b t) := by
  unfold lookupIpcBuffer
  refine NdDlA.bind (threadGet_dlA _ _) fun _ => NdDlA.bind (NdDlA.pure _) fun _ => NdDlA.bind (getCap_dlA _) fun c => ?_
  split
  · split <;> exact NdDlA.pure _
  · exact NdDlA.pure _

theorem replyFromKernel_dlA (t : ObjRef) (x : Data × List Data) : NdDlA (replyFromKernel (Z := Unit) t x) := by
  unfold replyFromKernel
  refine NdDlA.bind (NdDlA.pure _) fun p => ?_
  obtain ⟨l, mm⟩ := p
  exact NdDlA.bind (lookupIpcBuffer_dlA _ _) fun _ => NdDlA.bind (asUser_dlA _ _) fun _ =>
    NdDlA.bind (setMrs_dlA _ _ _) fun _ => setMessageInfo_dlA _ _

macro "rsres" : tactic => `(tactic|
  repeat' (first
    | exact rs_of setSchedulerAction_rvA (setSchedulerAction_chA _)
    | exact rs_of (tcbSchedDequeue_rvA _) (tcbSchedDequeue_chA _)
    | exact rs_of (tcbReleaseRemove_rvA _) (tcbReleaseRemove_chA _)
    | exact rs_of rescheduleRequired_rvA rescheduleRequired_chA
    | exact rs_of (setInactive_rvA _) (setInactive_chA _)
    | exact rs_of (cancelIpc_rvA _) (cancelIpc_chP _)
    | exact rs_ofSk (setReply_skA _ _)
    | exact rs_ofSk (setEndpoint_skA _ _)
    | exact rs_ofSk (setNotification_skA _ _)
    | (refine rs_ofSk ?_; apply threadSet_skA <;> intro _ <;> first | rfl | exact Or.inl rfl | exact Or.inr rfl)
    | exact updateSchedContext_rsA _ _ (fun _ => ⟨rfl, rfl, Or.inl rfl⟩)
    | exact updateSchedContext_rsA _ _ (fun _ => ⟨rfl, rfl, Or.inr rfl⟩)
    | exact rs_ofEq (getReply_eqPresR _)
    | exact rs_ofEq (getEndpoint_eqPresR _)
    | exact rs_ofEq (getNotification_eqPres _)
    | exact rs_ofEq (getSchedContext_eqPres _)
    | exact rs_ofEq (threadGet_eqPres _ _)
    | exact rs_ofDl (asUser_dlA _ _)
    | exact rs_ofDl (replyFromKernel_dlA _ _)
    | exact rs_ofSk (setNtfnObjRef_skA _ _ _)
    | exact rs_ofSk (doUnbindNtfnSc_skA _ _)
    | exact rs_ofSk (doUnbindNotification_skA _ _)
    | exact PresR.pure _
    | exact PresR.gets _
    | exact PresR.getsThe _
    | exact PresR.assertOpt _
    | exact PresR.assert _
    | exact PresR.fail
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | unfold setReplyObjRef
    | unfold updateSkObjRef
    | unfold getScObjRef
    | unfold getTcbObjRef
    | unfold setTcbObjRef
    | unfold NonDet.maybeM
    | unfold NonDet.liftM
    | dsimp only
    | split))

/-! ## The SchedContext finaliser -/

theorem completeYieldTo_rsA (t : ObjRef) : PresR RsA (completeYieldTo (Z := Unit) t) := by
  unfold completeYieldTo setConsumed schedContextUpdateConsumed schedContextCancelYieldTo
  rsres

theorem unbindTcb_rsA (p : ObjRef) : PresR RsA (schedContextUnbindTcb (Z := Unit) p) := by
  unfold schedContextUnbindTcb
  rsres

theorem unbindAllTcbs_rsA (p : ObjRef) : PresR RsA (schedContextUnbindAllTcbs (Z := Unit) p) := by
  unfold schedContextUnbindAllTcbs
  refine PresR.bind (rs_ofEq (getSchedContext_eqPres _)) fun _ => PresR.when (unbindTcb_rsA _)

theorem scUnbindNtfn_rsA (p : ObjRef) : PresR RsA (schedContextUnbindNtfn (Z := Unit) p) := by
  unfold schedContextUnbindNtfn
  rsres

theorem scUnbindReply_rsA (p : ObjRef) : PresR RsA (schedContextUnbindReply (Z := Unit) p) := by
  unfold schedContextUnbindReply
  rsres

theorem scUnbindYieldFrom_rsA (p : ObjRef) : PresR RsA (schedContextUnbindYieldFrom (Z := Unit) p) := by
  unfold schedContextUnbindYieldFrom
  refine PresR.bind (rs_ofEq (getSchedContext_eqPres _)) fun sc => ?_
  cases sc.scYieldFrom with
  | none => exact PresR.pure _
  | some t => exact completeYieldTo_rsA _

theorem finaliseCap_scRs (sc : ObjRef) (n' : Nat) (d : Bool) (hni : sc ≠ idleScPtr) :
    PresR RsA (finaliseCap (Z := Unit) (.schedContextCap sc n') d) := by
  unfold finaliseCap
  refine PresR.bind (PresR.when (unbindAllTcbs_rsA _)) fun _ => PresR.bind (PresR.when (scUnbindNtfn_rsA _)) fun _ =>
    PresR.bind (PresR.when (scUnbindReply_rsA _)) fun _ => PresR.bind (PresR.when (scUnbindYieldFrom_rsA _)) fun _ =>
      PresR.bind (PresR.when (schedContextSetInactive_rsA _ hni)) fun _ => PresR.pure _

/-- The SchedContext kind's side condition: the current SC is an SC, and the cap names no idle SC. -/
def ScPrA (σ : State Unit) (c : capability.Cap) : Prop :=
  CurScA σ ∧ ∀ p b, c = .SchedContext p b → specPtr p ≠ idleScPtr

/-- **`FinBodySpecCA` for a SchedContext cap** (module docstring). -/
theorem finBodySpec_scA {ct : ObjRef} {m : McState} : FinBodySpecCA fl4FinaliseCap .schedContext ct m ScPrA := by
  intro c ac d σ x σ' _ hP hk hac hmem
  obtain ⟨p, b, rfl⟩ : ∃ p b, c = .SchedContext p b := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, rfl⟩
  have hni := hP.2 p b rfl
  obtain rfl : ac = absCapA (.SchedContext p b) := hac.symm
  simp only [absCapA] at hmem
  rw [fl4FinaliseCap_plainA (by intro h; exact h)] at hmem
  have K := finaliseCap_scRs _ _ d hni σ (x, σ') hmem
  exact K.step hP.1

end

end Fl4ProofsA64.P3.Sched
