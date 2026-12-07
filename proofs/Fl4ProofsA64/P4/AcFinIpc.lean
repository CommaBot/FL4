/-
P4 (DESIGN.md §9), S2f, AArch64: **`cancelAllIpc`** (l4v `cancel_all_ipc_respects`). A subject that may `reset` the
endpoint restarts its queued threads (`tcbRestart`, or `tcbInactiveFault` for a thread with a pending fault).

The queue fact read is that every queued thread is blocked on the endpoint (`EpQueueOk`, from `AcInvQcapA.epCap`).

**`ReplyCancelStep` is S0 delta 2's `replyCancelRecv` (`replyCancelStep`);** before it, no S0 constructor allowed it. A queued receiver may hold a reserved Reply
object, whose `replyTcb` `cancelAllIpc` clears. `replyUnlinkRecv` asks for `syncSend` / `notify` and for a `receive`
edge from the *Reply object's* label, which `StateObjsToPolicy` never produces; `replyDrop` asks for ownership of, or
`reply` to, the thread. `ReplyCancelStep` is the missing atomic step, with the two facts available here: the subject's
`reset` over the endpoint and the thread's `receive` edge to it.
-/
import Fl4ProofsA64.P4.AcFinSched
import Fl4ProofsA64.P4.AcFinArms

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The missing atomic step (module docstring). -/
def ReplyCancelStep (aag : PASA L) : Prop :=
  ∀ (r : Reply) (rp t ep : ObjRef), r.replyTcb = some t → (aag.objAbs t, Auth.receive, aag.objAbs ep) ∈ aag.policy →
    (aag.subject, Auth.reset, aag.objAbs ep) ∈ aag.policy →
    IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs rp)) (some (.reply r))
      (some (.reply { r with replyTcb := none }))

/-- **`ReplyCancelStep` holds**: S0 delta 2's `replyCancelRecv` (S2f row 1). -/
theorem replyCancelStep (aag : PASA L) : ReplyCancelStep aag :=
  fun r _ t ep h1 h2 h3 => Relation.ReflTransGen.single (.replyCancelRecv r t ep aag.subject h1 h2 rfl h3)

/-- The threads of `ep`'s queue are blocked on `ep`. -/
def EpQueueOk (σ : State Z) (ep : ObjRef) : Prop :=
  ∀ y, σ.kheap ep = some (.endpoint y) → ∀ u ∈ y.epQueue, ∃ st, tcbStates σ u = some st ∧ blockedOn ep st

theorem finSimpleKo_get {α : Type} [Nonempty α] {C : α → KernelObject} (hC : ∀ a b, C a = C b → a = b)
    {σ : State Z} {p : ObjRef} {y : α × State Z} (h : y ∈ ((getSimpleKo C p : SMonad Z α) σ).1) :
    σ.kheap p = some (C y.1) ∧ y.2 = σ := by
  unfold getSimpleKo at h
  obtain ⟨⟨ko, s⟩, hz, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hz
  cases e
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := hy2
  subst e2
  dsimp only at h2
  cases hn : partialInv C ko with
  | none => rw [hn] at h2; simp [NonDet.fail] at h2
  | some n =>
    rw [hn] at h2
    have e := pure_mem h2
    subst e
    have hne : partialInv C ko ≠ none := by rw [hn]; simp
    obtain ⟨m, hm⟩ := partialInv_some_of_ne hne
    have : partialInv C ko = some m := by
      rw [← hm]
      unfold partialInv The
      have hu : ∃! y, C y = C m := ⟨m, rfl, fun _ h => hC _ _ h⟩
      rw [if_pos hu, dif_pos hu]
      exact congrArg some (hC _ _ hu.choose_spec.1)
    rw [hn] at this
    cases this
    exact ⟨hm ▸ hk, rfl⟩

theorem finSimpleKo_set {α : Type} [Nonempty α] {C : α → KernelObject} {σ : State Z} {p : ObjRef} {n : α}
    {x : Unit × State Z} (h : x ∈ ((setSimpleKo C p n : SMonad Z Unit) σ).1) :
    ∃ old, σ.kheap p = some (C old) ∧ x = ((), updHeap σ p (C n)) := by
  unfold setSimpleKo at h
  obtain ⟨⟨ko, s⟩, hz, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hz
  cases e
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨hne, e3⟩ := hy3
  subst e3
  obtain ⟨old, ho⟩ := partialInv_some_of_ne hne
  obtain ⟨_, _, e⟩ := setObject_memC h3
  exact ⟨old, ho ▸ hk, e⟩

theorem getEndpoint_finMem {σ : State Z} {p : ObjRef} {y : Endpoint × State Z}
    (h : y ∈ ((getEndpoint p : SMonad Z Endpoint) σ).1) : σ.kheap p = some (.endpoint y.1) ∧ y.2 = σ :=
  finSimpleKo_get (fun _ _ => KernelObject.endpoint.inj) h

theorem getReply_finMem {σ : State Z} {p : ObjRef} {y : Reply × State Z}
    (h : y ∈ ((getReply p : SMonad Z Reply) σ).1) : σ.kheap p = some (.reply y.1) ∧ y.2 = σ :=
  finSimpleKo_get (fun _ _ => KernelObject.reply.inj) h

theorem setEndpoint_finMem {σ : State Z} {p : ObjRef} {n : Endpoint} {x : Unit × State Z}
    (h : x ∈ ((setEndpoint p n : SMonad Z Unit) σ).1) :
    ∃ old, σ.kheap p = some (.endpoint old) ∧ x = ((), updHeap σ p (.endpoint n)) := finSimpleKo_set h

theorem setReply_finMem {σ : State Z} {p : ObjRef} {n : Reply} {x : Unit × State Z}
    (h : x ∈ ((setReply p n : SMonad Z Unit) σ).1) :
    ∃ old, σ.kheap p = some (.reply old) ∧ x = ((), updHeap σ p (.reply n)) := finSimpleKo_set h

/-- `setThreadState` writes the thread's state; the scheduler action it may change is invisible. -/
theorem setThreadState_out {σ : State Z} {t : ObjRef} {st : ThreadState} {x : Unit × State Z}
    (h : x ∈ ((setThreadState t st : SMonad Z Unit) σ).1) :
    ∃ tc, σ.kheap t = some (.tcb tc) ∧ Frame (updHeap σ t (.tcb { tc with tcbState := st })) x.2 := by
  unfold setThreadState at h
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem h
  obtain ⟨tc, hk, e⟩ := threadSet_memF h1
  cases e
  refine ⟨tc, hk, ?_⟩
  unfold setThreadStateAct at g
  obtain ⟨z1, hz1, g1⟩ := bind_mem g
  have e1 := (show z1 = (_, _) from hz1)
  subst e1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  have e2 := (show z2 = (_, _) from hz2)
  subst e2
  obtain ⟨z3, hz3, g3⟩ := bind_mem g2
  have e3 := (show z3 = (_, _) from hz3)
  subst e3
  rcases when_mem g3 with g | g
  · unfold setSchedulerAction at g
    have e : x = ((), _) := g
    subst e
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩
  · subst g
    exact Frame.refl _

/-- Every queued thread of `ep` in `σ'` was blocked on `ep` in `σ` and has the same state. -/
theorem EpQueueOk.of_keep {σ σ' : State Z} {ep : ObjRef} (h : EpQueueOk σ ep)
    (hq : ∀ y', σ'.kheap ep = some (.endpoint y') → ∃ y, σ.kheap ep = some (.endpoint y) ∧
      ∀ u ∈ y'.epQueue, u ∈ y.epQueue ∧ tcbStates σ' u = tcbStates σ u) : EpQueueOk σ' ep := by
  intro y' hy' u hu
  obtain ⟨y, hy, hm⟩ := hq y' hy'
  obtain ⟨hu', e⟩ := hm u hu
  rw [e]
  exact h y hy u hu'

/-- One queued thread of `cancelAllIpc`: dequeued, its reserved Reply unlinked, restarted. -/
theorem restartEpWaiter_fin (hS : FinSched Z aag) (hR : ReplyCancelStep aag) {σ : State Z} {t ep : ObjRef}
    {x : Unit × State Z} (hp : PasRefined aag σ) (ha : (aag.subject, Auth.reset, aag.objAbs ep) ∈ aag.policy)
    (hq : EpQueueOk σ ep) (h : x ∈ ((removeAndRestartEpQueuedThread t ep : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ EpQueueOk x.2 ep := by
  unfold removeAndRestartEpQueuedThread at h
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem h
  -- dequeue
  unfold tcbEpDequeue at h1
  obtain ⟨⟨y, s0⟩, hg, d1⟩ := bind_mem h1
  obtain ⟨hk, es⟩ := getEndpoint_finMem hg
  dsimp only at hk es d1
  subst es
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨hmem, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at hmem d5
  obtain ⟨old, -, e1⟩ := setEndpoint_finMem d5
  have e1s := (Prod.mk.inj e1).2
  obtain ⟨ep', hep', hrest⟩ : ∃ ep' : Endpoint, s1 = updHeap s0 ep (.endpoint ep') ∧
      ∀ u ∈ ep'.epQueue, u ∈ y.epQueue ∧ u ≠ t := by
    refine ⟨_, e1s, fun u hu => ?_⟩
    have hsub : u ∈ removeAll t y.epQueue := by
      revert hu
      cases hq' : removeAll t y.epQueue with
      | nil => intro hu; cases hu
      | cons a l =>
        intro hu
        cases y <;> simpa [updateEpQueue, Endpoint.epQueue, hq'] using hu
    unfold removeAll at hsub
    rw [List.mem_filter] at hsub
    exact ⟨hsub.1, fun e => by simp [e] at hsub⟩
  obtain ⟨st, hst, hbl⟩ := hq y hk t hmem
  have hne : t ≠ ep := by
    rintro rfl
    unfold tcbStates tcbOf at hst
    rw [hk] at hst
    simp at hst
  obtain ⟨tc, htc, hstc⟩ : ∃ tc, s0.kheap t = some (.tcb tc) ∧ tc.tcbState = st := by
    unfold tcbStates at hst
    cases hh : tcbOf s0 t with
    | none => simp [hh] at hst
    | some tc =>
      simp [hh] at hst
      refine ⟨tc, ?_, hst⟩
      unfold tcbOf at hh
      split at hh
      · rename_i e; rw [e, Option.some.inj hh]
      · cases hh
  have I1 : Integrity aag s0 s1 := by
    rw [hep']
    exact Integrity.of_finObj hk (by simp) (by simp) (fun _ => rfl)
      (Relation.ReflTransGen.single (.ep y ep' .reset aag.subject (by simp) rfl ha))
  have P1 : PasRefined aag s1 := by rw [hep']; exact hp.of_shrink hk (new := .endpoint ep') True.intro
  have htc1 : s1.kheap t = some (.tcb tc) := by rw [hep']; simpa [updHeap, Function.update_of_ne hne] using htc
  have hstop : StopAuth aag {aag.subject} (aag.objAbs t) ep tc :=
    Or.inl ⟨hstc ▸ hbl, aag.subject, rfl, ha⟩
  -- the thread's one atomic step, from its blocked state to its final one
  have thread : ∀ (s : State Z) (st' : ThreadState), PasRefined aag s → s.kheap t = some (.tcb tc) →
      (st' = .restart ∧ tc.tcbFault = none) ∨ (st' = .inactive ∧ tc.tcbFault ≠ none) →
      Integrity aag s (updHeap s t (.tcb { tc with tcbState := st' })) ∧
        PasRefined aag (updHeap s t (.tcb { tc with tcbState := st' })) := by
    intro s st' hps hks hcase
    refine ⟨Integrity.of_finObj hks (by simp) (by simp) (fun _ => rfl) (Relation.ReflTransGen.single ?_),
      hps.of_shrink hks ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, fun _ h => ?_,
        fun _ _ _ h => by rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at h⟩⟩
    · rcases hcase with ⟨rfl, -⟩ | ⟨rfl, hf⟩
      · exact .tcbRestart tc ep hstop
      · exact .tcbInactiveFault tc ep hstop hf
    · rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [tcbStToAuth] at h
  obtain ⟨y6, hy6, g1⟩ := bind_mem h2
  unfold getThreadState at hy6
  obtain ⟨tc6, htc6, e6⟩ := threadGet_memF hy6
  have : tc6 = tc := by rw [htc1] at htc6; simpa using htc6.symm
  subst this
  subst e6
  dsimp only at g1
  obtain ⟨y7, hy7, g2⟩ := bind_mem g1
  have e7 := pure_mem hy7
  subst e7
  dsimp only at g2
  obtain ⟨⟨u8, s2⟩, hy8, g3⟩ := bind_mem g2
  -- after the reply unlink: either nothing, or the Reply is cleared and the thread is inactive for a moment
  have U : s2 = s1 ∨ ∃ (r : ObjRef) (rep : Reply), isBlockedOnReceive tc6.tcbState ∧
      s1.kheap r = some (.reply rep) ∧ rep.replyTcb = some t ∧
      Frame (updHeap (updHeap s1 r (.reply { rep with replyTcb := none })) t
        (.tcb { tc6 with tcbState := .inactive })) s2 := by
    cases hro : (if isBlockedOnReceive tc6.tcbState then replyObject tc6.tcbState else none) with
    | none =>
      rw [hro] at hy8
      have e : (u8, s2) = ((), s1) := hy8
      cases e
      exact Or.inl rfl
    | some r =>
      have hbr : isBlockedOnReceive tc6.tcbState := by
        by_contra hn
        rw [if_neg hn] at hro
        cases hro
      rw [hro] at hy8
      refine Or.inr ?_
      replace hy8 : (u8, s2) ∈ ((replyUnlinkTcb t r : SMonad Z Unit) s1).1 := hy8
      unfold replyUnlinkTcb at hy8
      obtain ⟨⟨rep, s3⟩, hz, k1⟩ := bind_mem hy8
      obtain ⟨hkr, es3⟩ := getReply_finMem hz
      dsimp only at hkr es3 k1
      subst es3
      obtain ⟨z2, hz2, k2⟩ := bind_mem k1
      obtain ⟨hrt, ez2⟩ := hz2
      subst ez2
      obtain ⟨z3, hz3, k3⟩ := bind_mem k2
      unfold getThreadState at hz3
      obtain ⟨tc3, -, ez3⟩ := threadGet_memF hz3
      subst ez3
      obtain ⟨z4, hz4, k4⟩ := bind_mem k3
      obtain ⟨-, ez4⟩ := hz4
      subst ez4
      obtain ⟨⟨u5, s5⟩, hz5, k5⟩ := bind_mem k4
      unfold setReplyObjRef updateSkObjRef at hz5
      obtain ⟨⟨rep', s6⟩, hz6, k6⟩ := bind_mem hz5
      obtain ⟨hkr', es6⟩ := getReply_finMem hz6
      dsimp only at hkr' es6 k6
      subst es6
      have : rep' = rep := by rw [hkr] at hkr'; simpa using hkr'.symm
      subst this
      obtain ⟨_, -, e5⟩ := setReply_finMem k6
      cases e5
      obtain ⟨tc7, htc7, fr⟩ := setThreadState_out k5
      have hrt' : r ≠ t := by
        rintro rfl
        rw [htc1] at hkr
        cases hkr
      have : tc7 = tc6 := by
        have : (updHeap s6 r (.reply (replyTcbUpdate (fun _ => none) rep'))).kheap t = some (.tcb tc6) := by
          simpa [updHeap, Function.update_of_ne hrt'.symm] using htc1
        rw [this] at htc7
        simpa using htc7.symm
      subst this
      exact ⟨r, rep', hbr, hkr, hrt, fr⟩
  -- the restart itself
  unfold restartThreadIfNoFault at g3
  obtain ⟨y9, hy9, g4⟩ := bind_mem g3
  obtain ⟨tc9, htc9, e9⟩ := threadGet_memF hy9
  subst e9
  dsimp only at g4
  -- the state reached once `setThreadState` has written the final state
  have reach : ∀ (st' : ThreadState) (s3 : State Z) (u : Unit),
      (st' = .restart ∧ tc6.tcbFault = none) ∨ (st' = .inactive ∧ tc6.tcbFault ≠ none) →
      (u, s3) ∈ ((setThreadState t st' : SMonad Z Unit) s2).1 → tc9.tcbFault = tc6.tcbFault →
      Integrity aag s1 s3 ∧ PasRefined aag s3 ∧ EpQueueOk s3 ep := by
    intro st' s3 u hcase hset _
    obtain ⟨tcm, htcm, fr3⟩ := setThreadState_out hset
    dsimp only at fr3
    obtain ⟨T1, Q1⟩ := thread s1 st' P1 htc1 hcase
    have queue : ∀ s' : State Z, s'.kheap ep = some (.endpoint ep') → (∀ w, w ≠ t → tcbStates s' w = tcbStates s0 w) →
        EpQueueOk s' ep := by
      intro s' he ht
      refine hq.of_keep fun y' hy' => ⟨y, hk, fun w hw => ?_⟩
      rw [he] at hy'
      cases hy'
      exact ⟨(hrest w hw).1, ht w (hrest w hw).2⟩
    have hepk : s1.kheap ep = some (.endpoint ep') := by rw [hep']; simp [updHeap]
    have hts1 : ∀ w, tcbStates s1 w = tcbStates s0 w := by
      intro w
      unfold tcbStates tcbOf
      rw [hep']
      by_cases hw : w = ep
      · subst hw; simp [updHeap, hk]
      · simp [updHeap, Function.update_of_ne hw]
    rcases U with e | ⟨r, rep, hbr, hkr, hrt, fr⟩
    · rw [e] at htcm fr3
      have : tcm = tc6 := by rw [htc1] at htcm; simpa using htcm.symm
      subst this
      refine ⟨Integrity.trans T1 (Integrity.of_frame fr3), Q1.of_frameU fr3, queue _ ?_ fun w hw => ?_⟩
      · rw [fr3.kheap]; simpa [updHeap, Function.update_of_ne hne.symm] using hepk
      · rw [← hts1]
        unfold tcbStates tcbOf
        rw [fr3.kheap]
        simp [updHeap, Function.update_of_ne hw]
    · have hrt' : r ≠ t := by
        rintro rfl
        rw [htc1] at hkr
        cases hkr
      have hre : r ≠ ep := by
        rintro rfl
        rw [hepk] at hkr
        cases hkr
      have htm : tcm = { tc6 with tcbState := .inactive } := by
        rw [fr.kheap] at htcm
        simpa [updHeap] using htcm.symm
      subst htm
      -- the actual state is the virtual one: the thread's step, then the Reply's
      have hkr1 : (updHeap s1 t (.tcb { tc6 with tcbState := st' })).kheap r = some (.reply rep) := by
        simpa [updHeap, Function.update_of_ne hrt'] using hkr
      have hrecv : (aag.objAbs t, Auth.receive, aag.objAbs ep) ∈ aag.policy := by
        have hb : (ep, Auth.receive) ∈ tcbStToAuth tc6.tcbState := by
          obtain ⟨e', ro, d, he⟩ := hbr
          have hbl' := hstc ▸ hbl
          rw [he] at hbl' ⊢
          simp only [blockedOn] at hbl'
          subst hbl'
          exact Or.inl rfl
        exact hp.objs _ _ _ (.threadSt t ep _ .receive (by simp [tcbStates, tcbOf, htc]) hb)
      have R2 : Integrity aag (updHeap s1 t (.tcb { tc6 with tcbState := st' }))
          (updHeap (updHeap s1 t (.tcb { tc6 with tcbState := st' })) r (.reply { rep with replyTcb := none })) :=
        Integrity.of_finObj hkr1 (by simp) (by simp) (fun _ => rfl) (hR rep r t ep hrt hrecv ha)
      have P2 := Q1.of_shrink hkr1 (new := .reply { rep with replyTcb := none }) (Or.inr rfl)
      have hk3 : s3.kheap = (updHeap (updHeap s1 t (.tcb { tc6 with tcbState := st' })) r
          (.reply { rep with replyTcb := none })).kheap := by
        rw [fr3.kheap]
        funext w
        by_cases hw : w = t
        · subst hw
          simp [updHeap, Function.update_of_ne hrt'.symm]
        · simp only [updHeap, Function.update_of_ne hw, fr.kheap]
          by_cases hwr : w = r
          · subst hwr; simp
          · simp [Function.update_of_ne hwr, Function.update_of_ne hw]
      have frv : Frame (updHeap (updHeap s1 t (.tcb { tc6 with tcbState := st' })) r
          (.reply { rep with replyTcb := none })) s3 :=
        ⟨hk3, fr3.cdt.trans fr.cdt, fr3.orig.trans fr.orig, fr3.irqNode.trans fr.irqNode,
          fr3.irqState.trans fr.irqState, fr3.rq.trans fr.rq, fr3.relq.trans fr.relq,
          fr.machine.transU fr3.machine, fr3.arch.trans fr.arch⟩
      refine ⟨Integrity.trans T1 (Integrity.trans R2 (Integrity.of_frame frv)), P2.of_frameU frv,
        queue _ ?_ fun w hw => ?_⟩
      · rw [hk3]; simpa [updHeap, Function.update_of_ne hre.symm, Function.update_of_ne hne.symm] using hepk
      · rw [← hts1]
        unfold tcbStates tcbOf
        rw [hk3]
        by_cases hwr : w = r
        · subst hwr; simp [updHeap, hkr]
        · simp [updHeap, Function.update_of_ne hwr, Function.update_of_ne hw]
  have hf9 : tc9.tcbFault = tc6.tcbFault := by
    rcases U with e | ⟨r, rep, -, -, -, fr⟩
    · rw [e, htc1] at htc9
      cases htc9
      rfl
    · rw [fr.kheap] at htc9
      simp [updHeap] at htc9
      rw [← htc9]
  have leaf : ∀ (m : SMonad Z Unit), SchedLeaf aag m → ∀ (s s' : State Z) (u : Unit), PasRefined aag s →
      EpQueueOk s ep → (u, s') ∈ (m s).1 → Integrity aag s s' ∧ PasRefined aag s' ∧ EpQueueOk s' ep := by
    intro m hm s s' u hps hqs hmm
    obtain ⟨I, P, T, N⟩ := hm s hps _ hmm
    dsimp only at I P T N
    refine ⟨I, P, fun y' hy' w hw => ?_⟩
    rw [T]
    exact hqs y' ((N ep _ (by simp)).1 hy') w hw
  by_cases hf : tc9.tcbFault = none
  · rw [if_pos hf] at g4
    obtain ⟨⟨u10, s3⟩, h10, g5⟩ := bind_mem g4
    obtain ⟨I2, P2, Q2⟩ := reach .restart s3 u10 (Or.inl ⟨rfl, hf9 ▸ hf⟩) h10 hf9
    obtain ⟨y11, hy11, g6⟩ := bind_mem g5
    unfold getTcbObjRef at hy11
    obtain ⟨_, -, e11⟩ := threadGet_memF hy11
    subst e11
    obtain ⟨⟨u12, s4⟩, h12, g7⟩ := bind_mem g6
    obtain ⟨I3, P3, Q3⟩ := leaf _ (hS.unblock _) _ _ _ P2 Q2 h12
    obtain ⟨I4, P4, Q4⟩ := leaf _ (hS.switch t) _ x.2 x.1 P3 Q3 g7
    exact ⟨Integrity.trans I1 (Integrity.trans I2 (Integrity.trans I3 I4)), P4, Q4⟩
  · rw [if_neg hf] at g4
    obtain ⟨I2, P2, Q2⟩ := reach .inactive x.2 x.1 (Or.inr ⟨rfl, hf9 ▸ hf⟩) g4 hf9
    exact ⟨Integrity.trans I1 I2, P2, Q2⟩

/-- **`cancelAllIpc`** of an endpoint the subject may `reset`. -/
theorem cancelAllIpc_fin (hS : FinSched Z aag) (hR : ReplyCancelStep aag) {σ : State Z} {ep : ObjRef}
    {x : Unit × State Z} (hp : PasRefined aag σ) (ha : (aag.subject, Auth.reset, aag.objAbs ep) ∈ aag.policy)
    (hq : EpQueueOk σ ep) (h : x ∈ ((cancelAllIpc ep : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold cancelAllIpc at h
  obtain ⟨⟨y, s0⟩, hg, h1⟩ := bind_mem h
  obtain ⟨-, es⟩ := getEndpoint_finMem hg
  dsimp only at es h1
  subst es
  have loop : ∀ (l : List ObjRef) (s : State Z) (z : Unit × State Z), PasRefined aag s → EpQueueOk s ep →
      z ∈ ((NonDet.mapMx (fun t => removeAndRestartEpQueuedThread t ep) l : SMonad Z Unit) s).1 →
      Integrity aag s z.2 ∧ PasRefined aag z.2 := by
    intro l
    induction l with
    | nil =>
      intro s z hps _ hz
      have e : z = ((), s) := hz
      subst e
      exact ⟨Integrity.refl _ _, hps⟩
    | cons a rest ih =>
      intro s z hps hqs hz
      obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem (show z ∈ ((removeAndRestartEpQueuedThread a ep >>= fun _ =>
        NonDet.mapMx (fun t => removeAndRestartEpQueuedThread t ep) rest : SMonad Z Unit) s).1 from hz)
      obtain ⟨I1, P1, Q1⟩ := restartEpWaiter_fin hS hR hps ha hqs h1
      obtain ⟨I2, P2⟩ := ih s1 z P1 Q1 h2
      exact ⟨Integrity.trans I1 I2, P2⟩
  have run : ∀ l, x ∈ (((NonDet.mapMx (fun t => removeAndRestartEpQueuedThread t ep) l : SMonad Z Unit) >>=
      fun _ => rescheduleRequired) s0).1 → Integrity aag s0 x.2 ∧ PasRefined aag x.2 := by
    intro l hx
    obtain ⟨⟨u, s1⟩, h2, h3⟩ := bind_mem hx
    obtain ⟨I1, P1⟩ := loop _ _ _ hp hq h2
    obtain ⟨I2, P2, -, -⟩ := hS.resched _ P1 x h3
    exact ⟨Integrity.trans I1 I2, P2⟩
  cases y with
  | idleEP =>
    have e : x = ((), s0) := h1
    subst e
    exact ⟨Integrity.refl _ _, hp⟩
  | sendEP q =>
    obtain ⟨z, hz, h2⟩ := bind_mem h1
    have e := pure_mem hz
    subst e
    exact run _ h2
  | recvEP q =>
    obtain ⟨z, hz, h2⟩ := bind_mem h1
    have e := pure_mem hz
    subst e
    exact run _ h2

/-- **The final endpoint-cap arm** of `fl4FinaliseCap`. `hQ`: the loop invariant gives the queue fact of the endpoint
a slot's cap names; `hK`: the arm keeps the loop invariant. Both are `P4-FinInv`'s. -/
theorem endpointArm_fin {K : State Unit → Prop} (hm : aag.mayEditReadyQueues) (hR : ReplyCancelStep aag)
    (p : ObjRef) (b : Badge) (r : CapRights)
    (hQ : ∀ (σ : State Unit) (slot : CslotPtr), K σ → HolderOkA σ slot.1 →
      capsOfState σ slot = some (.endpointCap p b r) → EpQueueOk σ p)
    (hK : ∀ (σ : State Unit) (slot : CslotPtr), PasRefined aag σ → K σ → HolderOkA σ slot.1 →
      capsOfState σ slot = some (.endpointCap p b r) →
      ∀ x ∈ (fl4FinaliseCap (.endpointCap p b r) true σ).1, K x.2) :
    FinalArm aag K (.endpointCap p b r) := by
  intro σ slot hp hk hh hc ho _ x hx
  have K' := hK σ slot hp hk hh hc x hx
  have ha : (aag.subject, Auth.reset, aag.objAbs p) ∈ aag.policy := by
    have := hp.objs _ _ _ (.caps slot _ p .reset hc (by simp [objRefsAc, objRefs]) (Or.inl rfl))
    rwa [ho] at this
  have hx' : x ∈ (NonDet.liftM (fun _ => (Cap.nullCap, Cap.nullCap))
      (NonDet.when (true = true) (cancelAllIpc p : SMonad Unit Unit)) σ).1 := hx
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem (show x ∈ ((NonDet.when (true = true) (cancelAllIpc p : SMonad Unit Unit) >>=
    fun _ => Pure.pure (Cap.nullCap, Cap.nullCap)) σ).1 from hx')
  have e := pure_mem g
  subst e
  unfold NonDet.when at h1
  rw [if_pos rfl] at h1
  obtain ⟨I, P⟩ := cancelAllIpc_fin (finSched_of_mayEdit hm) hR hp ha (hQ σ slot hk hh hc) h1
  exact ⟨I, P, K', Or.inl rfl, CapPolicyOk.nullCap _ _, CleanupOk.null⟩

end

end Fl4ProofsA64.P4
