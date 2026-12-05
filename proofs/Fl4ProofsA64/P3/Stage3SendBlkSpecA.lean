/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-1): **the spec state after a blocking send** (`EpSendBlkFpA.blkSendA`): its
objects and scheduler data, and the record's spec-side facts across it: `SIKA` (movers: the sender), `SpecSchedA`,
`SchedValidA`, and `QBlkA` (the endpoint's queue stays priority sorted).

No named premise. New module.
-/
import Fl4ProofsA64.P3.EpSendBlkFpA
import Fl4ProofsA64.P3.Stage3SortInsA
import Fl4ProofsA64.P3.Stage3IpcKeepSA
import Fl4ProofsA64.P3.Stage3SchedValidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

/-- The facts of `blkSendA` (module docstring): `t` blocked, `t` inserted into the queue of `e`, the other objects
and the scheduler queues kept. -/
structure BlkStepA (σ σ' : State Unit) (t e : ObjRef) (x : Endpoint) (xt : Tcb) (pl : SenderPayload) : Prop where
  atT : σ'.kheap t = some (.tcb (blkTcbA xt e pl))
  atE : σ'.kheap e = some (.endpoint (.sendEP (specIns x.epQueue (prioOf σ) xt.tcbPriority t)))
  far : ∀ p, p ≠ t → p ≠ e → σ'.kheap p = σ.kheap p
  frame : σ' = { σ with kheap := σ'.kheap, schedulerAction := σ'.schedulerAction }
  act : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread
  cur : σ'.schedulerAction = .resumeCurThread → t ≠ σ.curThread

theorem blkSendA_step {σ : State Unit} {t e : ObjRef} {x : Endpoint} {xt : Tcb} {pl : SenderPayload}
    (hte : t ≠ e) : BlkStepA σ (blkSendA σ t e x xt pl) t e x xt pl := by
  have kh : (blkSendA σ t e x xt pl).kheap = Function.update (Function.update σ.kheap t (some (.tcb (blkTcbA xt e pl)))) e
      (some (.endpoint (.sendEP (specIns x.epQueue (prioOf σ) xt.tcbPriority t)))) := by
    unfold blkSendA
    rw [updK_kheap, stsAct_kheap, updK_kheap]
  have sa : (blkSendA σ t e x xt pl).schedulerAction =
      (stsAct (updK σ t (.tcb (blkTcbA xt e pl))) t).schedulerAction := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kh, Function.update_of_ne hte, Function.update_self]
  · rw [kh, Function.update_self]
  · intro p h1 h2
    rw [kh, Function.update_of_ne h2, Function.update_of_ne h1]
  · unfold blkSendA stsAct updK
    split_ifs <;> rfl
  · rw [sa]
    unfold stsAct
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro h ht
    rw [sa] at h
    unfold stsAct at h
    split_ifs at h with c
    refine c ⟨ht, h, ?_⟩
    have k : (updK σ t (.tcb (blkTcbA xt e pl))).kheap t = some (.tcb (blkTcbA xt e pl)) := by
      rw [updK_kheap, Function.update_self]
    intro hs
    unfold schedulable at hs
    simp only [decide_eq_true_eq] at hs
    obtain ⟨h1, -, -⟩ := hs
    have e : Fl4Spec.optMapSome (tcbsOf (updK σ t (.tcb (blkTcbA xt e pl)))) Tcb.tcbState t =
        some (ThreadState.blockedOnSend e pl) := by simp [Fl4Spec.optMapSome, Fl4Spec.optMap, tcbsOf, tcbsOfKh, tcbOf, updK_kheap]
    unfold Fl4Spec.optPred at h1
    rw [e] at h1
    simp [runnable] at h1

section
variable {σ σ' : State Unit} {t e : ObjRef} {x : Endpoint} {xt : Tcb} {pl : SenderPayload}

theorem BlkStepA.curThread (S : BlkStepA σ σ' t e x xt pl) : σ'.curThread = σ.curThread := by rw [S.frame]
theorem BlkStepA.idleThread (S : BlkStepA σ σ' t e x xt pl) : σ'.idleThread = σ.idleThread := by rw [S.frame]
theorem BlkStepA.readyQueues (S : BlkStepA σ σ' t e x xt pl) : σ'.readyQueues = σ.readyQueues := by rw [S.frame]
theorem BlkStepA.releaseQueue (S : BlkStepA σ σ' t e x xt pl) : σ'.releaseQueue = σ.releaseQueue := by rw [S.frame]
theorem BlkStepA.machine (S : BlkStepA σ σ' t e x xt pl) : σ'.machineState = σ.machineState := by rw [S.frame]

/-- Every object of the new state: the sender, the endpoint, or kept. -/
theorem BlkStepA.cases (S : BlkStepA σ σ' t e x xt pl) {p : ObjRef} {o : KernelObject} (h : σ'.kheap p = some o) :
    (p = t ∧ o = .tcb (blkTcbA xt e pl)) ∨
    (p = e ∧ o = .endpoint (.sendEP (specIns x.epQueue (prioOf σ) xt.tcbPriority t))) ∨
    (p ≠ t ∧ p ≠ e ∧ σ.kheap p = some o) := by
  by_cases h1 : p = t
  · subst h1; rw [S.atT] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
  · by_cases h2 : p = e
    · subst h2; rw [S.atE] at h; cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, by rw [← S.far p h1 h2]; exact h⟩)

/-- **`SIKA`** across the blocking send: the sender is the only mover. -/
theorem BlkStepA.sika (S : BlkStepA σ σ' t e x xt pl) (hkt : σ.kheap t = some (.tcb xt))
    (hk : σ.kheap e = some (.endpoint x)) {i : ObjRef} {M N : ObjRef → Prop} {don : Bool} (hM : M t) :
    SIKA i M N don σ σ' := by
  refine ⟨?_, fun p => ?_, fun d pr y h => Or.inl (by rwa [S.readyQueues] at h),
    fun y h => by rwa [S.releaseQueue] at h, S.act.imp_right Or.inl, fun g => ?_⟩
  rotate_left 2
  · have ht : σ'.curTime = σ.curTime := by rw [S.frame]
    have hc : σ'.consumedTime = σ.consumedTime := by rw [S.frame]
    have hs : σ'.curSc = σ.curSc := by rw [S.frame]
    refine ⟨fun y n h => ?_, fun hne y k hy a => ?_⟩
    · rcases S.cases h with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, c⟩
      · cases c
      · cases c
      · rw [ht]; exact g.1 y n c
    · rw [hc] at hne
      rw [hs] at hy
      rcases S.cases hy with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, c⟩
      · cases c
      · cases c
      · show refillReady σ'.curTime _ = true
        rw [ht]; exact g.2 hne y k c a
  · exact S.frame.trans (by rw [S.frame])
  · by_cases h1 : p = t
    · subst h1
      rw [hkt, S.atT]
      exact .tcb _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hM, by simp [blkTcbA]⟩, Or.inl rfl, rfl, rfl⟩
    · by_cases h2 : p = e
      · subst h2
        rw [hk, S.atE]
        exact .ep _ _ fun u hu _ => mem_specInsA.2 (Or.inr hu)
      · rw [S.far p h1 h2]
        exact .same _

theorem BlkStepA.specSched (S : BlkStepA σ σ' t e x xt pl) (hkt : σ.kheap t = some (.tcb xt))
    (hk : σ.kheap e = some (.endpoint x)) : SpecSchedA σ σ' := by
  refine ⟨fun p => ?_, by rw [S.frame], by rw [S.frame], by rw [S.frame], by rw [S.frame], by rw [S.frame],
    by rw [S.frame]⟩
  by_cases h1 : p = t
  · subst h1
    exact Or.inr (Or.inl ⟨_, _, hkt, S.atT, rfl, rfl, rfl⟩)
  · by_cases h2 : p = e
    · subst h2
      exact Or.inr (Or.inr ⟨_, _, hk, S.atE, Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))⟩)
    · exact Or.inl (S.far p h1 h2)

/-- **`SchedValidA`** across the blocking send: the sender's SC (if any) is active. -/
theorem BlkStepA.schedValid (S : BlkStepA σ σ' t e x xt pl) (V : SchedValidA σ)
    (hkt : σ.kheap t = some (.tcb xt)) (hk : σ.kheap e = some (.endpoint x))
    (hsc : ∀ sc, xt.tcbSchedContext = some sc → ScActiveAtA σ sc) : SchedValidA σ' := by
  have act : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, k, h, a⟩ => by
    refine ⟨y, k, ?_, a⟩
    rw [S.far p (fun c => by rw [c, hkt] at h; cases h) (fun c => by rw [c, hk] at h; cases h)]
    exact h
  have tcb : ∀ u y, σ.kheap u = some (.tcb y) → ∃ y', σ'.kheap u = some (.tcb y') ∧
      y'.tcbSchedContext = y.tcbSchedContext := fun u y h => by
    by_cases h1 : u = t
    · subst h1; rw [hkt] at h; cases h; exact ⟨_, S.atT, rfl⟩
    · refine ⟨y, ?_, rfl⟩
      rw [S.far u h1 (fun c => by rw [c, hk] at h; cases h)]
      exact h
  have bound : ∀ u, (∃ y sc, σ.kheap u = some (.tcb y) ∧ y.tcbSchedContext = some sc ∧ ScActiveAtA σ sc) →
      ∃ y sc, σ'.kheap u = some (.tcb y) ∧ y.tcbSchedContext = some sc ∧ ScActiveAtA σ' sc :=
    fun u ⟨y, sc, h, es, a⟩ => by
      obtain ⟨y', h', e'⟩ := tcb u y h
      exact ⟨y', sc, h', e'.trans es, act _ a⟩
  refine ⟨fun d p u hm => ?_, fun ha hi => ?_, fun u y sc hy hb es => ?_, fun u hu => ?_⟩
  · rw [S.readyQueues] at hm
    obtain ⟨h, n⟩ := V.rq d p u hm
    exact ⟨bound u h, by rw [S.releaseQueue]; exact n⟩
  · have ha0 : σ.schedulerAction = .resumeCurThread := by
      rcases S.act with c | c
      · rw [← c]; exact ha
      · rw [c] at ha; cases ha
    rw [S.curThread, S.idleThread] at hi
    obtain ⟨h, n⟩ := V.act ha0 hi
    rw [S.curThread, S.releaseQueue]
    exact ⟨bound _ h, n⟩
  · rcases S.cases hy with ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, -, hy0⟩
    · cases ho
      exact act _ (hsc sc es)
    · cases ho
    · exact act _ (V.blk u y sc hy0 hb es)
  · rw [S.releaseQueue] at hu
    exact bound u (V.rls u hu)

/-- **`QBlkA`** across the blocking send (module docstring): `ipcSorted` at the new state. -/
theorem BlkStepA.qblk (S : BlkStepA σ σ' t e x xt pl) {E N : Set ObjRef} (h : IpcSortedA E N σ)
    (hkt : σ.kheap t = some (.tcb xt)) (hk : σ.kheap e = some (.endpoint x))
    (hq : ∀ a ∈ x.epQueue, ∃ y, σ.kheap a = some (.tcb y)) : QBlkA E N σ σ' := by
  have hp : ∀ a y, σ.kheap a = some (.tcb y) → ∃ y', σ'.kheap a = some (.tcb y') ∧ y'.tcbPriority = y.tcbPriority :=
    fun a y ha => by
      by_cases h1 : a = t
      · subst h1; rw [hkt] at ha; cases ha; exact ⟨_, S.atT, rfl⟩
      · exact ⟨y, by rw [S.far a h1 (fun c => by rw [c, hk] at ha; cases ha)]; exact ha, rfl⟩
  have back : ∀ a y, σ'.kheap a = some (.tcb y) → ∃ y0, σ.kheap a = some (.tcb y0) ∧ y.tcbPriority = y0.tcbPriority :=
    fun a y ha => by
      rcases S.cases ha with ⟨rfl, ho⟩ | ⟨-, ho⟩ | ⟨-, -, h0⟩
      · cases ho; exact ⟨xt, hkt, rfl⟩
      · cases ho
      · exact ⟨y, h0, rfl⟩
  refine ⟨h.of_ins hkt hp back (fun p _ z hz => ?_) (fun p _ z hz => ?_), fun A p y k hy => ?_, fun p y hy => ?_,
    ⟨congrArg (·.domainIndex) S.frame, congrArg (·.domainStartIndex) S.frame, congrArg (·.domainList) S.frame, congrArg (·.archState.armUsGlobalVspace) S.frame⟩⟩
  · rcases S.cases hz with ⟨-, ho⟩ | ⟨ep, ho⟩ | ⟨-, -, h0⟩
    · cases ho
    · cases ho
      exact ⟨x, by rw [ep]; exact hk, Or.inr ⟨rfl, hq⟩⟩
    · exact ⟨z, h0, Or.inl (List.Sublist.refl _)⟩
  · rcases S.cases hz with ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, -, h0⟩
    · cases ho
    · cases ho
    · exact ⟨z, h0, Or.inl (List.Sublist.refl _)⟩
  · rcases S.cases hy with ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, -, h0⟩
    · cases ho
    · cases ho
    · exact A p y k h0
  · rcases S.cases hy with ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, -, h0⟩
    · cases ho
    · cases ho
    · exact ⟨y, h0, id⟩

end

end

end Fl4ProofsA64.P3
