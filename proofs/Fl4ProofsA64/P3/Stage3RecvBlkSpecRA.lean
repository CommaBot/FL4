/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **the spec state after a blocking receive with a reply object**
(`blkRecvRA`, `Stage3RecvBlkSpecA` plus the reply): the receiver blocks with `some r`, the reply `r` gets
`replyTcb := some t`, the receiver is inserted into the endpoint's queue. The record's spec-side facts across it:
`SIKA` (mover: the receiver; the reply keeps its SC), `SpecSchedA`, `SchedValidA`, `QBlkRA`.

* `blkRecvRA`, `blkRecvR_specA`: the one outcome of `receiveIpcBlocked True t e (some r)`.
* `RcvStepRA` and its consequences (`sika`, `specSched`, `schedValid`, `qblkR`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvBlkSpecA
import Fl4ProofsA64.P3.EpSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

/-- The receiver's TCB after a blocking receive on `e` with the reply object `r`. -/
abbrev rcvTcbRA (xt : Tcb) (e r : ObjRef) : Tcb := { xt with tcbState := .blockedOnReceive e (some r) rcvPl0A }

/-- **The spec's state after a blocking receive with a reply object** (module docstring). -/
def blkRecvRA (σ : State Unit) (t e r : ObjRef) (x : Endpoint) (xr : Reply) (xt : Tcb) : State Unit :=
  updK (updK (stsAct (updK σ t (.tcb (rcvTcbRA xt e r))) t) r (.reply { xr with replyTcb := some t })) e
    (.endpoint (.recvEP (specIns x.epQueue (prioOf σ) xt.tcbPriority t)))

/-- The spec's blocking receive with a reply object has this one outcome. -/
theorem blkRecvR_specA {σ : State Unit} {t e r : ObjRef} {x : Endpoint} {xr : Reply} {xt : Tcb}
    (hk : σ.kheap e = some (.endpoint x)) (hkt : σ.kheap t = some (.tcb xt)) (hkr : σ.kheap r = some (.reply xr))
    (htq : t ∉ x.epQueue) (hc : CanBlockA true x)
    (hmq : ∀ y ∈ x.epQueue, ∃ z, σ.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ y) :
    receiveIpcBlocked (Z := Unit) true t e (some r) σ = ({((), blkRecvRA σ t e r x xr xt)}, False) := by
  have hnt : e ≠ t := fun h => by rw [h, hkt] at hk; cases hk
  have hrt : r ≠ t := fun h => by rw [h, hkt] at hkr; cases hkr
  have hre : r ≠ e := fun h => by rw [h, hk] at hkr; cases hkr
  set σ1 := stsAct (updK σ t (.tcb (rcvTcbRA xt e r))) t with h1
  have hkr1 : σ1.kheap r = some (.reply xr) := by
    rw [h1, stsAct_kheap, updK_kheap, Function.update_of_ne hrt, hkr]
  set σ2 := updK σ1 r (.reply { xr with replyTcb := some t }) with h2
  have hk2 : σ2.kheap e = some (.endpoint x) := by
    rw [h2, updK_kheap, Function.update_of_ne hre.symm, h1, stsAct_kheap, updK_kheap, Function.update_of_ne hnt, hk]
  have hkt2 : σ2.kheap t = some (.tcb (rcvTcbRA xt e r)) := by
    rw [h2, updK_kheap, Function.update_of_ne hrt.symm, h1, stsAct_kheap, updK_kheap, Function.update_self]
  have app : tcbEpAppend (Z := Unit) t e true σ2 = ({((), blkRecvRA σ t e r x xr xt)}, False) := by
    rw [tcbEpAppend_eq hk2 hkt2 (prioOf σ) (fun y hy => by
      obtain ⟨z, hz, ez⟩ := hmq y hy
      refine ⟨z, ?_, ez⟩
      have hyr : y ≠ r := fun h => by rw [h, hkr] at hz; cases hz
      have hyt : y ≠ t := fun h => htq (by rw [← h]; exact hy)
      rw [h2, updK_kheap, Function.update_of_ne hyr, h1, stsAct_kheap, updK_kheap, Function.update_of_ne hyt]
      exact hz), epIns_eqA hc]
    rfl
  unfold receiveIpcBlocked
  simp only [↓reduceIte]
  rw [nd_bind_one (setThreadState_eq _ hkt)]
  refine (nd_bind_one (setReplyTcb_eq (some t) hkr1) (fun _ => tcbEpAppend (Z := Unit) t e true)).trans ?_
  exact app

/-- The facts of `blkRecvRA` (module docstring): `t` blocked, the reply `r` linked to `t`, `t` inserted into the queue
of `e`, the other objects and the scheduler queues kept. -/
structure RcvStepRA (σ σ' : State Unit) (t e r : ObjRef) (x : Endpoint) (xr : Reply) (xt : Tcb) : Prop where
  atT : σ'.kheap t = some (.tcb (rcvTcbRA xt e r))
  atR : σ'.kheap r = some (.reply { xr with replyTcb := some t })
  atE : σ'.kheap e = some (.endpoint (.recvEP (specIns x.epQueue (prioOf σ) xt.tcbPriority t)))
  far : ∀ p, p ≠ t → p ≠ r → p ≠ e → σ'.kheap p = σ.kheap p
  frame : σ' = { σ with kheap := σ'.kheap, schedulerAction := σ'.schedulerAction }
  act : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread
  cur : σ'.schedulerAction = .resumeCurThread → t ≠ σ.curThread

theorem blkRecvRA_step {σ : State Unit} {t e r : ObjRef} {x : Endpoint} {xr : Reply} {xt : Tcb}
    (hte : t ≠ e) (hrt : r ≠ t) (hre : r ≠ e) : RcvStepRA σ (blkRecvRA σ t e r x xr xt) t e r x xr xt := by
  have kh : (blkRecvRA σ t e r x xr xt).kheap = Function.update (Function.update (Function.update σ.kheap t
      (some (.tcb (rcvTcbRA xt e r)))) r (some (.reply { xr with replyTcb := some t }))) e
      (some (.endpoint (.recvEP (specIns x.epQueue (prioOf σ) xt.tcbPriority t)))) := by
    unfold blkRecvRA
    rw [updK_kheap, updK_kheap, stsAct_kheap, updK_kheap]
  have sa : (blkRecvRA σ t e r x xr xt).schedulerAction =
      (stsAct (updK σ t (.tcb (rcvTcbRA xt e r))) t).schedulerAction := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kh, Function.update_of_ne hte, Function.update_of_ne hrt.symm, Function.update_self]
  · rw [kh, Function.update_of_ne hre, Function.update_self]
  · rw [kh, Function.update_self]
  · intro p h1 h2 h3
    rw [kh, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  · unfold blkRecvRA stsAct updK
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
    intro hs
    unfold schedulable at hs
    simp only [decide_eq_true_eq] at hs
    obtain ⟨h1, -, -⟩ := hs
    have e : Fl4Spec.optMapSome (tcbsOf (updK σ t (.tcb (rcvTcbRA xt e r)))) Tcb.tcbState t =
        some (ThreadState.blockedOnReceive e (some r) rcvPl0A) := by
      simp [Fl4Spec.optMapSome, Fl4Spec.optMap, tcbsOf, tcbsOfKh, tcbOf, updK_kheap]
    unfold Fl4Spec.optPred at h1
    rw [e] at h1
    simp [runnable] at h1

section
variable {σ σ' : State Unit} {t e r : ObjRef} {x : Endpoint} {xr : Reply} {xt : Tcb}

theorem RcvStepRA.curThread (S : RcvStepRA σ σ' t e r x xr xt) : σ'.curThread = σ.curThread := by rw [S.frame]
theorem RcvStepRA.idleThread (S : RcvStepRA σ σ' t e r x xr xt) : σ'.idleThread = σ.idleThread := by rw [S.frame]
theorem RcvStepRA.readyQueues (S : RcvStepRA σ σ' t e r x xr xt) : σ'.readyQueues = σ.readyQueues := by rw [S.frame]
theorem RcvStepRA.releaseQueue (S : RcvStepRA σ σ' t e r x xr xt) : σ'.releaseQueue = σ.releaseQueue := by rw [S.frame]
theorem RcvStepRA.machine (S : RcvStepRA σ σ' t e r x xr xt) : σ'.machineState = σ.machineState := by rw [S.frame]

/-- Every object of the new state: the receiver, the reply, the endpoint, or kept. -/
theorem RcvStepRA.cases (S : RcvStepRA σ σ' t e r x xr xt) {p : ObjRef} {o : KernelObject}
    (h : σ'.kheap p = some o) :
    (p = t ∧ o = .tcb (rcvTcbRA xt e r)) ∨ (p = r ∧ o = .reply { xr with replyTcb := some t }) ∨
    (p = e ∧ o = .endpoint (.recvEP (specIns x.epQueue (prioOf σ) xt.tcbPriority t))) ∨
    (p ≠ t ∧ p ≠ r ∧ p ≠ e ∧ σ.kheap p = some o) := by
  by_cases h1 : p = t
  · subst h1; rw [S.atT] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
  · by_cases h2 : p = r
    · subst h2; rw [S.atR] at h; cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · by_cases h3 : p = e
      · subst h3; rw [S.atE] at h; cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by rw [← S.far p h1 h2 h3]; exact h⟩))

/-- **`SIKA`** across the blocking receive with a reply: the receiver is the only mover. -/
theorem RcvStepRA.sika (S : RcvStepRA σ σ' t e r x xr xt) (hkt : σ.kheap t = some (.tcb xt))
    (hk : σ.kheap e = some (.endpoint x)) (hkr : σ.kheap r = some (.reply xr))
    {i : ObjRef} {M N : ObjRef → Prop} {don : Bool} (hM : M t) :
    SIKA i M N don σ σ' := by
  refine ⟨?_, fun p => ?_, fun d pr y h => Or.inl (by rwa [S.readyQueues] at h),
    fun y h => by rwa [S.releaseQueue] at h, S.act.imp_right Or.inl, fun g => ?_⟩
  · exact S.frame.trans (by rw [S.frame])
  · by_cases h1 : p = t
    · subst h1
      rw [hkt, S.atT]
      exact .tcb _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hM, by simp⟩, Or.inl rfl, rfl, rfl⟩
    · by_cases h2 : p = r
      · subst h2
        rw [hkr, S.atR]
        exact .reply _ _ fun _ => rfl
      · by_cases h3 : p = e
        · subst h3
          rw [hk, S.atE]
          exact .ep _ _ fun u hu _ => mem_specInsA.2 (Or.inr hu)
        · rw [S.far p h1 h2 h3]
          exact .same _
  · have ht : σ'.curTime = σ.curTime := by rw [S.frame]
    have hc' : σ'.consumedTime = σ.consumedTime := by rw [S.frame]
    have hs : σ'.curSc = σ.curSc := by rw [S.frame]
    refine ⟨fun y n h => ?_, fun hne y k hy a => ?_⟩
    · rcases S.cases h with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, -, c⟩
      · cases c
      · cases c
      · cases c
      · rw [ht]; exact g.1 y n c
    · rw [hs] at hy; rw [hc'] at hne; rw [ht]
      rcases S.cases hy with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, -, c⟩
      · cases c
      · cases c
      · cases c
      · exact g.2 hne y k c a

theorem RcvStepRA.specSched (S : RcvStepRA σ σ' t e r x xr xt) (hkt : σ.kheap t = some (.tcb xt))
    (hk : σ.kheap e = some (.endpoint x)) (hkr : σ.kheap r = some (.reply xr)) : SpecSchedA σ σ' := by
  refine ⟨fun p => ?_, by rw [S.frame], by rw [S.frame], by rw [S.frame], by rw [S.frame], by rw [S.frame],
    by rw [S.frame]⟩
  by_cases h1 : p = t
  · subst h1
    exact Or.inr (Or.inl ⟨_, _, hkt, S.atT, rfl, rfl, rfl⟩)
  · by_cases h2 : p = r
    · subst h2
      exact Or.inr (Or.inr ⟨_, _, hkr, S.atR, Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))⟩)
    · by_cases h3 : p = e
      · subst h3
        exact Or.inr (Or.inr ⟨_, _, hk, S.atE, Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))⟩)
      · exact Or.inl (S.far p h1 h2 h3)

/-- **`SchedValidA`** across the blocking receive with a reply: the receiver's SC (if any) is active. -/
theorem RcvStepRA.schedValid (S : RcvStepRA σ σ' t e r x xr xt) (V : SchedValidA σ)
    (hkt : σ.kheap t = some (.tcb xt)) (hk : σ.kheap e = some (.endpoint x)) (hkr : σ.kheap r = some (.reply xr))
    (hsc : ∀ sc, xt.tcbSchedContext = some sc → ScActiveAtA σ sc) : SchedValidA σ' := by
  have act : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, k, h, a⟩ => by
    refine ⟨y, k, ?_, a⟩
    rw [S.far p (fun c => by rw [c, hkt] at h; cases h) (fun c => by rw [c, hkr] at h; cases h)
      (fun c => by rw [c, hk] at h; cases h)]
    exact h
  have tcb : ∀ u y, σ.kheap u = some (.tcb y) → ∃ y', σ'.kheap u = some (.tcb y') ∧
      y'.tcbSchedContext = y.tcbSchedContext := fun u y h => by
    by_cases h1 : u = t
    · subst h1; rw [hkt] at h; cases h; exact ⟨_, S.atT, rfl⟩
    · refine ⟨y, ?_, rfl⟩
      rw [S.far u h1 (fun c => by rw [c, hkr] at h; cases h) (fun c => by rw [c, hk] at h; cases h)]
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
  · rcases S.cases hy with ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, -, -, hy0⟩
    · cases ho
      exact act _ (hsc sc es)
    · cases ho
    · cases ho
    · exact act _ (V.blk u y sc hy0 hb es)
  · rw [S.releaseQueue] at hu
    exact bound u (V.rls u hu)

/-- **`QBlkRA`** across the blocking receive with a reply: `ipcSorted` at the new state. -/
theorem RcvStepRA.qblkR (S : RcvStepRA σ σ' t e r x xr xt) {E N : Set ObjRef} (h : IpcSortedA E N σ)
    (hkt : σ.kheap t = some (.tcb xt)) (hk : σ.kheap e = some (.endpoint x)) (hkr : σ.kheap r = some (.reply xr))
    (hq : ∀ a ∈ x.epQueue, ∃ y, σ.kheap a = some (.tcb y)) : QBlkRA E N σ σ' := by
  have hp : ∀ a y, σ.kheap a = some (.tcb y) → ∃ y', σ'.kheap a = some (.tcb y') ∧ y'.tcbPriority = y.tcbPriority :=
    fun a y ha => by
      by_cases h1 : a = t
      · subst h1; rw [hkt] at ha; cases ha; exact ⟨_, S.atT, rfl⟩
      · exact ⟨y, by rw [S.far a h1 (fun c => by rw [c, hkr] at ha; cases ha)
          (fun c => by rw [c, hk] at ha; cases ha)]; exact ha, rfl⟩
  have back : ∀ a y, σ'.kheap a = some (.tcb y) → ∃ y0, σ.kheap a = some (.tcb y0) ∧ y.tcbPriority = y0.tcbPriority :=
    fun a y ha => by
      rcases S.cases ha with ⟨rfl, ho⟩ | ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, -, -, h0⟩
      · cases ho; exact ⟨xt, hkt, rfl⟩
      · cases ho
      · cases ho
      · exact ⟨y, h0, rfl⟩
  refine ⟨h.of_ins hkt hp back (fun p _ z hz => ?_) (fun p _ z hz => ?_), fun A p y k hy => ?_,
    ⟨by rw [S.frame], by rw [S.frame], by rw [S.frame], by rw [S.frame]⟩⟩
  · rcases S.cases hz with ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨ep, ho⟩ | ⟨-, -, -, h0⟩
    · cases ho
    · cases ho
    · cases ho
      exact ⟨x, by rw [ep]; exact hk, Or.inr ⟨rfl, hq⟩⟩
    · exact ⟨z, h0, Or.inl (List.Sublist.refl _)⟩
  · rcases S.cases hz with ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, -, -, h0⟩
    · cases ho
    · cases ho
    · cases ho
    · exact ⟨z, h0, Or.inl (List.Sublist.refl _)⟩
  · rcases S.cases hy with ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, -, -, h0⟩
    · cases ho
    · cases ho
    · cases ho
    · exact A p y k h0

end

end

end Fl4ProofsA64.P3
