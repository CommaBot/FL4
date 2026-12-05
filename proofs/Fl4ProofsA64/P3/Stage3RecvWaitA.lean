/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **blocking `Wait` at the record**: `handle_recv` with `blocking = true` on an
idle or waiting notification without an SC. The caller is inserted by priority into the notification's queue
(`blkWaitA`; the other waiters' queue links change, so `NtfnStateRel` comes from FL4's body, not from keeps). P1's
facts come from `receive_signal.sw`.

* **`JSyscallA.waitBlockA`**: `HRecvPostA`.

Every spec datum is pinned by the lookup equation, the invoked slot's cap and the spec heap at the entry state.

[S] the notification idle or waiting, without an SC; bound to no other thread; `numNodes = 1`.
[P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvBlockA
import Fl4ProofsA64.P3.Stage3RecvActiveA
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3RecvWaitBlkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The objects of `blkWaitA`: the waiter, the notification, or kept. -/
structure WaitStepA (σ σ' : State Unit) (t n : ObjRef) (x' : Notification) (xt : Tcb) : Prop where
  atT : σ'.kheap t = some (.tcb (waitTcbA xt n))
  atN : σ'.kheap n = some (.notification x')
  far : ∀ p, p ≠ t → p ≠ n → σ'.kheap p = σ.kheap p
  frame : σ' = { σ with kheap := σ'.kheap, schedulerAction := σ'.schedulerAction }
  act : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread
  cur : σ'.schedulerAction = .resumeCurThread → t ≠ σ.curThread

/-- The facts of the state `set_thread_state` leaves. -/
theorem waitSts_frameA (σ : State Unit) (t n : ObjRef) (xt : Tcb) :
    waitStsA σ t n xt = { σ with kheap := (waitStsA σ t n xt).kheap,
                                 schedulerAction := (waitStsA σ t n xt).schedulerAction } := by
  unfold waitStsA stsAct updK
  split_ifs <;> rfl

theorem waitSts_actA (σ : State Unit) (t n : ObjRef) (xt : Tcb) :
    (waitStsA σ t n xt).schedulerAction = σ.schedulerAction ∨
      (waitStsA σ t n xt).schedulerAction = .chooseNewThread := by
  unfold waitStsA stsAct
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem waitSts_curA (σ : State Unit) (t n : ObjRef) (xt : Tcb)
    (h : (waitStsA σ t n xt).schedulerAction = .resumeCurThread) : t ≠ σ.curThread := by
  intro ht
  unfold waitStsA stsAct at h
  split_ifs at h with c
  refine c ⟨ht, h, ?_⟩
  have k : (updK σ t (.tcb (waitTcbA xt n))).kheap t = some (.tcb (waitTcbA xt n)) := by
    rw [updK_kheap, Function.update_self]
  intro hs
  unfold schedulable at hs
  simp only [decide_eq_true_eq] at hs
  obtain ⟨h1, -, -⟩ := hs
  have e : Fl4Spec.optMapSome (tcbsOf (updK σ t (.tcb (waitTcbA xt n)))) Tcb.tcbState t =
      some (ThreadState.blockedOnNotification n) := by
    simp [Fl4Spec.optMapSome, Fl4Spec.optMap, tcbsOf, tcbsOfKh, tcbOf, updK_kheap]
  unfold Fl4Spec.optPred at h1
  rw [e] at h1
  simp [runnable] at h1

/-- **`SIKA`** up to the state `set_thread_state` leaves: the waiter is the only mover. -/
theorem waitSts_sikaA {σ : State Unit} {t n i : ObjRef} {xt : Tcb} (hkt : σ.kheap t = some (.tcb xt))
    {M N : ObjRef → Prop} {don : Bool} (hM : M t) : SIKA i M N don σ (waitStsA σ t n xt) := by
  have hrq : (waitStsA σ t n xt).readyQueues = σ.readyQueues := by rw [waitSts_frameA]
  have hrl : (waitStsA σ t n xt).releaseQueue = σ.releaseQueue := by rw [waitSts_frameA]
  have htm : (waitStsA σ t n xt).curTime = σ.curTime := by rw [waitSts_frameA]
  refine ⟨?_, fun p => ?_, fun d pr y h => Or.inl (by rwa [hrq] at h),
    fun y h => by rwa [hrl] at h, (waitSts_actA σ t n xt).imp_right Or.inl, fun g => ⟨fun y k h => by
      rw [htm]
      rw [waitStsA_kheap] at h
      by_cases e : idleScPtr = t
      · rw [e, Function.update_self] at h; cases h
      · rw [Function.update_of_ne e] at h; exact g.1 y k h, fun hne y k h a => by
      have hc : (waitStsA σ t n xt).consumedTime = σ.consumedTime := by rw [waitSts_frameA]
      have hs : (waitStsA σ t n xt).curSc = σ.curSc := by rw [waitSts_frameA]
      rw [hc] at hne
      rw [hs, waitStsA_kheap] at h
      rw [htm]
      by_cases e : σ.curSc = t
      · rw [e, Function.update_self] at h; cases h
      · rw [Function.update_of_ne e] at h; exact g.2 hne y k h a⟩⟩
  · exact (waitSts_frameA σ t n xt).trans (by rw [waitSts_frameA σ t n xt])
  · rw [waitStsA_kheap]
    by_cases h1 : p = t
    · subst h1
      rw [hkt, Function.update_self]
      exact .tcb _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hM, by simp⟩, Or.inl rfl, rfl, rfl⟩
    · rw [Function.update_of_ne h1]
      exact .same _

theorem blkWait_stepA {σ : State Unit} {t n : ObjRef} {x : Notification} {xt : Tcb} (htn : t ≠ n) :
    WaitStepA σ (blkWaitA σ t n x xt) t n (waitNtfnA σ t x xt) xt := by
  have kh : (blkWaitA σ t n x xt).kheap = Function.update (Function.update σ.kheap t (some (.tcb (waitTcbA xt n)))) n
      (some (.notification (waitNtfnA σ t x xt))) := by
    unfold blkWaitA
    rw [updK_kheap, waitStsA_kheap]
  have sa : (blkWaitA σ t n x xt).schedulerAction = (waitStsA σ t n xt).schedulerAction := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kh, Function.update_of_ne htn, Function.update_self]
  · rw [kh, Function.update_self]
  · intro p h1 h2
    rw [kh, Function.update_of_ne h2, Function.update_of_ne h1]
  · unfold blkWaitA waitStsA stsAct updK
    split_ifs <;> rfl
  · rw [sa]; exact waitSts_actA σ t n xt
  · intro h
    rw [sa] at h
    exact waitSts_curA σ t n xt h

section
variable {σ σ' : State Unit} {t n : ObjRef} {x x' : Notification} {xt : Tcb}

theorem WaitStepA.curThread (S : WaitStepA σ σ' t n x' xt) : σ'.curThread = σ.curThread := by rw [S.frame]
theorem WaitStepA.idleThread (S : WaitStepA σ σ' t n x' xt) : σ'.idleThread = σ.idleThread := by rw [S.frame]
theorem WaitStepA.readyQueues (S : WaitStepA σ σ' t n x' xt) : σ'.readyQueues = σ.readyQueues := by rw [S.frame]
theorem WaitStepA.releaseQueue (S : WaitStepA σ σ' t n x' xt) : σ'.releaseQueue = σ.releaseQueue := by rw [S.frame]

theorem WaitStepA.cases (S : WaitStepA σ σ' t n x' xt) {p : ObjRef} {o : KernelObject} (h : σ'.kheap p = some o) :
    (p = t ∧ o = .tcb (waitTcbA xt n)) ∨ (p = n ∧ o = .notification x') ∨
    (p ≠ t ∧ p ≠ n ∧ σ.kheap p = some o) := by
  by_cases h1 : p = t
  · subst h1; rw [S.atT] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
  · by_cases h2 : p = n
    · subst h2; rw [S.atN] at h; cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, by rw [← S.far p h1 h2]; exact h⟩)

/-- An object that is neither a TCB nor a notification is kept, both ways. -/
theorem WaitStepA.keep (S : WaitStepA σ σ' t n x' xt) (hkt : σ.kheap t = some (.tcb xt))
    (hk : σ.kheap n = some (.notification x)) {p : ObjRef} {o : KernelObject} (h1 : ∀ y, o ≠ .tcb y)
    (h2 : ∀ y, o ≠ .notification y) : (σ.kheap p = some o ↔ σ'.kheap p = some o) := by
  constructor
  · intro h
    rw [S.far p (fun c => by rw [c, hkt] at h; exact h1 _ (Option.some.inj h).symm)
      (fun c => by rw [c, hk] at h; exact h2 _ (Option.some.inj h).symm)]
    exact h
  · intro h
    rcases S.cases h with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, c⟩
    · exact absurd c (h1 _)
    · exact absurd c (h2 _)
    · exact c

theorem WaitStepA.specSched (S : WaitStepA σ σ' t n x' xt) (hkt : σ.kheap t = some (.tcb xt))
    (hk : σ.kheap n = some (.notification x)) : SpecSchedA σ σ' := by
  refine ⟨fun p => ?_, by rw [S.frame], by rw [S.frame], by rw [S.frame], by rw [S.frame], by rw [S.frame],
    by rw [S.frame]⟩
  by_cases h1 : p = t
  · subst h1
    exact Or.inr (Or.inl ⟨_, _, hkt, S.atT, rfl, rfl, rfl⟩)
  · by_cases h2 : p = n
    · subst h2
      exact Or.inr (Or.inr ⟨_, _, hk, S.atN, Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)⟩)
    · exact Or.inl (S.far p h1 h2)

theorem WaitStepA.schedValid (S : WaitStepA σ σ' t n x' xt) (V : SchedValidA σ)
    (hkt : σ.kheap t = some (.tcb xt)) (hk : σ.kheap n = some (.notification x))
    (hsc : ∀ sc, xt.tcbSchedContext = some sc → ScActiveAtA σ sc) : SchedValidA σ' := by
  have act : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, k, h, a⟩ =>
    ⟨y, k, (S.keep hkt hk (fun _ c => by cases c) (fun _ c => by cases c)).1 h, a⟩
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
    obtain ⟨h, m⟩ := V.rq d p u hm
    exact ⟨bound u h, by rw [S.releaseQueue]; exact m⟩
  · have ha0 : σ.schedulerAction = .resumeCurThread := by
      rcases S.act with c | c
      · rw [← c]; exact ha
      · rw [c] at ha; cases ha
    rw [S.curThread, S.idleThread] at hi
    obtain ⟨h, m⟩ := V.act ha0 hi
    rw [S.curThread, S.releaseQueue]
    exact ⟨bound _ h, m⟩
  · rcases S.cases hy with ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, -, hy0⟩
    · cases ho
      exact act _ (hsc sc es)
    · cases ho
    · exact act _ (V.blk u y sc hy0 hb es)
  · rw [S.releaseQueue] at hu
    exact bound u (V.rls u hu)

theorem WaitStepA.qblk (S : WaitStepA σ σ' t n x' xt) {E N : Set ObjRef} (h : IpcSortedA E N σ)
    (hkt : σ.kheap t = some (.tcb xt)) (hk : σ.kheap n = some (.notification x))
    (hq' : x'.ntfnObj.ntfnQueue = specIns x.ntfnObj.ntfnQueue (prioOf σ) xt.tcbPriority t)
    (hq : ∀ a ∈ x.ntfnObj.ntfnQueue, ∃ y, σ.kheap a = some (.tcb y)) : QBlkA E N σ σ' := by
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
    ⟨by rw [S.frame], by rw [S.frame], by rw [S.frame], by rw [S.frame]⟩⟩
  · rcases S.cases hz with ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨-, -, h0⟩
    · cases ho
    · cases ho
    · exact ⟨z, h0, Or.inl (List.Sublist.refl _)⟩
  · rcases S.cases hz with ⟨-, ho⟩ | ⟨ep, ho⟩ | ⟨-, -, h0⟩
    · cases ho
    · cases ho
      exact ⟨x, by rw [ep]; exact hk, Or.inr ⟨hq', hq⟩⟩
    · exact ⟨z, h0, Or.inl (List.Sublist.refl _)⟩
  · exact A p y k ((S.keep hkt hk (fun _ c => by cases c) (fun _ c => by cases c)).2 hy)
  · exact ⟨y, (S.keep hkt hk (fun _ c => by cases c) (fun _ c => by cases c)).2 hy, id⟩

end

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit}
  {m : McState}

/-- A TCB word the blocking `Wait` does not write. -/
theorem JStage3A.tcbKept_waitA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    {t p : U64} (ht : t ∈ Z.T) (hp : p ∈ N) {xs : List U64} (hxs : ∀ y ∈ xs, y ∈ Z.T)
    (w : WritesIn st s s' (WaitFpA (fun σ b => MWrA (st := st) Z m σ s b) σ t p xs))
    {u : U64} (hu : u ∈ Z.T) {K : U64} (hK : K.val < 4096) (h8 : K.val % 8 = 0)
    (h : K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504)
    (hut : u = t → K.val ≠ 3328 ∧ K.val ≠ 3336) :
    L.mem s' (wa u K) = L.mem s (wa u K) := by
  have hP := J.iplaced
  have hua := J.sr.core.tcbs u hu
  have hfit := hua.fits
  have hv : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have apart : ∀ v ∈ Z.T, v ≠ u → v.val + 4096 ≤ u.val ∨ u.val + 4096 ≤ v.val := fun v hv' ne => by
    have := J.sr.place.apart v u .tcb .tcb ((J.sr.thT v).2 hv') ((J.sr.thT u).2 hu) ne
    have hsz : ObjKindA.size .tcb = 4096 := rfl
    omega
  have hta := hP.e.tcb t ht
  refine w.mem_eq (field_aligned hua hK h8) ?_
  rintro ((c | c) | c | (c | c) | ⟨v, hv', c⟩)
  · have e := congrArg (fun w : U64 => w.val) c
    have := val_st hta
    simp only [hv] at e
    by_cases d : u = t
    · subst d; have := (hut rfl).1; omega
    · have := apart t ht (Ne.symm d); omega
  · have e := congrArg (fun w : U64 => w.val) c
    have := val_blk hta
    simp only [hv] at e
    by_cases d : u = t
    · subst d; have := (hut rfl).2; omega
    · have := apart t ht (Ne.symm d); omega
  · exact J.tcbWord_offMwrA hu hK (by omega) c
  · have e := congrArg (fun w : U64 => w.val) c
    rw [Notif.epHeadA_eq] at e
    simp only [hv] at e
    rw [Notif.nfield_val (hP.n.ntfn p hp) (by simp)] at e
    have := hP.n.disj p hp u hu
    simp at e
    omega
  · have e := congrArg (fun w : U64 => w.val) c
    rw [Notif.epTSA_eq] at e
    simp only [hv] at e
    rw [Notif.nfield_val (hP.n.ntfn p hp) (by simp)] at e
    have := hP.n.disj p hp u hu
    simp at e
    omega
  · have hvT : v ∈ Z.T := by
      rcases List.mem_cons.1 hv' with rfl | h'
      exacts [ht, hxs v h']
    have hva := hP.e.tcb v hvT
    have := hva.fits
    have e : (wa u K).val = v.val + 3496 ∨ (wa u K).val = v.val + 3504 := by
      rcases c with c | c
      · exact Or.inl (by rw [c, val_next hva])
      · exact Or.inr (by rw [c, val_prev hva])
    rw [hv] at e
    by_cases d : v = u
    · subst d; omega
    · have := apart v hvT d; omega

set_option maxHeartbeats 4000000 in
/-- **Blocking `Wait`** (module docstring). -/
theorem RecvPreA.waitBlockA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot : U64} {send canReply : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Notification p badge send true)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hsc : capA st s slot = .Notification p badge send true)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b) (hnsc : x.ntfnSc = none)
    (hbt : x.ntfnBoundTcb = some σ.curThread ∨ x.ntfnBoundTcb = none) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true canReply σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        σ' = blkWaitA σ σ.curThread (specPtr p) x y) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hnvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM := J.nvm
  have hrunS : xt.tcbState = .running ∨ xt.tcbState = .restart := J.state hkt
  have hr : runnable xt.tcbState = true := by rcases hrunS with e | e <;> rw [e] <;> rfl
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  have hidle : specPtr t ≠ σ.idleThread := by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    intro h
    rw [← h, hkt] at hy
    cases hy
    rcases hrunS with e | e <;> rw [e] at hs <;> cases hs
  have hRun : SndRunA σ (specPtr t) xt := J.sndRun hkt
  have hsca : ∀ sc, xt.tcbSchedContext = some sc → ScActiveAtA σ sc := fun sc hs => J.scAct xt sc hkc hs
  have hcm : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  have hSOps := ipcSchedOpsA (st := st) (ar := ar) (κ := κ) J.iplaced J.ipcPlace hcm hmb hmax htu
  have hF : SchedFootNA st ar N Z.T (IpcSchedRelA st Z m κ) (DonLocalA (st := st) Z.C)
      (fun σ s => MWrA (st := st) Z m σ s) := schedFootNA_of_sched J.iplaced.n hcm hmb J.ipcPlace.notification
  have hSR : IpcSchedRelA st Z m κ s σ := ⟨Z.Q, Z.R, J.sr⟩
  have hx := J.ntfn.at_ntfn hp hk
  obtain ⟨xs, hQ, hxs, hbq⟩ := hx.obj.queue
  have hxsT : ∀ y ∈ xs, y ∈ Z.T := fun y hy => hQ.mem y hy
  have hsrt := J.ipcSorted.2 (specPtr p) ⟨p, hp, rfl⟩ x hk
  have hsorted : PrioSorted (fun y => L.mem s (prioA y)) xs := by
    unfold PrioSortedA at hsrt
    rw [hxs, List.pairwise_map] at hsrt
    refine hsrt.imp_of_mem fun {a b} ha hb hab => ?_
    obtain ⟨xa, hka, ra⟩ := J.ntfn.tcb a (hxsT a ha)
    obtain ⟨xb, hkb, rb⟩ := J.ntfn.tcb b (hxsT b hb)
    have h := hab xa xb hka hkb
    rw [← ra.prio, ← rb.prio] at h
    exact h
  have hq : ∀ a ∈ x.ntfnObj.ntfnQueue, ∃ y, σ.kheap a = some (.tcb y) := by
    intro a ha
    rw [hxs] at ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, -⟩ := J.ntfn.tcb u (hxsT u hu)
    exact ⟨y, hy⟩
  have hmq : ∀ y ∈ ntfnQueueOf x, ∃ z, σ.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ y := fun y hy => by
    obtain ⟨z, hz⟩ := hq y hy
    refine ⟨z, hz, ?_⟩
    simp [prioOf, Fl4Spec.optMapSome, Fl4Spec.optMap, tcbsOf, tcbsOfKh, tcbOf, hz]
  have hnb : ∀ m, xt.tcbState ≠ .blockedOnNotification m := fun m c => by
    rcases hrunS with e | e <;> rw [e] at c <;> cases c
  have htq : specPtr t ∉ ntfnQueueOf x := not_member J.ntfn htZ hkt hnb p hp x hk
  have htp : specPtr t ≠ specPtr p := fun h => by rw [h, hk] at hkt; cases hkt
  -- FL4 and spec
  have body := receive_signal_waitA (st := st) (ar := ar) (hSOps).1 hSOps.2.2.1 hSOps.2.1 hF J.iplaced s a σ J.ntfn J.ep
    hSR htZ hkt hRun hp hk hna hnsc hQ hxs hsorted
  obtain ⟨⟨s2, a2⟩, ew, ea, N2, E2, ⟨Q, Rl, sr2⟩, w⟩ := spec_existsA body
  simp only at ea N2 E2 sr2 w
  subst a2
  obtain ⟨σt, hσt⟩ : ∃ σt, waitStsA σ (specPtr t) (specPtr p) xt = σt := ⟨_, rfl⟩
  obtain ⟨y4, hy4⟩ : ∃ y4, waitNtfnA σ (specPtr t) x xt = y4 := ⟨_, rfl⟩
  have eσ0 : blkWaitA σ (specPtr t) (specPtr p) x xt = updK σt (specPtr p) (.notification y4) := by
    unfold blkWaitA; rw [hσt, hy4]
  obtain ⟨σ', hσ'⟩ : ∃ σ', blkWaitA σ (specPtr t) (specPtr p) x xt = σ' := ⟨_, rfl⟩
  rw [hσ'] at N2 E2 sr2
  have eσ : σ' = updK σt (specPtr p) (.notification y4) := hσ'.symm.trans eσ0
  have B : WaitStepA σ σ' (specPtr t) (specPtr p) y4 xt := by
    rw [← hσ', ← hy4]; exact blkWait_stepA htp
  have hyq : y4.ntfnObj = .waitingNtfn (specIns (ntfnQueueOf x) (prioOf σ) xt.tcbPriority (specPtr t)) := by
    rw [← hy4]; unfold waitNtfnA; rfl
  -- FL4: `handle_recv`
  have hb : L.mem s (Notif.nBoundA p) = t ∨ L.mem s (Notif.nBoundA p) = 0#u64 := by
    by_cases h0 : L.mem s (Notif.nBoundA p) = 0#u64
    · exact Or.inr h0
    · rcases hbt with h | h
      · rw [hx.bound, optRef, if_neg h0, ct] at h
        exact Or.inl (specPtr_inj (Option.some.inj h))
      · rw [hx.bound, optRef, if_neg h0] at h
        cases h
  have hfl : syscall.handle_recv st ar s a true canReply = ok (s2, a) := by
    unfold syscall.handle_recv
    rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
    rw [show L.curW s = t from rfl, hcap]
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨v', hv', e⟩ := spec_existsA (Notif.obj.Ntfn.bound_tcb.spec (st := st) s p)
    rw [hv', bind_ok, e]
    rcases hb with h | h
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ite_self]
      exact ew
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ew
  -- the spec
  have hrecv : ((), σ') ∈ (receiveSignal (Z := Unit) (specPtr t)
      (absCapA (.Notification p badge send true)) true σ).1 := by
    rw [show absCapA (.Notification p badge send true) =
      .notificationCap (specPtr p) badge.bv (rightsOfA send true false false) from rfl,
      blkWait_specA hk hkt hna hnsc htq hmq, hσ']
    exact Set.mem_singleton _
  have hmem : ((), σ') ∈ (handleRecv (Z := Unit) true canReply σ).1 := by
    have capReg : (L.mem s (regWA t layout.reg.CAP)).bv = xt.tcbArch.tcbContext.userRegs cap_register := by
      rw [← r.regs cap_register, regIdxA_capA]; rfl
    have capRead : NonDet.liftM dataToCptr (asUser (Z := Unit) (specPtr t) (getRegister cap_register)) σ =
        ({(toBl (L.mem s (regWA t layout.reg.CAP)).bv, σ)}, False) := by
      unfold NonDet.liftM
      rw [nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← capReg]
      rfl
    have hc0 : (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.CAP)).bv)).run σ =
        ({(.ok (absCapA (.Notification p badge send true)), σ)}, False) := by
      have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ J.j.1.st J.j.1.cv t hthT _) hcap
      obtain ⟨e, he, hrel⟩ := l
      cases e with
      | error _ => exact hrel.elim
      | ok ac =>
        obtain rfl : absCapA (.Notification p badge send true) = ac := hrel.2
        exact he
    have hc1 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.CAP)).bv)) true
        (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.CAP)).bv))).run σ =
        ({(.ok (absCapA (.Notification p badge send true)), σ)}, False) := run_handleE_okA hc0
    rw [handleRecv, nd_gets_bindSc, ct, nd_bind_oneSc capRead]
    apply mem_bindA.2
    refine ⟨(.ok (), σ'), ?_, rfl⟩
    rw [run_bind_okA hc1]
    dsimp only [absCapA]
    have boundRead : (NonDetE.liftE (ε := Fault)
        (getNtfnObjRef (Z := Unit) Notification.ntfnBoundTcb (specPtr p))).run σ =
        ({(.ok x.ntfnBoundTcb, σ)}, False) := run_liftEA (getNtfnObjRef_eqA hk _)
    rw [if_pos (by simp [AllowRecv, rightsOfA]), run_bind_okA boundRead, if_pos (by rwa [ct] at hbt)]
    unfold NonDetE.liftE
    rw [ExceptT.run_lift]
    exact mem_bindA.2 ⟨((), σ'), hrecv, rfl⟩
  -- P1's walk
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have h : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x, sg, sc⟩ := J.sys.ent.bxi
    exact ⟨q, b, x, sc, sg⟩
  have D := J.decPreA (extra := Aeneas.Std.Array.repeat 3#usize 0#u64) hslot (fun z hz hne => by
    exact absurd (by simpa [Aeneas.Std.Array.repeat] using hz) hne)
  have hH : H p = some .ntfn := J.utIpc.ntfn p hp
  have regs : RpPost st H Z.Cs OS Z.V ia ie Ac s s2 := by
    have walk := Fl4ProofsA64.P1.W7.R.ST.receive_signal.sw (st := st) hA a t p true I J.core0 J.ko
      (SW.start J.sys.sysl J.symL h) D.cb
      (by rcases J.runW with e | e | e <;> rw [e] <;>
            simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_INACTIVE])
      (show p ∈ H.ntfns from hH) hH
      (by
        rw [epState_eq]
        have : stOf (L.mem s) p = obj.NTFN_IDLE ∨ stOf (L.mem s) p = obj.NTFN_WAITING := by
          cases h : x.ntfnObj with
          | idleNtfn => exact Or.inl (stOf_idle (T := Z.T) (h ▸ hx.obj) rfl)
          | waitingNtfn q => exact Or.inr (stOf_waiting (T := Z.T) (h ▸ hx.obj) rfl)
          | activeNtfn b => exact absurd h (hna b)
        rcases this with e | e <;> rw [e] <;> simp [ntfn_consts.1, ntfn_consts.2.1])
      (J.runVcpu.zero htZ hnvm)
      (fun k hk' _ => by
        rw [hH] at hk'
        cases hk'
        exact ⟨slot, hslot, by rw [hsc]; exact names_ntfn⟩)
    exact (post_of_okA (P := fun q => SW st H Z.Cs OS Z.V ia ie Ac s q.1) walk ew).1.post
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.toJStage3A.finRpA hA hPl rfl regs σ'
  -- the record
  have hP := J.iplaced
  have twk := fun (u : U64) (hu : u ∈ Z.T) (K : U64) => J.toJStage3A.tcbKept_waitA (s' := s2) htZ hp hxsT w hu (K := K)
  have wN : WritesIn st s s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    w.mono fun b h => by
      have hta := hP.e.tcb t htZ
      have tw : ∀ (k : Nat), b.val = t.val + k → TWOffN k → IpcFpA st Z E Rp Bf m σ s b := fun k hv hk' =>
        Or.inl (Or.inr (Or.inr (Or.inl ⟨t, htZ, Or.inl (twf_ofA k hv hk')⟩)))
      have lift : IpcFpA st Z E Rp Bf m σ s b → SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b :=
        fun h => h.elim (ewrite_stepNA_buf J.sr.core.tcbs) fun h => Or.inl (Or.inl (Or.inl h))
      have nw : ∀ k : Nat, b.val = p.val + k → k < 40 → SchedStepNWA (st := st) N E Rp Z m σ s b := fun k hv hk' =>
        Or.inr (Or.inl ⟨p, hp, by omega, by omega⟩)
      rcases h with (c | c) | c | (c | c) | ⟨v, hv, c⟩
      · exact lift (tw 3328 (by rw [c, val_st hta]) (by unfold TWOffN; omega))
      · exact lift (tw 3336 (by rw [c, val_blk hta]) (by unfold TWOffN; omega))
      · exact lift (Or.inr c)
      · refine Or.inl (nw 0 ?_ (by omega))
        rw [c, Notif.epHeadA_eq, Notif.nfield_val (hP.n.ntfn p hp) (by simp)]
        simp
      · refine Or.inl (nw 8 ?_ (by omega))
        rw [c, Notif.epTSA_eq, Notif.nfield_val (hP.n.ntfn p hp) (by simp)]
        simp
      · have hvT : v ∈ Z.T := by
          rcases List.mem_cons.1 hv with rfl | hv
          exacts [htZ, hxsT v hv]
        have hva := hP.e.tcb v hvT
        refine lift (Or.inl (Or.inr (Or.inr (Or.inl ⟨v, hvT, Or.inr ?_⟩))))
        rcases c with c | c
        · exact c ▸ (a_next hva).2
        · exact c ▸ (a_prev hva).2
  set M : ObjRef → Prop := fun o => o = specPtr t with hMdef
  have K0 : SIKA σ.idleThread M (fun _ => False) false σ σt := by
    rw [← hσt]; exact waitSts_sikaA hkt rfl
  have notM : ∀ c < n, ¬ M (m.idleThreadOf c) := by
    intro c hc' h
    obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc'
    rw [h, hkt] at hy
    cases hy
    rcases hrunS with e | e <;> rw [e] at hs <;> cases hs
  have sinv0 : SInvXA σt m n := by
    refine K0.sinvSw J.sinv J.sidle J.body.sw J.noSelf (fun u hu h => J.swCur u hu h) notM (fun h => hRun.2.2.2 h.symm) ?_ (fun _ h => h.elim) (fun _ h => h.elim)
      (fun y hy => by rw [show y = specPtr t from hy]; exact hRun.2.1.2) (J.sidle.rdyA J.sinv)
      (K0.mfA J.sinv fun q hq x hx => by
        rw [show q = specPtr t from hq, hkt] at hx; cases hx
        exact fun hf => by have h0 := FaultStA.notRun hf; rw [hRun.1] at h0; cases h0)
    intro y hy dm pr
    rw [show y = specPtr t from hy]
    exact hRun.2.1.1 dm pr
  have sidle0 := K0.sidle J.sidle notM (J.sidle.rdyA J.sinv)
  have atp : σ'.kheap (specPtr p) = some (.notification y4) := B.atN
  have eid : σ'.idleThread = σt.idleThread := by rw [eσ]; rfl
  have etm : σ'.curTime = σt.curTime := by rw [eσ]; rfl
  have ktp : σt.kheap (specPtr p) = some (.notification x) := by
    rw [← hσt, waitStsA_kheap, Function.update_of_ne (Ne.symm htp), hk]
  have same : ∀ q, q ≠ specPtr p → σ'.kheap q = σt.kheap q := fun q e => by
    rw [eσ, updK_kheap, Function.update_of_ne e]
  have keepK : ∀ q ob, σt.kheap q = some ob → (∀ y, ob ≠ .notification y) → σ'.kheap q = some ob :=
    fun q ob h ne => by
      rw [same q fun e => by rw [e, ktp] at h; exact ne x (Option.some.inj h).symm]
      exact h
  have backK : ∀ q ob, σ'.kheap q = some ob → (∀ y, ob ≠ .notification y) → σt.kheap q = some ob :=
    fun q ob h ne => by
      by_cases e : q = specPtr p
      · rw [e, atp] at h
        exact absurd (Option.some.inj h).symm (ne _)
      · rwa [same q e] at h
  have sinv : SInvXA σ' m n := by
    have same' : SchedSameA σt σ' :=
      { kh := fun q ko hko => by
          have ne : ∀ y, ko ≠ .notification y := fun y e => by
            rcases hko with ⟨_, e'⟩ | ⟨_, _, e'⟩ <;> rw [e] at e' <;> cases e'
          exact ⟨fun h => backK q ko h ne, fun h => keepK q ko h ne⟩
        cur := by rw [eσ]; rfl
        idle := by rw [eσ]; rfl
        csc := by rw [eσ]; rfl
        rq := by rw [eσ]; rfl
        rls := by rw [eσ]; rfl
        time := by rw [eσ]; rfl
        cons := by rw [eσ]; rfl }
    refine sinv0.of_spec same' (by rw [eσ]; rfl) ?_
    have I := sinv0.irqN
    have kk : ∀ q ob b a', (updK σt (specPtr p) (.notification y4)).kheap q = some ob → capOf ob b = some a' →
        σt.kheap q = some ob := fun q ob b a' h hc' => by
      refine backK q ob (by rw [eσ]; exact h) fun y e => ?_
      subst e
      cases hc'
    have ct' : ∀ k q, capTableAt k q (updK σt (specPtr p) (.notification y4)) ↔ capTableAt k q σt := fun k q => by
      rw [← eσ]
      unfold capTableAt
      by_cases e : q = specPtr p
      · rw [e, atp, ktp]
        constructor <;> rintro ⟨cs, h, -⟩ <;> simp at h
      · rw [same q e]
    rw [eσ]
    refine ⟨?_, fun irq hi ob b a' h hc' => I.slot irq hi ob b a' (kk _ _ _ _ h hc') hc',
      fun q ob b a' h hc' => I.ref q ob b a' (kk _ _ _ _ h hc') hc'⟩
    obtain ⟨⟨inj, tab⟩, dom⟩ := I.node
    exact ⟨⟨inj, fun irq h => (ct' _ _).2 (tab irq h)⟩, fun irq h k c => dom irq h k ((ct' _ _).1 c)⟩
  have idleVt : ∀ c < n, vtCapA σ' (m.idleThreadOf c) = some .nullCap ∧ vcpuOfA σ' (m.idleThreadOf c) = none := by
    intro c hc'
    obtain ⟨y, hy, -⟩ := sidle0.f3 c hc'
    exact idleVtSameA (by rw [hy]; exact keepK _ _ hy (fun _ e => by cases e)) (sidle0.idleSlot c hc')
      (sidle0.idleBound c hc')
  have sidle : SIdleA σ' m n :=
    { f3 := fun c hc' => by
        obtain ⟨y, hy, hs⟩ := sidle0.f3 c hc'
        exact ⟨y, keepK _ _ hy (fun _ e => by cases e), hs⟩
      f4 := fun y k h => sidle0.f4 y k (backK _ _ h (fun _ e => by cases e))
      f5 := fun q y k h => by
        rw [eid]; exact sidle0.f5 q y k (backK _ _ h (fun _ e => by cases e))
      f6 := sidle0.f6.of_eq fun sl => by
        unfold specCapAtA
        by_cases e : sl.1 = specPtr p
        · rw [e, atp, ktp]
        · rw [same _ e]
      f7 := fun y k h => by
        rw [etm]; exact sidle0.f7 y k (backK _ _ h (fun _ e => by cases e))
      idleSlot := fun c hc' => (idleVt c hc').1
      idleBound := fun c hc' => (idleVt c hc').2 }
  have HS := B.specSched hkt hk
  have keepS : ∀ q y k, σ.kheap q = some (.schedContext y k) ↔ σ'.kheap q = some (.schedContext y k) :=
    fun q y k => B.keep hkt hk (fun _ e => by cases e) (fun _ e => by cases e)
  have keepR : ∀ q y, σ.kheap q = some (.reply y) ↔ σ'.kheap q = some (.reply y) :=
    fun q y => B.keep hkt hk (fun _ e => by cases e) (fun _ e => by cases e)
  have ssz : SSzA σ σ' := fun q y k h => ⟨y, (keepS q y k).2 h⟩
  have reply : ReplyStackRelA (L.mem s2) Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r' hr' => ?_) (fun c _ y k h => ⟨y, k, (keepS _ _ _).1 h, rfl⟩)
      (fun _ _ y h => ⟨y, (keepR _ _).2 h, rfl⟩)
    have hrH : H r' = some .reply := J.utIpc.reply r' hr'
    obtain ⟨r32, -, rfit⟩ := hP.e.rep r' hr'
    have one : ∀ o : U64, 8 ≤ o.val → o.val < 32 → o.val % 8 = 0 → L.mem s2 (wa r' o) = L.mem s (wa r' o) := by
      intro o h1 h2 h3
      have hv : (wa r' o).val = r'.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine w.mem_eq (by unfold Aligned; rw [hv]; omega) ?_
      have hw : IpcObjWA N E Rp (wa r' o) := Or.inr (Or.inr ⟨r', hr', by omega, by omega⟩)
      have offT : ∀ v ∈ Z.T, ∀ k, k < 4096 → (wa r' o).val ≠ v.val + k := fun v hv' k hk' => by
        have := hP.e.rt r' hr' v hv'; omega
      have offN : (wa r' o).val ≠ p.val ∧ (wa r' o).val ≠ p.val + 8 := by
        have := hP.nr p hp r' hr'; omega
      have hta := hP.e.tcb t htZ
      rintro ((c | c) | c | (c | c) | ⟨v, hv', c⟩)
      · exact offT t htZ 3328 (by omega) (by rw [c, val_st hta])
      · exact offT t htZ 3336 (by omega) (by rw [c, val_blk hta])
      · exact J.ipc_offMwrA hw c
      · refine offN.1 ?_
        rw [c, Notif.epHeadA_eq, Notif.nfield_val (hP.n.ntfn p hp) (by simp)]
        simp
      · refine offN.2 ?_
        rw [c, Notif.epTSA_eq, Notif.nfield_val (hP.n.ntfn p hp) (by simp)]
        simp
      · have hvT : v ∈ Z.T := by
          rcases List.mem_cons.1 hv' with rfl | h'
          exacts [htZ, hxsT v h']
        have hva := hP.e.tcb v hvT
        rcases c with c | c
        · exact offT v hvT 3496 (by omega) (by rw [c, val_next hva])
        · exact offT v hvT 3504 (by omega) (by rw [c, val_prev hva])
    exact ⟨one _ (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]),
      one _ (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])⟩
  have tcbF : ∀ q y, σ.kheap q = some (.tcb y) → ∃ y', σ'.kheap q = some (.tcb y') ∧ y'.tcbFault = y.tcbFault ∧
      y'.tcbIpcframe = y.tcbIpcframe ∧ y'.tcbIpcBuffer = y.tcbIpcBuffer ∧ y'.tcbMcpriority = y.tcbMcpriority ∧
      y'.tcbYieldTo = y.tcbYieldTo ∧ y'.tcbFlags = y.tcbFlags := fun q y hy => by
    by_cases e : q = specPtr t
    · subst e
      rw [hkt] at hy; cases hy
      exact ⟨_, B.atT, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨y, by rw [B.far q e (fun c => by rw [c, hk] at hy; cases hy)]; exact hy, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have Kk : IpcKeepA σ σ' := ⟨tcbF, fun q y k h => ⟨y, k, (keepS _ _ _).1 h, rfl⟩,
    fun q y k h => ⟨y, k, (keepS _ _ _).2 h, rfl⟩⟩
  have twr : ∀ u ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 ∨ O.val = 3456 → O.val % 8 = 0 →
      L.mem s2 (wa u O) = L.mem s (wa u O) := fun u hu O hO h8 =>
    twk u hu O (by omega) h8 (by omega) (fun _ => by omega)
  have kst : ∀ u ∈ Z.T, u ≠ t → L.mem s2 (stA u) = L.mem s (stA u) := fun u hu ne => by
    rw [stA_eq]
    exact twk u hu 3328#u64 (by simp) (by simp) (by simp) (fun c => absurd c ne)
  have kblk : ∀ u ∈ Z.T, u ≠ t → L.mem s2 (Notif.tBlockA u) = L.mem s (Notif.tBlockA u) := fun u hu ne => by
    rw [show Notif.tBlockA u = wa u 3336#u64 from rfl]
    exact twk u hu 3336#u64 (by simp) (by simp) (by simp) (fun c => absurd c ne)
  have rv : RunVcpuInv st Z.T s2 := fun u hu h0 => by
    have e : L.mem s2 (runVcpuA u) = L.mem s (runVcpuA u) :=
      twk u hu 3672#u64 (by simp) (by simp) (by simp) (fun _ => by simp)
    rw [e] at h0
    by_cases c : u = t
    · subst c
      exact absurd (J.runVcpu.zero htZ hnvm) h0
    · rw [show L.mem s2 (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) from kst u hu c]
      exact J.runVcpu u hu h0
  have blkQ : BlkQueuedA Z.T E N (L.mem s2) σ' := by
    have old : ∀ u ∈ Z.T, ∀ y, σ'.kheap (specPtr u) = some (.tcb y) → u ≠ t → σ.kheap (specPtr u) = some (.tcb y) := by
      intro u _ y hy ne
      rcases B.cases hy with ⟨c, -⟩ | ⟨-, c⟩ | ⟨-, -, c⟩
      · exact absurd (specPtr_inj c) ne
      · cases c
      · exact c
    refine ⟨fun u hu y hy e hb' => ?_, fun u hu y hy q hq' => ?_⟩
    · have ne : u ≠ t := fun c => by
        rw [c, B.atT] at hy
        cases hy
        cases hb'
      obtain ⟨hE, z, hz, hm⟩ := J.blkQ.ep u hu y (old u hu y hy ne) e hb'
      exact ⟨by rw [kblk u hu ne]; exact hE, z, (B.keep (x := x) hkt hk (fun _ c => by cases c)
        (fun _ c => by cases c)).1 hz, hm⟩
    · by_cases c : u = t
      · subst c
        rw [B.atT] at hy
        cases hy
        cases hq'
        obtain ⟨y1, hy1, r'⟩ := N2.tcb t htZ
        rw [B.atT] at hy1; cases hy1
        have eb : L.mem s2 (Notif.tBlockA t) = p := specPtr_inj (r'.blk (specPtr p) rfl)
        exact ⟨by rw [eb]; exact hp, _, _, atp, hyq, mem_specInsA.2 (Or.inl rfl)⟩
      · obtain ⟨hN, z, l, hz, ho, hm⟩ := J.blkQ.ntfn u hu y (old u hu y hy c) q hq'
        refine ⟨by rw [kblk u hu c]; exact hN, ?_⟩
        by_cases e : q = specPtr p
        · subst e
          rw [hk] at hz
          cases hz
          refine ⟨_, _, atp, hyq, mem_specInsA.2 (Or.inr ?_)⟩
          show specPtr u ∈ ntfnQueueOf x
          unfold ntfnQueueOf
          rw [ho]; exact hm
        · refine ⟨z, l, ?_, ho, hm⟩
          rw [B.far q (fun d => by rw [d, hkt] at hz; cases hz) e]
          exact hz
  have J2 := J.toJStage3A.of_ipcStepUSA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN
    HS ssz (B.qblk J.ipcSorted hkt hk (by rw [hyq]; rfl) hq) (fun _ _ => by rw [B.frame]) (fun _ _ => rfl) bxi sysl
    symL userOK j7 sr2 E2 N2 reply J.deadExt.reply Kk twr sinv sidle rv blkQ (B.schedValid J.schedValid hkt hk hsca)
  refine ⟨s2, a, σ', hfl, hmem, ⟨xt, hkc, by rw [ct]; exact hσ'.symm⟩, A64RelS3.ofJ J2 ?bo,
    curW_keptA J.toJStage3A J2 B.curThread, ?bo⟩
  refine J.body.stepEq (σ' := σ') (by
    rw [eσ]
    exact (K0.swA J.body.sw (fun u hu h => J.swCur u hu h) (fun c => by cases c) (fun _ h _ => h.elim)).updOther ktp
      (fun _ c => by cases c) (fun _ _ c => by cases c)) (by rw [B.frame]) (by rw [B.frame]) B.curThread
    (by rw [B.frame]) (by rw [B.frame]) B.releaseQueue (fun y' k' hz => ?_) (fun h => ?_)
    (fun hh => by
      have h' : σt.schedulerAction = .resumeCurThread := by rw [eσ] at hh; exact hh
      rcases K0.act with e | e | ⟨y, -, e⟩ <;> first | (rw [e] at h'; exact h') | (rw [e] at h'; cases h'))
  · exact ⟨y', (keepS _ _ _).2 hz, rfl, rfl, rfl⟩
  · exact absurd ct.symm (B.cur h)

set_option maxHeartbeats 1000000 in
/-- **`RecvPreA.waitBlockA` at a syscall entry.** -/
theorem JSyscallA.waitBlockA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot : U64} {send canReply : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Notification p badge send true)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hsc : capA st s slot = .Notification p badge send true)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b) (hnsc : x.ntfnSc = none)
    (hbt : x.ntfnBoundTcb = some σ.curThread ∨ x.ntfnBoundTcb = none) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true canReply σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        σ' = blkWaitA σ σ.curThread (specPtr p) x y) :=
  RecvPreA.waitBlockA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hp hk hna hnsc hbt

end

end Fl4ProofsA64.P3
