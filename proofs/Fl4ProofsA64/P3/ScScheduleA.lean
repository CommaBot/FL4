import Fl4ProofsA64.P3.ScAwakenA
import Fl4ProofsA64.P3.ScDomainChooseA
import Fl4ProofsA64.P3.ScScheduleTimerA
import Fl4ProofsA64.P3.ScInstallA
import Fl4ProofsA64.P3.ScFinishVcpuA
import Fl4ProofsA64.P3.ScAppendA

/-! Composition of the local scheduler. The concrete action prefix is
factored at the outgoing enqueue, candidate comparison, and final
action reset. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- Offer the candidate to the ready queue before using the normal
selector. A priority tie appends instead of taking the queue head. -/
private def enqueueAndChooseA (put : S → U64 → Result S) (s : S) (a : A) (t : U64) : Result (S × A) := do
  let s1 ← put s t
  let s2 ← sched.set_action st s1 sched.ACTION_CHOOSE_NEW
  sched.schedule_choose_new_thread st ar s2 a

private def equalOrSwitchA (s : S) (a : A) (t : U64) (p q : U64) (was : Bool) : Result (S × A) :=
  if was = true ∧ p = q then enqueueAndChooseA (st := st) (ar := ar) (sched.append st) s a t
  else sched.switch_to_thread st ar s a t

private def chooseCandidateA (s : S) (a : A) (t : U64) (was : Bool) : Result (S × A) := do
  let ct := L.curW s
  let idle := L.idleW s
  let p := L.mem s (prioA t)
  let q := L.mem s (prioA ct)
  if ct = idle ∨ p < q then
    let top ← sched.is_highest_prio st s (L.mem s (core.num.U64.wrapping_add (L.ksb s) 8#u64)) p
    if top then equalOrSwitchA (st := st) (ar := ar) s a t p q was
    else enqueueAndChooseA (st := st) (ar := ar) (sched.enqueue st) s a t
  else equalOrSwitchA (st := st) (ar := ar) s a t p q was

/-- The concrete action selection after the wake and expiry check. -/
def scheduleSelectActionA (s : S) (a : A) : Result (S × A) := do
  let t := L.actionW s
  if t = sched.ACTION_RESUME_CURRENT then ok (s, a) else
    let was ← sched.is_schedulable st s (L.curW s)
    let s1 ← if was then sched.enqueue st s (L.curW s) else ok s
    if t = sched.ACTION_CHOOSE_NEW then sched.schedule_choose_new_thread st ar s1 a
    else chooseCandidateA (st := st) (ar := ar) s1 a t was

def scheduleTailA (s : S) (a : A) : Result (S × A) := do
  let s1 ← sched.set_action st s sched.ACTION_RESUME_CURRENT
  let (s2, a2) ← sched.switch_sched_context st ar s1 a
  let c ← st.cur_cpu s2
  let v ← obj.node_get st s2 c layout.node.REPROGRAM
  let (s3, a3) ← if v != 0#u64 then do
    let (s4, a4) ← sched.set_next_interrupt st ar s2 a2
    let s5 ← obj.node_set st s4 c layout.node.REPROGRAM 0#u64
    ok (s5, a4)
    else ok (s2, a2)
  smp.send_pending st ar s3 a3

private theorem candidateBranchesEqA (ct idle p q : U64) (was : Bool) (check : Result Bool)
    (queue tail direct : Result (S × A)) :
    (if ct = idle ∨ p < q then
      (do
        let b ← check
        if b then (if was then if p = q then tail else direct else direct) else queue)
      else if was then if p = q then tail else direct else direct) =
    (if ct = idle ∨ p < q then
      (do
        let b ← check
        if b then (if was = true ∧ p = q then tail else direct) else queue)
      else if was = true ∧ p = q then tail else direct) := by
  have tie :
      (if was then if p = q then tail else direct else direct) =
        (if was = true ∧ p = q then tail else direct) := by
    cases was <;> simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and]
  rw [tie]

private theorem candidateValueEqA (s : S) (a : A) (t : U64) (was : Bool) :
    (do
      let ct ← sched.cur_thread st s
      let idle ← sched.idle_thread st s
      let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq ct idle
      let fast ← if b then ok true else do
        let p ← obj.Tcb.prio st t s
        let q ← obj.Tcb.prio st ct s
        if p < q then ok true else ok false
      if fast then do
        let d ← sched.cur_domain st s
        let p ← obj.Tcb.prio st t s
        let b' ← sched.is_highest_prio st s d p
        if b' then
          if was then do
            let q ← obj.Tcb.prio st ct s
            if p = q then enqueueAndChooseA (st := st) (ar := ar) (sched.append st) s a t
            else sched.switch_to_thread st ar s a t
          else sched.switch_to_thread st ar s a t
        else enqueueAndChooseA (st := st) (ar := ar) (sched.enqueue st) s a t
      else if was then do
        let p ← obj.Tcb.prio st t s
        let q ← obj.Tcb.prio st ct s
        if p = q then enqueueAndChooseA (st := st) (ar := ar) (sched.append st) s a t
        else sched.switch_to_thread st ar s a t
      else sched.switch_to_thread st ar s a t) = chooseCandidateA (st := st) (ar := ar) s a t was := by
  rw [eq_of_spec_fd (sched.cur_thread.spec s), bind_ok, eq_of_spec_fd (sched.idle_thread.spec' s), bind_ok]
  unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq
  simp only [bind_ok, eq_of_spec_fd (obj.Tcb.prio.spec s _)]
  unfold chooseCandidateA equalOrSwitchA
  dsimp only
  have dom : sched.cur_domain st s = ok (L.mem s (core.num.U64.wrapping_add (L.ksb s) 8#u64)) :=
    eq_of_spec_fd (sched.cur_domain.specA s)
  have fast (p q : U64) (eq : Prop) [Decidable eq] :
      (if decide eq then ok true else if p < q then ok true else ok false) =
      ok (decide (eq ∨ p < q)) := by
    by_cases e : eq <;> by_cases h : p < q <;> simp [e, h]
  rw [fast, bind_ok]
  simp only [decide_eq_true_eq, dom, bind_ok]
  exact candidateBranchesEqA (L.curW s) (L.idleW s) _ _ was _ _ _ _

/-- The extracted schedule consists of the wake, selection, and final
context and timer phases. Candidate reads have been collapsed without
discarding their concrete outcomes. -/
theorem schedule_phasesA (s : S) (a : A) :
    sched.schedule st ar s a =
      (do
        let (s1, a1) ← sched.awaken st ar s a
        let (s2, a2) ← scheduleSelectActionA (st := st) (ar := ar) s1 a1
        scheduleTailA (st := st) (ar := ar) s2 a2) := by
  unfold sched.schedule
  congr 1
  funext r
  obtain ⟨s1, a1⟩ := r
  simp only [uncurry_apply_pair, check_domain_time_singleA, bind_ok]
  rw [eq_of_spec_fd (sched.action.spec s1), bind_ok]
  unfold scheduleSelectActionA scheduleTailA
  congr 1
  by_cases resume : L.actionW s1 = sched.ACTION_RESUME_CURRENT
  · simp [resume]
  · rw [if_neg resume, if_pos (bne_iff_ne.2 resume), eq_of_spec_fd (sched.cur_thread.spec s1), bind_ok]
    congr 1
    funext was
    congr 1
    funext s2
    by_cases choose : L.actionW s1 = sched.ACTION_CHOOSE_NEW
    · simp only [if_pos choose]
    · rw [if_neg choose, if_neg choose]
      exact candidateValueEqA s2 a1 _ was

theorem reachedResultA {α : Type} {r : Result α} {P : α → Prop}
    (step : r ⦃ P ⦄) : r ⦃ v => r = ok v ∧ P v ⦄ := by
  obtain ⟨v, eq, post⟩ := spec_ex_fd step
  rw [eq, WP.spec_ok]
  exact ⟨rfl, post⟩

private theorem setActionStepA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    (w : U64) {act : SchedulerAction} (encode : act = actOfA w)
    (noSwitch : ∀ t : ObjRef, act ≠ .switchThread t) :
    sched.set_action st s w ⦃ s' =>
      YieldQueueRelA (st := st) Z m κ s' {σ with schedulerAction := act} ∧
      MFrA (st := st) Z m s s' σ {σ with schedulerAction := act} ⦄ := by
  refine WP.spec_mono (sched.set_action.spec s w) ?_
  rintro s' rfl
  let τ := {σ with schedulerAction := act}
  have f := H.sched.toSchedSRN.act_wr w
  obtain ⟨states, mcp, links⟩ := yieldQueueFrameA (σ' := τ) H.sched H.states H.mcp H.links rfl
    (f.mono fun _ w => Or.inr w)
  exact ⟨⟨H.sched.set_action w encode (fun t e => (noSwitch (specPtr t) e).elim), states, mcp, links⟩,
    MFrA.of_sw rfl f⟩

private theorem setActionWordsA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (v : U64) :
    sched.set_action st s v ⦃ s' => DomWordsA (st := st) s s' ⦄ := by
  refine WP.spec_mono (sched.set_action.spec s v) ?_
  rintro s' rfl
  have fit := H.ksFit
  have al := H.ksb_al
  have big : ksSizeA = 788736 := rfl
  obtain ⟨n, _, hn, cs⟩ := H.csN
  have hc : (L.cpu s).val < 128 := by have := (cs _).1 H.sch.cpuCs; omega
  have va := nodeAt_valSc (s := s) (c := L.cpu s) (o := layout.node.SCHED_ACTION) fit hc
    (by simp [layout.node.SCHED_ACTION])
  have e : (layout.node.SCHED_ACTION).val = 16 := by simp [layout.node.SCHED_ACTION]
  refine ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun b ab lo hi => ?_⟩
  exact L.mem_wr_ne (by unfold Aligned; omega) ab (by omega)

/-- A scheduler-queue footprint with node offsets from 136 keeps the domain words. -/
theorem SchedSRN.domWords_qfoot {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    (w : WritesIn st s s' (L.QFoot s (t :: Z.Q (L.mem s (affA t)) (L.mem s (prioA t))) (L.mem s (affA t)) (136 ≤ ·) t)) :
    DomWordsA (st := st) s s' := by
  refine ⟨w.1, w.2.1, fun b ab lo hi => ?_⟩
  have fit := H.ksFit
  have al := H.ksb_al
  have big : ksSizeA = 788736 := rfl
  have mem (u : U64) (hu : u ∈ t :: Z.Q (L.mem s (affA t)) (L.mem s (prioA t))) : u ∈ Z.T := by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ht
    · exact H.core.memT (H.core.aff t ht) (H.core.prio t ht) hu
  have tcbOff (u : U64) (hu : u ∈ Z.T) (c : U64)
      (h : c = scA u ∨ c = nextA .Sched u ∨ c = prevA .Sched u ∨ c = inqA u) : c ≠ b := by
    intro e
    have hfit := (H.core.tcbs u hu).fits
    have hv (K : U64) (hK : K.val < 4096) : (core.num.U64.wrapping_add u K).val = u.val + K.val := by
      rw [wa_valm]; omega
    have hin : u.val ≤ c.val ∧ c.val < u.val + 4096 := by
      rcases h with h | h | h | h
      · change c = core.num.U64.wrapping_add u 3464#u64 at h
        rw [h, hv _ (by simp)]; simp
      · change c = core.num.U64.wrapping_add u 3480#u64 at h
        rw [h, hv _ (by simp)]; simp
      · change c = core.num.U64.wrapping_add u 3488#u64 at h
        rw [h, hv _ (by simp)]; simp
      · change c = core.num.U64.wrapping_add u 3592#u64 at h
        rw [h, hv _ (by simp)]; simp
    have out := H.tcb_ks hu
    rw [e] at hin
    omega
  have nodeOff (c o : U64) (hc : c ∈ Z.Cs) (ho : o.val < 4288) : L.nodeAt s c o ≠ b := by
    intro e
    obtain ⟨n, _, hn, cs⟩ := H.csN
    have hc' : c.val < 128 := by have := (cs c).1 hc; omega
    have v := nodeAt_valSc (s := s) (o := o) fit hc' ho
    rw [e] at v
    omega
  refine w.mem_eq ab fun h => ?_
  rcases h with ⟨u, hu, e | e⟩ | ⟨o, -, ho, -, e⟩ | e | ⟨o, -, ho, -, e⟩
  · exact tcbOff u (mem u hu) b (Or.inr (Or.inl e)) rfl
  · exact tcbOff u (mem u hu) b (Or.inr (Or.inr (Or.inl e))) rfl
  · exact nodeOff _ o (H.core.aff t ht) ho e.symm
  · exact tcbOff t ht b (Or.inr (Or.inr (Or.inr e))) rfl
  · exact nodeOff _ o H.sch.cpuCs ho e.symm

private theorem schedulerPushA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (run : schedulable (specPtr t) σ = true) (append : Bool) :
    (if append then sched.append st s t else sched.enqueue st s t) ⦃ s' =>
      ∃ τ Q, tcbSchedAction (Z := Unit) (if append then tcbSchedAppend else tcbSchedEnqueue) (specPtr t) σ =
          ({((), τ)}, False) ∧
        τ.kheap = σ.kheap ∧ τ.releaseQueue = σ.releaseQueue ∧ τ.schedulerAction = σ.schedulerAction ∧ SFixA σ τ ∧
        YieldQueueRelA (st := st) {Z with Q := Q} m κ s' τ ∧ MFrA (st := st) Z m s s' σ τ ∧ DomKeepA σ τ ∧
        DomWordsA (st := st) s s' ⦄ := by
  obtain ⟨runnable, rel⟩ := schedulable_partsA run
  have linked : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 := (H.sched.relOn ht hon).2 rel
  cases append
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_mono (enqueue_refines_localA H.sched t ht hon (fun _ => linked) runnable) ?_
    rintro s' ⟨τ, abs, heap, queue, action, w, hs⟩
    obtain ⟨x, hx, dom, _, _⟩ := H.sched.rest.prio t ht
    have eq := tcbSchedAction_eqA hx dom tcbSchedEnqueue
    rw [eq] at abs
    have tau := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst abs))).2
    have w' := w.mono fun _ h => H.sched.toSchedSRN.enq_swr ht h
    obtain ⟨states, mcp, links⟩ := yieldQueueFrameA H.sched H.states H.mcp H.links heap
      (w'.mono fun _ a => Or.inr a)
    refine ⟨τ, _, eq.trans abs, heap, queue, action, ?_, ⟨hs, states, mcp, links⟩, MFrA.of_sw heap w', ?_,
      H.sched.toSchedSRN.domWords_qfoot ht w⟩
    · rw [← tau]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← tau]
      exact ⟨rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    refine WP.spec_mono (reachedResultA (append_refines_localA H.sched ht hon (fun _ => linked) runnable)) ?_
    rintro s' ⟨reached, τ, abs, heap, queue, action, fix, hs, w⟩
    have words : DomWordsA (st := st) s s' := by
      have core := append_coreA H.sched.core H.sched.sch.cpuCs ht (fun _ => linked)
      rw [reached, WP.spec_ok] at core
      exact H.sched.toSchedSRN.domWords_qfoot ht core.2
    obtain ⟨states, mcp, links⟩ := yieldQueueFrameA H.sched H.states H.mcp H.links heap
      (w.mono fun _ a => Or.inr a)
    refine ⟨τ, _, abs, heap, queue, action, fix, ⟨hs, states, mcp, links⟩, MFrA.of_sw heap w, ?_⟩
    obtain ⟨x, hx, dom, _, _⟩ := H.sched.rest.prio t ht
    have eq := tcbSchedAction_eqA hx dom tcbSchedAppend
    rw [eq] at abs
    have tau := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst abs))).2
    rw [← tau]
    exact ⟨⟨rfl, rfl, rfl⟩, words⟩


private def candidateThenChooseA (limit : Nat) (t : ObjRef) (tail : Bool) : SMonad Unit Unit := do
  tcbSchedAction (if tail then tcbSchedAppend else tcbSchedEnqueue) t
  setSchedulerAction .chooseNewThread
  fl4ChooseNewThread limit

open Classical in
private theorem candidateAbstractA {σ : State Unit} {t : ObjRef} {x y : Tcb}
    (hx : σ.kheap t = some (.tcb x)) (hy : σ.kheap σ.curThread = some (.tcb y)) (was : Bool)
    (idleNotRunnable : σ.curThread = σ.idleThread → was = false) (limit : Nat) :
    fl4SelectCandidate limit t σ.curThread σ.idleThread σ.curDomain was σ =
      (if (σ.curThread = σ.idleThread ∨ x.tcbPriority < y.tcbPriority) ∧
          ¬isHighestPrio σ.curDomain x.tcbPriority σ then candidateThenChooseA limit t false
        else if was = true ∧ x.tcbPriority = y.tcbPriority then candidateThenChooseA limit t true
        else fl4SwitchToThread t) σ := by
  classical
  unfold fl4SelectCandidate
  rw [nd_bind_oneSc (threadGet_eqSc _ hx)]
  by_cases idle : σ.curThread = σ.idleThread
  · rw [if_pos idle, nd_pure_bindSc]
    dsimp only
    rw [nd_gets_bindSc, idleNotRunnable idle]
    simp only [idle, true_or, true_and, Bool.false_eq_true, false_and, ↓reduceIte]
    by_cases high : isHighestPrio σ.curDomain x.tcbPriority σ <;>
      simp [high, candidateThenChooseA]
  · rw [if_neg idle, nd_bind_oneSc (threadGet_eqSc _ hy)]
    dsimp only
    rw [nd_gets_bindSc]
    by_cases high : (σ.curThread = σ.idleThread ∨ x.tcbPriority < y.tcbPriority) ∧
        ¬isHighestPrio σ.curDomain x.tcbPriority σ
    · simp [high, candidateThenChooseA]
    · by_cases tail : was = true ∧ x.tcbPriority = y.tcbPriority <;>
        simp [high, tail, candidateThenChooseA]

/-- The concrete candidate decision uses the abstract fast-fail and
priority-tie tests at the post-enqueue queue. Each continuation proves
the selected abstract branch. -/
private theorem candidateCasesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) (a : A)
    {t : U64} (ht : t ∈ Z.T) (was : Bool) (idleNotRunnable : σ.curThread = σ.idleThread → was = false)
    (P : S × A → SMonad Unit Unit → Prop)
    (onPush : ∀ tail : Bool,
      enqueueAndChooseA (st := st) (ar := ar) (if tail then sched.append st else sched.enqueue st) s a t
        ⦃ r => P r (candidateThenChooseA layout.NUM_DOMAIN_SCHEDULES.val (specPtr t) tail) ⦄)
    (onSwitch : sched.switch_to_thread st ar s a t ⦃ r => P r (fl4SwitchToThread (specPtr t)) ⦄)
    (transport : ∀ r (X Y : SMonad Unit Unit), X σ = Y σ → P r X → P r Y) :
    chooseCandidateA (st := st) (ar := ar) s a t was
      ⦃ r => P r (fl4SelectCandidate layout.NUM_DOMAIN_SCHEDULES.val (specPtr t)
        σ.curThread σ.idleThread σ.curDomain was) ⦄ := by
  classical
  obtain ⟨x, hx, _, _, px⟩ := H.rest.prio _ ht
  obtain ⟨y, hy, _, _, py⟩ := H.rest.prio _ H.curT
  have hcur := H.sch.curThread
  have hidle := H.sch.idle
  have hxspec : BitVec.ofNat 8 (L.mem s (prioA t)).val = x.tcbPriority := by
    rw [px]
    simp
  let lt := L.mem s (prioA t) < L.mem s (prioA (L.curW s))
  let eq := L.mem s (prioA t) = L.mem s (prioA (L.curW s))
  have ltEq : lt ↔ x.tcbPriority < y.tcbPriority := by
    change (L.mem s (prioA t)).val < (L.mem s (prioA (L.curW s))).val ↔ _
    rw [px, py, BitVec.lt_def]
  have eqEq : eq ↔ x.tcbPriority = y.tcbPriority := by
    exact ⟨fun e => BitVec.eq_of_toNat_eq (px.symm.trans ((congrArg UScalar.val e).trans py)),
      fun e => UScalar.eq_of_val_eq (px.trans ((congrArg BitVec.toNat e).trans py.symm))⟩
  have idleEq : L.curW s = L.idleW s ↔ σ.curThread = σ.idleThread := by
    rw [hcur, hidle]
    exact ⟨congrArg specPtr, specPtr_inj⟩
  let fast := σ.curThread = σ.idleThread ∨ x.tcbPriority < y.tcbPriority
  let high := isHighestPrio σ.curDomain x.tcbPriority σ
  let tie := was = true ∧ x.tcbPriority = y.tcbPriority
  let X : SMonad Unit Unit := fl4SelectCandidate layout.NUM_DOMAIN_SCHEDULES.val (specPtr t) σ.curThread σ.idleThread σ.curDomain was
  have abs := candidateAbstractA hx (by rw [hcur]; exact hy) was idleNotRunnable layout.NUM_DOMAIN_SCHEDULES.val
  have next : ¬(fast ∧ ¬high) →
      equalOrSwitchA (st := st) (ar := ar) s a t (L.mem s (prioA t)) (L.mem s (prioA (L.curW s))) was
        ⦃ r => P r X ⦄ := by
    intro skip
    unfold equalOrSwitchA
    have aligned : was = true ∧ eq ↔ tie := and_congr_right fun _ => eqEq
    split
    · rename_i test
      refine WP.spec_mono (by simpa only [↓reduceIte] using onPush true) ?_
      intro r post
      exact transport r _ X (by dsimp only [X]; rw [abs, if_neg skip, if_pos (aligned.1 test)]) post
    · rename_i test
      refine WP.spec_mono onSwitch ?_
      intro r post
      exact transport r _ X (by dsimp only [X]; rw [abs, if_neg skip, if_neg (mt aligned.2 test)]) post
  unfold chooseCandidateA
  dsimp only
  rw [H.rest.curDom.2]
  have matching : (L.curW s = L.idleW s ∨ lt) ↔ fast := or_congr idleEq ltEq
  split
  · rename_i test
    refine WP.spec_bind (is_highest_prio_refinesA H.toSchedSRN (H.core.prio _ ht)) ?_
    intro b hb
    change b = @decide _ (Classical.propDecidable (isHighestPrio σ.curDomain
      (BitVec.ofNat 8 (L.mem s (prioA t)).val) σ)) at hb
    rw [hxspec] at hb
    by_cases top : high
    · have b1 : b = true := hb.trans (@decide_eq_true _ (Classical.propDecidable high) top)
      rw [if_pos b1]
      exact next (fun h => h.2 top)
    · have b0 : b = false := hb.trans (@decide_eq_false _ (Classical.propDecidable high) top)
      simp only [b0, Bool.false_eq_true, ↓reduceIte]
      refine WP.spec_mono (by simpa only [Bool.false_eq_true, ↓reduceIte] using onPush false) ?_
      intro r post
      exact transport r _ X (by dsimp only [X]; rw [abs, if_pos (show fast ∧ ¬high from ⟨matching.1 test, top⟩)]) post
  · rename_i test
    exact next (fun h => test (matching.2 h.1))

def selectResultA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {a : A} (P : ArchSwFA st ar) (r : S × A) (step : SMonad Unit Unit) : Prop :=
  ∃ τ Q writes, step σ = ({((), τ)}, False) ∧
    (P.rootWrites a r.2 (L.cpu s).val writes ∨ (r.2 = a ∧ writes = [])) ∧
    YieldQueueRelA (st := st) {Z with Q := Q, curOf := Function.update Z.curOf m.curCore τ.curThread}
      m κ r.1 τ ∧ MFrDA (st := st) Z m s r.1 σ τ ∧ (NdOKA (st := st) s σ → NdOKA (st := st) r.1 τ)

private theorem selectResultEqA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {a : A} (P : ArchSwFA st ar) (r : S × A) (X Y : SMonad Unit Unit)
    (eq : X σ = Y σ) (post : selectResultA (Z := Z) (m := m) (κ := κ) (s := s) (σ := σ) (a := a) P r X) :
    selectResultA (Z := Z) (m := m) (κ := κ) (s := s) (σ := σ) (a := a) P r Y := by
  obtain ⟨τ, Q, writes, e, h⟩ := post
  exact ⟨τ, Q, writes, eq.symm.trans e, h⟩

private theorem chooseWordA : (.chooseNewThread : SchedulerAction) = actOfA sched.ACTION_CHOOSE_NEW := by
  unfold sched.ACTION_CHOOSE_NEW actOfA
  decide

private theorem resumeWordA : (.resumeCurThread : SchedulerAction) = actOfA sched.ACTION_RESUME_CURRENT := by
  unfold sched.ACTION_RESUME_CURRENT actOfA
  decide

private theorem actionSetChooseA (σ : State Unit) :
    setSchedulerAction .chooseNewThread σ = ({((), {σ with schedulerAction := .chooseNewThread})}, False) := rfl

/-- [J] The root and domain facts are read at the state where the
selector uses them, after any enqueue and a zero-time domain advance. -/
private theorem candidate_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} {AR : A → HwRootA → Prop}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (P : ArchSwFA st ar)
    {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (run : schedulable (specPtr t) σ = true) (was : Bool)
    (idleNotRunnable : σ.curThread = σ.idleThread → was = false)
    (domain : ∀ Q s1 σ1,
      YieldQueueRelA (st := st) {Z with Q := Q} m κ s1 σ1 → MFrA (st := st) Z m s s1 σ σ1 →
      SchedFrameA σ σ1 → DomKeepA σ σ1 → DomWordsA (st := st) s s1 → σ1.domainTime = 0 → NdOKA (st := st) s1 σ1)
    (roots : ∀ Q s1 σ1,
      YieldQueueRelA (st := st) {Z with Q := Q} m κ s1 σ1 → MFrDA (st := st) Z m s s1 σ σ1 →
      SchedFrameA σ σ1 → JAtZAX (L := L) AR {Z with Q := Q} s1 a σ1 m ∧ VsRootOKA σ1 ∧ IdleVtA σ1 ∧
      L.mem s1 (affA (L.idleW s1)) = L.cpu s1) :
    chooseCandidateA (st := st) (ar := ar) s a t was ⦃ r =>
      selectResultA (Z := Z) (m := m) (κ := κ) (s := s) (σ := σ) (a := a) P r
        (fl4SelectCandidate layout.NUM_DOMAIN_SCHEDULES.val (specPtr t) σ.curThread σ.idleThread σ.curDomain was) ⦄ := by
  apply candidateCasesA H.sched a ht was idleNotRunnable
  · intro tail
    unfold enqueueAndChooseA
    have put : (if tail then sched.append st else sched.enqueue st) s t =
        (if tail then sched.append st s t else sched.enqueue st s t) := by cases tail <;> rfl
    rw [put]
    refine WP.spec_bind (schedulerPushA H ht hon run tail) ?_
    rintro s1 ⟨σ1, Q1, push, _, _, _, fixed, H1, F1, D1, W1⟩
    refine WP.spec_bind (reachedResultA (setActionStepA H1 sched.ACTION_CHOOSE_NEW chooseWordA (by intro t eq; cases eq))) ?_
    rintro s2 ⟨e2, H2, F2⟩
    have W2 : DomWordsA (st := st) s s2 := by
      have step := setActionWordsA H1.sched.toSchedSRN sched.ACTION_CHOOSE_NEW
      rw [e2, WP.spec_ok] at step
      exact W1.trans step
    have frame := F1.trans F2 rfl rfl
    let σ2 := {σ1 with schedulerAction := .chooseNewThread}
    have S1 : SchedFrameA σ σ1 :=
      (inferInstance : SPresInst (tcbSchedAction (Z := Unit) (if tail then tcbSchedAppend else tcbSchedEnqueue)
        (specPtr t))).pres σ ((), σ1) (by rw [push]; exact Set.mem_singleton _)
    have S2 : SchedFrameA σ σ2 := PreO.trans S1 (SchedFrameA.of_eq rfl rfl rfl rfl rfl rfl rfl rfl)
    have D2 : DomKeepA σ σ2 := D1.trans ⟨rfl, rfl, rfl⟩
    have spec := schedule_choose_new_refinesA H2 P (domain Q1 s2 σ2 H2 frame S2 D2)
      (fun s3 σ3 H3 F3 S3 => roots Q1 s3 σ3 H3 (frame.transD F3 rfl rfl) (PreO.trans S2 S3))
    refine WP.spec_mono spec ?_
    rintro r ⟨τ, Q, writes, abs, root, rel, frame', nd'⟩
    rw [frame.wr.2.1] at root
    refine ⟨τ, Q, writes, ?_, Or.inl root, rel, frame.transD frame' rfl rfl, fun N0 =>
      nd' (NdOKA.keepF (st := st) (NdOKA.keepF (st := st) N0 D1 H.sched.toSchedSRN F1)
        ⟨rfl, rfl, rfl⟩ H1.sched.toSchedSRN F2)⟩
    unfold candidateThenChooseA
    rw [nd_bind_oneSc push, nd_bind_oneSc (actionSetChooseA σ1)]
    exact abs
  · obtain ⟨J, V, _, _⟩ := roots Z.Q s σ H (MFrDA.refl _ _ _ _) (PreO.refl σ)
    refine WP.spec_mono (switch_to_thread_refinesA H J P V ht hon) ?_
    rintro r ⟨τ, Q, abs, root, rel, frame⟩
    have selected : τ.curThread = specPtr t := by
      rw [← rel.sched.sch.cur]
      exact Function.update_self _ _ _
    refine ⟨τ, Q, _, abs, Or.inl root, ?_, frame.toD,
      fun N0 => NdOKA.keepF (st := st) N0 (domKeep_ofQA _ abs) H.sched.toSchedSRN frame⟩
    rw [selected]
    exact rel
  · exact selectResultEqA (Z := Z) (m := m) (κ := κ) (s := s) (σ := σ) (a := a) P

private theorem pushCurrentA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (was : Bool) (value : was = schedulable σ.curThread σ) :
    (if was then sched.enqueue st s (L.curW s) else ok s) ⦃ s' =>
      ∃ τ Q, (NonDet.when was (tcbSchedAction (Z := Unit) tcbSchedEnqueue σ.curThread)) σ =
        ({((), τ)}, False) ∧ τ.kheap = σ.kheap ∧ τ.releaseQueue = σ.releaseQueue ∧
        τ.schedulerAction = σ.schedulerAction ∧ SFixA σ τ ∧
        YieldQueueRelA (st := st) {Z with Q := Q} m κ s' τ ∧ MFrA (st := st) Z m s s' σ τ ∧
        SchedFrameA σ τ ∧ DomKeepA σ τ ∧ DomWordsA (st := st) s s' ⦄ := by
  cases was
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨σ, Z.Q, rfl, rfl, rfl, rfl, SFixA.refl _, H, MFrA.refl _ _ _ _, PreO.refl σ, DomKeepA.refl σ,
      DomWordsA.refl s⟩
  · have run : schedulable (specPtr (L.curW s)) σ = true := by
      rw [← H.sched.sch.curThread]
      exact value.symm
    simp only [↓reduceIte]
    refine WP.spec_mono (schedulerPushA H H.sched.curT H.sched.curOn run false) ?_
    rintro s' ⟨τ, Q, e, heap, release, act, fix, rel, frame, kept, words⟩
    refine ⟨τ, Q, ?_, heap, release, act, fix, rel, frame,
      (inferInstance : SPresInst (tcbSchedAction (Z := Unit) tcbSchedEnqueue (specPtr (L.curW s)))).pres σ ((), τ)
        (by rw [show tcbSchedAction (Z := Unit) tcbSchedEnqueue (specPtr (L.curW s)) σ = ({((), τ)}, False) from e]
            exact Set.mem_singleton _), kept, words⟩
    simpa only [NonDet.when, ↓reduceIte, Bool.false_eq_true, H.sched.sch.curThread] using e

/-- Select the next thread for each of the three action words. The
domain and root premises are the frozen [J] facts at the reached
input of those operations. -/
theorem select_action_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} {AR : A → HwRootA → Prop}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (P : ArchSwFA st ar) (AI : ActIdleA σ)
    (domain : ∀ Q s1 σ1,
      YieldQueueRelA (st := st) {Z with Q := Q} m κ s1 σ1 → MFrA (st := st) Z m s s1 σ σ1 →
      SchedFrameA σ σ1 → DomKeepA σ σ1 → DomWordsA (st := st) s s1 → σ1.domainTime = 0 → NdOKA (st := st) s1 σ1)
    (roots : ∀ Q s1 σ1,
      YieldQueueRelA (st := st) {Z with Q := Q} m κ s1 σ1 → MFrDA (st := st) Z m s s1 σ σ1 →
      SchedFrameA σ σ1 → JAtZAX (L := L) AR {Z with Q := Q} s1 a σ1 m ∧ VsRootOKA σ1 ∧ IdleVtA σ1 ∧
      L.mem s1 (affA (L.idleW s1)) = L.cpu s1) :
    scheduleSelectActionA (st := st) (ar := ar) s a ⦃ r =>
      selectResultA (Z := Z) (m := m) (κ := κ) (s := s) (σ := σ) (a := a) P r
        (fl4SelectAction layout.NUM_DOMAIN_SCHEDULES.val) ⦄ := by
  let w := L.actionW s
  let limit := layout.NUM_DOMAIN_SCHEDULES.val
  have act : σ.schedulerAction = actOfA w := H.sched.sch.act
  have resume : σ.schedulerAction = .resumeCurThread ↔ w = sched.ACTION_RESUME_CURRENT := by
    unfold sched.ACTION_RESUME_CURRENT
    rw [act]
    unfold actOfA
    split
    · simp [*]
    · split <;> simp [*]
  have get : NonDet.get σ = ({(σ, σ)}, False) := rfl
  unfold scheduleSelectActionA
  by_cases noWork : w = sched.ACTION_RESUME_CURRENT
  · rw [if_pos noWork, WP.spec_ok]
    have same : Function.update Z.curOf m.curCore σ.curThread = Z.curOf := by
      rw [← H.sched.sch.cur, Function.update_eq_self]
    have rel : YieldQueueRelA (st := st)
        {Z with Q := Z.Q, curOf := Function.update Z.curOf m.curCore σ.curThread} m κ s σ := by
      rw [same]
      exact H
    refine ⟨σ, Z.Q, [], ?_, Or.inr ⟨rfl, rfl⟩, rel, MFrDA.refl _ _ _ _, id⟩
    unfold fl4SelectAction
    rw [nd_bind_oneSc get, NonDet.when, if_neg (not_not.2 (resume.2 noWork))]
    rfl
  · rw [if_neg noWork]
    let was := schedulable σ.curThread σ
    have runEq : sched.is_schedulable st s (L.curW s) = ok was := by
      rw [is_schedulable_eqA]
      have eq := schedulable_eqA H.sched.toSchedSRN H.sched.curT
        (H.sched.relOn H.sched.curT H.sched.curOn) H.states
      rw [eq]
      dsimp only [was]
      rw [H.sched.sch.curThread]
    rw [runEq, bind_ok]
    refine WP.spec_bind (pushCurrentA H was rfl) ?_
    rintro s1 ⟨σ1, Q1, enq, heap, released, action, fix, H1, F1, S1, D1, W1⟩
    have abstractStep (branch : SMonad Unit Unit) {τ : State Unit}
        (choose : (match σ.schedulerAction with
          | .resumeCurThread => pure ()
          | .chooseNewThread => fl4ChooseNewThread limit
          | .switchThread candidate => fl4SelectCandidate limit candidate σ.curThread σ.idleThread σ.curDomain was) = branch)
        (post : branch σ1 = ({((), τ)}, False)) :
        fl4SelectAction limit σ = ({((), τ)}, False) := by
      unfold fl4SelectAction
      rw [nd_bind_oneSc get, NonDet.when, if_pos (mt resume.1 noWork), nd_bind_oneSc enq]
      exact (congrFun choose σ1).trans post
    by_cases choose : w = sched.ACTION_CHOOSE_NEW
    · rw [if_pos choose]
      have hchoose : σ.schedulerAction = .chooseNewThread := (act.trans (congrArg actOfA choose)).trans chooseWordA.symm
      refine WP.spec_mono (schedule_choose_new_refinesA H1 P (domain Q1 s1 σ1 H1 F1 S1 D1)
        (fun s2 σ2 H2 F2 S2 => roots Q1 s2 σ2 H2 (F1.transD F2 rfl rfl) (PreO.trans S1 S2))) ?_
      rintro r ⟨τ, Q, writes, abs, root, rel, frame, nd⟩
      rw [F1.wr.2.1] at root
      exact ⟨τ, Q, writes, abstractStep _ (by rw [hchoose]) abs, Or.inl root, rel, F1.transD frame rfl rfl,
        fun N0 => nd (NdOKA.keepF (st := st) N0 D1 H.sched.toSchedSRN F1)⟩
    · rw [if_neg choose]
      have no0 : w ≠ 0#u64 := by simpa only [sched.ACTION_RESUME_CURRENT] using noWork
      have no1 : w ≠ 1#u64 := by simpa only [sched.ACTION_CHOOSE_NEW] using choose
      have hswitch : σ.schedulerAction = .switchThread (specPtr w) := by
        rw [act, actOfA, if_neg no0, if_neg no1]
      obtain ⟨ht, hon⟩ := H1.sched.actOn w (action.trans hswitch)
      have fresh : schedulable (specPtr w) σ1 = true := by
        have stable : schedulable (specPtr w) σ1 = schedulable (specPtr w) σ := by
          unfold schedulable
          apply decide_eq_decide.2
          simp only [tcbsOf, scsOf]
          rw [heap, released]
        exact stable.trans (AI.1 _ hswitch)
      have notIdle : σ1.curThread = σ1.idleThread → was = false := by
        intro idle
        cases h : was
        · rfl
        · obtain ⟨x, hk, _, hstate, _⟩ := AI.2
          have current : σ.curThread = σ.idleThread := by
            rwa [fix.curThread, fix.idleThread] at idle
          have awake : schedulable σ.curThread σ = true := h
          obtain ⟨run, _⟩ := schedulable_partsA awake
          have wrong := run x (current.symm ▸ hk)
          rw [hstate] at wrong
          cases wrong
      refine WP.spec_mono (candidate_refinesA H1 P ht hon fresh was notIdle
        (fun Q s2 σ2 H2 F2 S2 D2 => domain Q s2 σ2 H2 (F1.trans F2 rfl rfl) (PreO.trans S1 S2) (D1.trans D2))
        (fun Q s2 σ2 H2 F2 S2 => roots Q s2 σ2 H2 (F1.transD F2 rfl rfl) (PreO.trans S1 S2))) ?_
      rintro r ⟨τ, Q, writes, abs, root | silent, rel, frame, nd⟩
      · rw [F1.wr.2.1] at root
        refine ⟨τ, Q, writes, abstractStep _ (by rw [hswitch]) ?_, Or.inl root, rel, F1.transD frame rfl rfl,
          fun N0 => nd (NdOKA.keepF (st := st) N0 D1 H.sched.toSchedSRN F1)⟩
        simpa only [fix.curThread, fix.idleThread, fix.curDomain] using abs
      · refine ⟨τ, Q, writes, abstractStep _ (by rw [hswitch]) ?_, Or.inr silent, rel, F1.transD frame rfl rfl,
          fun N0 => nd (NdOKA.keepF (st := st) N0 D1 H.sched.toSchedSRN F1)⟩
        simpa only [fix.curThread, fix.idleThread, fix.curDomain] using abs

/-- [J] The current TCB link and the incoming SC at the state produced
by thread selection. The outgoing SC remains current until its charge. -/
structure ScheduleContextInputsA (Z : XSetsA) (m : McState) (s : S) (σ : State Unit) : Prop where
  selected : ∃ t, σ.kheap σ.curThread = some (.tcb t) ∧
    let c := L.mem s (scA (L.curW s))
    c ∈ Z.C ∧ t.tcbSchedContext = some (scNameA m c)
  refresh : ∀ x n, σ.kheap (scNameA m (L.mem s (scA (L.curW s)))) = some (.schedContext x n) →
    ¬x.scSporadic → scActive x = true ∧
    ∀ t ∈ σ.releaseQueue, ∀ y, σ.kheap t = some (.tcb y) →
      y.tcbSchedContext ≠ some (scNameA m (L.mem s (scA (L.curW s))))

private def resetActionA (σ : State Unit) : State Unit :=
  {σ with schedulerAction := .resumeCurThread}

private theorem resetActionSpecA (σ : State Unit) :
    setSchedulerAction .resumeCurThread σ = ({((), resetActionA σ)}, False) := rfl

/-- The tail consumes the frozen outgoing and incoming SC projections,
the local timer observations, and the two zero pending-IPI words. -/
structure ScheduleTailInputsA (Z : XSetsA) (m : McState) (κ : U64 → U64) (s : S) (a : A)
    (σ : State Unit) (ar : machine.Arch A) (timer : A → Nat → DeadlineViewA) (view : State Unit → Fl4TimerView) : Prop where
  context : ScheduleContextInputsA (st := st) Z m s σ
  charge : ∀ s0 σ0 s1 σ1, YieldQueueRelA (st := st) Z m κ s0 σ0 →
    σ0 = resetActionA σ → MFrA (st := st) Z m s s0 σ σ0 →
    YieldQueueRelA (st := st) Z m κ s1 σ1 → MFrA (st := st) Z m s0 s1 σ0 σ1 →
    scheduleIncomingStepA σ0 (scNameA m (L.mem s0 (scA (L.curW s0)))) σ0 = ({((), σ1)}, False) →
    σ1.reprogramTimer = true → OutgoingChargeA m σ1
  ticks : ScCfgTimeAgreeA ar a
  timer : ∀ C σ0 s0 s1 σ1,
    sched.set_action st s sched.ACTION_RESUME_CURRENT = ok s0 →
    sched.switch_sched_context st ar s0 a = ok (s1, a) →
    fl4SwitchSchedContext (Z := Unit) σ0 = ({((), σ1)}, False) →
    σ0 = resetActionA σ → MFrA (st := st) Z m s s1 σ σ1 →
    YieldQueueRelA (st := st) {Z with curScOf := C} m κ s1 σ1 →
    σ1.reprogramTimer = true →
    ScheduleTimerInputsA (st := st) s1 σ1 view ∧ SniHypA ar timer a (L.cpu s1).val
  silent : ∀ s0 s1, sched.set_action st s sched.ACTION_RESUME_CURRENT = ok s0 →
    sched.switch_sched_context st ar s0 a = ok (s1, a) → SilentScheduleIpiA (st := st) s1

private theorem selectResetKeepsContextA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s s1 : S} {σ : State Unit} (H1 : YieldQueueRelA (st := st) Z m κ s1 (resetActionA σ))
    (context : ScheduleContextInputsA (st := st) Z m s σ) :
    ScheduleContextInputsA (st := st) Z m s1 (resetActionA σ) := by
  obtain ⟨t, ht, hc, link⟩ := context.1
  obtain ⟨t', htb, fromWord⟩ := H1.sched.sch.tcb (L.curW s1) H1.sched.curT
  have hh : (resetActionA σ).kheap (resetActionA σ).curThread = some (.tcb t) := ht
  rw [← H1.sched.sch.curThread, hh] at htb
  cases htb
  let c := L.mem s (scA (L.curW s))
  have link1 : t.tcbSchedContext = some (scNameA m c) := link
  have nz : L.mem s1 (scA (L.curW s1)) ≠ 0#u64 := by
    intro e
    rw [fromWord, optScA, if_pos e] at link1
    cases link1
  have names : scNameA m (L.mem s1 (scA (L.curW s1))) = scNameA m c := by
    rw [fromWord, optScA, if_neg nz] at link1
    exact Option.some.inj link1
  have word : L.mem s1 (scA (L.curW s1)) = c :=
    H1.sched.scp.inj _ (H1.sched.rest.scMem _ H1.sched.curT nz) _ hc names
  refine ⟨⟨t, ht, by rw [word]; exact hc, by rw [word]; exact link⟩, ?_⟩
  rw [word]
  exact context.2

theorem schedule_tail_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} {timer : A → Nat → DeadlineViewA}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (view : State Unit → Fl4TimerView)
    (domains : numDomains = 1) (minAgree : fl4MinBudget = MIN_BUDGET)
    (inputs : ScheduleTailInputsA (st := st) Z m κ s a σ ar timer view) :
    scheduleTailA (st := st) (ar := ar) s a ⦃ r => ∃ τ C,
      ((), τ) ∈ ((setSchedulerAction .resumeCurThread >>= fun _ => fl4ScAndTimer view) σ).1 ∧
      YieldQueueRelA (st := st) {Z with curScOf := C} m κ r.1 τ ∧
      MFrA (st := st) Z m s r.1 σ τ ⦄ := by
  unfold scheduleTailA
  refine WP.spec_bind (reachedResultA (setActionStepA H sched.ACTION_RESUME_CURRENT resumeWordA
    (by intro t eq; cases eq))) ?_
  rintro s0 ⟨acted, H0, F0⟩
  let σ0 := resetActionA σ
  let word := L.mem s0 (scA (L.curW s0))
  have ready := selectResetKeepsContextA H0 inputs.context
  obtain ⟨t, ht, hc, link⟩ := ready.selected
  have account := switch_sched_context_refinesA H0 ht hc rfl link ready.refresh
    (fun s1 σ1 H1 F1 h => inputs.charge s0 σ0 s1 σ1 H0 rfl F0 H1 F1 h) minAgree inputs.ticks
  refine WP.spec_bind (reachedResultA account) ?_
  rintro ⟨s1, a1⟩ ⟨switched, σ1, sw, same, H1, F1⟩
  change a1 = a at same
  subst a1
  simp only [uncurry_apply_pair]
  let C := Function.update Z.curScOf m.curCore (scNameA m word)
  have F01 := F0.trans F1 rfl rfl
  have time := inputs.timer C σ0 s0 s1 σ1 acted switched sw rfl F01 H1
  refine WP.spec_mono (schedule_timer_tail_refinesA H1 view domains
    (fun h => (time h).1) (fun h => (time h).2)
    (inputs.silent s0 s1 acted switched)) ?_
  rintro r ⟨τ, step, H2, F2⟩
  refine ⟨τ, C, ?_, H2, F01.trans F2 rfl rfl⟩
  rw [nd_bind_oneSc (resetActionSpecA σ)]
  unfold fl4ScAndTimer
  apply mem_bindA.2
  refine ⟨((), σ1), sw.symm ▸ Set.mem_singleton _, ?_⟩
  rw [nd_gets_bindSc]
  exact step

/-- [J] The frozen selection projections. Each observation is tied to
the frame from the state following the wake step. -/
structure ScheduleSelectionInputsA (Z : XSetsA) (m : McState) (κ : U64 → U64) (s : S) (a : A)
    (σ : State Unit) (AR : A → HwRootA → Prop) : Prop where
  action : ActIdleA σ
  domain : ∀ Q s1 σ1,
    YieldQueueRelA (st := st) {Z with Q := Q} m κ s1 σ1 → MFrA (st := st) Z m s s1 σ σ1 →
    SchedFrameA σ σ1 → DomKeepA σ σ1 → DomWordsA (st := st) s s1 → σ1.domainTime = 0 → NdOKA (st := st) s1 σ1
  roots : ∀ Q s1 σ1,
    YieldQueueRelA (st := st) {Z with Q := Q} m κ s1 σ1 → MFrDA (st := st) Z m s s1 σ σ1 →
    SchedFrameA σ σ1 → JAtZAX (L := L) AR {Z with Q := Q} s1 a σ1 m ∧ VsRootOKA σ1 ∧ IdleVtA σ1 ∧
    L.mem s1 (affA (L.idleW s1)) = L.cpu s1

/-- The phase inputs for scheduling on one core. [J] The exact timer
fire is followed by the local release walk. [J] Domain, root, and
context facts are used at the reached phase boundaries. [P] Architecture
root writes and timer programming use the existing platform contracts. -/
structure ScheduleInputsA (Z : XSetsA) (m : McState) (κ : U64 → U64) (s : S) (a : A)
    (σ : State Unit) (ar : machine.Arch A) (timer : A → Nat → DeadlineViewA) (view : State Unit → Fl4TimerView)
    (AR : A → HwRootA → Prop) : Prop where
  oneDomain : numDomains = 1
  minAgree : fl4MinBudget = MIN_BUDGET
  fire : fl4_core_a64.timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
    fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ⦄
  selection : ∀ (r : S × A) σ1 σ2 Q R,
    sched.awaken st ar s a = ok r →
    fl4TimerFires σ σ1 → awaken (Z := Unit) σ1 = ({((), σ2)}, False) →
    YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ2 →
    ScheduleSelectionInputsA (st := st) {Z with Q := Q, R := R} m κ r.1 r.2 σ2 AR
  tail : ∀ (start selected : S × A) σ1 σ2 σ3 Q R Q',
    sched.awaken st ar s a = ok start →
    scheduleSelectActionA (st := st) (ar := ar) start.1 start.2 = ok selected →
    fl4TimerFires σ σ1 → awaken (Z := Unit) σ1 = ({((), σ2)}, False) →
    fl4SelectAction layout.NUM_DOMAIN_SCHEDULES.val σ2 = ({((), σ3)}, False) →
    MFrDA (st := st) {Z with Q := Q, R := R} m start.1 selected.1 σ2 σ3 →
    YieldQueueRelA (st := st) {Z with Q := Q', R := R, curOf := Function.update Z.curOf m.curCore σ3.curThread}
      m κ selected.1 σ3 →
    ScheduleTailInputsA (st := st) {Z with Q := Q', R := R, curOf := Function.update Z.curOf m.curCore σ3.curThread}
      m κ selected.1 selected.2 σ3 ar timer view

/-- Full local scheduler against the FL4 scheduler spec. The
selection proof checks ordered roots before timer programming. -/
theorem schedule_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} {timer : A → Nat → DeadlineViewA}
    {AR : A → HwRootA → Prop} (P : ArchSwFA st ar) (view : State Unit → Fl4TimerView)
    (inputs : ScheduleInputsA (st := st) Z m κ s a σ ar timer view AR) :
    sched.schedule st ar s a ⦃ r => ∃ τ Q R Tcur Ccur,
      ((), τ) ∈ (fl4Schedule layout.NUM_DOMAIN_SCHEDULES.val view σ).1 ∧
      YieldQueueRelA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 τ ⦄ := by
  rw [schedule_phasesA]
  refine WP.spec_bind (reachedResultA (awaken_refinesA inputs.fire)) ?_
  rintro ⟨s1, a1⟩ ⟨wake, σ1, σ2, Q, R, fires, waking, wakeRel⟩
  simp only [uncurry_apply_pair]
  have steps := inputs.selection (s1, a1) σ1 σ2 Q R wake fires waking wakeRel
  refine WP.spec_bind (reachedResultA (select_action_refinesA wakeRel P steps.action steps.domain steps.roots)) ?_
  rintro ⟨s2, a2⟩ ⟨selected, σ3, Q', _, selection, _, H2, frame, _⟩
  simp only [uncurry_apply_pair]
  have ready := inputs.tail (s1, a1) (s2, a2) σ1 σ2 σ3 Q R Q' wake selected fires waking selection frame H2
  refine WP.spec_mono (schedule_tail_refinesA H2 view inputs.oneDomain inputs.minAgree ready) ?_
  rintro r ⟨τ, C, tail, H3, _⟩
  refine ⟨τ, Q', R, _, C, ?_, H3⟩
  unfold fl4Schedule
  apply mem_bindA.2
  refine ⟨((), σ1), mem_fl4Awaken.2 fires, ?_⟩
  rw [nd_bind_oneSc waking, nd_bind_oneSc (checkDomainTime_single_specA σ2 inputs.oneDomain)]
  unfold fl4SelectThread
  rw [nd_bind_assocSc, nd_bind_oneSc selection]
  exact tail

/-- [J] Activation and the local VCPU check at the actual scheduler
successor. An active guest notification uses the existing S4 hook. -/
structure ScheduleFinishInputsA (Z : XSetsA) (m : McState) (κ : U64 → U64)
    (s : S) (a : A) (σ : State Unit) (ar : machine.Arch A) : Prop where
  nonnull : ∀ c ∈ Z.C, c ≠ 0#u64
  ticks : Fl4TicksToUsAgreeA ar a
  activation : ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧ ActivateStateOKA x.tcbState ∧
    (L.mem s (regWA (L.curW s) layout.reg.FAULT_IP)).bv = x.tcbArch.tcbContext.userRegs .faultIP
  guest : ∀ s1 σ1 y,
    sched.activate_thread st ar s a = ok (s1, a) →
    fl4ActivateThread (Z := Unit) σ = ({((), σ1)}, False) →
    σ1.kheap σ1.curThread = some (.tcb y) → y.tcbState = .ext .runningVM →
    FinishVcpuReadyA (st := st) Z m κ s1 a σ1 y ar

/-- The complete syscall finish refines schedule, activation, and the
post-activation VCPU check in concrete execution order. -/
theorem finish_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} {timer : A → Nat → DeadlineViewA}
    {AR : A → HwRootA → Prop} (P : ArchSwFA st ar) (view : State Unit → Fl4TimerView)
    (inputs : ScheduleInputsA (st := st) Z m κ s a σ ar timer view AR)
    (finish : ∀ (r : S × A) τ Q R Tcur Ccur,
      sched.schedule st ar s a = ok r →
      ((), τ) ∈ (fl4Schedule layout.NUM_DOMAIN_SCHEDULES.val view σ).1 →
      YieldQueueRelA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 τ →
      ScheduleFinishInputsA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur}
        m κ r.1 r.2 τ ar) :
    syscall.finish st ar s a ⦃ r => ∃ τ Q R Tcur Ccur,
      ((), τ) ∈ (fl4Finish layout.NUM_DOMAIN_SCHEDULES.val view σ).1 ∧
      YieldQueueRelA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 τ ⦄ := by
  unfold syscall.finish
  refine WP.spec_bind (reachedResultA (schedule_refinesA P view inputs)) ?_
  rintro ⟨s1, a1⟩ ⟨scheduled, τ, Q, R, Tcur, Ccur, step, H⟩
  simp only [uncurry_apply_pair]
  obtain ⟨nonnull, ticks, ⟨x, htcb, legal, pc⟩, guest⟩ := finish (s1, a1) τ Q R Tcur Ccur scheduled step H
  refine WP.spec_mono (finish_after_schedule_refinesA H a1 nonnull ticks htcb legal pc guest) ?_
  rintro r ⟨ρ, abs, Hρ⟩
  refine ⟨ρ, Q, R, Tcur, Ccur, ?_, Hρ⟩
  unfold fl4Finish
  exact mem_bindA.2 ⟨((), τ), step, abs.symm ▸ Set.mem_singleton _⟩

end

end Fl4ProofsA64.P3.Sched
