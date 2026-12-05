/-
P3 (aarch64, A64-P3 Stage 3, Lift 3e): **the spec invariants across SetPriority of a queued or current thread**
(dequeue, priority write, enqueue, `reschedule_required`).

* `prioKhA`, **`LoopInvA.prioWrA`**: the three spec invariants across the priority write.
* **`LoopInvA.queueEn`**: `LoopInvA.queueE` for a step that ends with the action not `resumeCurThread`, so the current
  thread may be enqueued (the `ctQ` clause is vacuous).
* **`prioQ_specInvA`**: `LoopInvA` (dequeue by `queueE` with no additions: the thread leaves every queue; priority write;
  enqueue and `reschedule_required` as one `queueEn` step) and `SchedValidA` (`HT.deqD`, `congr`, `HT.enq`,
  `resched_fia`), and the thread's absence from the queues after the dequeue.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbPrioQA
import Fl4ProofsA64.P3.Stage3DelReplyRemoveA
import Fl4ProofsA64.P3.Stage3ScYieldRqA
import Fl4ProofsA64.P3.Stage3RqDomPrioA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

theorem prioKhA {σ : State Unit} {t : ObjRef} {y : Tcb} {pr : Priority} (q : ObjRef) :
    (prioStateA σ t y pr).kheap q = if q = t then some (.tcb { y with tcbPriority := pr }) else σ.kheap q := by
  unfold prioStateA
  rw [updKSc_kheap, Function.update_apply]

section
variable {σ : State Unit} {m : McState} {n : Nat} {t : ObjRef} {y : Tcb} {pr : Priority}

theorem prioFwdA (hy : σ.kheap t = some (.tcb y)) {q : ObjRef} {z : Tcb} (h : σ.kheap q = some (.tcb z)) :
    ∃ w, (prioStateA σ t y pr).kheap q = some (.tcb w) ∧ w = { z with tcbPriority := w.tcbPriority } := by
  by_cases e : q = t
  · rw [e, hy] at h
    obtain rfl : y = z := KernelObject.tcb.inj (Option.some.inj h)
    exact ⟨{ y with tcbPriority := pr }, by rw [prioKhA, if_pos e], rfl⟩
  · exact ⟨z, by rw [prioKhA, if_neg e]; exact h, rfl⟩

theorem prioBwdA (hy : σ.kheap t = some (.tcb y)) {q : ObjRef} {w : Tcb} (h : (prioStateA σ t y pr).kheap q = some (.tcb w)) :
    ∃ z, σ.kheap q = some (.tcb z) ∧ w = { z with tcbPriority := w.tcbPriority } := by
  by_cases e : q = t
  · rw [prioKhA, if_pos e] at h
    cases h
    exact ⟨y, e ▸ hy, rfl⟩
  · rw [prioKhA, if_neg e] at h
    exact ⟨w, h, rfl⟩

theorem prioKeepA (hy : σ.kheap t = some (.tcb y)) {q : ObjRef} {o : KernelObject} (h : σ.kheap q = some o)
    (n1 : ∀ z, o ≠ .tcb z) : (prioStateA σ t y pr).kheap q = some o := by
  rw [prioKhA, if_neg (fun e => by rw [e, hy] at h; exact n1 y (Option.some.inj h).symm)]
  exact h

theorem prioBackA {q : ObjRef} {o : KernelObject} (h : (prioStateA σ t y pr).kheap q = some o)
    (n1 : ∀ z, o ≠ .tcb z) : σ.kheap q = some o := by
  rw [prioKhA] at h
  split at h
  · exact absurd (Option.some.inj h).symm (n1 _)
  · exact h

theorem prioStateRq_congrA {σd : State Unit}
    (e : σd = { σ with readyQueues := σd.readyQueues, schedulerAction := σd.schedulerAction }) :
    prioStateA σd t y pr = { prioStateA σ t y pr with
      readyQueues := σd.readyQueues, schedulerAction := σd.schedulerAction } := by
  conv_lhs => rw [e]
  rfl

theorem LoopInvA.prioWrA (h : LoopInvA σ m n) (hy : σ.kheap t = some (.tcb y)) :
    LoopInvA (prioStateA σ t y pr) m n := by
  have keepO : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .tcb z) → (prioStateA σ t y pr).kheap q = some o :=
    fun q o h' n1 => prioKeepA hy h' n1
  have backO : ∀ q o, (prioStateA σ t y pr).kheap q = some o → (∀ z, o ≠ .tcb z) → σ.kheap q = some o :=
    fun q o h' n1 => prioBackA h' n1
  refine ⟨?_, ?_, ?_⟩
  · refine h.sinv.of_fr
      { tcb := fun q x hq => by
          obtain ⟨w, hw, e⟩ := prioFwdA hy hq
          exact ⟨w, hw, by rw [e], by rw [e], by rw [e]⟩
        tcb' := fun q w hq => by
          obtain ⟨z, hz, e⟩ := prioBwdA hy hq
          exact ⟨z, hz, by rw [e], by rw [e], by rw [e]⟩
        sc := fun q z k => ⟨fun hq => backO q _ hq (fun _ e => by cases e), fun hq => keepO q _ hq (fun _ e => by cases e)⟩
        cur := rfl
        idle := rfl
        csc := rfl
        rq := rfl
        rls := rfl
        act := rfl, time := rfl, cons := rfl } ?_
    exact h.sinv.irqN.updTcbA hy rfl
  · exact
    { f3 := fun c hc => by
        obtain ⟨x, hx, hs⟩ := h.sidle.f3 c hc
        obtain ⟨w, hw, e⟩ := prioFwdA hy hx
        exact ⟨w, hw, by rw [e]; exact hs⟩
      f4 := fun z k hq => h.sidle.f4 z k (backO _ _ hq (fun _ e => by cases e))
      f5 := fun q z k hq => h.sidle.f5 q z k (backO _ _ hq (fun _ e => by cases e))
      f6 := h.sidle.f6.of_eq fun sl => by
        unfold specCapAtA
        by_cases e : sl.1 = t
        · rw [prioKhA, if_pos e, e, hy]
          rfl
        · rw [prioKhA, if_neg e]
      f7 := fun y k hq => h.sidle.f7 y k (backO _ _ hq (fun _ e => by cases e))
      idleSlot := fun c hc => by
        have h0 := h.sidle.idleSlot c hc
        unfold vtCapA at h0 ⊢
        by_cases e : m.idleThreadOf c = t
        · rw [prioKhA, if_pos e]; rw [e, hy] at h0; exact h0
        · rw [prioKhA, if_neg e]; exact h0
      idleBound := fun c hc => by
        have h0 := h.sidle.idleBound c hc
        unfold vcpuOfA at h0 ⊢
        by_cases e : m.idleThreadOf c = t
        · rw [prioKhA, if_pos e]; rw [e, hy] at h0; exact h0
        · rw [prioKhA, if_neg e]; exact h0 }
  · refine ⟨fun u eu => h.sact.f1 u eu, ?_⟩
    obtain ⟨x, hx, hs⟩ := h.sact.f2
    obtain ⟨w, hw, e⟩ := prioFwdA hy hx
    exact ⟨w, hw, by rw [e]; exact hs⟩

theorem LoopInvA.queueEn {P : ObjRef → Prop} {σ σ' : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n)
    (Q : QueueE P σ σ')
    (hP : ∀ y, P y → (∀ c < n, m.idleThreadOf c ≠ y) ∧ ∃ x, σ.kheap y = some (.tcb x) ∧ runnable x.tcbState = true)
    (hna : σ'.schedulerAction ≠ .resumeCurThread)
    (hA : ∀ u, σ'.schedulerAction = .switchThread u →
      σ.schedulerAction = .switchThread u ∨ (u ≠ σ.curThread ∧ u ≠ σ.idleThread)) : LoopInvA σ' m n := by
  have e := Q.1
  have hk : σ'.kheap = σ.kheap := by rw [e]
  have hcur : σ'.curThread = σ.curThread := by rw [e]
  have hidle : σ'.idleThread = σ.idleThread := by rw [e]
  have hcsc : σ'.curSc = σ.curSc := by rw [e]
  have hrls : σ'.releaseQueue = σ.releaseQueue := by rw [e]
  have hnode : σ'.interruptIrqNode = σ.interruptIrqNode := by rw [e]
  have hct : ∀ k p, capTableAt k p σ' ↔ capTableAt k p σ := fun k p => by
    unfold capTableAt; rw [hk]
  have S := h.sinv
  refine
    { sinv :=
        { mc := S.mc
          view := by unfold McView; rw [hidle]; exact S.view
          curTcb := by rw [hk, hcur]; exact S.curTcb
          idleTcb := by rw [hk, hidle]; exact S.idleTcb
          onlyIdle := by rw [hk]; exact S.onlyIdle
          idleSc := by rw [hk, hidle]; exact S.idleSc
          curSc := by rw [hk, hcsc]; exact S.curSc
          ctQ := fun hres => (hna hres).elim
          idleQ := fun d p c hc hm => by
            rcases Q.2 d p _ hm with a | a
            · exact S.idleQ d p c hc a
            · exact (hP _ a).1 c hc rfl
          rq := fun d p t hm => by
            rw [hk]
            rcases Q.2 d p t hm with a | a
            · exact S.rq d p t a
            · exact (hP _ a).2
          rls := fun t ht => by rw [hrls] at ht; rw [hk]; exact S.rls t ht
          rpos := by rw [hk]; exact S.rpos
          irqN := by
            obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := S.irqN
            refine ⟨⟨⟨?_, fun irq hi => ?_⟩, fun irq hi k hk' => ?_⟩, fun irq hi o b c ho hc => ?_,
              fun p o b c ho hc => ?_⟩
            · rw [hnode]; exact hinj
            · rw [hnode]; exact (hct _ _).2 (hcn irq hi)
            · rw [hnode] at hk'; exact hdom irq hi k ((hct _ _).1 hk')
            · rw [hk, hnode] at ho; exact hsl irq hi o b c ho hc
            · rw [hnode]; rw [hk] at ho; exact href p o b c ho hc
          zc := by
            have hcons : σ'.consumedTime = σ.consumedTime := by rw [e]
            unfold ZeroConsA; rw [hk, hcsc, hrls, hcons]; exact S.zc
          rlsRun := by unfold RlsRunA; rw [hrls, hk]; exact S.rlsRun
          curScReady := by
            have hcons : σ'.consumedTime = σ.consumedTime := by rw [e]
            have htime : σ'.curTime = σ.curTime := by rw [e]
            unfold CurRdyA; rw [hk, hcsc, hcons, htime]; exact S.curScReady
          faultSt := by unfold FaultStOkA; rw [hk]; exact S.faultSt }
      sidle := h.sidle.congr hk hidle (by rw [show σ'.curTime = σ.curTime by rw [e]]; exact Nat.le_refl _)
      sact :=
        { f1 := fun u eu => by
            rw [hcur, hidle]
            rcases hA u eu with a | a
            · exact h.sact.f1 u a
            · exact a
          f2 := by rw [hk, hcur]; exact h.sact.f2 } }


theorem prioQ_specInvA {σ σd σp σe σr : State Unit} (L1 : LoopInvA σ m n) (sv : SchedValidA σ) (hrd : RqDomPrio σ)
    (hk : σ.kheap t = some (.tcb y)) (hrun : runnable y.tcbState = true) (hT : TgtA t σ)
    (hnidle : ∀ c < n, m.idleThreadOf c ≠ t)
    (d : tcbSchedAction (Z := Unit) tcbSchedDequeue t σ = ({((), σd)}, False))
    (hp : σp = prioStateA σd t y pr)
    (e : tcbSchedAction (Z := Unit) tcbSchedEnqueue t σp = ({((), σe)}, False))
    (r : rescheduleRequired (Z := Unit) σe = ({((), σr)}, False)) :
    LoopInvA σr m n ∧ SchedValidA σr ∧ NoQ t σd ∧ σd.kheap = σ.kheap := by
  have dm : ((), σd) ∈ (tcbSchedAction (Z := Unit) tcbSchedDequeue t σ).1 := by rw [d]; exact Set.mem_singleton _
  have em : ((), σe) ∈ (tcbSchedAction (Z := Unit) tcbSchedEnqueue t σp).1 := by rw [e]; exact Set.mem_singleton _
  have rm : ((), σr) ∈ (rescheduleRequired (Z := Unit) σe).1 := by rw [r]; exact Set.mem_singleton _
  have Sd := tcbSchedAction_shapeA tcbSchedDequeue (fun _ _ _ h => Or.inr (List.mem_filter.1 h).1) t dm
  have Se := tcbSchedAction_enq_memA t em
  have Rs := rescheduleRequired_memA rm
  have h2 := deqD t (fun _ => True) (fun _ _ _ => trivial) σ ⟨Sched.SchedValidA.toFIA sv, hrd, trivial⟩ _ dm
  have hkd : σd.kheap = σ.kheap := congrArg (fun z => z.kheap) Sd.1.1
  have hkdt : σd.kheap t = some (.tcb y) := by rw [hkd]; exact hk
  have QF : QueueE (fun _ => False) σ σd :=
    ⟨Sd.1.1, fun d' p' y' hy' => (Sd.1.2 d' p' y' hy').imp_right fun e' => absurd (e' ▸ hy') (h2.2.2 d' p')⟩
  have Ld : LoopInvA σd m n := L1.queueE QF (fun _ p => p.elim) (fun u h' => Or.inl (Sd.2.symm.trans h'))
    (fun h' => Sd.2.symm.trans h')
  subst hp
  have Lp := Ld.prioWrA (pr := pr) hkdt
  have hσe : σe = { prioStateA σd t y pr with readyQueues := σe.readyQueues, schedulerAction := σe.schedulerAction } :=
    Se.1.1
  have Q2 : QueueE (fun u => u = t ∨ PendA σe u) (prioStateA σd t y pr) σr :=
    (Se.1.mono fun _ h' => Or.inl h').trans (Rs.1.mono fun _ h' => Or.inr h')
  have hsch : ∀ u, schedulable u σe = schedulable u (prioStateA σd t y pr) := fun u => by rw [hσe]; rfl
  have L3 : LoopInvA σr m n := Lp.queueEn Q2 (fun u hu => by
      rcases hu with rfl | ⟨ha, hs⟩
      · exact ⟨hnidle, { y with tcbPriority := pr }, by rw [prioKhA, if_pos rfl], hrun⟩
      · have := (Lp.pendOk (y := u) ⟨by rw [← Se.2]; exact ha, by rw [← hsch]; exact hs⟩).2
        exact this)
    (by rw [Rs.2]; intro h'; cases h') (fun u hu => by rw [Rs.2] at hu; cases hu)
  -- `SchedValidA`
  have hrel : (prioStateA σd t y pr).releaseQueue = σ.releaseQueue := by
    have := congrArg (fun z => z.releaseQueue) Sd.1.1
    exact this
  have F1 : SchedValidA (prioStateA σd t y pr) := by
    have hA := h2.1.1.toA h2.1.2
    refine hA.congr rfl rfl rfl rfl rfl rfl (fun q o k hq => by rw [prioKhA, if_neg (fun e' => by rw [e', hkdt] at hq; cases hq)]; exact hq)
      (fun u x hx => ?_) (fun u x hx => ?_)
    · obtain ⟨w, hw, e'⟩ := prioFwdA hkdt hx
      exact ⟨w, hw, by rw [e']⟩
    · obtain ⟨z, hz, e'⟩ := prioBwdA hkdt hx
      exact ⟨z, hz, by rw [e'], by rw [e']⟩
  have hTp : ActTcbA (prioStateA σd t y pr) t ∧ t ∉ (prioStateA σd t y pr).releaseQueue := by
    obtain ⟨⟨x0, sc, e0, es, y0, k, ey, ea⟩, hn⟩ := hT
    rw [hk] at e0
    cases e0
    refine ⟨⟨{ y with tcbPriority := pr }, sc, by rw [prioKhA, if_pos rfl], es, y0, k, ?_, ea⟩, by rw [hrel]; exact hn⟩
    rw [prioKhA, if_neg (fun e' => by rw [e', hk] at ey; cases ey)]
    rw [hkd]; exact ey
  have h3 := HT.enq t (fun _ => True) (fun _ _ _ => trivial) _ ⟨Sched.SchedValidA.toFIA F1, trivial, hTp⟩ _ em
  have h4 := resched_fia (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial) σe
    ⟨h3.1, trivial⟩ _ rm
  exact ⟨L3, h4.1.1.toA h4.1.2, h2.2.2, hkd⟩

end

end

end Fl4ProofsA64.P3
