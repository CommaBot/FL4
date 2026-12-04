/-
P3 (aarch64, A64-P3 Stage 3, Lift 3e): **the scheduler relation across a priority write** of a thread in no ready
queue (x86 `P3/IpcSetPrio`'s `SchedRel.prio_wr`): FL4 writes the thread's `PRIO` word, the spec its `tcbPriority`
(`thread_set_priority`).

* Spec side: `ScInvA.tcbUpdA`, `RdA.tcbUpdA`, `RunQA.tcbUpdA`: a TCB update keeping the SC, state and fault keeps
  them (they read no priority).
* `SchedCoreA.agreePA`: `SchedCoreA.agree` with one thread's priority word changed, the thread in no ready queue.
* `SchedSRN.rebuildPrioA`: `SchedSRN.rebuildNodeDomainTimeA` with the TCBs' priorities given (`hpr`) instead of kept.
* **`SchedSRA.prioWrA`**: the composition.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbF0A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Spec
open Fl4SpecA64

variable {σ : State Unit} {t : ObjRef} {x y : Tcb}

/-- The TCBs after a TCB update, forwards. -/
theorem tcbUpd_fwdA (hk : σ.kheap t = some (.tcb x)) (hsc : y.tcbSchedContext = x.tcbSchedContext)
    (hst : y.tcbState = x.tcbState) {u : ObjRef} {z : Tcb} (hu : σ.kheap u = some (.tcb z)) :
    ∃ w, (updKSc σ t (.tcb y)).kheap u = some (.tcb w) ∧ w.tcbSchedContext = z.tcbSchedContext ∧
      w.tcbState = z.tcbState := by
  by_cases e : u = t
  · subst e
    rw [hk] at hu
    cases hu
    exact ⟨y, by simp, hsc, hst⟩
  · exact ⟨z, by rw [updKSc_kheap, Function.update_of_ne e]; exact hu, rfl, rfl⟩

/-- The TCBs after a TCB update, backwards. -/
theorem tcbUpd_bwdA (hk : σ.kheap t = some (.tcb x)) (hsc : y.tcbSchedContext = x.tcbSchedContext)
    (hst : y.tcbState = x.tcbState) (hf : y.tcbFault = x.tcbFault) {u : ObjRef} {w : Tcb}
    (hu : (updKSc σ t (.tcb y)).kheap u = some (.tcb w)) :
    ∃ z, σ.kheap u = some (.tcb z) ∧ w.tcbSchedContext = z.tcbSchedContext ∧ w.tcbState = z.tcbState ∧
      w.tcbFault = z.tcbFault := by
  rw [updKSc_kheap, Function.update_apply] at hu
  split at hu
  · rename_i e
    cases hu
    exact ⟨x, e ▸ hk, hsc, hst, hf⟩
  · exact ⟨w, hu, rfl, rfl, rfl⟩

/-- Every other object is kept by a TCB update, forwards. -/
theorem tcbUpd_othA (hk : σ.kheap t = some (.tcb x)) {q : ObjRef} {o : KernelObject} (hq : σ.kheap q = some o)
    (hn : ∀ z, o ≠ .tcb z) : (updKSc σ t (.tcb y)).kheap q = some o := by
  rw [updKSc_kheap, Function.update_of_ne (fun e => by rw [e, hk] at hq; exact hn x (Option.some.inj hq).symm)]
  exact hq

/-- Every other object is kept by a TCB update, backwards. -/
theorem tcbUpd_othBA {q : ObjRef} {o : KernelObject} (hq : (updKSc σ t (.tcb y)).kheap q = some o)
    (hn : ∀ z, o ≠ .tcb z) : σ.kheap q = some o := by
  rw [updKSc_kheap, Function.update_apply] at hq
  split at hq
  · exact absurd (Option.some.inj hq).symm (hn y)
  · exact hq

/-- **`ScInvA` across a TCB update keeping the SC** (module docstring). -/
theorem ScInvA.tcbUpdA {m : McState} (h : ScInvA m σ) (hk : σ.kheap t = some (.tcb x))
    (hsc : y.tcbSchedContext = x.tcbSchedContext) : ScInvA m (updKSc σ t (.tcb y)) := by
  have scK : ∀ p z k, σ.kheap p = some (.schedContext z k) → (updKSc σ t (.tcb y)).kheap p = σ.kheap p :=
    fun p z k hp => by rw [tcbUpd_othA hk hp (fun _ c => by cases c), hp]
  have hR := h.relKeep (σ' := updKSc σ t (.tcb y)) rfl
    (fun u _ z hz => by
      by_cases e : u = t
      · subst e
        rw [hk] at hz
        cases hz
        exact ⟨y, by simp, hsc⟩
      · exact ⟨z, by rw [updKSc_kheap, Function.update_of_ne e]; exact hz, rfl⟩)
    (fun u _ z p hz hp => by
      obtain ⟨w, n, hw, -⟩ := h.back u z p hz hp
      exact scK p w n hw)
  have back : ∀ u w, (updKSc σ t (.tcb y)).kheap u = some (.tcb w) →
      ∃ z, σ.kheap u = some (.tcb z) ∧ w.tcbSchedContext = z.tcbSchedContext := by
    intro u w hu
    rw [updKSc_kheap, Function.update_apply] at hu
    split at hu
    · rename_i e
      cases hu
      exact ⟨x, e ▸ hk, hsc⟩
    · exact ⟨w, hu, rfl⟩
  refine ⟨fun p w n hw => h.refills p w n (tcbUpd_othBA hw (fun _ c => by cases c)),
    fun p w n hw => h.rr p w n (tcbUpd_othBA hw (fun _ c => by cases c)),
    fun q z hz => h.ntfnIdle q z (tcbUpd_othBA hz (fun _ c => by cases c)),
    fun q z hz => h.ntfnIdleOf q z (tcbUpd_othBA hz (fun _ c => by cases c)),
    hR.1, hR.2, fun u w p hw hp => ?_, fun u w p hw hp => ?_⟩
  · obtain ⟨z, hz, e⟩ := back u w hw
    obtain ⟨v, n, hv, hb⟩ := h.back u z p hz (e.symm.trans hp)
    exact ⟨v, n, tcbUpd_othA hk hv (fun _ c => by cases c), hb⟩
  · obtain ⟨z, hz, e⟩ := back u w hw
    exact h.tcbScNotIdle u z p hz (e.symm.trans hp)

/-- **`RdA` across a TCB update keeping the SC, state and fault**. -/
theorem RdA.tcbUpdA (h : RdA σ) (hk : σ.kheap t = some (.tcb x)) (hsc : y.tcbSchedContext = x.tcbSchedContext)
    (hst : y.tcbState = x.tcbState) (hf : y.tcbFault = x.tcbFault) : RdA (updKSc σ t (.tcb y)) := by
  intro u w hu hcls
  obtain ⟨z, hz, e1, e2, e3⟩ := tcbUpd_bwdA hk hsc hst hf hu
  have R := h u z hz (by rw [← e2, ← e3]; exact hcls)
  intro w' scp v n h1 h2 h3 h4 h5
  rw [hu] at h1
  cases h1
  exact R z scp v n hz (e1.symm.trans h2) (tcbUpd_othBA h3 (fun _ c => by cases c)) h4 h5

/-- **`RunQA` across a TCB update keeping the state**. -/
theorem RunQA.tcbUpdA (h : RunQA σ) (hk : σ.kheap t = some (.tcb x)) (hsc : y.tcbSchedContext = x.tcbSchedContext)
    (hst : y.tcbState = x.tcbState) : RunQA (updKSc σ t (.tcb y)) := by
  have k : ∀ u, (∃ z, σ.kheap u = some (.tcb z) ∧ runnable z.tcbState = true) →
      ∃ w, (updKSc σ t (.tcb y)).kheap u = some (.tcb w) ∧ runnable w.tcbState = true := by
    rintro u ⟨z, hz, hr⟩
    obtain ⟨w, hw, -, e⟩ := tcbUpd_fwdA hk hsc hst hz
    exact ⟨w, hw, by rw [e]; exact hr⟩
  exact ⟨fun d p u hu => k u (h.1 d p u hu), fun u hu => k u (h.2 u hu)⟩

end Spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`SchedCoreA.agree` with one thread's priority word changed**, the thread in no ready queue (module
docstring). -/
theorem SchedCoreA.agreePA {T Cs : Set U64} {s s' : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedCoreA st T Cs s Q R) (hk : L.ksb s' = L.ksb s)
    (hlink : ∀ y ∈ T, L.mem s' (nextA .Sched y) = L.mem s (nextA .Sched y) ∧
      L.mem s' (prevA .Sched y) = L.mem s (prevA .Sched y))
    (hnode : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → (o.val = 64 ∨ o.val = 72 ∨ 136 ≤ o.val) →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (hinq : ∀ y ∈ T, L.mem s' (inqA y) = L.mem s (inqA y))
    (haff : ∀ y ∈ T, L.mem s' (affA y) = L.mem s (affA y)) {t : U64} (ht : t ∈ T)
    (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64)
    (hprio : ∀ y ∈ T, y ≠ t → L.mem s' (prioA y) = L.mem s (prioA y)) (hpt : (L.mem s' (prioA t)).val < 256) :
    SchedCoreA st T Cs s' Q R := by
  have hT := h.tcbs
  have hn : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → (o.val = 64 ∨ o.val = 72 ∨ 136 ≤ o.val) →
      L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o) := by
    intro c hc o h1 h2 h3; rw [nodeAt_of_ksb hk]; exact hnode c hc o h1 h2 h3
  have hrel : ∀ {q xs}, QueueRel (L.mem s) T .Sched q xs → QueueRel (L.mem s') T .Sched q xs := fun hq =>
    ⟨hq.nodup, hq.mem, hq.head, hq.last, hq.seg.congr fun y hy =>
      ⟨(hlink y (hq.mem y hy)).2, (hlink y (hq.mem y hy)).1⟩⟩
  have nq : ∀ c ∈ Cs, ∀ p : U64, p.val < 256 → t ∉ Q c p := fun c hc p hp => h.notQ ht hq0 hc hp
  refine ⟨hT, fun c hc => (h.nodes c hc).ksb hk, fun y hy => (haff y hy) ▸ h.aff y hy,
    fun y hy => ?_, fun c hc => ?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases e : y = t
    · subst e; exact hpt
    · rw [hprio y hy e]; exact h.prio y hy
  · have hv : ViewsEq st s s' c := by
      refine ⟨fun p hp => ?_, ?_, fun g hg => ?_⟩
      · simp only [LawfulStore.rqQ]
        rw [hn c hc _ (by rw [rqOff_val hp]; omega) (by rw [rqOff_val hp]; omega) (by rw [rqOff_val hp]; omega),
          hn c hc _ (by rw [rqTailOff_val hp]; omega) (by rw [rqTailOff_val hp]; omega)
            (by rw [rqTailOff_val hp]; omega)]
      · exact hn c hc _ (by rw [l1Off_val]; omega) (by rw [l1Off_val]) (by rw [l1Off_val]; omega)
      · exact hn c hc _ (by rw [l2Off_val hg]; omega) (by rw [l2Off_val hg]; omega) (by rw [l2Off_val hg]; omega)
    refine ⟨(h.ready c hc).1.agree hv.1 fun p hp y hy => ?_, (h.ready c hc).2.views hv⟩
    exact hlink y (((h.ready c hc).1.rel p hp).mem y hy)
  · have e : L.relQ s' c = L.relQ s c := by
      simp only [LawfulStore.relQ]
      rw [hn c hc _ (by rw [relh_val]; omega) (by rw [relh_val]) (by rw [relh_val]; simp),
        hn c hc _ (by rw [relt_val]; omega) (by rw [relt_val]) (by rw [relt_val]; omega)]
    rw [e]; exact hrel (h.release c hc)
  · intro c hc p hp y hy
    have := h.inQ c hc p hp y hy
    have hyT := h.memT hc hp hy
    have ne : y ≠ t := fun e => nq c hc p hp (e ▸ hy)
    exact ⟨(haff y hyT).trans this.1, (hprio y hyT ne).trans this.2⟩
  · intro c hc y hy
    exact (haff y (h.memTR hc hy)).trans (h.inR c hc y hy)
  · intro y hy
    by_cases e : y = t
    · subst e
      rw [hinq y hy, hq0]
      have hc : L.mem s' (affA y) ∈ Cs := (haff y hy) ▸ h.aff y hy
      exact ⟨fun h0 => absurd rfl h0, fun hm => absurd hm (nq _ hc _ hpt)⟩
    · rw [hinq y hy, haff y hy, hprio y hy e]; exact h.queued y hy
  · intro y hy
    rw [hinq y hy, haff y hy]; exact h.released y hy
  · intro y hy hq
    by_cases e : y = t
    · subst e
      have hc : L.mem s' (affA y) ∈ Cs := (haff y hy) ▸ h.aff y hy
      exact absurd hq (nq _ hc _ hpt)
    · rw [haff y hy, hprio y hy e] at hq
      rw [haff y hy]
      exact h.excl y hy hq

/-- **`rebuildNodeDomainTimeA` with the TCBs' priorities given** (module docstring). -/
theorem SchedSRN.rebuildPrioA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ κ' : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {Q' : U64 → U64 → List U64} {R' : U64 → List U64}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 56 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (hdom : σ'.curDomain = 0 ∧ L.mem s' (wa (L.ksb s) 8#u64) = 0#u64)
    (hdomTime : σ'.domainTime = (L.mem s' (wa (L.ksb s) 16#u64)).bv)
    (htf : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3432#u64) → L.mem s' (wa t K) = L.mem s (wa t K))
    (hscS : ScStateRelA st Z.C m s' σ') (hscP : ScPlacedA Z.th (L.ksb s) Z.C m σ')
    (htcb : ∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbDomain = x.tcbDomain)
    (hpr : ∀ t ∈ Z.T, ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ (L.mem s' (prioA t)).val = y.tcbPriority.toNat)
    (htcbSc : ∀ t ∈ Z.T, ∃ x, σ'.kheap (specPtr t) = some (.tcb x) ∧
      x.tcbSchedContext = optScA m (L.mem s' (scA t)))
    (hscMem : ∀ t ∈ Z.T, L.mem s' (scA t) ≠ 0#u64 → L.mem s' (scA t) ∈ Z.C)
    (fCur : σ'.curThread = σ.curThread) (fCsc : σ'.curSc = σ.curSc) (fIdle : σ'.idleThread = σ.idleThread)
    (htime : σ'.curTime = (L.mem s' (L.nodeAt s (L.cpu s) layout.node.CUR_TIME)).bv)
    (hcons : σ'.consumedTime = (L.mem s' (L.nodeAt s (L.cpu s) layout.node.CONSUMED)).bv)
    (hrepr : σ'.reprogramTimer = decide (L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64))
    (hact : σ'.schedulerAction = actOfA (L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)))
    (hactOn : ∀ u, σ'.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s)
    (hinv : ScInvA m σ')
    (hcore : SchedCoreA st Z.T Z.Cs s' Q' R')
    (hrq : ∀ p : U64, p.val < 256 → σ'.readyQueues 0 (BitVec.ofNat 8 p.val) = (Q' (L.cpu s) p).map specPtr)
    (hrqd : ∀ d p, d ≠ 0 → σ'.readyQueues d p = [])
    (hrel : σ'.releaseQueue = (R' (L.cpu s)).map specPtr) (hrun : RunQA σ')
    (hscCore : ∀ c ∈ Z.C, L.mem s' (scCoreA c) = κ' c) :
    SchedSRN st { Z with Q := Q', R := R' } m κ' s' σ' := by
  have nK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 56 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o) := fun c hc o h1 h2 => by
    rw [nodeAt_of_ksb hks]; exact hnode c hc o h1 h2
  have hct : L.curW s' = L.curW s := by
    show L.mem _ (L.nodeAt _ (L.cpu _) _) = _
    rw [hcpu]; exact nK _ H.sch.cpuCs layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD])
  refine
    { sch := ?_, rest := ?_, scr := hscS, scp := ?_, thT := H.thT, place := by rw [hks]; exact H.place,
      csN := H.csN, ksFit := by rw [hks]; exact H.ksFit, curT := by rw [hct]; exact H.curT, core := hcore,
      curOn := ?_, run := hrun, actOn := fun u hu => ?_, cscC := ?_, inv := hinv,
      scCore := hscCore,
      cscAll := fun c hc => by
        rw [nK c hc layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]
        exact H.cscAll c hc }
  · exact
      { core := by rw [hcpu]; exact H.sch.core
        cpuCs := by rw [hcpu]; exact H.sch.cpuCs
        curOfW := fun c hc => by
          rw [nK c hc layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])]
          exact H.sch.curOfW c hc
        curScOfW := fun c hc => by
          rw [nK c hc layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]
          exact H.sch.curScOfW c hc
        cur := by rw [fCur]; exact H.sch.cur
        csc := by rw [fCsc]; exact H.sch.csc
        idle := by
          show σ'.idleThread = specPtr (L.mem _ (L.nodeAt _ (L.cpu _) layout.node.IDLE_THREAD))
          rw [hcpu, fIdle, nK _ H.sch.cpuCs layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD])
            (by simp [layout.node.IDLE_THREAD])]
          exact H.sch.idle
        idleOf := fun c hc => by
          rw [nK c hc layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])]
          exact H.sch.idleOf c hc
        idleScOf := fun c hc => by
          rw [nK c hc layout.node.IDLE_SC (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC])]
          exact H.sch.idleScOf c hc
        act := by
          show σ'.schedulerAction = actOfA (L.mem _ (L.nodeAt _ (L.cpu _) layout.node.SCHED_ACTION))
          rw [hcpu, nodeAt_of_ksb hks]; exact hact
        time := by
          show σ'.curTime = (L.mem _ (L.nodeAt _ (L.cpu _) layout.node.CUR_TIME)).bv
          rw [hcpu, nodeAt_of_ksb hks]
          exact htime
        aff := fun t ht => by
          rw [show affA t = wa t 3520#u64 from rfl, htf t ht 3520#u64 (by simp)]; exact H.sch.aff t ht
        affT := H.sch.affT
        tcb := htcbSc
        sc := ScStateRelA.schedSc hscS
        scOff := H.sch.scOff }
  · exact
      { rq := fun p hp => by rw [hcpu]; exact hrq p hp
        rqDom := hrqd
        rel := by rw [hcpu]; exact hrel
        consumed := by rw [hcpu, nodeAt_of_ksb hks]; exact hcons
        repr := by rw [hcpu, nodeAt_of_ksb hks]; exact hrepr
        curDom := by rw [hks]; exact hdom
        domTime := by rw [hks]; exact hdomTime
        prio := fun t ht => by
          obtain ⟨x, h1, h2, h3, -⟩ := H.rest.prio t ht
          obtain ⟨y, hy, e2⟩ := htcb t ht x h1
          obtain ⟨y', hy', hp'⟩ := hpr t ht
          rw [hy] at hy'
          cases hy'
          refine ⟨y, hy, by rw [e2]; exact h2, ?_, hp'⟩
          rw [show domA t = wa t 3432#u64 from rfl, htf t ht 3432#u64 (by simp)]; exact h3
        scMem := hscMem
        refillMax := ScStateRelA.refillMax hscS }
  · rw [hks]; exact hscP
  · rw [hct, hcpu, show affA (L.curW s) = wa (L.curW s) 3520#u64 from rfl, htf _ H.curT 3520#u64 (by simp)]
    exact H.curOn
  · obtain ⟨hu1, hu2⟩ := hactOn u hu
    exact ⟨hu1, by rw [hcpu, show affA u = wa u 3520#u64 from rfl, htf _ hu1 3520#u64 (by simp)]; exact hu2⟩
  · show L.mem _ (L.nodeAt _ (L.cpu _) _) ∈ Z.C
    rw [hcpu, nK _ H.sch.cpuCs layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]
    exact H.cscC

set_option maxHeartbeats 2000000 in
/-- **`SchedSRA` across a priority write** of a thread in no ready queue (module docstring). -/
theorem SchedSRA.prioWrA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64)
    {v : U64} (hv : v.val < 256) :
    SchedSRA st Z m κ (L.wr s (prioA t) v)
      (updKSc σ (specPtr t) (.tcb { x with tcbPriority := BitVec.ofNat 8 v.val })) := by
  set s' := L.wr s (prioA t) v with hs'
  set y : Fl4SpecA64.Tcb := { x with tcbPriority := BitVec.ofNat 8 v.val } with hy
  set σ' := updKSc σ (specPtr t) (.tcb y) with hσ'
  have hta : TcbAddr t := H.core.tcbs t ht
  have aP : Aligned (prioA t) := field_aligned hta (K := 3448#u64) (by simp) (by simp)
  have vP : (prioA t).val = t.val + 3448 := by
    show (wa t 3448#u64).val = _
    rw [Notif.tfield_val hta (by decide : (3448#u64 : U64).val < 4096)]; rfl
  have off : ∀ b, Aligned b → b.val ≠ t.val + 3448 → L.mem s' b = L.mem s b := fun b hb h =>
    mem_wr_ne' aP hb (fun e => h (by rw [← e]; exact vP))
  have w1 : WritesIn st s s' (fun b => b = prioA t) := writesIn_wr aP
  have hks : L.ksb s' = L.ksb s := w1.1
  have hcpu : L.cpu s' = L.cpu s := w1.2.1
  have hsz : ObjKindA.size .tcb = 4096 := rfl
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (u ≠ t ∨ K.val ≠ 3448) →
      L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K h1 h2 h3 => by
    have hua := H.core.tcbs u hu
    refine off _ (field_aligned hua h1 h2) ?_
    rw [Notif.tfield_val hua h1]
    by_cases e : u = t
    · subst e
      rcases h3 with h3 | h3
      · exact absurd rfl h3
      · omega
    · have := H.place.apart u t .tcb .tcb ((H.thT u).2 hu) ((H.thT t).2 ht) e
      rw [hsz] at this
      omega
  have hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) := fun c hc o ho h8 => by
    refine off _ (nodeAt_aligned (H.core.nodes c hc) ho h8) ?_
    have hv := H.node_in hc ho
    have h2 := H.tcb_ks ht
    omega
  have hglob : ∀ K : U64, K.val < ksSizeA → K.val % 8 = 0 →
      L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K) := fun K h1 h2 => by
    have hf := H.ksFit
    have hkb := H.ksb_al
    have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; omega
    refine off _ (by unfold Aligned; rw [hv]; omega) ?_
    have h3 := H.tcb_ks ht
    omega
  have hsc : ∀ a, Aligned a → ScFootA Z.C m σ a → L.mem s' a = L.mem s a := fun a ha hf => off a ha (by
    have hn := H.scp.th_out hf ((H.thT t).2 ht)
    rw [hsz] at hn
    omega)
  have hkc : ∀ c ∈ Z.C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c) := fun c hc => by
    obtain ⟨z, n, hkz, -⟩ := H.scr.sc c hc
    rw [hσ', tcbUpd_othA hk hkz (fun _ c => by cases c), hkz]
  have scW : ∀ u ∈ Z.T, L.mem s' (scA u) = L.mem s (scA u) := fun u hu =>
    tw u hu 3464#u64 (by simp) (by simp) (Or.inr (by simp))
  have fwd := fun {u : Fl4SpecA64.ObjRef} {z : Fl4SpecA64.Tcb} (hu : σ.kheap u = some (.tcb z)) =>
    tcbUpd_fwdA (y := y) hk rfl rfl hu
  have nT : ∀ u ∈ Z.T, u ≠ t → σ'.kheap (specPtr u) = σ.kheap (specPtr u) := fun u _ e => by
    rw [hσ', updKSc_kheap, Function.update_of_ne (fun h => e (specPtr_inj h))]
  have hpt : L.mem s' (prioA t) = v := L.mem_wr_same aP
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agreePA hks (fun u hu => ⟨tw u hu 3480#u64 (by simp) (by simp) (Or.inr (by simp)),
        tw u hu 3488#u64 (by simp) (by simp) (Or.inr (by simp))⟩)
      (fun c hc o h1 h2 _ => hnode c hc o h1 h2) (fun u hu => tw u hu 3592#u64 (by simp) (by simp) (Or.inr (by simp)))
      (fun u hu => tw u hu 3520#u64 (by simp) (by simp) (Or.inr (by simp))) ht hq0
      (fun u hu e => tw u hu 3448#u64 (by simp) (by simp) (Or.inl e)) (by rw [hpt]; exact hv)
  have N : SchedSRN st { Z with Q := Z.Q, R := Z.R } m κ s' σ' :=
    H.toSchedSRN.rebuildPrioA hks hcpu (fun c hc o h1 h2 => hnode c hc o (by omega) h2)
      (by rw [hglob 8#u64 (by simp [ksSizeA]) (by simp)]; exact H.rest.curDom)
      (by rw [hglob 16#u64 (by simp [ksSizeA]) (by simp)]; exact H.rest.domTime)
      (fun u hu K hK => tw u hu K (by rcases hK with rfl | rfl <;> simp) (by rcases hK with rfl | rfl <;> simp)
        (Or.inr (by rcases hK with rfl | rfl <;> simp)))
      (H.scr.frame hsc hkc) (ScPlacedA.of_kheap H.scp hkc)
      (fun u hu z hz => by
        by_cases e : u = t
        · subst e
          rw [hk] at hz
          cases hz
          exact ⟨y, by simp [hσ'], rfl⟩
        · exact ⟨z, by rw [nT u hu e]; exact hz, rfl⟩)
      (fun u hu => by
        by_cases e : u = t
        · subst e
          refine ⟨y, by simp [hσ'], ?_⟩
          rw [hpt]
          simp only [hy, BitVec.toNat_ofNat]
          omega
        · obtain ⟨z, hz, -, -, hp⟩ := H.rest.prio u hu
          refine ⟨z, by rw [nT u hu e]; exact hz, ?_⟩
          show (L.mem s' (wa u 3448#u64)).val = _
          rw [tw u hu 3448#u64 (by simp) (by simp) (Or.inl e)]
          exact hp)
      (fun u hu => by
        obtain ⟨z, hz, e⟩ := H.sch.tcb u hu
        obtain ⟨w, hw, e1, -⟩ := fwd hz
        exact ⟨w, hw, by rw [e1, scW u hu]; exact e⟩)
      (fun u hu h0 => by rw [scW u hu] at h0 ⊢; exact H.rest.scMem u hu h0)
      rfl rfl rfl
      (by rw [hnode _ H.sch.cpuCs layout.node.CUR_TIME (by simp [layout.node.CUR_TIME])
            (by simp [layout.node.CUR_TIME])]; exact H.sch.time)
      (by rw [hnode _ H.sch.cpuCs layout.node.CONSUMED (by simp [layout.node.CONSUMED])
            (by simp [layout.node.CONSUMED])]; exact H.rest.consumed)
      (by rw [hnode _ H.sch.cpuCs layout.node.REPROGRAM (by simp [layout.node.REPROGRAM])
            (by simp [layout.node.REPROGRAM])]; exact H.rest.repr)
      (by rw [hnode _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
            (by simp [layout.node.SCHED_ACTION])]; exact H.sch.act)
      H.actOn (ScInvA.tcbUpdA H.inv hk rfl) hcore H.rest.rq H.rest.rqDom H.rest.rel
      (RunQA.tcbUpdA H.run hk rfl rfl)
      (fun c hc => (hsc _ (H.scCoreFoot hc).1 (H.scCoreFoot hc).2).trans (H.scCore c hc))
  exact ⟨N, RdA.tcbUpdA H.rd hk rfl rfl rfl⟩

end

end

end Fl4ProofsA64.P3.Sched
