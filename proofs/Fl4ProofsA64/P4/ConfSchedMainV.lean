/-
P4 (DESIGN.md §9), confidentiality **C10-V5, lower half M: the `chooseNewThread` arm with VCPUs**.
`ChQV` is `ChInV` with the queue-domain invariant `QDom` in place of `PickDom`; the enqueue and `choose_arm` lemmas of `ConfSchedMain`
carry `ChQV` and the two-state `VRel` through the ready-queue changes. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedMain
import Fl4ProofsA64.P4.ConfSchedVcpu2b

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- `ChInV` with the queue-domain invariant in place of the derived `PickDom`. -/
structure ChQV (aag : PASA L) (l : L) (σ : State DetExt) : Prop where
  dom : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain
  qdom : QDom σ
  v : SchedV aag l σ
  fpu : FpuDom σ
  idle : Silent aag l σ.idleThread

theorem ChQV.toChInV {aag : PASA L} {l : L} {σ : State DetExt} (h : ChQV aag l σ) : ChInV aag l σ :=
  ⟨h.dom, pickDom_of_qdom h.qdom, h.v, h.fpu, h.idle⟩

/-- A change of one ready queue that adds or removes only the thread `t` (a TCB of the queue's domain) keeps `ChQV`. -/
theorem ChQV.rqMap {aag : PASA L} {l : L} {σ : State DetExt} (h : ChQV aag l σ) {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (f : ReadyQueue → ReadyQueue) (hf : ∀ q z, z ∈ f q → z ∈ q ∨ z = t) : ChQV aag l (Fl4ProofsA64.P4.rqMap σ x.tcbDomain x.tcbPriority f) :=
  { h with
    v := h.v.frame rfl rfl rfl rfl
    qdom := fun d p z hz => by
      have hz2 : z ∈ (if d = x.tcbDomain ∧ p = x.tcbPriority then f (σ.readyQueues x.tcbDomain x.tcbPriority) else σ.readyQueues d p) := by
        unfold Fl4ProofsA64.P4.rqMap at hz
        rw [rqUpd_eq] at hz
        exact hz
      by_cases hc : d = x.tcbDomain ∧ p = x.tcbPriority
      · rw [if_pos hc] at hz2
        rcases hf _ _ hz2 with hzq | rfl
        · obtain ⟨y, hy, hdy⟩ := h.qdom x.tcbDomain x.tcbPriority z hzq
          exact ⟨y, hy, by rw [hdy, hc.1]⟩
        · exact ⟨x, hk, hc.1.symm⟩
      · rw [if_neg hc] at hz2
        exact h.qdom d p z hz2 }

/-- A silent thread's enqueue is invisible: each run is `SchedEq`/`AffectsEquiv` to its own start, and `ChQV` is kept. -/
theorem enq_silentV (aag : PASA L) (l : L) (f : ObjRef → List ObjRef → List ObjRef) (hf : ∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) {σ : State DetExt} (hQ : ChQV aag l σ) (hd : aag.DomainsDistinct) {c : ObjRef} {x : Tcb}
    (hk : σ.kheap c = some (.tcb x)) (hs : Silent aag l c) :
    SchedEq aag σ (rqMap σ x.tcbDomain x.tcbPriority (f c)) ∧ AffectsEquiv aag l σ (rqMap σ x.tcbDomain x.tcbPriority (f c)) ∧
      ChQV aag l (rqMap σ x.tcbDomain x.tcbPriority (f c)) := by
  obtain ⟨hr, ha⟩ := silent_domain (σ := σ) hQ.dom hd hk hs
  obtain ⟨a, b⟩ := rqMap_silent (aag := aag) (l := l) (σ := σ) hr ha x.tcbPriority (f c)
  exact ⟨a, b, hQ.rqMap hk _ (fun q z hz => hf c q z hz)⟩

/-- The `when b (tcbSchedAction f c)` step (`f` enqueue/append) in two runs: lock-step for a readable thread (equal decision `bs = bt`, equal TCB), each run to its own start for a silent one. -/
theorem enq_rrV (aag : PASA L) (l : L) (f : ObjRef → List ObjRef → List ObjRef) (hf : ∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hQs : ChQV aag l s)
    (hQt : ChQV aag l t) (hV : VRel aag s t) (hd : aag.DomainsDistinct) {c : ObjRef} {xs xt : Tcb} (hks : s.kheap c = some (.tcb xs)) (hkt : t.kheap c = some (.tcb xt))
    {bs bt : Bool} (hcl : (aag.canRead c ∧ bs = bt ∧ xs = xt) ∨ Silent aag l c)
    {e e' : Unit × State DetExt} (he : e ∈ ((NonDet.when (bs = true) (tcbSchedAction f c) : SMonad DetExt Unit) s).1)
    (he' : e' ∈ ((NonDet.when (bt = true) (tcbSchedAction f c) : SMonad DetExt Unit) t).1) :
    SchedEq aag e.2 e'.2 ∧ AffectsEquiv aag l e.2 e'.2 ∧ ChQV aag l e.2 ∧ ChQV aag l e'.2 ∧ e.2.idleThread = s.idleThread ∧ e'.2.idleThread = t.idleThread ∧ VRel aag e.2 e'.2 := by
  rcases when_memS he with ⟨hb, h1⟩ | ⟨hb, e1⟩ <;> rcases when_memS he' with ⟨hb', h2⟩ | ⟨hb', e2⟩
  · rw [tcbSchedAction_eq _ hks] at h1
    rw [tcbSchedAction_eq _ hkt] at h2
    rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2]
    have q1 := hQs.rqMap hks (f c) (fun q z hz => hf c q z hz)
    have q2 := hQt.rqMap hkt (f c) (fun q z hz => hf c q z hz)
    rcases hcl with ⟨-, -, hx⟩ | hsil
    · subst hx
      exact ⟨fun c0 a0 => (rqMap_equiv (hS c0 a0) (hA.setCA c0 a0) xs.tcbDomain xs.tcbPriority (f c)).1,
        hA.rqMapA _ _ _, q1, q2, rfl, rfl, hV.frame rfl rfl rfl rfl⟩
    · obtain ⟨a1, b1, -⟩ := enq_silentV aag l f hf hQs hd hks hsil
      obtain ⟨a2, b2, -⟩ := enq_silentV aag l f hf hQt hd hkt hsil
      exact ⟨(a1.symm.trans hS).trans a2, (b1.symm.trans hA).trans b2, q1, q2, rfl, rfl, hV.frame rfl rfl rfl rfl⟩
  · rcases hcl with ⟨-, hbb, -⟩ | hsil
    · exact absurd (hbb ▸ hb) hb'
    · rw [tcbSchedAction_eq _ hks] at h1
      rw [Set.mem_singleton_iff.mp h1, e2]
      obtain ⟨a1, b1, c1⟩ := enq_silentV aag l f hf hQs hd hks hsil
      exact ⟨a1.symm.trans hS, b1.symm.trans hA, c1, hQt, rfl, rfl, hV.frame rfl rfl rfl rfl⟩
  · rcases hcl with ⟨-, hbb, -⟩ | hsil
    · exact absurd (hbb ▸ hb') hb
    · rw [tcbSchedAction_eq _ hkt] at h2
      rw [Set.mem_singleton_iff.mp h2, e1]
      obtain ⟨a2, b2, c2⟩ := enq_silentV aag l f hf hQt hd hkt hsil
      exact ⟨hS.trans a2, hA.trans b2, hQs, c2, rfl, rfl, hV.frame rfl rfl rfl rfl⟩
  · rw [e1, e2]
    exact ⟨hS, hA, hQs, hQt, rfl, rfl, hV⟩

/-- The `chooseNewThread` arm (equal actions): enqueue the current thread when schedulable, then `scheduleChooseNewThread`. -/
theorem choose_arm_rrV (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hQs : ChQV aag l s)
    (hQt : ChQV aag l t) (hV : VRel aag s t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) (hidle : s.idleThread = t.idleThread)
    {c : ObjRef} {xs xt : Tcb} (hks : s.kheap c = some (.tcb xs)) (hkt : t.kheap c = some (.tcb xt)) {bs bt : Bool}
    (hcl : (aag.canRead c ∧ bs = bt ∧ xs = xt) ∨ Silent aag l c) {e e' f g : Unit × State DetExt}
    (he : e ∈ ((NonDet.when (bs = true) (tcbSchedAction tcbSchedEnqueue c) : SMonad DetExt Unit) s).1)
    (he' : e' ∈ ((NonDet.when (bt = true) (tcbSchedAction tcbSchedEnqueue c) : SMonad DetExt Unit) t).1)
    (h2 : f ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) e.2).1) (g2 : g ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) e'.2).1) :
    SchedEq aag f.2 g.2 ∧ AffectsEquiv aag l f.2 g.2 ∧ CtOut aag l f.2.curThread g.2.curThread ∧ f.2.schedulerAction = .resumeCurThread ∧
      g.2.schedulerAction = .resumeCurThread := by
  obtain ⟨a, b, q1, q2, i1, i2, v12⟩ := enq_rrV aag l tcbSchedEnqueue (fun _ _ _ hz => enq_sub hz) hS hA hQs hQt hV hd hks hkt hcl he he'
  obtain ⟨f1, f2, ct, sa1, sa2, -⟩ := scnV_rr aag l a b q1.toChInV q2.toChInV v12 hd hcls (by rw [i1, i2]; exact hidle) h2 g2
  exact ⟨f1, f2, ct, sa1, sa2⟩

end

end Fl4ProofsA64.P4
