/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e: the `schedule` arms (`ChQX`, enqueue, `chooseNewThread` arm)** (A64 `ConfSchedMain`, first half).
`QDom` (every queued thread is a TCB of its queue's domain) derives `PickDom` (`setMax_memX`), so `ChQX` (`ChInX` over `QDom`) survives a ready-queue
change that adds or removes only a thread of its own domain (`ChQX.rqMap`). Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.ConfSchedChooseX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `Max` of a non-empty set of priorities is in the set. -/
theorem setMax_memX (S : Set Priority) (h : S.Nonempty) : setMax S ∈ S := by
  haveI : Finite Priority := Finite.of_injective (fun v : Priority => (⟨v.toNat, v.isLt⟩ : Fin (2 ^ 8)))
    (fun a b hab => BitVec.eq_of_toNat_eq (by simpa using congrArg Fin.val hab))
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image S BitVec.toNat (Set.toFinite S) h
  have hu : ∃! x, x ∈ S ∧ ∀ y ∈ S, y ≤ x := by
    refine ⟨m, ⟨hm, fun y hy => (BitVec.le_def).2 (hmax y hy)⟩, fun z hz => ?_⟩
    exact BitVec.eq_of_toNat_eq (le_antisymm (hmax z hz.1) ((BitVec.le_def).1 (hz.2 m hm)))
  unfold setMax The
  rw [dif_pos hu]
  exact (Classical.choose_spec hu).1.1

theorem pickDom_of_qdom {σ : State DetExt} (h : QDom σ) (d : Domain) : PickDom σ d := by
  intro hne
  push_neg at hne
  obtain ⟨p0, hp0⟩ := hne
  have hm := setMax_memX {prio | σ.readyQueues d prio ≠ []} ⟨p0, hp0⟩
  have hne' : σ.readyQueues d (setMax {prio | σ.readyQueues d prio ≠ []}) ≠ [] := hm
  have hq : maxNonEmptyQueue (σ.readyQueues d) = σ.readyQueues d (setMax {prio | σ.readyQueues d prio ≠ []}) := rfl
  obtain ⟨hd, tl, e⟩ := List.exists_cons_of_ne_nil hne'
  rw [hq, e]
  exact h d _ hd (by rw [e]; simp)

/-- `ChInX` with the queue-domain invariant in place of the derived `PickDom`. -/
structure ChQX (aag : PASX L) (l : L) (σ : State DetExt) : Prop where
  dom : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain
  qdom : QDom σ
  fpu : XasFpuDom σ
  idle : SilentX aag l σ.idleThread

theorem ChQX.toChInX {aag : PASX L} {l : L} {σ : State DetExt} (h : ChQX aag l σ) : ChInX aag l σ :=
  ⟨h.dom, pickDom_of_qdom h.qdom, h.fpu, h.idle⟩

/-- A change of one ready queue that adds or removes only the thread `t` (a TCB of the queue's domain) keeps `ChQX`. -/
theorem ChQX.rqMap {aag : PASX L} {l : L} {σ : State DetExt} (h : ChQX aag l σ) {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (f : ReadyQueue → ReadyQueue) (hf : ∀ q z, z ∈ f q → z ∈ q ∨ z = t) : ChQX aag l (Fl4Proofs.P4.rqMap σ x.tcbDomain x.tcbPriority f) :=
  { h with
    qdom := fun d p z hz => by
      have hz2 : z ∈ (if d = x.tcbDomain ∧ p = x.tcbPriority then f (σ.readyQueues x.tcbDomain x.tcbPriority) else σ.readyQueues d p) := by
        unfold Fl4Proofs.P4.rqMap at hz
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

/-- A silent thread's enqueue is invisible: each run is `SchedEqX`/`AffectsEquivX` to its own start, and `ChQX` is kept. -/
theorem enq_silentX (aag : PASX L) (l : L) (f : ObjRef → List ObjRef → List ObjRef) (hf : ∀ c q z, z ∈ f c q → z ∈ q ∨ z = c)
    {σ : State DetExt} (hQ : ChQX aag l σ) (hd : aag.DomainsDistinct) {c : ObjRef} {x : Tcb}
    (hk : σ.kheap c = some (.tcb x)) (hs : SilentX aag l c) :
    SchedEqX aag σ (rqMap σ x.tcbDomain x.tcbPriority (f c)) ∧ AffectsEquivX aag l σ (rqMap σ x.tcbDomain x.tcbPriority (f c)) ∧
      ChQX aag l (rqMap σ x.tcbDomain x.tcbPriority (f c)) := by
  obtain ⟨hr, ha⟩ := silent_domain (σ := σ) hQ.dom hd hk hs
  obtain ⟨a, b⟩ := rqMap_silent (aag := aag) (l := l) (σ := σ) hr ha x.tcbPriority (f c)
  exact ⟨a, b, hQ.rqMap hk _ (fun q z hz => hf c q z hz)⟩

/-- The `when b (tcbSchedAction f c)` step in two runs: lock-step for a readable thread (equal decision, equal TCB), each run to its own start
for a silent one. -/
theorem enq_rrX (aag : PASX L) (l : L) (f : ObjRef → List ObjRef → List ObjRef) (hf : ∀ c q z, z ∈ f c q → z ∈ q ∨ z = c)
    {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t) (hQs : ChQX aag l s)
    (hQt : ChQX aag l t) (hd : aag.DomainsDistinct) {c : ObjRef} {xs xt : Tcb} (hks : s.kheap c = some (.tcb xs))
    (hkt : t.kheap c = some (.tcb xt)) {bs bt : Bool} (hcl : (aag.canRead c ∧ bs = bt ∧ xs = xt) ∨ SilentX aag l c)
    {e e' : Unit × State DetExt} (he : e ∈ ((NonDet.when (bs = true) (tcbSchedAction f c) : SMonad DetExt Unit) s).1)
    (he' : e' ∈ ((NonDet.when (bt = true) (tcbSchedAction f c) : SMonad DetExt Unit) t).1) :
    SchedEqX aag e.2 e'.2 ∧ AffectsEquivX aag l e.2 e'.2 ∧ ChQX aag l e.2 ∧ ChQX aag l e'.2 ∧ e.2.idleThread = s.idleThread ∧
      e'.2.idleThread = t.idleThread := by
  rcases when_memS he with ⟨hb, h1⟩ | ⟨hb, e1⟩ <;> rcases when_memS he' with ⟨hb', h2⟩ | ⟨hb', e2⟩
  · rw [tcbSchedAction_eqZ _ hks] at h1
    rw [tcbSchedAction_eqZ _ hkt] at h2
    rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2]
    have q1 := hQs.rqMap hks (f c) (fun q z hz => hf c q z hz)
    have q2 := hQt.rqMap hkt (f c) (fun q z hz => hf c q z hz)
    rcases hcl with ⟨-, -, hx⟩ | hsil
    · subst hx
      exact ⟨(rqMap_equiv hS hA xs.tcbDomain xs.tcbPriority (f c)).1, (rqMap_equiv hS hA xs.tcbDomain xs.tcbPriority (f c)).2, q1, q2, rfl, rfl⟩
    · obtain ⟨a1, b1, -⟩ := enq_silentX aag l f hf hQs hd hks hsil
      obtain ⟨a2, b2, -⟩ := enq_silentX aag l f hf hQt hd hkt hsil
      exact ⟨(a1.symm.trans hS).trans a2, (b1.symm.trans hA).trans b2, q1, q2, rfl, rfl⟩
  · rcases hcl with ⟨-, hbb, -⟩ | hsil
    · exact absurd (hbb ▸ hb) hb'
    · rw [tcbSchedAction_eqZ _ hks] at h1
      rw [Set.mem_singleton_iff.mp h1, e2]
      obtain ⟨a1, b1, c1⟩ := enq_silentX aag l f hf hQs hd hks hsil
      exact ⟨a1.symm.trans hS, b1.symm.trans hA, c1, hQt, rfl, rfl⟩
  · rcases hcl with ⟨-, hbb, -⟩ | hsil
    · exact absurd (hbb ▸ hb') hb
    · rw [tcbSchedAction_eqZ _ hkt] at h2
      rw [Set.mem_singleton_iff.mp h2, e1]
      obtain ⟨a2, b2, c2⟩ := enq_silentX aag l f hf hQt hd hkt hsil
      exact ⟨hS.trans a2, hA.trans b2, hQs, c2, rfl, rfl⟩
  · rw [e1, e2]
    exact ⟨hS, hA, hQs, hQt, rfl, rfl⟩

/-- The `chooseNewThread` arm (equal actions): enqueue the current thread when schedulable, then `scheduleChooseNewThread`. -/
theorem choose_arm_rrX [X86HwP] (aag : PASX L) (l : L) {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    (hQs : ChQX aag l s) (hQt : ChQX aag l t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hidle : s.idleThread = t.idleThread) {c : ObjRef} {xs xt : Tcb} (hks : s.kheap c = some (.tcb xs)) (hkt : t.kheap c = some (.tcb xt))
    {bs bt : Bool} (hcl : (aag.canRead c ∧ bs = bt ∧ xs = xt) ∨ SilentX aag l c) {e e' f g : Unit × State DetExt}
    (he : e ∈ ((NonDet.when (bs = true) (tcbSchedAction tcbSchedEnqueue c) : SMonad DetExt Unit) s).1)
    (he' : e' ∈ ((NonDet.when (bt = true) (tcbSchedAction tcbSchedEnqueue c) : SMonad DetExt Unit) t).1)
    (h2 : f ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) e.2).1) (g2 : g ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) e'.2).1) :
    SchedEqX aag f.2 g.2 ∧ AffectsEquivX aag l f.2 g.2 ∧ CtOutX aag l f.2.curThread g.2.curThread ∧
      f.2.schedulerAction = .resumeCurThread ∧ g.2.schedulerAction = .resumeCurThread := by
  obtain ⟨a, b, q1, q2, i1, i2⟩ := enq_rrX aag l tcbSchedEnqueue (fun _ _ _ hz => enq_sub hz) hS hA hQs hQt hd hks hkt hcl he he'
  obtain ⟨f1, f2, ct, sa1, sa2, -⟩ := scn_rrX aag l a b q1.toChInX q2.toChInX hd hcls (by rw [i1, i2]; exact hidle) h2 g2
  exact ⟨f1, f2, ct, sa1, sa2⟩

end

end Fl4Proofs.P4
