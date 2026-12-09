/-
P4 (DESIGN.md §9), AArch64 confidentiality **W11-S5, stage S2a: FL4's thread selection in two runs** (`fl4SelectThread`).
The arch-free twin of `ConfSchedTop` / `ConfSchedSw*` for `Ext/SchedTail`: FL4's `fl4SwitchToThread` and `fl4NextDomain` do no
`archSwitchToThread` / `archPrepareNextDomain` (no VCPU, FPU or root change), so the proofs need only the queue invariant `Cq`
(`dom`, `qdom`, `idle`) of `ChQV`, none of its VCPU or FPU clauses. No premise beyond those of `scheduleV_rr2` ([S] `Cq` and the
dispatch facts of `ArmPreFQ`). No [J]/[P]/[W]. New module.
-/
import Fl4ProofsA64.P4.ConfFl4SchedA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The queue invariant of `ChQV` without its VCPU and FPU clauses. -/
structure Cq (aag : PASA L) (l : L) (σ : State DetExt) : Prop where
  dom : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain
  qdom : QDom σ
  idle : Silent aag l σ.idleThread

theorem ChQV.cq {aag : PASA L} {l : L} {σ : State DetExt} (h : ChQV aag l σ) : Cq aag l σ := ⟨h.dom, h.qdom, h.idle⟩

theorem Cq.of_eq {aag : PASA L} {l : L} {σ σ' : State DetExt} (h : Cq aag l σ) (hk : σ'.kheap = σ.kheap)
    (hq : σ'.readyQueues = σ.readyQueues) (hi : σ'.idleThread = σ.idleThread) : Cq aag l σ' :=
  { dom := fun p x e => by rw [hk] at e; exact h.dom p x e
    qdom := fun d p t ht => by
      rw [hq] at ht
      obtain ⟨x, hx, hd⟩ := h.qdom d p t ht
      exact ⟨x, by rw [hk]; exact hx, hd⟩
    idle := by rw [hi]; exact h.idle }

/-- A change of one ready queue that adds or removes only `t` keeps `Cq`. -/
theorem Cq.rqMap {aag : PASA L} {l : L} {σ : State DetExt} (h : Cq aag l σ) {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (f : ReadyQueue → ReadyQueue) (hf : ∀ q z, z ∈ f q → z ∈ q ∨ z = t) :
    Cq aag l (Fl4ProofsA64.P4.rqMap σ x.tcbDomain x.tcbPriority f) :=
  { h with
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

theorem deq_sub {t z : ObjRef} {q : List ObjRef} (h : z ∈ tcbSchedDequeue t q) : z ∈ q ∨ z = t :=
  Or.inl (List.mem_filter.mp h).1

/-! ### One run: `fl4SwitchToThread`, `fl4ChooseThread` -/

theorem cf_sw_eval {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {r : Unit × State DetExt}
    (h : r ∈ ((fl4SwitchToThread t : SMonad DetExt Unit) σ).1) :
    r = ((), { rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t) with curThread := t }) := by
  unfold fl4SwitchToThread at h
  obtain ⟨e, he, h1⟩ := bind_mem h
  rw [tcbSchedAction_eq _ hk] at he
  have : e = ((), rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) := Set.mem_singleton_iff.mp he
  subst this
  exact h1

theorem cf_choose_cases {σ : State DetExt} {r : Unit × State DetExt} (hr : r ∈ ((fl4ChooseThread : SMonad DetExt Unit) σ).1) :
    ((∀ prio, σ.readyQueues σ.curDomain prio = []) ∧ r = ((), { σ with curThread := σ.idleThread })) ∨
    (¬ (∀ prio, σ.readyQueues σ.curDomain prio = []) ∧
      r ∈ ((fl4SwitchToThread (the (maxNonEmptyQueue (σ.readyQueues σ.curDomain)).head?) : SMonad DetExt Unit) σ).1) := by
  unfold fl4ChooseThread at hr
  obtain ⟨y, hy, h1⟩ := bind_mem hr
  have e : y = (σ, σ) := hy
  subst e
  dsimp only at h1
  by_cases c : ∀ prio, σ.readyQueues σ.curDomain prio = []
  · rw [if_pos c] at h1
    exact Or.inl ⟨c, h1⟩
  · rw [if_neg c] at h1
    exact Or.inr ⟨c, h1⟩

/-- `fl4ChooseThread` in a silent domain, one run. -/
theorem cf_choose_unary (aag : PASA L) (l : L) {σ : State DetExt} (hQ : Cq aag l σ) (hd : DomSil aag l σ.curDomain) {r : Unit × State DetExt}
    (hr : r ∈ ((fl4ChooseThread : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ r.2 ∧ AffectsEquiv aag l σ r.2 ∧ Silent aag l r.2.curThread := by
  rcases cf_choose_cases hr with ⟨-, h⟩ | ⟨hne, h⟩
  · rw [h]
    exact ⟨(SchedEq.refl aag σ).ctR _, (AffectsEquiv.refl aag l σ).ctR _, hQ.idle⟩
  · obtain ⟨x, hk, hdx⟩ := pickDom_of_qdom hQ.qdom _ hne
    rw [cf_sw_eval hk h]
    obtain ⟨a, b⟩ := rqMap_silent (aag := aag) (l := l) (σ := σ) (d := x.tcbDomain) (by rw [hdx]; exact hd.1)
      (by rw [hdx]; exact hd.2) x.tcbPriority (tcbSchedDequeue (the (maxNonEmptyQueue (σ.readyQueues σ.curDomain)).head?))
    exact ⟨a.ctR _, b.ctR _, silent_of_dom hQ.dom hd hk hdx⟩

/-- `fl4ChooseThread` in a readable domain, two runs: equal queues, so the same choice. -/
theorem cf_choose_lock (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hQs : Cq aag l s)
    (hQt : Cq aag l t) (hd : aag.DomainsDistinct) (hdr : aag.canReadDomain s.curDomain) (hidle : s.idleThread = t.idleThread)
    {x y : Unit × State DetExt} (hx : x ∈ ((fl4ChooseThread : SMonad DetExt Unit) s).1) (hy : y ∈ ((fl4ChooseThread : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.curThread = y.2.curThread ∧ (aag.canRead x.2.curThread ∨ Silent aag l x.2.curThread) := by
  have hdt : s.curDomain = t.curDomain := (hS 0 .resumeCurThread).curDomain
  have hq : s.readyQueues s.curDomain = t.readyQueues t.curDomain := by
    obtain ⟨l', hm, hr'⟩ := hdr
    rw [← hdt]
    exact ((hS 0 .resumeCurThread).states l' hr').readyQueues s.curDomain ⟨l', hm, rfl⟩
  rcases cf_choose_cases hx with ⟨he, h1⟩ | ⟨hne, h1⟩ <;> rcases cf_choose_cases hy with ⟨he', h2⟩ | ⟨hne', h2⟩
  · rw [h1, h2]
    exact ⟨(hS.ctBoth _ _), (hA.ctBoth _ _), hidle, Or.inr hQs.idle⟩
  · exact absurd (fun prio => by rw [← hq]; exact he prio) hne'
  · exact absurd (fun prio => by rw [hq]; exact he' prio) hne
  · obtain ⟨xs, hks, hdxs⟩ := pickDom_of_qdom hQs.qdom _ hne
    obtain ⟨xt, hkt, hdxt⟩ := pickDom_of_qdom hQt.qdom _ hne'
    have hp : the (maxNonEmptyQueue (s.readyQueues s.curDomain)).head? = the (maxNonEmptyQueue (t.readyQueues t.curDomain)).head? := by rw [hq]
    rw [hp] at hks h1
    have hrd : aag.canRead (the (maxNonEmptyQueue (t.readyQueues t.curDomain)).head?) :=
      canRead_of_dom hd hdr (hdxs ▸ hQs.dom _ xs hks)
    have hxx : xs = xt := by
      have e := kheap_eq_sched hS hrd
      rw [hks, hkt] at e
      exact KernelObject.tcb.inj (Option.some.inj e)
    subst hxx
    rw [cf_sw_eval hks h1, cf_sw_eval hkt h2]
    exact ⟨(show SchedEq aag _ _ from fun c0 a0 => (rqMap_equiv (hS c0 a0) (hA.setCA c0 a0) xs.tcbDomain xs.tcbPriority (tcbSchedDequeue _)).1).ctBoth _ _,
      (hA.rqMapA xs.tcbDomain xs.tcbPriority (tcbSchedDequeue _)).ctBoth _ _, rfl, Or.inl hrd⟩

/-- `fl4ChooseThread` in two runs: lock-step in a readable domain, each run to its own start in a silent one. -/
theorem cf_choose_rr (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hQs : Cq aag l s)
    (hQt : Cq aag l t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) (hidle : s.idleThread = t.idleThread)
    {c c' : Unit × State DetExt} (hc : c ∈ ((fl4ChooseThread : SMonad DetExt Unit) s).1) (hc' : c' ∈ ((fl4ChooseThread : SMonad DetExt Unit) t).1) :
    SchedEq aag c.2 c'.2 ∧ AffectsEquiv aag l c.2 c'.2 ∧ CtOut aag l c.2.curThread c'.2.curThread := by
  rcases hcls s.curDomain with hr | hsil
  · obtain ⟨e, a, ct⟩ := cf_choose_lock aag l hS hA hQs hQt hd hr hidle hc hc'
    exact ⟨e, a, Or.inl ct⟩
  · have hdt : s.curDomain = t.curDomain := (hS 0 .resumeCurThread).curDomain
    obtain ⟨e1, a1, s1⟩ := cf_choose_unary aag l hQs hsil hc
    obtain ⟨e2, a2, s2⟩ := cf_choose_unary aag l hQt (by rw [← hdt]; exact hsil) hc'
    exact ⟨(e1.symm.trans hS).trans e2, (a1.symm.trans hA).trans a2, Or.inr ⟨s1, s2⟩⟩

/-! ### `fl4NextDomain` and `fl4ChooseNewThread` -/

/-- The index `fl4NextDomain` chooses, from the schedule key. -/
def cfI (limit : Nat) (k : List (Domain × DomainDuration) × Nat × Nat) : Nat := fl4NextDomainIndex limit k.2.1 k.2.2 k.1

/-- The state after `fl4NextDomain`, written through the schedule key. -/
def cfF (limit : Nat) (s : State DetExt) : State DetExt :=
  domSet s (cfI limit (DomKey s)) (the (DomKey s).1[cfI limit (DomKey s)]?).1 (ucast 64 (the (DomKey s).1[cfI limit (DomKey s)]?).2) 0

theorem cf_nextDomain_eval (limit : Nat) {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((fl4NextDomain limit : SMonad DetExt Unit) σ).1) : x = ((), cfF limit σ) := by
  unfold fl4NextDomain at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  subst hy1
  exact doExtendedOp_modify_mem h1

theorem cf_nd_reads (limit : Nat) {aag : PASA L} {s t : State DetExt} (hI : ReadsEquiv aag s t) :
    ReadsEquiv aag (cfF limit s) (cfF limit t) := by
  have hk := hI.domSched
  unfold cfF
  rw [← hk]
  exact hI.domSet _ _ _ _ (by have := hk; unfold DomKey at this; simp only [Prod.mk.injEq] at this; exact Prod.ext this.1 (Prod.ext rfl this.2.2))

theorem cf_nd2 (limit : Nat) {aag : PASA L} {l : L} {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) :
    SchedEq aag (cfF limit s) (cfF limit t) ∧ AffectsEquiv aag l (cfF limit s) (cfF limit t) :=
  ⟨fun c a => cf_nd_reads limit (hS c a), hA.domSet _ _ _ _ _ _ _ _⟩

/-- `fl4ChooseNewThread` in two runs: the domain switch (equal schedule key) when the domain time is up, then `fl4ChooseThread`. -/
theorem cf_cn_rr (limit : Nat) (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t)
    (hQs : Cq aag l s) (hQt : Cq aag l t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hidle : s.idleThread = t.idleThread) {x y : Unit × State DetExt}
    (hx : x ∈ ((fl4ChooseNewThread limit : SMonad DetExt Unit) s).1) (hy : y ∈ ((fl4ChooseNewThread limit : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ CtOut aag l x.2.curThread y.2.curThread := by
  have hdtm : s.domainTime = t.domainTime := (hS 0 .resumeCurThread).domainTime
  unfold fl4ChooseNewThread at hx hy
  obtain ⟨a1, ha1, h1⟩ := bind_mem hx
  obtain ⟨b1, hb1, g1⟩ := bind_mem hy
  have e1 : a1 = (s.domainTime, s) := ha1
  have f1 : b1 = (t.domainTime, t) := hb1
  subst e1 f1
  dsimp only at h1 g1
  obtain ⟨a2, ha2, h2⟩ := bind_mem h1
  obtain ⟨b2, hb2, g2⟩ := bind_mem g1
  by_cases hz : s.domainTime = 0
  · have hz' : t.domainTime = 0 := hdtm ▸ hz
    obtain ⟨-, hb⟩ := (when_memS ha2).resolve_right (fun h => h.1 hz)
    obtain ⟨-, hb'⟩ := (when_memS hb2).resolve_right (fun h => h.1 hz')
    have ea := cf_nextDomain_eval limit hb
    have eb := cf_nextDomain_eval limit hb'
    subst ea eb
    dsimp only at h2 g2
    obtain ⟨n1, n2⟩ := cf_nd2 limit hS hA
    exact cf_choose_rr aag l n1 n2 (hQs.of_eq rfl rfl rfl) (hQt.of_eq rfl rfl rfl) hd hcls hidle h2 g2
  · have hz' : ¬ t.domainTime = 0 := fun h => hz (hdtm ▸ h)
    obtain ⟨-, e2⟩ := (when_memS ha2).resolve_left (fun h => hz h.1)
    obtain ⟨-, e2'⟩ := (when_memS hb2).resolve_left (fun h => hz' h.1)
    subst e2 e2'
    exact cf_choose_rr aag l hS hA hQs hQt hd hcls hidle h2 g2

end

end Fl4ProofsA64.P4
