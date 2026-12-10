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


/-! ### The ready-queue steps -/

theorem cf_enq_silent (aag : PASA L) (l : L) (f : ObjRef → List ObjRef → List ObjRef) (hf : ∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) {σ : State DetExt}
    (hQ : Cq aag l σ) (hd : aag.DomainsDistinct) {c : ObjRef} {x : Tcb} (hk : σ.kheap c = some (.tcb x)) (hs : Silent aag l c) :
    SchedEq aag σ (rqMap σ x.tcbDomain x.tcbPriority (f c)) ∧ AffectsEquiv aag l σ (rqMap σ x.tcbDomain x.tcbPriority (f c)) ∧
      Cq aag l (rqMap σ x.tcbDomain x.tcbPriority (f c)) := by
  obtain ⟨hr, ha⟩ := silent_domain (σ := σ) hQ.dom hd hk hs
  obtain ⟨a, b⟩ := rqMap_silent (aag := aag) (l := l) hr ha x.tcbPriority (f c)
  exact ⟨a, b, hQ.rqMap hk _ (fun q z hz => hf c q z hz)⟩

/-- `when b (tcbSchedAction f c)` in two runs: lock-step for a readable thread, each run to its own start for a silent one. -/
theorem cf_enq (aag : PASA L) (l : L) (f : ObjRef → List ObjRef → List ObjRef) (hf : ∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) {s t : State DetExt}
    (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hQs : Cq aag l s) (hQt : Cq aag l t) (hd : aag.DomainsDistinct) {c : ObjRef} {xs xt : Tcb}
    (hks : s.kheap c = some (.tcb xs)) (hkt : t.kheap c = some (.tcb xt)) {bs bt : Bool} (hcl : (aag.canRead c ∧ bs = bt ∧ xs = xt) ∨ Silent aag l c)
    {e e' : Unit × State DetExt} (he : e ∈ ((NonDet.when (bs = true) (tcbSchedAction f c) : SMonad DetExt Unit) s).1)
    (he' : e' ∈ ((NonDet.when (bt = true) (tcbSchedAction f c) : SMonad DetExt Unit) t).1) :
    SchedEq aag e.2 e'.2 ∧ AffectsEquiv aag l e.2 e'.2 ∧ Cq aag l e.2 ∧ Cq aag l e'.2 := by
  rcases when_memS he with ⟨hb, h1⟩ | ⟨hb, e1⟩ <;> rcases when_memS he' with ⟨hb', h2⟩ | ⟨hb', e2⟩
  · rw [tcbSchedAction_eq _ hks] at h1
    rw [tcbSchedAction_eq _ hkt] at h2
    rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2]
    have q1 := hQs.rqMap hks (f c) (fun q z hz => hf c q z hz)
    have q2 := hQt.rqMap hkt (f c) (fun q z hz => hf c q z hz)
    rcases hcl with ⟨-, -, hx⟩ | hsil
    · subst hx
      exact ⟨fun c0 a0 => (rqMap_equiv (hS c0 a0) (hA.setCA c0 a0) xs.tcbDomain xs.tcbPriority (f c)).1, hA.rqMapA _ _ _, q1, q2⟩
    · obtain ⟨a1, b1, -⟩ := cf_enq_silent aag l f hf hQs hd hks hsil
      obtain ⟨a2, b2, -⟩ := cf_enq_silent aag l f hf hQt hd hkt hsil
      exact ⟨(a1.symm.trans hS).trans a2, (b1.symm.trans hA).trans b2, q1, q2⟩
  · rcases hcl with ⟨-, hbb, -⟩ | hsil
    · exact absurd (hbb ▸ hb) hb'
    · rw [tcbSchedAction_eq _ hks] at h1
      rw [Set.mem_singleton_iff.mp h1, e2]
      obtain ⟨a1, b1, c1⟩ := cf_enq_silent aag l f hf hQs hd hks hsil
      exact ⟨a1.symm.trans hS, b1.symm.trans hA, c1, hQt⟩
  · rcases hcl with ⟨-, hbb, -⟩ | hsil
    · exact absurd (hbb ▸ hb') hb
    · rw [tcbSchedAction_eq _ hkt] at h2
      rw [Set.mem_singleton_iff.mp h2, e1]
      obtain ⟨a2, b2, c2⟩ := cf_enq_silent aag l f hf hQt hd hkt hsil
      exact ⟨hS.trans a2, hA.trans b2, hQs, c2⟩
  · rw [e1, e2]
    exact ⟨hS, hA, hQs, hQt⟩

theorem app_sub' {t z : ObjRef} {q : List ObjRef} (h : z ∈ tcbSchedAppend t q) : z ∈ q ∨ z = t := app_sub h

/-! ### `fl4SelectCandidate` -/

/-- The outcome of `fl4SelectCandidate` after its decision, in the state `σ`. -/
def CandOut (limit : Nat) (b : Bool) (p ct it : ObjRef) (dom : Domain) (tp cp : Priority) (σ : State DetExt) (r : Unit × State DetExt) : Prop :=
  (((ct = it ∨ tp < cp) ∧ ¬ isHighestPrio dom tp σ) ∧
      r ∈ ((tcbSchedAction tcbSchedEnqueue p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => fl4ChooseNewThread limit : SMonad DetExt Unit) σ).1) ∨
  (¬ ((ct = it ∨ tp < cp) ∧ ¬ isHighestPrio dom tp σ) ∧ (b = true ∧ tp = cp) ∧
      r ∈ ((tcbSchedAction tcbSchedAppend p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => fl4ChooseNewThread limit : SMonad DetExt Unit) σ).1) ∨
  (¬ ((ct = it ∨ tp < cp) ∧ ¬ isHighestPrio dom tp σ) ∧ ¬ (b = true ∧ tp = cp) ∧ r ∈ ((fl4SwitchToThread p : SMonad DetExt Unit) σ).1)

theorem cf_cand_split {σ : State DetExt} {limit : Nat} {p ct it : ObjRef} {dom : Domain} {b : Bool} {r : Unit × State DetExt}
    (hr : r ∈ ((fl4SelectCandidate limit p ct it dom b : SMonad DetExt Unit) σ).1) :
    ∃ xp, σ.kheap p = some (.tcb xp) ∧ ∃ cp : Priority,
      ((ct = it ∧ cp = 0) ∨ ∃ xc, ct ≠ it ∧ σ.kheap ct = some (.tcb xc) ∧ cp = xc.tcbPriority) ∧
      CandOut limit b p ct it dom xp.tcbPriority cp σ r := by
  unfold fl4SelectCandidate at hr
  obtain ⟨t1, ht1, h1⟩ := bind_mem hr
  obtain ⟨xp, hkp, et⟩ := threadGet_memZ ht1
  rw [et] at h1
  dsimp only at h1
  have fin : ∀ cp : Priority, ∀ c1 : Unit × State DetExt → Prop, True → ∀ h : r ∈ ((do
      let highest ← NonDet.gets (isHighestPrio dom xp.tcbPriority)
      (if ((ct = it ∨ xp.tcbPriority < cp) ∧ ¬ highest) then
        (tcbSchedAction tcbSchedEnqueue p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => fl4ChooseNewThread limit)
       else if b = true ∧ xp.tcbPriority = cp then
        (tcbSchedAction tcbSchedAppend p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => fl4ChooseNewThread limit)
       else fl4SwitchToThread p) : SMonad DetExt Unit) σ).1, CandOut limit b p ct it dom xp.tcbPriority cp σ r := by
    intro cp _ _ h
    obtain ⟨y3, hy3, h3⟩ := bind_mem h
    have e3 : y3 = (isHighestPrio dom xp.tcbPriority σ, σ) := hy3
    rw [e3] at h3
    dsimp only at h3
    by_cases c1 : (ct = it ∨ xp.tcbPriority < cp) ∧ ¬ isHighestPrio dom xp.tcbPriority σ
    · rw [if_pos c1] at h3
      exact Or.inl ⟨c1, h3⟩
    · rw [if_neg c1] at h3
      by_cases c2 : b = true ∧ xp.tcbPriority = cp
      · rw [if_pos c2] at h3
        exact Or.inr (Or.inl ⟨c1, c2, h3⟩)
      · rw [if_neg c2] at h3
        exact Or.inr (Or.inr ⟨c1, c2, h3⟩)
  by_cases hct : ct = it
  · rw [if_pos hct] at h1
    obtain ⟨c1, hc1, h4⟩ := bind_mem h1
    have ec : c1 = (0, σ) := hc1
    rw [ec] at h4
    dsimp only at h4
    exact ⟨xp, hkp, 0, Or.inl ⟨hct, rfl⟩, fin 0 (fun _ => True) trivial h4⟩
  · rw [if_neg hct] at h1
    obtain ⟨c1, hc1, h4⟩ := bind_mem h1
    obtain ⟨xc, hkc, ec⟩ := threadGet_memZ hc1
    rw [ec] at h4
    dsimp only at h4
    exact ⟨xp, hkp, xc.tcbPriority, Or.inr ⟨xc, hct, hkc, rfl⟩, fin _ (fun _ => True) trivial h4⟩


/-- The candidate branch in a readable domain, two runs (after the optional enqueue of the current thread). -/
theorem cf_cand_lock (limit : Nat) (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hQs : Cq aag l s) (hQt : Cq aag l t)
    (hidle : s.idleThread = t.idleThread) {dom : Domain} (hdr : aag.canReadDomain dom) {p ct : ObjRef} {b : Bool} {xp : Tcb}
    (hps : s.kheap p = some (.tcb xp)) (hdp : xp.tcbDomain = dom)
    (hcs : ct = s.idleThread ∨ (aag.canRead ct ∧ ∃ xc, s.kheap ct = some (.tcb xc) ∧ t.kheap ct = some (.tcb xc)))
    {x y : Unit × State DetExt} (hx : x ∈ ((fl4SelectCandidate limit p ct s.idleThread dom b : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((fl4SelectCandidate limit p ct t.idleThread dom b : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ CtOut aag l x.2.curThread y.2.curThread := by
  have hpr : aag.canRead p := canRead_of_dom hd hdr (hdp ▸ hQs.dom p xp hps)
  have hpt : t.kheap p = some (.tcb xp) := by rw [← kheap_eq_sched hS hpr]; exact hps
  have hrq : s.readyQueues dom = t.readyQueues dom := by
    obtain ⟨l', hm, hr'⟩ := hdr
    exact ((hS 0 .resumeCurThread).states l' hr').readyQueues dom ⟨l', hm, rfl⟩
  obtain ⟨xp1, hk1, cp, hcp, hout⟩ := cf_cand_split hx
  obtain ⟨xp2, hk2, cp', hcp', hout'⟩ := cf_cand_split hy
  have u1 : xp1 = xp := KernelObject.tcb.inj (Option.some.inj (hk1.symm.trans hps))
  have u2 : xp2 = xp := KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans hpt))
  subst u1 u2
  have hcpe : cp = cp' := by
    rcases hcp with ⟨hi, rfl⟩ | ⟨c1, hn, k1, rfl⟩ <;> rcases hcp' with ⟨hi', rfl⟩ | ⟨c2, hn', k2, rfl⟩
    · rfl
    · exact absurd (hi.trans hidle) hn'
    · exact absurd (hi'.trans hidle.symm) hn
    · rcases hcs with h | ⟨-, xc, e1, e2⟩
      · exact absurd h hn
      · have a1 : c1 = xc := KernelObject.tcb.inj (Option.some.inj (k1.symm.trans e1))
        have a2 : c2 = xc := KernelObject.tcb.inj (Option.some.inj (k2.symm.trans e2))
        rw [a1, a2]
  subst hcpe
  have hC : (((ct = s.idleThread ∨ xp2.tcbPriority < cp) ∧ ¬ isHighestPrio dom xp2.tcbPriority s)) ↔
      (((ct = t.idleThread ∨ xp2.tcbPriority < cp) ∧ ¬ isHighestPrio dom xp2.tcbPriority t)) := by
    have hh : isHighestPrio dom xp2.tcbPriority s ↔ isHighestPrio dom xp2.tcbPriority t := by
      unfold isHighestPrio; rw [hrq]
    rw [← hidle, hh]
  have fin : ∀ f : ObjRef → List ObjRef → List ObjRef, (∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) → ∀ r r' : Unit × State DetExt,
      r ∈ ((tcbSchedAction f p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => fl4ChooseNewThread limit : SMonad DetExt Unit) s).1 →
      r' ∈ ((tcbSchedAction f p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => fl4ChooseNewThread limit : SMonad DetExt Unit) t).1 →
      SchedEq aag r.2 r'.2 ∧ AffectsEquiv aag l r.2 r'.2 ∧ CtOut aag l r.2.curThread r'.2.curThread := by
    intro f hf r r' h h'
    obtain ⟨m, hm, h1⟩ := bind_mem h
    obtain ⟨m2, hm2, h2⟩ := bind_mem h1
    obtain ⟨m', hm', h1'⟩ := bind_mem h'
    obtain ⟨m2', hm2', h2'⟩ := bind_mem h1'
    obtain ⟨ua, ub, uq1, uq2⟩ := cf_enq aag l f hf hS hA hQs hQt hd hps hpt (Or.inl ⟨hpr, rfl, rfl⟩) (tsa_when hm) (tsa_when hm')
    obtain ⟨-, -, f3, -, -⟩ := enq_frame _ hps (tsa_when hm)
    obtain ⟨-, -, g3, -, -⟩ := enq_frame _ hpt (tsa_when hm')
    have em : m2 = ((), { m.2 with schedulerAction := .chooseNewThread }) := hm2
    have em' : m2' = ((), { m'.2 with schedulerAction := .chooseNewThread }) := hm2'
    subst em em'
    dsimp only at h2 h2'
    exact cf_cn_rr limit aag l ((ua.actUpd .chooseNewThread).symm.actUpd .chooseNewThread).symm (ub.schedUpd_any .chooseNewThread .chooseNewThread)
      (uq1.of_eq rfl rfl rfl) (uq2.of_eq rfl rfl rfl) hd hcls (f3.trans (hidle.trans g3.symm)) h2 h2'
  rcases hout with ⟨h1, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases hout' with ⟨k1, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · exact fin _ (fun _ _ _ hz => enq_sub hz) _ _ h3 k3
  · exact absurd (hC.1 h1) k1
  · exact absurd (hC.1 h1) k1
  · exact absurd (hC.2 k1) h1
  · exact fin _ (fun _ _ _ hz => app_sub hz) _ _ h3 k3
  · exact absurd h2 k2
  · exact absurd (hC.2 k1) h1
  · exact absurd k2 h2
  · rw [cf_sw_eval hps h3, cf_sw_eval hpt k3]
    exact ⟨(show SchedEq aag _ _ from fun c0 a0 => (rqMap_equiv (hS c0 a0) (hA.setCA c0 a0) xp2.tcbDomain xp2.tcbPriority (tcbSchedDequeue p)).1).ctBoth _ _,
      (hA.rqMapA xp2.tcbDomain xp2.tcbPriority (tcbSchedDequeue p)).ctBoth _ _, Or.inl ⟨rfl, Or.inl hpr⟩⟩


/-! ### One run in a silent domain -/

/-- A run so far: `SchedEq` / `AffectsEquiv` to its start `σ0`, `Cq`, and the unchanged frame. -/
structure Ucq (aag : PASA L) (l : L) (σ0 σ : State DetExt) : Prop where
  eq : SchedEq aag σ0 σ
  aff : AffectsEquiv aag l σ0 σ
  q : Cq aag l σ
  fr : σ.kheap = σ0.kheap ∧ σ.curDomain = σ0.curDomain ∧ σ.domainTime = σ0.domainTime ∧ σ.idleThread = σ0.idleThread

theorem Ucq.refl {aag : PASA L} {l : L} {σ : State DetExt} (h : Cq aag l σ) : Ucq aag l σ σ :=
  ⟨SchedEq.refl _ _, AffectsEquiv.refl _ _ _, h, rfl, rfl, rfl, rfl⟩

theorem Ucq.sa {aag : PASA L} {l : L} {σ0 σ : State DetExt} (h : Ucq aag l σ0 σ) (a : SchedulerAction) :
    Ucq aag l σ0 { σ with schedulerAction := a } :=
  ⟨h.eq.actUpd a, h.aff.schedUpd_any σ0.schedulerAction a, h.q.of_eq rfl rfl rfl, h.fr⟩

theorem Ucq.tsa {aag : PASA L} {l : L} {σ0 σ : State DetExt} (h : Ucq aag l σ0 σ) (hd : aag.DomainsDistinct) (f : ObjRef → List ObjRef → List ObjRef)
    (hf : ∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) {c : ObjRef} {x : Tcb} (hk : σ.kheap c = some (.tcb x)) (hs : Silent aag l c)
    {e : Unit × State DetExt} (he : e ∈ ((tcbSchedAction f c : SMonad DetExt Unit) σ).1) : Ucq aag l σ0 e.2 := by
  rw [tcbSchedAction_eq _ hk] at he
  rw [Set.mem_singleton_iff.mp he]
  obtain ⟨a, b, q⟩ := cf_enq_silent aag l f hf h.q hd hk hs
  exact ⟨h.eq.trans a, h.aff.trans b, q, h.fr⟩

theorem Ucq.whenEnq {aag : PASA L} {l : L} {σ : State DetExt} (hQ : Cq aag l σ) (hd : aag.DomainsDistinct) {c : ObjRef} {x : Tcb}
    (hk : σ.kheap c = some (.tcb x)) (hs : Silent aag l c) {b : Bool} {e : Unit × State DetExt}
    (he : e ∈ ((NonDet.when (b = true) (tcbSchedAction tcbSchedEnqueue c) : SMonad DetExt Unit) σ).1) : Ucq aag l σ e.2 := by
  rcases when_memS he with ⟨-, h⟩ | ⟨-, h⟩
  · exact (Ucq.refl hQ).tsa hd _ (fun _ _ _ hz => enq_sub hz) hk hs h
  · rw [h]; exact Ucq.refl hQ

theorem CtDom.silentQ {aag : PASA L} {l : L} {σ : State DetExt} {ct : ObjRef} (hQ : Cq aag l σ) (hdm : DomSil aag l σ.curDomain) (hc : CtDom σ ct) :
    Silent aag l ct := by
  obtain ⟨x, hk, h | h⟩ := hc
  · rw [h]; exact hQ.idle
  · exact silent_of_dom hQ.dom hdm hk h

theorem cf_cn_unary (limit : Nat) (aag : PASA L) (l : L) {σ : State DetExt} (hQ : Cq aag l σ) (hd : DomSil aag l σ.curDomain)
    (nz : σ.domainTime ≠ 0) {r : Unit × State DetExt} (hr : r ∈ ((fl4ChooseNewThread limit : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ r.2 ∧ AffectsEquiv aag l σ r.2 ∧ Silent aag l r.2.curThread := by
  unfold fl4ChooseNewThread at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (σ.domainTime, σ) := hy1
  subst e1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := (when_memS hy2).resolve_left (fun h => nz h.1)
  subst e2
  exact cf_choose_unary aag l hQ hd h2

theorem cf_cand_unary (limit : Nat) (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) {σ0 σ : State DetExt} (hU : Ucq aag l σ0 σ)
    (hdm : DomSil aag l σ0.curDomain) (nz : σ0.domainTime ≠ 0) {p ct it : ObjRef} {dom : Domain} {b : Bool} {xp : Tcb}
    (hps : σ.kheap p = some (.tcb xp)) (hdp : xp.tcbDomain = σ0.curDomain) {r : Unit × State DetExt}
    (hr : r ∈ ((fl4SelectCandidate limit p ct it dom b : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ0 r.2 ∧ AffectsEquiv aag l σ0 r.2 ∧ Silent aag l r.2.curThread := by
  have hsp : Silent aag l p := silent_of_dom hU.q.dom (by rw [hU.fr.2.1]; exact hdm) hps (hdp.trans hU.fr.2.1.symm)
  obtain ⟨xp1, hk1, cp, -, hout⟩ := cf_cand_split hr
  have u1 : xp1 = xp := KernelObject.tcb.inj (Option.some.inj (hk1.symm.trans hps))
  subst u1
  have fin : ∀ f : ObjRef → List ObjRef → List ObjRef, (∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) →
      r ∈ ((tcbSchedAction f p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => fl4ChooseNewThread limit : SMonad DetExt Unit) σ).1 →
      SchedEq aag σ0 r.2 ∧ AffectsEquiv aag l σ0 r.2 ∧ Silent aag l r.2.curThread := by
    intro f hf h
    obtain ⟨e1, he1, h1⟩ := bind_mem h
    obtain ⟨e2, he2, h2⟩ := bind_mem h1
    have U1 := hU.tsa hd f hf hps hsp he1
    have ee2 : e2 = ((), { e1.2 with schedulerAction := .chooseNewThread }) := he2
    have U2 := U1.sa .chooseNewThread
    subst ee2
    obtain ⟨a, b', s'⟩ := cf_cn_unary limit aag l U2.q (by show DomSil aag l e1.2.curDomain; rw [U1.fr.2.1]; exact hdm)
      (by show e1.2.domainTime ≠ 0; rw [U1.fr.2.2.1]; exact nz) h2
    exact ⟨U2.eq.trans a, U2.aff.trans b', s'⟩
  rcases hout with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact fin _ (fun _ _ _ hz => enq_sub hz) h
  · exact fin _ (fun _ _ _ hz => app_sub hz) h
  · rw [cf_sw_eval hps h]
    obtain ⟨a2, b2⟩ := rqMap_silent (aag := aag) (l := l) (σ := σ) (d := xp1.tcbDomain) (by rw [hdp]; exact hdm.1)
      (by rw [hdp]; exact hdm.2) xp1.tcbPriority (tcbSchedDequeue p)
    exact ⟨(hU.eq.trans a2).ctR _, (hU.aff.trans b2).ctR _, hsp⟩

theorem cf_sa_split {σ : State DetExt} {limit : Nat} {x : Unit × State DetExt} (hx : x ∈ ((fl4SelectAction limit : SMonad DetExt Unit) σ).1) :
    (σ.schedulerAction = .resumeCurThread ∧ x = ((), σ)) ∨
    (σ.schedulerAction ≠ .resumeCurThread ∧
      ∃ e ∈ ((NonDet.when (schedulable σ.curThread σ = true) (tcbSchedAction tcbSchedEnqueue σ.curThread) : SMonad DetExt Unit) σ).1,
        (σ.schedulerAction = .chooseNewThread ∧ x ∈ ((fl4ChooseNewThread limit : SMonad DetExt Unit) e.2).1) ∨
        ∃ p, σ.schedulerAction = .switchThread p ∧
          x ∈ ((fl4SelectCandidate limit p σ.curThread σ.idleThread σ.curDomain (schedulable σ.curThread σ) : SMonad DetExt Unit) e.2).1) := by
  unfold fl4SelectAction at hx
  obtain ⟨y, hy, h1⟩ := bind_mem hx
  have e : y = (σ, σ) := hy
  subst e
  dsimp only at h1
  rcases when_memS h1 with ⟨hne, h2⟩ | ⟨hne, e⟩
  · obtain ⟨e, he, h3⟩ := bind_mem h2
    refine Or.inr ⟨hne, e, he, ?_⟩
    cases hca : σ.schedulerAction with
    | resumeCurThread => exact absurd hca hne
    | chooseNewThread => rw [hca] at h3; exact Or.inl ⟨rfl, h3⟩
    | switchThread p => rw [hca] at h3; exact Or.inr ⟨p, rfl, h3⟩
  · exact Or.inl ⟨not_not.mp hne, e⟩

/-- `fl4SelectAction` in a silent current domain with time left, one run. -/
theorem cf_sa_unary (limit : Nat) (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) {σ : State DetExt} (hQ : Cq aag l σ)
    (hdm : DomSil aag l σ.curDomain) (nz : σ.domainTime ≠ 0) (hc : CtDom σ σ.curThread)
    (hsw : ∀ p, σ.schedulerAction = .switchThread p → ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbDomain = σ.curDomain)
    {z : Unit × State DetExt} (hz : z ∈ ((fl4SelectAction limit : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ z.2 ∧ AffectsEquiv aag l σ z.2 ∧ Silent aag l z.2.curThread := by
  have hcs := CtDom.silentQ hQ hdm hc
  obtain ⟨xc, hkc, -⟩ := id hc
  rcases cf_sa_split hz with ⟨-, e⟩ | ⟨-, e, he, h | ⟨p, hp, h⟩⟩
  · rw [e]; exact ⟨SchedEq.refl _ _, AffectsEquiv.refl _ _ _, hcs⟩
  · obtain ⟨-, h⟩ := h
    have U0 := Ucq.whenEnq hQ hd hkc hcs he
    obtain ⟨a, b, s'⟩ := cf_cn_unary limit aag l U0.q (by rw [U0.fr.2.1]; exact hdm) (by rw [U0.fr.2.2.1]; exact nz) h
    exact ⟨U0.eq.trans a, U0.aff.trans b, s'⟩
  · have U0 := Ucq.whenEnq hQ hd hkc hcs he
    obtain ⟨xp, hkp, hdp⟩ := hsw p hp
    exact cf_cand_unary limit aag l hd U0 hdm nz (by rw [U0.fr.1]; exact hkp) hdp h

end

end Fl4ProofsA64.P4
