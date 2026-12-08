/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, the `switchThread` branch and the full `schedule`** (l4v `schedule_switch_thread_branch`, `schedule`).

In a readable current domain both runs take the same branch (the candidate and the current thread are readable or the idle thread, the decision reads only
readable data); in a silent one every branch is a silent step per run (`domainTime ≠ 0` after `checkDomainTime`, so `scheduleChooseNewThread` stays in the domain).

Scope premises (hypotheses, [S]): `SwPre` (candidate in the current domain, `domainTime ≠ 0`, `schedulable` of the current thread equal, current thread idle or in the domain).
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedMain

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The optional enqueue keeps the heap, the domain, the idle thread, the domain time and the current thread. -/
theorem enq_frame {σ : State DetExt} {e : Unit × State DetExt} (f : ObjRef → List ObjRef → List ObjRef) {c : ObjRef} {x : Tcb} (hk : σ.kheap c = some (.tcb x)) {b : Bool}
    (he : e ∈ ((NonDet.when (b = true) (tcbSchedAction f c) : SMonad DetExt Unit) σ).1) :
    e.2.kheap = σ.kheap ∧ e.2.curDomain = σ.curDomain ∧ e.2.idleThread = σ.idleThread ∧ e.2.domainTime = σ.domainTime ∧
      e.2.curThread = σ.curThread := by
  rcases when_memS he with ⟨-, h⟩ | ⟨-, h⟩
  · rw [tcbSchedAction_eq _ hk] at h
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The three outcomes of the decision part of the branch, in the state `σ` after the optional enqueue. -/
def SwOut (b : Bool) (p ct : ObjRef) (tp cp : Priority) (σ : State DetExt) (r : Unit × State DetExt) : Prop :=
  ((ct ≠ σ.idleThread → tp < cp) ∧ ¬ isHighestPrio σ.curDomain tp σ ∧
      r ∈ ((tcbSchedAction tcbSchedEnqueue p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => scheduleChooseNewThread :
        SMonad DetExt Unit) σ).1) ∨
  (¬ ((ct ≠ σ.idleThread → tp < cp) ∧ ¬ isHighestPrio σ.curDomain tp σ) ∧ (b = true ∧ cp = tp) ∧
      r ∈ ((tcbSchedAction tcbSchedAppend p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => scheduleChooseNewThread :
        SMonad DetExt Unit) σ).1) ∨
  (¬ ((ct ≠ σ.idleThread → tp < cp) ∧ ¬ isHighestPrio σ.curDomain tp σ) ∧ ¬ (b = true ∧ cp = tp) ∧
      r ∈ ((guardedSwitchTo p >>= fun _ => setSchedulerAction .resumeCurThread : SMonad DetExt Unit) σ).1)

theorem sw_tail {σ : State DetExt} {b : Bool} {p ct : ObjRef} {tp cp : Priority} {r : Unit × State DetExt}
    (hr : r ∈ ((scheduleSwitchThreadFastfail ct σ.idleThread cp tp >>= fun ff => NonDet.gets (fun s : State DetExt => s.curDomain) >>= fun cd =>
      NonDet.gets (fun s : State DetExt => decide (isHighestPrio cd tp s)) >>= fun hi =>
      (if ff = true ∧ ¬ hi = true then (tcbSchedAction tcbSchedEnqueue p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => scheduleChooseNewThread)
        else if b = true ∧ cp = tp then (tcbSchedAction tcbSchedAppend p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => scheduleChooseNewThread)
        else (guardedSwitchTo p >>= fun _ => setSchedulerAction .resumeCurThread)) : SMonad DetExt Unit) σ).1) :
    SwOut b p ct tp cp σ r := by
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (decide (ct ≠ σ.idleThread → tp < cp), σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (σ.curDomain, σ) := hy2
  rw [e2] at h2
  dsimp only at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : y3 = (decide (isHighestPrio σ.curDomain tp σ), σ) := hy3
  rw [e3] at h3
  dsimp only at h3
  by_cases c1 : (ct ≠ σ.idleThread → tp < cp) ∧ ¬ isHighestPrio σ.curDomain tp σ
  · rw [if_pos (by rw [decide_eq_true_eq, decide_eq_true_eq]; exact c1)] at h3
    exact Or.inl ⟨c1.1, c1.2, h3⟩
  · rw [if_neg (fun h => c1 (by rw [decide_eq_true_eq, decide_eq_true_eq] at h; exact h))] at h3
    by_cases c2 : b = true ∧ cp = tp
    · rw [if_pos c2] at h3
      exact Or.inr (Or.inl ⟨c1, c2, h3⟩)
    · rw [if_neg c2] at h3
      exact Or.inr (Or.inr ⟨c1, c2, h3⟩)

/-- One run of the branch: after the optional enqueue `e`, the priorities `tp`, `cp` and one of the three outcomes. -/
theorem sw_split {σ : State DetExt} {p ct : ObjRef} {b : Bool} {r : Unit × State DetExt}
    (hr : r ∈ ((scheduleSwitchThreadBranch p ct b : SMonad DetExt Unit) σ).1) :
    ∃ e ∈ ((NonDet.when (b = true) (tcbSchedAction tcbSchedEnqueue ct) : SMonad DetExt Unit) σ).1, ∃ tp cp : Priority,
      (∃ xp, e.2.kheap p = some (.tcb xp) ∧ tp = xp.tcbPriority) ∧
      ((ct = e.2.idleThread ∧ cp = 0) ∨ ∃ xc, ct ≠ e.2.idleThread ∧ e.2.kheap ct = some (.tcb xc) ∧ cp = xc.tcbPriority) ∧
      SwOut b p ct tp cp e.2 r := by
  unfold scheduleSwitchThreadBranch at hr
  obtain ⟨e, he, h1⟩ := bind_mem hr
  obtain ⟨i, hi, h2⟩ := bind_mem h1
  have ei : i = (e.2.idleThread, e.2) := hi
  rw [ei] at h2
  dsimp only at h2
  obtain ⟨t1, ht1, h3⟩ := bind_mem h2
  obtain ⟨xp, hkp, et⟩ := threadGet_memZ ht1
  rw [et] at h3
  dsimp only at h3
  by_cases hct : ct = e.2.idleThread
  · rw [if_neg (not_not.mpr hct)] at h3
    obtain ⟨c1, hc1, h4⟩ := bind_mem h3
    have ec : c1 = (0, e.2) := hc1
    rw [ec] at h4
    dsimp only at h4
    exact ⟨e, he, _, 0, ⟨xp, hkp, rfl⟩, Or.inl ⟨hct, rfl⟩, sw_tail h4⟩
  · rw [if_pos hct] at h3
    obtain ⟨c1, hc1, h4⟩ := bind_mem h3
    obtain ⟨xc, hkc, ec⟩ := threadGet_memZ hc1
    rw [ec] at h4
    dsimp only at h4
    exact ⟨e, he, _, _, ⟨xp, hkp, rfl⟩, Or.inr ⟨xc, hct, hkc, rfl⟩, sw_tail h4⟩

/-! ### A silent current domain: every branch is a silent step per run -/

/-- The current thread is a TCB, the idle thread or one of the current domain. -/
def CtDom (σ : State DetExt) (c : ObjRef) : Prop := ∃ x, σ.kheap c = some (.tcb x) ∧ (c = σ.idleThread ∨ x.tcbDomain = σ.curDomain)

/-- A run so far: `SchedEq`/`AffectsEquiv` to its start `σ0`, the queue invariant and the unchanged frame. -/
structure Un (aag : PASA L) (l : L) (σ0 σ : State DetExt) : Prop where
  eq : SchedEq aag σ0 σ
  aff : AffectsEquiv aag l σ0 σ
  q : ChQ aag l σ
  fr : σ.kheap = σ0.kheap ∧ σ.curDomain = σ0.curDomain ∧ σ.domainTime = σ0.domainTime ∧ σ.idleThread = σ0.idleThread

theorem Un.refl {aag : PASA L} {l : L} {σ : State DetExt} (h : ChQ aag l σ) : Un aag l σ σ := ⟨SchedEq.refl _ _, AffectsEquiv.refl _ _ _, h, rfl, rfl, rfl, rfl⟩

theorem Un.sa {aag : PASA L} {l : L} {σ0 σ : State DetExt} (h : Un aag l σ0 σ) (a : SchedulerAction) : Un aag l σ0 { σ with schedulerAction := a } :=
  ⟨h.eq.actUpd a, h.aff.schedUpd_any σ0.schedulerAction a, ⟨h.q.dom, h.q.qdom, h.q.sw, h.q.fpu, h.q.idle⟩, h.fr⟩

/-- A silent `tcbSchedAction` is a silent step. -/
theorem Un.tsa {aag : PASA L} {l : L} {σ0 σ : State DetExt} (h : Un aag l σ0 σ) (hd : aag.DomainsDistinct) (f : ObjRef → List ObjRef → List ObjRef)
    (hf : ∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) {c : ObjRef} {x : Tcb} (hk : σ.kheap c = some (.tcb x)) (hs : Silent aag l c)
    {e : Unit × State DetExt} (he : e ∈ ((tcbSchedAction f c : SMonad DetExt Unit) σ).1) : Un aag l σ0 e.2 := by
  rw [tcbSchedAction_eq _ hk] at he
  rw [Set.mem_singleton_iff.mp he]
  obtain ⟨a, b, q⟩ := enq_silent aag l f hf h.q hd hk hs
  exact ⟨h.eq.trans a, h.aff.trans b, q, h.fr⟩

/-- A silent `guardedSwitchTo` is a silent step; the new current thread is the candidate. -/
theorem gsw_unary (aag : PASA L) (l : L) {σ : State DetExt} (hQ : ChQ aag l σ) (hd : DomSil aag l σ.curDomain) {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) {r : Unit × State DetExt} (hr : r ∈ ((guardedSwitchTo p : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ r.2 ∧ AffectsEquiv aag l σ r.2 ∧ r.2.curThread = p := by
  obtain ⟨hdx, a, mr, ka, e⟩ := guardedSwitchTo_eval hk (hQ.toChIn.swScope hk) hr
  rw [e]
  have hown : ∀ o, σ.archState.armCurrentFpuOwner = some o → Silent aag l o := fun o ho => by
    obtain ⟨tcb, hk', hd'⟩ := hQ.fpu o ho
    exact silent_of_dom hQ.dom hd hk' hd'
  obtain ⟨a1, b1⟩ := swF_self aag l σ mr ka hown
  obtain ⟨a2, b2⟩ := rqMap_silent (aag := aag) (l := l) (σ := swF σ a mr false) (d := x.tcbDomain) (by rw [hdx]; exact hd.1)
    (by rw [hdx]; exact hd.2) x.tcbPriority (tcbSchedDequeue _)
  exact ⟨(a1.trans a2).ctR _, (b1.trans b2).ctR _, rfl⟩

/-- `scheduleChooseNewThread` in a silent domain with time left: `chooseThread` in the same domain. -/
theorem scn_unary (aag : PASA L) (l : L) {σ : State DetExt} (hQ : ChQ aag l σ) (hd : DomSil aag l σ.curDomain) (nz : σ.domainTime ≠ 0)
    {r : Unit × State DetExt} (hr : r ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ r.2 ∧ AffectsEquiv aag l σ r.2 ∧ Silent aag l r.2.curThread ∧ r.2.schedulerAction = .resumeCurThread := by
  unfold scheduleChooseNewThread at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (σ.domainTime, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := (when_memS hy2).resolve_left (fun h => nz h.1)
  rw [e2] at h2
  obtain ⟨c, hc, h3⟩ := bind_mem h2
  have ex : r = ((), { c.2 with schedulerAction := .resumeCurThread }) := h3
  obtain ⟨a, b, s, -⟩ := choose_unary aag l hQ.toChIn hd hc
  rw [ex]
  exact ⟨a.actUpd _, b.schedUpd_any σ.schedulerAction _, s, rfl⟩

theorem CtDom.silent {aag : PASA L} {l : L} {σ : State DetExt} {ct : ObjRef} (hQ : ChQ aag l σ) (hdm : DomSil aag l σ.curDomain) (hc : CtDom σ ct) :
    Silent aag l ct := by
  obtain ⟨x, hk, h | h⟩ := hc
  · rw [h]; exact hQ.idle
  · exact silent_of_dom hQ.dom hdm hk h

theorem Un.whenEnq {aag : PASA L} {l : L} {σ : State DetExt} (hQ : ChQ aag l σ) (hd : aag.DomainsDistinct) {c : ObjRef} {x : Tcb}
    (hk : σ.kheap c = some (.tcb x)) (hs : Silent aag l c) {b : Bool} {e : Unit × State DetExt}
    (he : e ∈ ((NonDet.when (b = true) (tcbSchedAction tcbSchedEnqueue c) : SMonad DetExt Unit) σ).1) : Un aag l σ e.2 := by
  rcases when_memS he with ⟨-, h⟩ | ⟨-, h⟩
  · exact (Un.refl hQ).tsa hd _ (fun _ _ _ hz => enq_sub hz) hk hs h
  · rw [h]; exact Un.refl hQ

theorem app_sub {t z : ObjRef} {q : List ObjRef} (h : z ∈ tcbSchedAppend t q) : z ∈ q ∨ z = t := by
  unfold tcbSchedAppend at h
  split_ifs at h
  · exact Or.inl h
  · rcases List.mem_append.mp h with e | e
    · exact Or.inl e
    · exact Or.inr (List.mem_singleton.mp e)

/-- **The `switchThread` branch in a silent current domain, one run**: a silent step ending with `resumeCurThread` and a silent current thread. -/
theorem sw_unary (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) {σ : State DetExt} {p ct : ObjRef} {b : Bool} (hQ : ChQ aag l σ)
    (hdm : DomSil aag l σ.curDomain) (nz : σ.domainTime ≠ 0) (hp : ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbDomain = σ.curDomain)
    (hc : CtDom σ ct) {r : Unit × State DetExt} (hr : r ∈ ((scheduleSwitchThreadBranch p ct b : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ r.2 ∧ AffectsEquiv aag l σ r.2 ∧ Silent aag l r.2.curThread ∧ r.2.schedulerAction = .resumeCurThread := by
  obtain ⟨xp, hkp0, hdp⟩ := hp
  obtain ⟨xc, hkc, hcd⟩ := hc
  have hsp : Silent aag l p := silent_of_dom hQ.dom hdm hkp0 hdp
  have hsc : Silent aag l ct := CtDom.silent hQ hdm ⟨xc, hkc, hcd⟩
  obtain ⟨e, he, tp, cp, -, -, hout⟩ := sw_split hr
  have U0 : Un aag l σ e.2 := Un.whenEnq hQ hd hkc hsc he
  have hkp : e.2.kheap p = some (.tcb xp) := by rw [U0.fr.1]; exact hkp0
  have fin : ∀ f, (∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) → ∀ r' : Unit × State DetExt,
      r' ∈ ((tcbSchedAction f p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => scheduleChooseNewThread : SMonad DetExt Unit) e.2).1 →
      SchedEq aag σ r'.2 ∧ AffectsEquiv aag l σ r'.2 ∧ Silent aag l r'.2.curThread ∧ r'.2.schedulerAction = .resumeCurThread := by
    intro f hf r' h
    obtain ⟨e1, he1, h1⟩ := bind_mem h
    obtain ⟨e2, he2, h2⟩ := bind_mem h1
    have U1 := U0.tsa hd f hf hkp hsp he1
    have ee2 : e2 = ((), { e1.2 with schedulerAction := .chooseNewThread }) := he2
    have U2 := U1.sa .chooseNewThread
    rw [ee2] at h2
    obtain ⟨a, b', s, sa⟩ := scn_unary aag l U2.q (by show DomSil aag l e1.2.curDomain; rw [U1.fr.2.1]; exact hdm)
      (by show e1.2.domainTime ≠ 0; rw [U1.fr.2.2.1]; exact nz) h2
    exact ⟨U2.eq.trans a, U2.aff.trans b', s, sa⟩
  rcases hout with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact fin _ (fun _ _ _ hz => enq_sub hz) _ h
  · exact fin _ (fun _ _ _ hz => app_sub hz) _ h
  · obtain ⟨e1, he1, h1⟩ := bind_mem h
    obtain ⟨a, b', hct⟩ := gsw_unary aag l U0.q (by rw [U0.fr.2.1]; exact hdm) hkp he1
    have er : r = ((), { e1.2 with schedulerAction := .resumeCurThread }) := h1
    rw [er]
    exact ⟨U0.eq.trans (a.actUpd _), U0.aff.trans (b'.schedUpd_any e.2.schedulerAction _), by show Silent aag l e1.2.curThread; rw [hct]; exact hsp, rfl⟩

/-! ### A readable current domain: both runs take the same branch -/

theorem canRead_of_dom {aag : PASA L} (hd : aag.DomainsDistinct) {d : Domain} (hdr : aag.canReadDomain d) {p : ObjRef}
    (hm : aag.objAbs p ∈ aag.domainAbs d) : aag.canRead p := by
  obtain ⟨l0, e0⟩ := hd d
  obtain ⟨l', hm', hr'⟩ := hdr
  rw [e0] at hm hm'
  show SubjectReads aag.policy aag.subject _
  rw [Set.mem_singleton_iff.mp hm, ← Set.mem_singleton_iff.mp hm']
  exact hr'

theorem tsa_when {σ : State DetExt} {e : Unit × State DetExt} {f : ObjRef → List ObjRef → List ObjRef} {c : ObjRef}
    (h : e ∈ ((tcbSchedAction f c : SMonad DetExt Unit) σ).1) : e ∈ ((NonDet.when (true = true) (tcbSchedAction f c) : SMonad DetExt Unit) σ).1 := by
  unfold NonDet.when
  simpa using h

/-- A readable candidate: `guardedSwitchTo` in lock-step. -/
theorem gsw_rr (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hQs : ChQ aag l s) (hQt : ChQ aag l t)
    {p : ObjRef} {x : Tcb} (hks : s.kheap p = some (.tcb x)) (hkt : t.kheap p = some (.tcb x)) {r r' : Unit × State DetExt}
    (hr : r ∈ ((guardedSwitchTo p : SMonad DetExt Unit) s).1) (hr' : r' ∈ ((guardedSwitchTo p : SMonad DetExt Unit) t).1) :
    SchedEq aag r.2 r'.2 ∧ AffectsEquiv aag l r.2 r'.2 ∧ r.2.curThread = p ∧ r'.2.curThread = p := by
  obtain ⟨-, a, mr, ka, e1⟩ := guardedSwitchTo_eval hks (hQs.toChIn.swScope hks) hr
  obtain ⟨-, a', mr', ka', e2⟩ := guardedSwitchTo_eval hkt (hQt.toChIn.swScope hkt) hr'
  rw [e1, e2]
  unfold gsF
  have hsw := hS.swF (mr := mr) (mr' := mr') ka ka'
  have hAsw := hA.swF (mr := mr) (mr' := mr') ka ka'
  exact ⟨(show SchedEq aag _ _ from fun c0 a0 => (rqMap_equiv (hsw c0 a0) (hAsw.setCA c0 a0) x.tcbDomain x.tcbPriority (tcbSchedDequeue _)).1).ctBoth _ _,
    (hAsw.rqMapA x.tcbDomain x.tcbPriority (tcbSchedDequeue _)).ctBoth _ _, rfl, rfl⟩

theorem ChQ.sa {aag : PASA L} {l : L} {σ : State DetExt} (h : ChQ aag l σ) (a : SchedulerAction) : ChQ aag l { σ with schedulerAction := a } :=
  ⟨h.dom, h.qdom, h.sw, h.fpu, h.idle⟩

/-- **The `switchThread` branch in a readable current domain, two runs**: the decision reads only readable data, so both runs take the same branch. -/
theorem sw_lock (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {s t : State DetExt}
    (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hQs : ChQ aag l s) (hQt : ChQ aag l t) (hidle : s.idleThread = t.idleThread)
    (hdr : aag.canReadDomain s.curDomain) {p ct : ObjRef} {b : Bool} {xp : Tcb} (hps : s.kheap p = some (.tcb xp)) (hdp : xp.tcbDomain = s.curDomain)
    (hcs : CtDom s ct) (hct : CtDom t ct) {x y : Unit × State DetExt}
    (hx : x ∈ ((scheduleSwitchThreadBranch p ct b : SMonad DetExt Unit) s).1) (hy : y ∈ ((scheduleSwitchThreadBranch p ct b : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.schedulerAction = .resumeCurThread ∧ y.2.schedulerAction = .resumeCurThread ∧
      CtOut aag l x.2.curThread y.2.curThread := by
  have hdt : s.curDomain = t.curDomain := (hS 0 .resumeCurThread).curDomain
  have hpr : aag.canRead p := canRead_of_dom hd hdr (hdp ▸ hQs.dom p xp hps)
  have hpt : t.kheap p = some (.tcb xp) := by rw [← kheap_eq_sched hS hpr]; exact hps
  obtain ⟨xc, hkcs, hcd⟩ := hcs
  obtain ⟨xc', hkct, -⟩ := hct
  have hrd : ct ≠ s.idleThread → aag.canRead ct ∧ xc = xc' := fun hne => by
    have hr := canRead_of_dom hd hdr ((hcd.resolve_left hne) ▸ hQs.dom ct xc hkcs)
    have e := kheap_eq_sched hS hr
    rw [hkcs, hkct] at e
    exact ⟨hr, KernelObject.tcb.inj (Option.some.inj e)⟩
  have hcl : (aag.canRead ct ∧ b = b ∧ xc = xc') ∨ Silent aag l ct := by
    by_cases h : ct = s.idleThread
    · exact Or.inr (by rw [h]; exact hQs.idle)
    · exact Or.inl ⟨(hrd h).1, rfl, (hrd h).2⟩
  obtain ⟨e, he, tp, cp, ⟨xq, hkq, htp⟩, hcp, hout⟩ := sw_split hx
  obtain ⟨e', he', tp', cp', ⟨xq', hkq', htp'⟩, hcp', hout'⟩ := sw_split hy
  obtain ⟨a, a', q1, q2, i1, i2⟩ := enq_rr aag l tcbSchedEnqueue (fun _ _ _ hz => enq_sub hz) hS hA hQs hQt hd hkcs hkct hcl he he'
  obtain ⟨f1, f2, f3, -, -⟩ := enq_frame _ hkcs he
  obtain ⟨g1, g2, g3, -, -⟩ := enq_frame _ hkct he'
  have hq1 : xq = xp := KernelObject.tcb.inj (Option.some.inj ((by rw [← f1]; exact hkq : s.kheap p = some (.tcb xq)).symm.trans hps))
  have hq2 : xq' = xp := KernelObject.tcb.inj (Option.some.inj ((by rw [← g1]; exact hkq' : t.kheap p = some (.tcb xq')).symm.trans hpt))
  have hxx : xq' = xq := hq2.trans hq1.symm
  subst hxx
  have htpe : tp = tp' := by rw [htp, htp']
  subst htpe
  have hiE : e.2.idleThread = e'.2.idleThread := f3.trans (hidle.trans g3.symm)
  have hcpe : cp = cp' := by
    rcases hcp with ⟨hi, rfl⟩ | ⟨c1, hn, hk1, rfl⟩ <;> rcases hcp' with ⟨hi', rfl⟩ | ⟨c2, hn', hk2, rfl⟩
    · rfl
    · exact absurd (hi.trans hiE) hn'
    · exact absurd (hi'.trans hiE.symm) hn
    · have hn0 : ct ≠ s.idleThread := fun h => hn (h.trans f3.symm)
      have k1 : s.kheap ct = some (.tcb c1) := by rw [← f1]; exact hk1
      have k2 : t.kheap ct = some (.tcb c2) := by rw [← g1]; exact hk2
      have u1 : c1 = xc := KernelObject.tcb.inj (Option.some.inj (k1.symm.trans hkcs))
      have u2 : c2 = xc' := KernelObject.tcb.inj (Option.some.inj (k2.symm.trans hkct))
      rw [u1, u2, (hrd hn0).2]
  subst hcpe
  have hdd : e.2.curDomain = e'.2.curDomain := by rw [f2, g2]; exact hdt
  have hrq : e.2.readyQueues e.2.curDomain = e'.2.readyQueues e.2.curDomain := by
    obtain ⟨l', hm, hr'⟩ := (show aag.canReadDomain e.2.curDomain by rw [f2]; exact hdr)
    exact ((a 0 .resumeCurThread).states l' hr').readyQueues _ ⟨l', hm, rfl⟩
  have hC : ((ct ≠ e.2.idleThread → tp < cp) ∧ ¬ isHighestPrio e.2.curDomain tp e.2) ↔
      ((ct ≠ e'.2.idleThread → tp < cp) ∧ ¬ isHighestPrio e'.2.curDomain tp e'.2) := by
    have hh : isHighestPrio e.2.curDomain tp e.2 ↔ isHighestPrio e'.2.curDomain tp e'.2 := by
      rw [← hdd]; unfold isHighestPrio; rw [hrq]
    rw [hiE, hh]
  have fin : ∀ f : ObjRef → List ObjRef → List ObjRef, (∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) → ∀ r r' : Unit × State DetExt,
      r ∈ ((tcbSchedAction f p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => scheduleChooseNewThread : SMonad DetExt Unit) e.2).1 →
      r' ∈ ((tcbSchedAction f p >>= fun _ => setSchedulerAction .chooseNewThread >>= fun _ => scheduleChooseNewThread : SMonad DetExt Unit) e'.2).1 →
      SchedEq aag r.2 r'.2 ∧ AffectsEquiv aag l r.2 r'.2 ∧ r.2.schedulerAction = .resumeCurThread ∧ r'.2.schedulerAction = .resumeCurThread ∧
        CtOut aag l r.2.curThread r'.2.curThread := by
    intro f hf r r' h h'
    obtain ⟨m, hm, h1⟩ := bind_mem h
    obtain ⟨m2, hm2, h2⟩ := bind_mem h1
    obtain ⟨m', hm', h1'⟩ := bind_mem h'
    obtain ⟨m2', hm2', h2'⟩ := bind_mem h1'
    obtain ⟨ua, ub, uq1, uq2, ui1, ui2⟩ := enq_rr aag l f hf a a' q1 q2 hd hkq hkq' (Or.inl ⟨hpr, rfl, rfl⟩) (tsa_when hm) (tsa_when hm')
    have em : m2 = ((), { m.2 with schedulerAction := .chooseNewThread }) := hm2
    have em' : m2' = ((), { m'.2 with schedulerAction := .chooseNewThread }) := hm2'
    rw [em] at h2
    rw [em'] at h2'
    dsimp only at h2 h2'
    obtain ⟨v1, v2, v3, v4, v5, -⟩ := scn_rr aag l ((ua.actUpd .chooseNewThread).symm.actUpd .chooseNewThread).symm (ub.schedUpd_any .chooseNewThread .chooseNewThread) (uq1.sa _).toChIn (uq2.sa _).toChIn hd hcls
      (ui1.trans (hiE.trans ui2.symm)) h2 h2'
    exact ⟨v1, v2, v4, v5, v3⟩
  rcases hout with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases hout' with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · exact fin _ (fun _ _ _ hz => enq_sub hz) _ _ h3 k3
  · exact absurd (hC.1 ⟨h1, h2⟩) k1
  · exact absurd (hC.1 ⟨h1, h2⟩) k1
  · exact absurd (hC.2 ⟨k1, k2⟩) h1
  · exact fin _ (fun _ _ _ hz => app_sub hz) _ _ h3 k3
  · exact absurd h2 k2
  · exact absurd (hC.2 ⟨k1, k2⟩) h1
  · exact absurd k2 h2
  · obtain ⟨m, hm, h4⟩ := bind_mem h3
    obtain ⟨m', hm', k4⟩ := bind_mem k3
    obtain ⟨s1, s2, c1, c2⟩ := gsw_rr aag l a a' q1 q2 hkq hkq' hm hm'
    have er : x = ((), { m.2 with schedulerAction := .resumeCurThread }) := h4
    have er' : y = ((), { m'.2 with schedulerAction := .resumeCurThread }) := k4
    rw [er, er']
    exact ⟨((s1.actUpd .resumeCurThread).symm.actUpd .resumeCurThread).symm, s2.schedUpd_any .resumeCurThread .resumeCurThread, rfl, rfl, by
      show CtOut aag l m.2.curThread m'.2.curThread
      rw [c1, c2]; exact Or.inl ⟨rfl, Or.inl hpr⟩⟩

/-! ### The full `schedule` -/

/-- [S] What the dispatch needs after `checkDomainTime`: the current thread, the queues, the candidate (in the current domain), and that differing actions
only occur in a silent domain with time left. -/
structure ArmPreF (aag : PASA L) (l : L) (u v : State DetExt) : Prop where
  ct : CtOut aag l u.curThread v.curThread
  qs : ChQ aag l u
  qt : ChQ aag l v
  idle : u.idleThread = v.idleThread
  cur : ∃ (xs xt : Tcb), u.kheap u.curThread = some (.tcb xs) ∧ v.kheap u.curThread = some (.tcb xt) ∧
    ((aag.canRead u.curThread ∧ schedulable u.curThread u = schedulable u.curThread v ∧ xs = xt) ∨ Silent aag l u.curThread)
  bb : schedulable u.curThread u = schedulable u.curThread v
  cds : CtDom u u.curThread
  cdt : CtDom v v.curThread
  sw : ∀ p, u.schedulerAction = .switchThread p → ∃ x, u.kheap p = some (.tcb x) ∧ x.tcbDomain = u.curDomain
  swt : ∀ p, v.schedulerAction = .switchThread p → ∃ x, v.kheap p = some (.tcb x) ∧ x.tcbDomain = v.curDomain
  nz : (u.schedulerAction ≠ v.schedulerAction ∨ ∃ p, u.schedulerAction = .switchThread p) → u.domainTime ≠ 0
  diff : u.schedulerAction ≠ v.schedulerAction → DomSil aag l u.curDomain

theorem armK_split {σ : State DetExt} {x : Unit × State DetExt} {ct : ObjRef} {b : Bool} {act : SchedulerAction}
    (hx : x ∈ (armK (fun _ => scAndTimer) ct b act σ).1) :
    ∃ z ∈ (armK (fun _ => pure ()) ct b act σ).1, x ∈ ((scAndTimer : SMonad DetExt Unit) z.2).1 := by
  cases act with
  | resumeCurThread => exact ⟨((), σ), Set.mem_singleton _, hx⟩
  | chooseNewThread =>
    obtain ⟨e, he, h1⟩ := bind_mem hx
    obtain ⟨f, hf, h2⟩ := bind_mem h1
    exact ⟨f, ⟨e, he, f, hf, rfl⟩, h2⟩
  | switchThread p =>
    obtain ⟨f, hf, h2⟩ := bind_mem hx
    exact ⟨f, ⟨f, hf, rfl⟩, h2⟩

/-- The dispatch of one run in a silent domain with time left: a silent step ending with `resumeCurThread`. -/
theorem arm_unary (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) {σ : State DetExt} (hQ : ChQ aag l σ) (hdm : DomSil aag l σ.curDomain)
    (nz : σ.domainTime ≠ 0) (hc : CtDom σ σ.curThread)
    (hsw : ∀ p, σ.schedulerAction = .switchThread p → ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbDomain = σ.curDomain) {z : Unit × State DetExt}
    (hz : z ∈ (armK (fun _ => pure ()) σ.curThread (schedulable σ.curThread σ) σ.schedulerAction σ).1) :
    SchedEq aag σ z.2 ∧ AffectsEquiv aag l σ z.2 ∧ Silent aag l z.2.curThread ∧ z.2.schedulerAction = .resumeCurThread := by
  have hcs := CtDom.silent hQ hdm hc
  obtain ⟨xc, hkc, -⟩ := id hc
  cases hca : σ.schedulerAction with
  | resumeCurThread =>
    rw [hca] at hz
    have ez : z = ((), σ) := hz
    subst ez
    exact ⟨SchedEq.refl _ _, AffectsEquiv.refl _ _ _, hcs, hca⟩
  | chooseNewThread =>
    rw [hca] at hz
    obtain ⟨e, he, h1⟩ := bind_mem hz
    obtain ⟨f, hf, h2⟩ := bind_mem h1
    have ez : z = f := h2
    subst ez
    have U0 := Un.whenEnq hQ hd hkc hcs he
    obtain ⟨a, b, s', sa⟩ := scn_unary aag l U0.q (by rw [U0.fr.2.1]; exact hdm) (by rw [U0.fr.2.2.1]; exact nz) hf
    exact ⟨U0.eq.trans a, U0.aff.trans b, s', sa⟩
  | switchThread p =>
    rw [hca] at hz
    obtain ⟨f, hf, h2⟩ := bind_mem hz
    have ez : z = f := h2
    subst ez
    exact sw_unary aag l hd hQ hdm nz (hsw p hca) hc hf

/-- **The dispatch in two runs**: lock-step for equal actions (`resume`, `chooseNewThread`, `switchThread` in a readable domain), a silent step per run otherwise. -/
theorem arm_rr (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {u v : State DetExt}
    (hR : SchedRel aag l u v) (P : ArmPreF aag l u v) {z z' : Unit × State DetExt}
    (hz : z ∈ (armK (fun _ => pure ()) u.curThread (schedulable u.curThread u) u.schedulerAction u).1)
    (hz' : z' ∈ (armK (fun _ => pure ()) v.curThread (schedulable v.curThread v) v.schedulerAction v).1) :
    SchedEq aag z.2 z'.2 ∧ AffectsEquiv aag l z.2 z'.2 ∧ z.2.schedulerAction = .resumeCurThread ∧ z'.2.schedulerAction = .resumeCurThread ∧
      CtOut aag l z.2.curThread z'.2.curThread := by
  have hdc : u.curDomain = v.curDomain := (hR.eq 0 .resumeCurThread).curDomain
  have hdt : u.domainTime = v.domainTime := (hR.eq 0 .resumeCurThread).domainTime
  have un : DomSil aag l u.curDomain → u.domainTime ≠ 0 → SchedEq aag z.2 z'.2 ∧ AffectsEquiv aag l z.2 z'.2 ∧ z.2.schedulerAction = .resumeCurThread ∧
      z'.2.schedulerAction = .resumeCurThread ∧ CtOut aag l z.2.curThread z'.2.curThread := fun hdm nz => by
    obtain ⟨a, b, s1, sa⟩ := arm_unary aag l hd P.qs hdm nz P.cds P.sw hz
    obtain ⟨a', b', s2, sa'⟩ := arm_unary aag l hd P.qt (by rw [← hdc]; exact hdm) (by rw [← hdt]; exact nz) P.cdt P.swt hz'
    exact ⟨(a.symm.trans hR.eq).trans a', (b.symm.trans hR.aff).trans b', sa, sa', Or.inr ⟨s1, s2⟩⟩
  by_cases hs : u.schedulerAction = v.schedulerAction
  · cases hca : u.schedulerAction with
    | resumeCurThread =>
      have hda : v.schedulerAction = .resumeCurThread := hs ▸ hca
      rw [hca] at hz
      rw [hda] at hz'
      have ez : z = ((), u) := hz
      have ez' : z' = ((), v) := hz'
      subst ez ez'
      exact ⟨hR.eq, hR.aff, hca, hda, P.ct⟩
    | chooseNewThread =>
      have hda : v.schedulerAction = .chooseNewThread := hs ▸ hca
      rw [hca] at hz
      rw [hda] at hz'
      obtain ⟨e, he, h1⟩ := bind_mem hz
      obtain ⟨f, hf, h2⟩ := bind_mem h1
      obtain ⟨e', he', h1'⟩ := bind_mem hz'
      obtain ⟨g, hg, h2'⟩ := bind_mem h1'
      have ez : z = f := h2
      have ez' : z' = g := h2'
      subst ez ez'
      rw [← hR.ct] at he'
      obtain ⟨xs, xt, hks, hkt, hcl⟩ := P.cur
      obtain ⟨f1, f2, ct, sa1, sa2⟩ := choose_arm_rr aag l hR.eq hR.aff P.qs P.qt hd hcls P.idle hks hkt hcl he he' hf hg
      exact ⟨f1, f2, sa1, sa2, ct⟩
    | switchThread p =>
      have hda : v.schedulerAction = .switchThread p := hs ▸ hca
      rcases hcls u.curDomain with hr | hsil
      · rw [hca] at hz
        rw [hda] at hz'
        obtain ⟨f, hf, h2⟩ := bind_mem hz
        obtain ⟨g, hg, h2'⟩ := bind_mem hz'
        have ez : z = f := h2
        have ez' : z' = g := h2'
        subst ez ez'
        rw [← hR.ct, ← P.bb] at hg
        obtain ⟨xp, hps, hdp⟩ := P.sw p hca
        exact sw_lock aag l hd hcls hR.eq hR.aff P.qs P.qt P.idle hr hps hdp P.cds (by rw [hR.ct]; exact P.cdt) hf hg
      · exact un hsil (P.nz (Or.inr ⟨p, hca⟩))
  · exact un (P.diff hs) (P.nz (Or.inl hs))

/-- **`schedule` in two runs** (Slice C): `SchedEq`, `AffectsEquiv`, `resumeCurThread` in both runs and an equal readable-or-silent (or both silent) current thread. -/
theorem schedule_rr (aag : PASA L) (l : L) {s t : State DetExt} (hR : AwRel aag l s t) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hChk : ∀ u ∈ ((awaken : SMonad DetExt Unit) s).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) t).1, ChkPre aag l u.2 v.2)
    (hArm : ∀ u ∈ ((awaken : SMonad DetExt Unit) s).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) t).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, ArmPreF aag l u'.2 v'.2)
    (hSc : ∀ u ∈ ((awaken : SMonad DetExt Unit) s).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) t).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1, ScPre aag l z.2 z'.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((schedule : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedule : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.schedulerAction = .resumeCurThread ∧ y.2.schedulerAction = .resumeCurThread ∧
      CtOut aag l x.2.curThread y.2.curThread := by
  obtain ⟨a, ha, c, hc, h⟩ := schedule_split hx
  obtain ⟨b, hb, d, hdd, h'⟩ := schedule_split hy
  have hAw := awaken_rr aag l hR hd ha hb
  obtain ⟨c1, c2, c3, c4⟩ := hChk a ha b hb
  have hRc := checkDomainTime_rr aag l hAw.toSchedRel c1 c2 hd c3 c4 hc hdd
  obtain ⟨z, hz, hxz⟩ := armK_split h
  obtain ⟨z', hz', hxz'⟩ := armK_split h'
  obtain ⟨e1, e2, e4, e5, e3⟩ := arm_rr aag l hd hcls hRc (hArm a ha b hb c hc d hdd) hz hz'
  obtain ⟨xs, xt, scp, scp', k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hSc a ha b hb c hc d hdd z hz z' hz'
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := scAndTimer_rr aag l e1 e2 k1 k2 k3 k4 k5 k6 k7 k8 k9 hxz hxz'
  exact ⟨r1, r2, r5.trans e4, r6.trans e5, by rw [r3, r4]; exact e3⟩

end

end Fl4ProofsA64.P4
