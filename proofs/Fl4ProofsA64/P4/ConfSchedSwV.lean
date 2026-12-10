/-
P4 (DESIGN.md §9), confidentiality **C10-V5, lower half S1: the `switchThread` branch with VCPUs, one run and the lock-step switch**.
The `ConfSchedSw` steps over `ChQV`: `sw_unaryV` (silent current domain) and `gsw_rrV` (readable candidate, with `VRel`). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedSw
import Fl4ProofsA64.P4.ConfSchedMainV

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

theorem ChQV.sa {aag : PASA L} {l : L} {σ : State DetExt} (h : ChQV aag l σ) (a : SchedulerAction) : ChQV aag l { σ with schedulerAction := a } :=
  ⟨h.dom, h.qdom, h.v.frame rfl rfl rfl rfl, h.fpu, h.idle⟩

/-- A run so far: `SchedEq`/`AffectsEquiv` to its start `σ0`, the queue and VCPU invariants and the unchanged frame. -/
structure UnV (aag : PASA L) (l : L) (σ0 σ : State DetExt) : Prop where
  eq : SchedEq aag σ0 σ
  aff : AffectsEquiv aag l σ0 σ
  q : ChQV aag l σ
  fr : σ.kheap = σ0.kheap ∧ σ.curDomain = σ0.curDomain ∧ σ.domainTime = σ0.domainTime ∧ σ.idleThread = σ0.idleThread

theorem UnV.refl {aag : PASA L} {l : L} {σ : State DetExt} (h : ChQV aag l σ) : UnV aag l σ σ := ⟨SchedEq.refl _ _, AffectsEquiv.refl _ _ _, h, rfl, rfl, rfl, rfl⟩

theorem UnV.sa {aag : PASA L} {l : L} {σ0 σ : State DetExt} (h : UnV aag l σ0 σ) (a : SchedulerAction) : UnV aag l σ0 { σ with schedulerAction := a } :=
  ⟨h.eq.actUpd a, h.aff.schedUpd_any σ0.schedulerAction a, h.q.sa a, h.fr⟩

/-- A silent `tcbSchedAction` is a silent step. -/
theorem UnV.tsa {aag : PASA L} {l : L} {σ0 σ : State DetExt} (h : UnV aag l σ0 σ) (hd : aag.DomainsDistinct) (f : ObjRef → List ObjRef → List ObjRef)
    (hf : ∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) {c : ObjRef} {x : Tcb} (hk : σ.kheap c = some (.tcb x)) (hs : Silent aag l c)
    {e : Unit × State DetExt} (he : e ∈ ((tcbSchedAction f c : SMonad DetExt Unit) σ).1) : UnV aag l σ0 e.2 := by
  rw [tcbSchedAction_eq _ hk] at he
  rw [Set.mem_singleton_iff.mp he]
  obtain ⟨a, b, q⟩ := enq_silentV aag l f hf h.q hd hk hs
  exact ⟨h.eq.trans a, h.aff.trans b, q, h.fr⟩

/-- A silent `guardedSwitchTo` is a silent step; the new current thread is the candidate. -/
theorem gsw_unaryV (aag : PASA L) (l : L) {σ : State DetExt} (hQ : ChQV aag l σ) (hdm : DomSil aag l σ.curDomain) {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) {r : Unit × State DetExt} (hr : r ∈ ((guardedSwitchTo p : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ r.2 ∧ AffectsEquiv aag l σ r.2 ∧ r.2.curThread = p := by
  obtain ⟨hdx, z, hz, e⟩ := guardedSwitchToV_eval hk hr
  rw [e]
  obtain ⟨a1, b1⟩ := v5_switchSil hQ.v hQ.fpu hQ.dom hdm hk hdx hz
  obtain ⟨a2, b2⟩ := rqMap_silent (aag := aag) (l := l) (σ := z.2) (d := x.tcbDomain) (by rw [hdx]; exact hdm.1)
    (by rw [hdx]; exact hdm.2) x.tcbPriority (tcbSchedDequeue p)
  exact ⟨(a1.sched.trans a2).ctR _, (b1.trans b2).ctR _, rfl⟩

/-- `scheduleChooseNewThread` in a silent domain with time left: `chooseThread` in the same domain. -/
theorem scn_unaryV (aag : PASA L) (l : L) {σ : State DetExt} (hQ : ChQV aag l σ) (hd : DomSil aag l σ.curDomain) (nz : σ.domainTime ≠ 0)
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
  obtain ⟨a, b, s, -⟩ := choose_unaryV aag l hQ.toChInV hd hc
  rw [ex]
  exact ⟨a.actUpd _, b.schedUpd_any σ.schedulerAction _, s, rfl⟩

theorem CtDom.silentV {aag : PASA L} {l : L} {σ : State DetExt} {ct : ObjRef} (hQ : ChQV aag l σ) (hdm : DomSil aag l σ.curDomain) (hc : CtDom σ ct) :
    Silent aag l ct := by
  obtain ⟨x, hk, h | h⟩ := hc
  · rw [h]; exact hQ.idle
  · exact silent_of_dom hQ.dom hdm hk h

theorem UnV.whenEnq {aag : PASA L} {l : L} {σ : State DetExt} (hQ : ChQV aag l σ) (hd : aag.DomainsDistinct) {c : ObjRef} {x : Tcb}
    (hk : σ.kheap c = some (.tcb x)) (hs : Silent aag l c) {b : Bool} {e : Unit × State DetExt}
    (he : e ∈ ((NonDet.when (b = true) (tcbSchedAction tcbSchedEnqueue c) : SMonad DetExt Unit) σ).1) : UnV aag l σ e.2 := by
  rcases when_memS he with ⟨-, h⟩ | ⟨-, h⟩
  · exact (UnV.refl hQ).tsa hd _ (fun _ _ _ hz => enq_sub hz) hk hs h
  · rw [h]; exact UnV.refl hQ

/-- **The `switchThread` branch in a silent current domain, one run**: a silent step ending with `resumeCurThread` and a silent current thread. -/
theorem sw_unaryV (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) {σ : State DetExt} {p ct : ObjRef} {b : Bool} (hQ : ChQV aag l σ)
    (hdm : DomSil aag l σ.curDomain) (nz : σ.domainTime ≠ 0) (hp : ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbDomain = σ.curDomain)
    (hc : CtDom σ ct) {r : Unit × State DetExt} (hr : r ∈ ((scheduleSwitchThreadBranch p ct b : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ r.2 ∧ AffectsEquiv aag l σ r.2 ∧ Silent aag l r.2.curThread ∧ r.2.schedulerAction = .resumeCurThread := by
  obtain ⟨xp, hkp0, hdp⟩ := hp
  obtain ⟨xc, hkc, hcd⟩ := hc
  have hsp : Silent aag l p := silent_of_dom hQ.dom hdm hkp0 hdp
  have hsc : Silent aag l ct := CtDom.silentV hQ hdm ⟨xc, hkc, hcd⟩
  obtain ⟨e, he, tp, cp, -, -, hout⟩ := sw_split hr
  have U0 : UnV aag l σ e.2 := UnV.whenEnq hQ hd hkc hsc he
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
    obtain ⟨a, b', s, sa⟩ := scn_unaryV aag l U2.q (by show DomSil aag l e1.2.curDomain; rw [U1.fr.2.1]; exact hdm)
      (by show e1.2.domainTime ≠ 0; rw [U1.fr.2.2.1]; exact nz) h2
    exact ⟨U2.eq.trans a, U2.aff.trans b', s, sa⟩
  rcases hout with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact fin _ (fun _ _ _ hz => enq_sub hz) _ h
  · exact fin _ (fun _ _ _ hz => app_sub hz) _ h
  · obtain ⟨e1, he1, h1⟩ := bind_mem h
    obtain ⟨a, b', hct⟩ := gsw_unaryV aag l U0.q (by rw [U0.fr.2.1]; exact hdm) hkp he1
    have er : r = ((), { e1.2 with schedulerAction := .resumeCurThread }) := h1
    rw [er]
    exact ⟨U0.eq.trans (a.actUpd _), U0.aff.trans (b'.schedUpd_any e.2.schedulerAction _), by show Silent aag l e1.2.curThread; rw [hct]; exact hsp, rfl⟩

/-- A readable candidate: `guardedSwitchTo` in lock-step. -/
theorem gsw_rrV (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hQs : ChQV aag l s)
    (hQt : ChQV aag l t) (hV : VRel aag s t) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {p : ObjRef} {x : Tcb} (hks : s.kheap p = some (.tcb x)) (hkt : t.kheap p = some (.tcb x)) {r r' : Unit × State DetExt}
    (hr : r ∈ ((guardedSwitchTo p : SMonad DetExt Unit) s).1) (hr' : r' ∈ ((guardedSwitchTo p : SMonad DetExt Unit) t).1) :
    SchedEq aag r.2 r'.2 ∧ AffectsEquiv aag l r.2 r'.2 ∧ r.2.curThread = p ∧ r'.2.curThread = p := by
  obtain ⟨hd1, z1, hz1, e1⟩ := guardedSwitchToV_eval hks hr
  obtain ⟨hd2, z2, hz2, e2⟩ := guardedSwitchToV_eval hkt hr'
  obtain ⟨hsw, hAsw⟩ := archSwitchToThreadV_rr hS hA hQs.v hQt.v hV hQs.fpu hQt.fpu hQs.dom hQt.dom hd hcls hks hkt (Or.inl rfl) hd1 hd2 hz1 hz2
  rw [e1, e2]
  exact ⟨(show SchedEq aag _ _ from fun c0 a0 => (rqMap_equiv (hsw c0 a0) (hAsw.setCA c0 a0) x.tcbDomain x.tcbPriority (tcbSchedDequeue _)).1).ctBoth _ _,
    (hAsw.rqMapA x.tcbDomain x.tcbPriority (tcbSchedDequeue _)).ctBoth _ _, rfl, rfl⟩

end

end Fl4ProofsA64.P4
