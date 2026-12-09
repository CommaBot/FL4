/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the scheduler dispatch of one run in a silent domain** (port of the A64 `arm_unaryV`,
`sw_unaryV`, `scn_unaryV`). With a silent current domain and domain time left, every scheduler action (`resumeCurThread`,
`chooseNewThread`, `switchThread`) is invisible: the run is `SchedEqX` / `AffectsEquivX` to its own start, ends on a silent current thread
with `resumeCurThread`.

Premises, single-state: `ChQX`, `xsev_CtDom` (the current thread is the idle thread or a thread of the current domain), a switch candidate of
the current domain. [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfSchedMainX
import Fl4Proofs.P4.ConfSchedSwitchThreadX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The thread is the idle thread or a thread of the current domain. -/
def xsev_CtDom (σ : State DetExt) (c : ObjRef) : Prop :=
  ∃ x, σ.kheap c = some (.tcb x) ∧ (c = σ.idleThread ∨ x.tcbDomain = σ.curDomain)

theorem xsev_CtDom.silent {aag : PASX L} {l : L} {σ : State DetExt} {c : ObjRef} (h : xsev_CtDom σ c) (hQ : ChQX aag l σ)
    (hd : DomSilX aag l σ.curDomain) : SilentX aag l c := by
  obtain ⟨x, hk, e | e⟩ := h
  · rw [e]; exact hQ.idle
  · exact silent_of_domX hQ.dom hd hk e

/-- A silent run from `σ0` as far as `σ`. -/
structure xsev_Un (aag : PASX L) (l : L) (σ0 σ : State DetExt) : Prop where
  eq : SchedEqX aag σ0 σ
  aff : AffectsEquivX aag l σ0 σ
  q : ChQX aag l σ
  fr : σ.kheap = σ0.kheap ∧ σ.curDomain = σ0.curDomain ∧ σ.domainTime = σ0.domainTime

theorem xsev_Un.refl {aag : PASX L} {l : L} {σ : State DetExt} (h : ChQX aag l σ) : xsev_Un aag l σ σ :=
  ⟨SchedEqX.refl _ _, AffectsEquivX.refl _ _ _, h, rfl, rfl, rfl⟩

theorem xsev_Un.sa {aag : PASX L} {l : L} {σ0 σ : State DetExt} (h : xsev_Un aag l σ0 σ) (a : SchedulerAction) :
    xsev_Un aag l σ0 { σ with schedulerAction := a } :=
  ⟨h.eq.actUpd σ0.schedulerAction a σ0.reprogramTimer σ.reprogramTimer,
    h.aff.actUpd σ0.schedulerAction a σ0.reprogramTimer σ.reprogramTimer, ⟨h.q.dom, h.q.qdom, h.q.fpu, h.q.idle⟩, h.fr⟩

theorem xsev_Un.queue {aag : PASX L} {l : L} {σ0 σ : State DetExt} (h : xsev_Un aag l σ0 σ) (hd : aag.DomainsDistinct)
    (f : ObjRef → List ObjRef → List ObjRef) (hf : ∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) {c : ObjRef} {x : Tcb}
    (hk : σ.kheap c = some (.tcb x)) (hs : SilentX aag l c) {e : Unit × State DetExt}
    (he : e ∈ ((tcbSchedAction f c : SMonad DetExt Unit) σ).1) : xsev_Un aag l σ0 e.2 := by
  rw [tcbSchedAction_eqZ _ hk] at he
  rw [Set.mem_singleton_iff.mp he]
  obtain ⟨a, b, q⟩ := enq_silentX aag l f hf h.q hd hk hs
  exact ⟨h.eq.trans a, h.aff.trans b, q, h.fr⟩

theorem xsev_Un.whenEnq {aag : PASX L} {l : L} {σ : State DetExt} (hQ : ChQX aag l σ) (hd : aag.DomainsDistinct) {c : ObjRef} {x : Tcb}
    (hk : σ.kheap c = some (.tcb x)) (hs : SilentX aag l c) {b : Bool} {e : Unit × State DetExt}
    (he : e ∈ ((NonDet.when (b = true) (tcbSchedAction tcbSchedEnqueue c) : SMonad DetExt Unit) σ).1) : xsev_Un aag l σ e.2 := by
  unfold NonDet.when at he
  split_ifs at he
  · exact (xsev_Un.refl hQ).queue hd _ (fun _ _ _ hz => enq_sub hz) hk hs he
  · rw [pure_mem he]; exact xsev_Un.refl hQ

/-- `scheduleChooseNewThread` of one run in a silent domain with time left. -/
theorem xsev_scn [X86HwP] (aag : PASX L) (l : L) {σ : State DetExt} (hQ : ChQX aag l σ) (hd : DomSilX aag l σ.curDomain)
    (nz : σ.domainTime ≠ 0) {r : Unit × State DetExt} (hr : r ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) σ).1) :
    SchedEqX aag σ r.2 ∧ AffectsEquivX aag l σ r.2 ∧ SilentX aag l r.2.curThread ∧ r.2.schedulerAction = .resumeCurThread := by
  unfold scheduleChooseNewThread at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (σ.domainTime, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = ((), σ) := by
    unfold NonDet.when at hy2
    rw [if_neg nz] at hy2
    exact pure_mem hy2
  rw [e2] at h2
  obtain ⟨c, hc, h3⟩ := bind_mem h2
  have ex : r = ((), { c.2 with schedulerAction := .resumeCurThread }) := h3
  obtain ⟨a, b, s, -⟩ := choose_unaryX aag l hQ.toChInX hd hc
  rw [ex]
  exact ⟨a.trans ((SchedEqX.refl aag c.2).actUpd c.2.schedulerAction .resumeCurThread c.2.reprogramTimer c.2.reprogramTimer),
    b.trans ((AffectsEquivX.refl aag l c.2).actUpd c.2.schedulerAction .resumeCurThread c.2.reprogramTimer c.2.reprogramTimer),
    s, rfl⟩

/-- `guardedSwitchTo` a thread of a silent current domain. -/
theorem xsev_gsw [X86HwP] (aag : PASX L) (l : L) {σ : State DetExt} (hQ : ChQX aag l σ) (hd : DomSilX aag l σ.curDomain) {p : ObjRef}
    {x : Tcb} (hk : σ.kheap p = some (.tcb x)) {r : Unit × State DetExt} (hr : r ∈ ((guardedSwitchTo p : SMonad DetExt Unit) σ).1) :
    SchedEqX aag σ r.2 ∧ AffectsEquivX aag l σ r.2 ∧ r.2.curThread = p := by
  obtain ⟨hdx, z, hz, e⟩ := guardedSwitchTo_evalX hk hr
  have hs := silent_of_domX hQ.dom hd hk hdx
  obtain ⟨a1, b1⟩ := arch_silentX aag l hQ.toChInX hd hk hs hz
  obtain ⟨a2, b2⟩ := rqMap_silent (aag := aag) (l := l) (σ := z.2) (d := x.tcbDomain) (by rw [hdx]; exact hd.1)
    (by rw [hdx]; exact hd.2) x.tcbPriority (tcbSchedDequeue p)
  rw [e]
  exact ⟨(a1.sched.trans a2).ctR _, (b1.trans b2).ctR _, rfl⟩

/-- The `switchThread` branch of one run in a silent domain with time left. -/
theorem xsev_sw [X86HwP] (aag : PASX L) (l : L) (hdd : aag.DomainsDistinct) {σ : State DetExt} {p ct : ObjRef} {b : Bool}
    (hQ : ChQX aag l σ) (hd : DomSilX aag l σ.curDomain) (nz : σ.domainTime ≠ 0)
    (hp : ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbDomain = σ.curDomain) (hc : xsev_CtDom σ ct) {r : Unit × State DetExt}
    (hr : r ∈ ((scheduleSwitchThreadBranch p ct b : SMonad DetExt Unit) σ).1) :
    SchedEqX aag σ r.2 ∧ AffectsEquivX aag l σ r.2 ∧ SilentX aag l r.2.curThread ∧ r.2.schedulerAction = .resumeCurThread := by
  obtain ⟨xp, hkp0, hdp⟩ := hp
  have hsp : SilentX aag l p := silent_of_domX hQ.dom hd hkp0 hdp
  have hsc : SilentX aag l ct := hc.silent hQ hd
  obtain ⟨xc, hkc, -⟩ := hc
  obtain ⟨e, he, hout⟩ := xss_cases hkc hkp0 hr
  have U0 := xsev_Un.whenEnq hQ hdd hkc hsc he
  have hkp : e.2.kheap p = some (.tcb xp) := by rw [U0.fr.1]; exact hkp0
  have fin : ∀ f, (∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) → ∀ r' : Unit × State DetExt, r' ∈ ((xssRequeue f p) e.2).1 →
      SchedEqX aag σ r'.2 ∧ AffectsEquivX aag l σ r'.2 ∧ SilentX aag l r'.2.curThread ∧ r'.2.schedulerAction = .resumeCurThread := by
    intro f hf r' h
    unfold xssRequeue at h
    obtain ⟨e1, he1, h1⟩ := bind_mem h
    obtain ⟨e2, he2, h2⟩ := bind_mem h1
    have U1 := U0.queue hdd f hf hkp hsp he1
    have ee2 : e2 = ((), { e1.2 with schedulerAction := .chooseNewThread }) := he2
    have U2 := U1.sa .chooseNewThread
    rw [ee2] at h2
    obtain ⟨a, b', s, sa⟩ := xsev_scn aag l U2.q (by show DomSilX aag l e1.2.curDomain; rw [U1.fr.2.1]; exact hd)
      (by show e1.2.domainTime ≠ 0; rw [U1.fr.2.2]; exact nz) h2
    exact ⟨U2.eq.trans a, U2.aff.trans b', s, sa⟩
  rcases hout with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact fin _ (fun _ _ _ hz => enq_sub hz) _ h
  · exact fin _ (fun _ _ _ hz => xss_append_sub hz) _ h
  · unfold xssSwitch at h
    obtain ⟨e1, he1, h1⟩ := bind_mem h
    obtain ⟨a, b', hct⟩ := xsev_gsw aag l U0.q (by rw [U0.fr.2.1]; exact hd) hkp he1
    have er : r = ((), { e1.2 with schedulerAction := .resumeCurThread }) := h1
    rw [er]
    exact ⟨(U0.eq.trans a).trans ((SchedEqX.refl aag e1.2).actUpd e1.2.schedulerAction .resumeCurThread e1.2.reprogramTimer
        e1.2.reprogramTimer), (U0.aff.trans b').trans ((AffectsEquivX.refl aag l e1.2).actUpd e1.2.schedulerAction .resumeCurThread
        e1.2.reprogramTimer e1.2.reprogramTimer), by show SilentX aag l e1.2.curThread; rw [hct]; exact hsp, rfl⟩

/-- **The dispatch of one run in a silent domain with time left**, every scheduler action. -/
theorem xsev_arm_unary [X86HwP] (aag : PASX L) (l : L) (hdd : aag.DomainsDistinct) {σ : State DetExt} (hQ : ChQX aag l σ)
    (hd : DomSilX aag l σ.curDomain) (nz : σ.domainTime ≠ 0) (hc : xsev_CtDom σ σ.curThread)
    (hsw : ∀ p, σ.schedulerAction = .switchThread p → ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbDomain = σ.curDomain)
    {z : Unit × State DetExt}
    (hz : z ∈ (armK (fun _ => pure ()) σ.curThread (schedulable σ.curThread σ) σ.schedulerAction σ).1) :
    SchedEqX aag σ z.2 ∧ AffectsEquivX aag l σ z.2 ∧ SilentX aag l z.2.curThread ∧ z.2.schedulerAction = .resumeCurThread := by
  have hcs := hc.silent hQ hd
  obtain ⟨xc, hkc, -⟩ := id hc
  cases hca : σ.schedulerAction with
  | resumeCurThread =>
    rw [hca] at hz
    have ez : z = ((), σ) := hz
    rw [ez]
    exact ⟨SchedEqX.refl _ _, AffectsEquivX.refl _ _ _, hcs, hca⟩
  | chooseNewThread =>
    rw [hca] at hz
    obtain ⟨e, he, h1⟩ := bind_mem hz
    obtain ⟨f, hf, h2⟩ := bind_mem h1
    have ez : z = f := h2
    rw [ez]
    have U0 := xsev_Un.whenEnq hQ hdd hkc hcs he
    obtain ⟨a, b, s, sa⟩ := xsev_scn aag l U0.q (by rw [U0.fr.2.1]; exact hd) (by rw [U0.fr.2.2]; exact nz) hf
    exact ⟨U0.eq.trans a, U0.aff.trans b, s, sa⟩
  | switchThread p =>
    rw [hca] at hz
    obtain ⟨f, hf, h2⟩ := bind_mem hz
    have ez : z = f := h2
    rw [ez]
    exact xsev_sw aag l hdd hQ hd nz (hsw p hca) hc hf

end

end Fl4Proofs.P4
