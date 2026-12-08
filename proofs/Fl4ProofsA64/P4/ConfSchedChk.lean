/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, `checkDomainTime`** (l4v `check_domain_time`): `rescheduleRequired` when the domain time is up,
without `NoSwitch`, with a candidate that may be **silent**.

`Silent aag l x`: the subject cannot read `x` and `l` (when the subject can affect `l`) cannot read it either. A silent thread's TCB and its domain's ready queue
are in neither equivalence (`PasRefined.domMap`, `DomainsDistinct`), so a step that touches only them keeps `SchedEq` and `AffectsEquiv` (`rescheduleRequired_silent`).
`SchedRel aag l s t` is the relation the scheduler steps keep: `SchedEq`, `AffectsEquiv`, equal current thread, and **equal scheduler actions or both candidates silent**
(an `awaken` step on a silent thread of the current domain changes the action in one run only).

Scope premise (a hypothesis of the theorem, [S]): the `switchThread` candidate is readable or silent (`hsw`), and the context of a readable candidate is readable (`hsc`).
No [J]/[P]/[W]. No `sorry`.
-/
import Fl4ProofsA64.P4.ConfSchedRel
import Fl4ProofsA64.P4.ConfInvSwOk

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The subject cannot read `x`, and nor can `l` when the subject can affect `l`. -/
def Silent (aag : PASA L) (l : L) (x : ObjRef) : Prop := ¬ aag.canRead x ∧ ¬ aag.canAffect l x

/-- The `switchThread` candidate, if any, is silent. -/
def SilentAct (aag : PASA L) (l : L) {Z : Type} (σ : State Z) : Prop := ∀ p, σ.schedulerAction = .switchThread p → Silent aag l p

/-- What the scheduler steps keep (see the header). -/
structure SchedRel (aag : PASA L) (l : L) (s t : State DetExt) : Prop where
  eq : SchedEq aag s t
  aff : AffectsEquiv aag l s t
  ct : s.curThread = t.curThread
  act : s.schedulerAction = t.schedulerAction ∨ (SilentAct aag l s ∧ SilentAct aag l t)

theorem SchedRel.ofReads {aag : PASA L} {l : L} {s t : State DetExt} (h : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) : SchedRel aag l s t :=
  ⟨h.sched, hA, h.curThread, Or.inl h.schedulerAction⟩

/-- A silent thread's domain is silent: `domMap` and one label per domain. -/
theorem silent_domain {aag : PASA L} {l : L} {σ : State DetExt} (hp : ∀ p t, σ.kheap p = some (.tcb t) → aag.objAbs p ∈ aag.domainAbs t.tcbDomain) (hd : aag.DomainsDistinct) {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (hs : Silent aag l p) : ¬ aag.canReadDomain x.tcbDomain ∧ ¬ aag.canAffectDomain l x.tcbDomain := by
  have hm := hp p x hk
  obtain ⟨l0, e⟩ := hd x.tcbDomain
  rw [e] at hm
  have hl : aag.objAbs p = l0 := hm
  constructor
  · rintro ⟨l', hl', hr⟩
    rw [e] at hl'
    exact hs.1 (by have : l' = l0 := hl'; rw [PAS.canRead, hl, ← this]; exact hr)
  · rintro ⟨hc, l', hl', hr⟩
    rw [e] at hl'
    exact hs.2 ⟨hc, by have : l' = l0 := hl'; rw [hl, ← this]; exact hr⟩

theorem rqUpd_self {Z : Type} [StateExt Z] (σ : State Z) (d : Domain) (p : Priority) : rqUpd σ d p (σ.readyQueues d p) = σ := by
  unfold rqUpd
  rw [Function.update_eq_self, Function.update_eq_self]

/-- A change of one ready queue of a silent domain is invisible to both equivalences. -/
theorem rqMap_silent {aag : PASA L} {l : L} {σ : State DetExt} {d : Domain} (hr : ¬ aag.canReadDomain d) (ha : ¬ aag.canAffectDomain l d)
    (p : Priority) (f : ReadyQueue → ReadyQueue) : SchedEq aag σ (rqMap σ d p f) ∧ AffectsEquiv aag l σ (rqMap σ d p f) := by
  have h1 := (ReadsEquiv.refl aag σ).rqUpd_unobs hr p p (σ.readyQueues d p) (f (σ.readyQueues d p))
  have h2 := (AffectsEquiv.refl aag l σ).rqUpd_unobs ha p p (σ.readyQueues d p) (f (σ.readyQueues d p))
  rw [rqUpd_self] at h1 h2
  exact ⟨h1.sched, h2⟩

theorem SchedEq.actUpd {aag : PASA L} {s t : State DetExt} (h : SchedEq aag s t) (a : SchedulerAction) :
    SchedEq aag s { t with schedulerAction := a } := fun c a' => h c a'

theorem SchedRel.reprog {aag : PASA L} {l : L} {s t : State DetExt} (h : SchedRel aag l s t) (b b' : Bool) :
    SchedRel aag l { s with reprogramTimer := b } { t with reprogramTimer := b' } :=
  ⟨fun c a => (h.eq c a).reprogram b b', h.aff.reprogram b b', h.ct, h.act⟩

/-- **A silent `rescheduleRequired`** (the candidate, if any, is silent): the state is unchanged for both equivalences, and the action becomes `chooseNewThread`. -/
theorem rescheduleRequired_silent (aag : PASA L) (l : L) {σ : State DetExt} (hp : ∀ p t, σ.kheap p = some (.tcb t) → aag.objAbs p ∈ aag.domainAbs t.tcbDomain) (hd : aag.DomainsDistinct) (hs : SilentAct aag l σ)
    {x : Unit × State DetExt} (hx : x ∈ ((rescheduleRequired : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ x.2 ∧ AffectsEquiv aag l σ x.2 ∧ x.2.curThread = σ.curThread ∧ x.2.schedulerAction = .chooseNewThread := by
  unfold rescheduleRequired at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (σ.schedulerAction, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  have plain : x = ((), { σ with schedulerAction := .chooseNewThread }) →
      SchedEq aag σ x.2 ∧ AffectsEquiv aag l σ x.2 ∧ x.2.curThread = σ.curThread ∧ x.2.schedulerAction = .chooseNewThread := by
    intro ex
    rw [ex]
    exact ⟨(SchedEq.refl aag σ).actUpd _, (AffectsEquiv.refl aag l σ).schedUpd_any σ.schedulerAction .chooseNewThread, rfl, rfl⟩
  cases hact : σ.schedulerAction with
  | resumeCurThread => rw [hact] at h1; exact plain h1
  | chooseNewThread => rw [hact] at h1; exact plain h1
  | switchThread p =>
    rw [hact] at h1
    dsimp only at h1
    have hsp := hs p hact
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (schedulable p σ, σ) := hy2
    rw [e2] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    have ex : x = ((), { y3.2 with schedulerAction := .chooseNewThread }) := h3
    suffices h : SchedEq aag σ y3.2 ∧ AffectsEquiv aag l σ y3.2 ∧ y3.2.curThread = σ.curThread by
      rw [ex]
      have hA := h.2.1.schedUpd_any σ.schedulerAction .chooseNewThread
      exact ⟨h.1.actUpd _, hA, h.2.2, rfl⟩
    rcases when_memS hy3 with ⟨hc, h4⟩ | ⟨hc, e4⟩
    · obtain ⟨a1, ha1, h5⟩ := bind_mem h4
      obtain ⟨xs, hks, ea1⟩ := threadGet_memZ ha1
      obtain ⟨a2, ha2, h6⟩ := bind_mem h5
      obtain ⟨hsc1, hsc2⟩ := assertOpt_memZ ha2
      rw [ea1] at hsc1 hsc2
      dsimp only at hsc1 hsc2
      obtain ⟨a3, ha3, h7⟩ := bind_mem h6
      obtain ⟨-, hs3⟩ := getsThe_mem' ha3
      obtain ⟨a4, ha4, h8⟩ := bind_mem h7
      obtain ⟨-, hs4⟩ := getsThe_mem' ha4
      obtain ⟨a5, ha5, h9⟩ := bind_mem h8
      have e5 : a5 = ((), a4.2) := ha5.2
      have sa : a5.2 = σ := by rw [e5]; exact hs4.trans (hs3.trans hsc2)
      rw [sa, tcbSchedAction_eq _ hks] at h9
      have ey3 := Set.mem_singleton_iff.mp h9
      rw [ey3]
      obtain ⟨hr, ha⟩ := silent_domain hp hd hks hsp
      obtain ⟨h1, h2⟩ := rqMap_silent (σ := σ) (l := l) hr ha xs.tcbPriority (tcbSchedEnqueue p)
      exact ⟨h1, h2, rfl⟩
    · rw [e4]
      exact ⟨SchedEq.refl aag σ, AffectsEquiv.refl aag l σ, rfl⟩

/-- One `rescheduleRequired` in both runs keeps `SchedRel` (`hms`/`hmt`: `PasRefined.domMap`; `hsw`, `hsc`: the scope hypotheses of the header). -/
theorem rescheduleRequired_rel (aag : PASA L) (l : L) {s t : State DetExt} (hR : SchedRel aag l s t)
    (hms : ∀ p x, s.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hmt : ∀ p x, t.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : aag.DomainsDistinct)
    (hsw : ∀ p, s.schedulerAction = .switchThread p → aag.canRead p ∨ Silent aag l p)
    (hsc : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    {x y : Unit × State DetExt} (hx : x ∈ ((rescheduleRequired : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((rescheduleRequired : SMonad DetExt Unit) t).1) : SchedRel aag l x.2 y.2 := by
  have silent : SilentAct aag l s → SilentAct aag l t → SchedRel aag l x.2 y.2 := by
    intro hSs hSt
    obtain ⟨e1, a1, c1, s1⟩ := rescheduleRequired_silent aag l hms hd hSs hx
    obtain ⟨e2, a2, c2, s2⟩ := rescheduleRequired_silent aag l hmt hd hSt hy
    exact ⟨(e1.symm.trans hR.eq).trans e2, (a1.symm.trans hR.aff).trans a2, by rw [c1, c2]; exact hR.ct, Or.inl (s1.trans s2.symm)⟩
  rcases hR.act with ha | ⟨hSs, hSt⟩
  · by_cases hrd : ∃ p, s.schedulerAction = .switchThread p ∧ aag.canRead p
    · obtain ⟨p, hact, hp⟩ := hrd
      have hI := hR.eq.reads hR.ct ha
      have hs' : SwOk aag s := fun q hq => by
        rw [hact] at hq
        cases hq
        exact hp
      obtain ⟨hI', hA', -, -, hx1, hy1⟩ := rescheduleRequired_rr aag l hI hR.aff hs' hsc hx hy
      exact ⟨hI'.sched, hA', hI'.curThread, Or.inl (hx1.trans hy1.symm)⟩
    · refine silent (fun q hq => ?_) (fun q hq => ?_)
      · rcases hsw q hq with h | h
        · exact absurd ⟨q, hq, h⟩ hrd
        · exact h
      · rw [← ha] at hq
        rcases hsw q hq with h | h
        · exact absurd ⟨q, hq, h⟩ hrd
        · exact h
  · exact silent hSs hSt

/-- **`checkDomainTime`**: the expiry test reads `domainTime`, equal in both runs; the expired branch is `reprogramTimer` and `rescheduleRequired`. -/
theorem checkDomainTime_rr (aag : PASA L) (l : L) {s t : State DetExt} (hR : SchedRel aag l s t)
    (hms : ∀ p x, s.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hmt : ∀ p x, t.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : aag.DomainsDistinct)
    (hsw : ∀ p, s.schedulerAction = .switchThread p → aag.canRead p ∨ Silent aag l p)
    (hsc : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    {x y : Unit × State DetExt} (hx : x ∈ ((checkDomainTime : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((checkDomainTime : SMonad DetExt Unit) t).1) : SchedRel aag l x.2 y.2 := by
  unfold checkDomainTime at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  have e1 : y1 = (isCurDomainExpired s, s) := hy1
  have f1 : z1 = (isCurDomainExpired t, t) := hz1
  rw [e1] at h1
  rw [f1] at g1
  dsimp only at h1 g1
  have hdt : s.domainTime = t.domainTime := (hR.eq 0 .resumeCurThread).domainTime
  have hexp : isCurDomainExpired s = isCurDomainExpired t := by unfold isCurDomainExpired; rw [hdt]
  rcases when_memS h1 with ⟨hc, h2⟩ | ⟨hc, e⟩ <;> rcases when_memS g1 with ⟨hc', g2⟩ | ⟨hc', f⟩
  · obtain ⟨a1, ha1, h3⟩ := bind_mem h2
    obtain ⟨b1, hb1, g3⟩ := bind_mem g2
    have ea : a1 = ((), { s with reprogramTimer := true }) := ha1
    have fb : b1 = ((), { t with reprogramTimer := true }) := hb1
    rw [ea] at h3
    rw [fb] at g3
    exact rescheduleRequired_rel aag l (hR.reprog true true) hms hmt hd hsw hsc h3 g3
  · exact absurd (hexp ▸ hc) hc'
  · exact absurd (hexp ▸ hc') hc
  · rw [e, f]
    exact hR

end

end Fl4ProofsA64.P4
