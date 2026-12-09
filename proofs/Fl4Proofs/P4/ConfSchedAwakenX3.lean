/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1, `awaken` part 3**: the release-queue loop in two runs. Each run wakes a
prefix of its `TimeSorted` queue, so the round counts differ: a silent head is processed in one run only (`whileRel`), the
same readable head in both. Port of the A64 `ConfSchedAwaken`. Premises: `AwRelX` (with `AwInvX` of both states) and
`DomainsDistinct`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfSchedAwakenX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- **Two `whileLoop` runs, asynchronously**: `R` is kept when one side's round is silent, or both rounds are taken together. -/
theorem whileRelX {α σ : Type} (C : α → σ → Prop) (B : α → NonDet σ α) (R : α → σ → α → σ → Prop)
    (hL : ∀ r s r2 t, R r s r2 t → C r s → ¬ C r2 t → ∀ r' s', (r', s') ∈ (B r s).1 → R r' s' r2 t)
    (hR : ∀ r s r2 t, R r s r2 t → ¬ C r s → C r2 t → ∀ r' t', (r', t') ∈ (B r2 t).1 → R r s r' t')
    (hB : ∀ r s r2 t, R r s r2 t → C r s → C r2 t →
      (∀ r' s', (r', s') ∈ (B r s).1 → R r' s' r2 t) ∨ (∀ r' t', (r', t') ∈ (B r2 t).1 → R r s r' t') ∨
      (∀ r' s' r2' t', (r', s') ∈ (B r s).1 → (r2', t') ∈ (B r2 t).1 → R r' s' r2' t'))
    {r s r2 t : _} {x y : α × σ} (h1 : NonDet.WhileResults C B r s x) (h2 : NonDet.WhileResults C B r2 t y) (h : R r s r2 t) :
    R x.1 x.2 y.1 y.2 := by
  induction h1 generalizing r2 t y with
  | done hc1 =>
    induction h2 with
    | done _ => exact h
    | step hc2 hb2 _ ih2 => exact ih2 (hR _ _ _ _ h hc1 hc2 _ _ hb2)
  | step hc1 hb1 _ ih1 =>
    induction h2 with
    | done hc2 => exact ih1 (NonDet.WhileResults.done hc2) (hL _ _ _ _ h hc1 hc2 _ _ hb1)
    | step hc2 hb2 h2' ih2 =>
      rcases hB _ _ _ _ h hc1 hc2 with a | a | a
      · exact ih1 (NonDet.WhileResults.step hc2 hb2 h2') (a _ _ hb1)
      · exact ih2 (a _ _ hb2)
      · exact ih1 h2' (a _ _ _ _ hb1 hb2)

variable {L : Type} [HasIoAbs L]

/-- The current domain is neither readable nor affectable. -/
def DomSilX (aag : PASX L) (l : L) (d : Domain) : Prop := ¬ aag.canReadDomain d ∧ ¬ aag.canAffectDomain l d

/-- In a silent current domain every `switchThread` candidate is silent (`swDom`, `domMap`). -/
theorem silentAct_of_domSilX {aag : PASX L} {l : L} {σ : State DetExt} (hI : AwInvX aag l σ)
    (hd : DomSilX aag l σ.curDomain) : SilentActX aag l σ := by
  intro p hp
  obtain ⟨x, hk, hdom⟩ := hI.swDom p hp
  have hm := hI.dom p x hk
  rw [hdom] at hm
  exact ⟨fun hr => hd.1 ⟨_, hm, hr⟩, fun ⟨hc, hr⟩ => hd.2 ⟨hc, _, hm, hr⟩⟩

/-- **A round on a silent head** (one run) is invisible; the action is kept, or the current domain is silent. -/
theorem round_silentX (aag : PASX L) (l : L) {σ : State DetExt} (hI : AwInvX aag l σ) (hd : aag.DomainsDistinct) {h : ObjRef}
    {q : List ObjRef} (hq : σ.releaseQueue = h :: q) (hs : SilentX aag l h) {r : Unit × State DetExt}
    (hr : r ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) σ).1) :
    SchedEqX aag σ r.2 ∧ AffectsEquivX aag l σ r.2 ∧ (r.2.schedulerAction = σ.schedulerAction ∨ DomSilX aag l σ.curDomain) := by
  obtain ⟨b, hb⟩ := round_cases hq hr
  obtain ⟨x, hk, hsc0⟩ := hI.rqTcb h (by simp [hq])
  have hnq : h ∉ (relDeq σ h b).releaseQueue := by simp [relDeq, tcbSchedDequeue]
  have hk' : (relDeq σ h b).kheap h = some (.tcb x) := hk
  obtain ⟨a0, b0⟩ := relDeq_silent (aag := aag) (l := l) (σ := σ) hs b
  obtain ⟨hdr, hda⟩ := silent_domain (σ := σ) hI.dom hd hk hs
  rcases psw_cases hk' hsc0 hnq hb with ⟨-, e⟩ | ⟨hd1, -, e⟩ | ⟨hd1, -, y, hy, e⟩
  · obtain ⟨a1, b1⟩ := rqMap_silent (aag := aag) (l := l) (σ := relDeq σ h b) hdr hda x.tcbPriority (tcbSchedEnqueue h)
    rw [e]
    exact ⟨a0.trans a1, b0.trans b1, Or.inl rfl⟩
  · have hds : DomSilX aag l σ.curDomain := (show x.tcbDomain = σ.curDomain from hd1) ▸ ⟨hdr, hda⟩
    rw [e]
    exact ⟨a0.trans (SchedEqX.actUpd (SchedEqX.refl aag (relDeq σ h b)) _ (.switchThread h) _ _),
      b0.trans (AffectsEquivX.actUpd (AffectsEquivX.refl aag l (relDeq σ h b)) _ (.switchThread h) _ _), Or.inr hds⟩
  · have hds : DomSilX aag l σ.curDomain := (show x.tcbDomain = σ.curDomain from hd1) ▸ ⟨hdr, hda⟩
    have hI' : SilentActX aag l (relDeq σ h b) := fun p hp => silentAct_of_domSilX hI hds p hp
    obtain ⟨e1, f1, -, -⟩ := rescheduleRequired_silentX aag l (σ := relDeq σ h b) hI.dom hd hI' hy
    obtain ⟨a2, b2⟩ := rqMap_silent (aag := aag) (l := l) (σ := y.2) hdr hda x.tcbPriority (tcbSchedEnqueue h)
    rw [e]
    exact ⟨(a0.trans e1).trans a2, (b0.trans f1).trans b2, Or.inr hds⟩

/-- What the loop keeps between the two runs. -/
structure AwRelX (aag : PASX L) (l : L) (s t : State DetExt) : Prop where
  eq : SchedEqX aag s t
  aff : AffectsEquivX aag l s t
  ct : s.curThread = t.curThread
  act : s.schedulerAction = t.schedulerAction ∨ DomSilX aag l s.curDomain
  hs : AwInvX aag l s
  ht : AwInvX aag l t

theorem AwRelX.curDomain {aag : PASX L} {l : L} {s t : State DetExt} (h : AwRelX aag l s t) : s.curDomain = t.curDomain :=
  (h.eq 0 .resumeCurThread).curDomain

theorem AwRelX.symm {aag : PASX L} {l : L} {s t : State DetExt} (h : AwRelX aag l s t) : AwRelX aag l t s := by
  refine ⟨h.eq.symm, h.aff.symm, h.ct.symm, ?_, h.ht, h.hs⟩
  rcases h.act with e | d
  · exact Or.inl e.symm
  · exact Or.inr (h.curDomain ▸ d)

/-- A round on a silent head of `s` keeps the relation (the other run waits). -/
theorem AwRelX.roundL {aag : PASX L} {l : L} {s t : State DetExt} (hR : AwRelX aag l s t) (hd : aag.DomainsDistinct)
    {h : ObjRef} {q : List ObjRef} (hq : s.releaseQueue = h :: q) (hs : SilentX aag l h) {r : Unit × State DetExt}
    (hr : r ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) s).1) : AwRelX aag l r.2 t := by
  obtain ⟨e, a, hact⟩ := round_silentX aag l hR.hs hd hq hs hr
  obtain ⟨_, -, -, f, -, -⟩ := round_outX hR.hs hq hr
  have f2 : r.2.curDomain = s.curDomain := (congrArg (fun s : State DetExt => s.curDomain) f.eq).trans rfl
  have f3 : r.2.curThread = s.curThread := (congrArg (fun s : State DetExt => s.curThread) f.eq).trans rfl
  refine ⟨e.symm.trans hR.eq, a.symm.trans hR.aff, f3.trans hR.ct, ?_, awInvX_round hR.hs hq hr, hR.ht⟩
  rw [f2]
  rcases hR.act with e2 | d2
  · rcases hact with e1 | d
    · exact Or.inl (e1.trans e2)
    · exact Or.inr d
  · exact Or.inr d2

theorem kheap_eq_schedX {aag : PASX L} {s t : State DetExt} (h : SchedEqX aag s t) {p : ObjRef} (hp : aag.canRead p) :
    s.kheap p = t.kheap p := ((h 0 .resumeCurThread).states _ hp).kheap p rfl

/-- **A round on the same readable head in both runs** keeps the relation. -/
theorem round_lockX (aag : PASX L) (l : L) {s t : State DetExt} (hR : AwRelX aag l s t) (hd : aag.DomainsDistinct) {h : ObjRef}
    {q1 q2 : List ObjRef} (hq1 : s.releaseQueue = h :: q1) (hq2 : t.releaseQueue = h :: q2) (hrd : aag.canRead h)
    {r1 r2 : Unit × State DetExt} (hr1 : r1 ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) s).1)
    (hr2 : r2 ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) t).1) : AwRelX aag l r1.2 r2.2 := by
  obtain ⟨b1, hb1⟩ := round_cases hq1 hr1
  obtain ⟨b2, hb2⟩ := round_cases hq2 hr2
  obtain ⟨x, hk, hsc0⟩ := hR.hs.rqTcb h (by simp [hq1])
  have hkt : t.kheap h = some (.tcb x) := (kheap_eq_schedX hR.eq hrd).symm.trans hk
  have hnq1 : h ∉ (relDeq s h b1).releaseQueue := by simp [relDeq, tcbSchedDequeue]
  have hnq2 : h ∉ (relDeq t h b2).releaseQueue := by simp [relDeq, tcbSchedDequeue]
  have hk1 : (relDeq s h b1).kheap h = some (.tcb x) := hk
  have hk2 : (relDeq t h b2).kheap h = some (.tcb x) := hkt
  have hS : SchedEqX aag (relDeq s h b1) (relDeq t h b2) := SchedEqX.relDeq hR.eq h b1 b2
  have hA : AffectsEquivX aag l (relDeq s h b1) (relDeq t h b2) := AffectsEquivX.relDeq hR.aff h b1 b2
  have hdr : aag.canReadDomain x.tcbDomain := ⟨aag.objAbs h, hR.hs.dom h x hk, hrd⟩
  by_cases hdc : x.tcbDomain = s.curDomain
  · have hact : s.schedulerAction = t.schedulerAction := by
      rcases hR.act with e | dd
      · exact e
      · exact absurd (hdc ▸ hdr) dd.1
    have hI : ReadsEquivX aag (relDeq s h b1) (relDeq t h b2) := hS.reads hR.ct hact
    have hSw : SwOkX aag (relDeq s h b1) := fun p hp => by
      obtain ⟨xp, hkp, hdp⟩ := hR.hs.swDom p hp
      obtain ⟨l0, e0⟩ := hd x.tcbDomain
      have m1 := hR.hs.dom p xp hkp
      rw [hdp, ← hdc, e0] at m1
      have m2 := hR.hs.dom h x hk
      rw [e0] at m2
      have e : aag.objAbs p = aag.objAbs h := (Set.mem_singleton_iff.mp m1).trans (Set.mem_singleton_iff.mp m2).symm
      show SubjectReads aag.policy aag.subject (aag.objAbs p)
      rw [e]
      exact hrd
    obtain ⟨hI', hA', -, -⟩ := possibleSwitchTo_rrX aag l hI hA hSw
      (fun p x' sc' hp hk' hs' => hR.hs.scRead p x' sc' hk' hs' (hSw p hp)) hrd hk1 hk2 hb1 hb2
    exact ⟨hI'.sched, hA', hI'.curThread, Or.inl hI'.schedulerAction, awInvX_round hR.hs hq1 hr1, awInvX_round hR.ht hq2 hr2⟩
  · have e1 : r1.2 = rqMap (relDeq s h b1) x.tcbDomain x.tcbPriority (tcbSchedEnqueue h) := by
      rcases psw_cases hk1 hsc0 hnq1 hb1 with ⟨-, e⟩ | ⟨c, -⟩ | ⟨c, -⟩
      · exact e
      · exact absurd c hdc
      · exact absurd c hdc
    have e2 : r2.2 = rqMap (relDeq t h b2) x.tcbDomain x.tcbPriority (tcbSchedEnqueue h) := by
      have hdc' : x.tcbDomain ≠ t.curDomain := fun e => hdc (e.trans hR.curDomain.symm)
      rcases psw_cases hk2 hsc0 hnq2 hb2 with ⟨-, e⟩ | ⟨c, -⟩ | ⟨c, -⟩
      · exact e
      · exact absurd c hdc'
      · exact absurd c hdc'
    obtain ⟨hS', hA'⟩ := rqMap_equiv hS hA x.tcbDomain x.tcbPriority (tcbSchedEnqueue h)
    have i1 := awInvX_round hR.hs hq1 hr1
    have i2 := awInvX_round hR.ht hq2 hr2
    rw [e1] at i1 ⊢
    rw [e2] at i2 ⊢
    exact ⟨hS', hA', hR.ct, hR.act, i1, i2⟩

/-- If one run stops while the other continues, the other's head is silent (a readable ready thread behind a stopped head is
impossible by `sorted`). -/
theorem head_silentX {aag : PASX L} {l : L} {s t : State DetExt} (hR : AwRelX aag l s t) {h : ObjRef} {q : List ObjRef}
    (hq : s.releaseQueue = h :: q) (hc : the (readReleaseQNonEmptyAndReady s) = true)
    (hnc : ¬ the (readReleaseQNonEmptyAndReady t) = true) : SilentX aag l h := by
  have hmem : h ∈ s.releaseQueue := by simp [hq]
  rcases hR.hs.cls h hmem with hrd | hsil
  swap
  · exact hsil
  exfalso
  have hmt : h ∈ t.releaseQueue := (releaseQueue_memX (hR.eq 0 .resumeCurThread) hrd).1 hmem
  obtain ⟨h2, q2, hq2⟩ : ∃ h2 q2, t.releaseQueue = h2 :: q2 := by
    cases ht : t.releaseQueue with
    | nil => simp [ht] at hmt
    | cons h2 q2 => exact ⟨h2, q2, rfl⟩
  obtain ⟨x, sc, c, n, hk, hs, hsc, hne⟩ := hR.hs.rqOk h hmem
  have ek : t.kheap h = some (.tcb x) := (kheap_eq_schedX hR.eq hrd).symm.trans hk
  have esc : t.kheap sc = some (.schedContext c n) := (kheap_eq_schedX hR.eq (hR.hs.scRead h x sc hk hs hrd)).symm.trans hsc
  have ready : the (readTcbReadyTime h t) ≤ t.curTime := by
    have h1 := (cond_iffX hR.hs hq).1 hc
    have hct : s.curTime = t.curTime := (hR.eq 0 .resumeCurThread).curTime
    rw [rt_eqX hk hs hsc hne] at h1
    rw [rt_eqX ek hs esc hne, ← hct]
    exact h1
  have stop : ¬ the (readTcbReadyTime h2 t) ≤ t.curTime := fun hh => hnc ((cond_iffX hR.ht hq2).2 hh)
  have hsorted := hR.ht.sorted
  rw [hq2, List.pairwise_cons] at hsorted
  rw [hq2] at hmt
  rcases List.mem_cons.mp hmt with e | hm
  · exact stop (e ▸ ready)
  · exact stop (BitVec.le_trans (hsorted.1 h hm) ready)

theorem AwRelX.toSchedRel {aag : PASX L} {l : L} {s t : State DetExt} (h : AwRelX aag l s t) : SchedRelX aag l s t := by
  refine ⟨h.eq, h.aff, h.ct, ?_⟩
  rcases h.act with e | d
  · exact Or.inl e
  · exact Or.inr ⟨silentAct_of_domSilX h.hs d, silentAct_of_domSilX h.ht (h.curDomain ▸ d)⟩

theorem head_eqX {aag : PASX L} {s t : State DetExt} (h : SchedEqX aag s t) {h1 h2 : ObjRef} {q1 q2 : List ObjRef}
    (hq1 : s.releaseQueue = h1 :: q1) (hq2 : t.releaseQueue = h2 :: q2) (r1 : aag.canRead h1) (r2 : aag.canRead h2) : h1 = h2 := by
  have e : s.releaseQueue.filter (fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) =
      t.releaseQueue.filter (fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) :=
    (h 0 .resumeCurThread).releaseQueue
  have d1 : decide (SubjectReads aag.policy aag.subject (aag.objAbs h1)) = true := decide_eq_true r1
  have d2 : decide (SubjectReads aag.policy aag.subject (aag.objAbs h2)) = true := decide_eq_true r2
  rw [hq1, hq2, List.filter_cons_of_pos (p := fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) d1,
    List.filter_cons_of_pos (p := fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) d2] at e
  exact (List.cons.inj e).1

/-- **`awaken` keeps the relation** in two related runs, whatever their numbers of rounds. -/
theorem awaken_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hR : AwRelX aag l s t) (hd : aag.DomainsDistinct)
    {x y : Unit × State DetExt} (hx : x ∈ ((awaken : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((awaken : SMonad DetExt Unit) t).1) : AwRelX aag l x.2 y.2 := by
  have nonempty : ∀ u : State DetExt, the (readReleaseQNonEmptyAndReady u) = true → ∃ h q, u.releaseQueue = h :: q := by
    intro u hc
    cases hu : u.releaseQueue with
    | nil => exact absurd hc (cond_nil hu)
    | cons h q => exact ⟨h, q, rfl⟩
  unfold awaken at hx hy
  refine whileRelX (fun _ u => the (readReleaseQNonEmptyAndReady u) = true) (fun _ => tcbReleaseDequeue)
    (fun _ u _ v => AwRelX aag l u v) ?_ ?_ ?_ hx hy hR
  · intro _ u _ v hR' hc hnc _ u' hb
    obtain ⟨h, q, hq⟩ := nonempty u hc
    exact hR'.roundL hd hq (head_silentX hR' hq hc hnc) hb
  · intro _ u _ v hR' hnc hc _ v' hb
    obtain ⟨h, q, hq⟩ := nonempty v hc
    exact (hR'.symm.roundL hd hq (head_silentX hR'.symm hq hc hnc) hb).symm
  · intro _ u _ v hR' hc1 hc2
    obtain ⟨h1, q1, hq1⟩ := nonempty u hc1
    obtain ⟨h2, q2, hq2⟩ := nonempty v hc2
    rcases hR'.hs.cls h1 (by simp [hq1]) with hr1 | hs1
    · rcases hR'.ht.cls h2 (by simp [hq2]) with hr2 | hs2
      · have e : h1 = h2 := head_eqX hR'.eq hq1 hq2 hr1 hr2
        subst e
        exact Or.inr (Or.inr fun _ _ _ _ hb1 hb2 => round_lockX aag l hR' hd hq1 hq2 hr1 hb1 hb2)
      · exact Or.inr (Or.inl fun _ _ hb => (hR'.symm.roundL hd hq2 hs2 hb).symm)
    · exact Or.inl fun _ _ hb => hR'.roundL hd hq1 hs1 hb

end

end Fl4Proofs.P4
