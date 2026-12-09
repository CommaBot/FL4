/-
P4 (DESIGN.md §9), confidentiality **C10-V5, lower half S2: `schedule` with VCPUs** (`scheduleV_rr`).
The lock-step `switchThread` branch and the dispatch of `ConfSchedSw` over `ChQV`; `ArmPreFV` is `ArmPreF` with `ChQV` and the
two-state `VRel` ([S] premises on the results of `awaken` and `checkDomainTime`, as in `schedule_rr`). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedSwV

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- **The `switchThread` branch in a readable current domain, two runs**: the decision reads only readable data, so both runs take the same branch. -/
theorem sw_lockV (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {s t : State DetExt}
    (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hQs : ChQV aag l s) (hQt : ChQV aag l t) (hV : VRel aag s t) (hidle : s.idleThread = t.idleThread)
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
  obtain ⟨a, a', q1, q2, i1, i2, v12⟩ := enq_rrV aag l tcbSchedEnqueue (fun _ _ _ hz => enq_sub hz) hS hA hQs hQt hV hd hkcs hkct hcl he he'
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
    obtain ⟨ua, ub, uq1, uq2, ui1, ui2, uv⟩ := enq_rrV aag l f hf a a' q1 q2 v12 hd hkq hkq' (Or.inl ⟨hpr, rfl, rfl⟩) (tsa_when hm) (tsa_when hm')
    have em : m2 = ((), { m.2 with schedulerAction := .chooseNewThread }) := hm2
    have em' : m2' = ((), { m'.2 with schedulerAction := .chooseNewThread }) := hm2'
    rw [em] at h2
    rw [em'] at h2'
    dsimp only at h2 h2'
    obtain ⟨v1, v2, v3, v4, v5, -⟩ := scnV_rr aag l ((ua.actUpd .chooseNewThread).symm.actUpd .chooseNewThread).symm (ub.schedUpd_any .chooseNewThread .chooseNewThread) (uq1.sa _).toChInV (uq2.sa _).toChInV (uv.frame rfl rfl rfl rfl) hd hcls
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
    obtain ⟨s1, s2, c1, c2⟩ := gsw_rrV aag l hd a a' q1 q2 v12 hcls hkq hkq' hm hm'
    have er : x = ((), { m.2 with schedulerAction := .resumeCurThread }) := h4
    have er' : y = ((), { m'.2 with schedulerAction := .resumeCurThread }) := k4
    rw [er, er']
    exact ⟨((s1.actUpd .resumeCurThread).symm.actUpd .resumeCurThread).symm, s2.schedUpd_any .resumeCurThread .resumeCurThread, rfl, rfl, by
      show CtOut aag l m.2.curThread m'.2.curThread
      rw [c1, c2]; exact Or.inl ⟨rfl, Or.inl hpr⟩⟩

/-- [S] What the dispatch needs after `checkDomainTime`: the current thread, the queues, the candidate (in the current domain), and that differing actions
only occur in a silent domain with time left. -/
structure ArmPreFV (aag : PASA L) (l : L) (u v : State DetExt) : Prop where
  ct : CtOut aag l u.curThread v.curThread
  qs : ChQV aag l u
  qt : ChQV aag l v
  idle : u.idleThread = v.idleThread
  vr : VRel aag u v
  cur : ∃ (xs xt : Tcb), u.kheap u.curThread = some (.tcb xs) ∧ v.kheap u.curThread = some (.tcb xt) ∧
    ((aag.canRead u.curThread ∧ schedulable u.curThread u = schedulable u.curThread v ∧ xs = xt) ∨ Silent aag l u.curThread)
  bb : schedulable u.curThread u = schedulable u.curThread v
  cds : CtDom u u.curThread
  cdt : CtDom v v.curThread
  sw : ∀ p, u.schedulerAction = .switchThread p → ∃ x, u.kheap p = some (.tcb x) ∧ x.tcbDomain = u.curDomain
  swt : ∀ p, v.schedulerAction = .switchThread p → ∃ x, v.kheap p = some (.tcb x) ∧ x.tcbDomain = v.curDomain
  nz : (u.schedulerAction ≠ v.schedulerAction ∨ ∃ p, u.schedulerAction = .switchThread p) → u.domainTime ≠ 0
  diff : u.schedulerAction ≠ v.schedulerAction → DomSil aag l u.curDomain

/-- The dispatch of one run in a silent domain with time left: a silent step ending with `resumeCurThread`. -/
theorem arm_unaryV (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) {σ : State DetExt} (hQ : ChQV aag l σ) (hdm : DomSil aag l σ.curDomain)
    (nz : σ.domainTime ≠ 0) (hc : CtDom σ σ.curThread)
    (hsw : ∀ p, σ.schedulerAction = .switchThread p → ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbDomain = σ.curDomain) {z : Unit × State DetExt}
    (hz : z ∈ (armK (fun _ => pure ()) σ.curThread (schedulable σ.curThread σ) σ.schedulerAction σ).1) :
    SchedEq aag σ z.2 ∧ AffectsEquiv aag l σ z.2 ∧ Silent aag l z.2.curThread ∧ z.2.schedulerAction = .resumeCurThread := by
  have hcs := CtDom.silentV hQ hdm hc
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
    have U0 := UnV.whenEnq hQ hd hkc hcs he
    obtain ⟨a, b, s', sa⟩ := scn_unaryV aag l U0.q (by rw [U0.fr.2.1]; exact hdm) (by rw [U0.fr.2.2.1]; exact nz) hf
    exact ⟨U0.eq.trans a, U0.aff.trans b, s', sa⟩
  | switchThread p =>
    rw [hca] at hz
    obtain ⟨f, hf, h2⟩ := bind_mem hz
    have ez : z = f := h2
    subst ez
    exact sw_unaryV aag l hd hQ hdm nz (hsw p hca) hc hf

/-- **The dispatch in two runs**: lock-step for equal actions (`resume`, `chooseNewThread`, `switchThread` in a readable domain), a silent step per run otherwise. -/
theorem arm_rrV (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {u v : State DetExt}
    (hR : SchedRel aag l u v) (P : ArmPreFV aag l u v) {z z' : Unit × State DetExt}
    (hz : z ∈ (armK (fun _ => pure ()) u.curThread (schedulable u.curThread u) u.schedulerAction u).1)
    (hz' : z' ∈ (armK (fun _ => pure ()) v.curThread (schedulable v.curThread v) v.schedulerAction v).1) :
    SchedEq aag z.2 z'.2 ∧ AffectsEquiv aag l z.2 z'.2 ∧ z.2.schedulerAction = .resumeCurThread ∧ z'.2.schedulerAction = .resumeCurThread ∧
      CtOut aag l z.2.curThread z'.2.curThread := by
  have hdc : u.curDomain = v.curDomain := (hR.eq 0 .resumeCurThread).curDomain
  have hdt : u.domainTime = v.domainTime := (hR.eq 0 .resumeCurThread).domainTime
  have un : DomSil aag l u.curDomain → u.domainTime ≠ 0 → SchedEq aag z.2 z'.2 ∧ AffectsEquiv aag l z.2 z'.2 ∧ z.2.schedulerAction = .resumeCurThread ∧
      z'.2.schedulerAction = .resumeCurThread ∧ CtOut aag l z.2.curThread z'.2.curThread := fun hdm nz => by
    obtain ⟨a, b, s1, sa⟩ := arm_unaryV aag l hd P.qs hdm nz P.cds P.sw hz
    obtain ⟨a', b', s2, sa'⟩ := arm_unaryV aag l hd P.qt (by rw [← hdc]; exact hdm) (by rw [← hdt]; exact nz) P.cdt P.swt hz'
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
      obtain ⟨f1, f2, ct, sa1, sa2⟩ := choose_arm_rrV aag l hR.eq hR.aff P.qs P.qt P.vr hd hcls P.idle hks hkt hcl he he' hf hg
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
        exact sw_lockV aag l hd hcls hR.eq hR.aff P.qs P.qt P.vr P.idle hr hps hdp P.cds (by rw [hR.ct]; exact P.cdt) hf hg
      · exact un hsil (P.nz (Or.inr ⟨p, hca⟩))
  · exact un (P.diff hs) (P.nz (Or.inl hs))

/-- **`schedule` in two runs** with VCPUs (C10-V5): `SchedEq`, `AffectsEquiv`, `resumeCurThread` in both runs and an equal readable-or-silent (or both silent) current thread. -/
theorem scheduleV_rr (aag : PASA L) (l : L) {s t : State DetExt} (hR : AwRel aag l s t) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hChk : ∀ u ∈ ((awaken : SMonad DetExt Unit) s).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) t).1, ChkPre aag l u.2 v.2)
    (hArm : ∀ u ∈ ((awaken : SMonad DetExt Unit) s).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) t).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, ArmPreFV aag l u'.2 v'.2)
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
  obtain ⟨e1, e2, e4, e5, e3⟩ := arm_rrV aag l hd hcls hRc (hArm a ha b hb c hc d hdd) hz hz'
  obtain ⟨xs, xt, scp, scp', k1, k2, k3, k4, k5, k6, k7⟩ := hSc a ha b hb c hc d hdd z hz z' hz'
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := scAndTimer_rr aag l e1 e2 k1 k2 k3 k4 k5 k6 k7 hxz hxz'
  exact ⟨r1, r2, r5.trans e4, r6.trans e5, by rw [r3, r4]; exact e3⟩

end

end Fl4ProofsA64.P4
