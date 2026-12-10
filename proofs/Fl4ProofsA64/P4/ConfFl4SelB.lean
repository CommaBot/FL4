/-
P4 (DESIGN.md §9), AArch64 confidentiality **W11-S5, stage S2a (second half): `fl4SelectThread` in two runs and from the facts at the
entry of `fl4ScheduleRest`** (prefix `cf_`; `ConfFl4SelA` holds the pieces).
* `ArmPreFQ`: `ArmPreFV` without the VCPU clause (`vr`), with the schedulability equality only in a readable domain.
* `cf_sa_core`, `cf_arm_rr`: the dispatch of `arm_rrV` for `fl4SelectAction` / `fl4SelectThread` (equal actions in lock-step,
  `cf_sa_unary` per run otherwise).
* `cf_sev_arm`: `sev_arm` for `fl4SelectThread`: the premises are those of `sev_Pre` / `AwRel`, so a caller of `scheduleV_rr2` supplies them.
No [J]/[P]/[W]. New module.
-/
import Fl4ProofsA64.P4.ConfFl4SelA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- [S] What the dispatch needs after `checkDomainTime` (`ArmPreFV` without `vr`; `bb` only in a readable domain). -/
structure ArmPreFQ (aag : PASA L) (l : L) (u v : State DetExt) : Prop where
  ct : CtOut aag l u.curThread v.curThread
  qs : Cq aag l u
  qt : Cq aag l v
  idle : u.idleThread = v.idleThread
  cur : ∃ (xs xt : Tcb), u.kheap u.curThread = some (.tcb xs) ∧ v.kheap u.curThread = some (.tcb xt) ∧
    ((aag.canRead u.curThread ∧ schedulable u.curThread u = schedulable u.curThread v ∧ xs = xt) ∨ Silent aag l u.curThread)
  bb : aag.canReadDomain u.curDomain → schedulable u.curThread u = schedulable u.curThread v
  cds : CtDom u u.curThread
  cdt : CtDom v v.curThread
  sw : ∀ p, u.schedulerAction = .switchThread p → ∃ x, u.kheap p = some (.tcb x) ∧ x.tcbDomain = u.curDomain
  swt : ∀ p, v.schedulerAction = .switchThread p → ∃ x, v.kheap p = some (.tcb x) ∧ x.tcbDomain = v.curDomain
  nz : (u.schedulerAction ≠ v.schedulerAction ∨ ∃ p, u.schedulerAction = .switchThread p) → u.domainTime ≠ 0
  diff : u.schedulerAction ≠ v.schedulerAction → DomSil aag l u.curDomain

/-- **`fl4SelectAction` in two runs**. -/
theorem cf_sa_core (limit : Nat) (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    {u v : State DetExt} (hR : SchedRel aag l u v) (P : ArmPreFQ aag l u v) {a b : Unit × State DetExt}
    (ha : a ∈ ((fl4SelectAction limit : SMonad DetExt Unit) u).1) (hb : b ∈ ((fl4SelectAction limit : SMonad DetExt Unit) v).1) :
    SchedEq aag a.2 b.2 ∧ AffectsEquiv aag l a.2 b.2 ∧ CtOut aag l a.2.curThread b.2.curThread := by
  have hdc : u.curDomain = v.curDomain := (hR.eq 0 .resumeCurThread).curDomain
  have hdt : u.domainTime = v.domainTime := (hR.eq 0 .resumeCurThread).domainTime
  have un : DomSil aag l u.curDomain → u.domainTime ≠ 0 →
      SchedEq aag a.2 b.2 ∧ AffectsEquiv aag l a.2 b.2 ∧ CtOut aag l a.2.curThread b.2.curThread := fun hdm nz => by
    obtain ⟨a1, b1, s1⟩ := cf_sa_unary limit aag l hd P.qs hdm nz P.cds P.sw ha
    obtain ⟨a2, b2, s2⟩ := cf_sa_unary limit aag l hd P.qt (by rw [← hdc]; exact hdm) (by rw [← hdt]; exact nz) P.cdt P.swt hb
    exact ⟨(a1.symm.trans hR.eq).trans a2, (b1.symm.trans hR.aff).trans b2, Or.inr ⟨s1, s2⟩⟩
  by_cases hs : u.schedulerAction = v.schedulerAction
  · rcases cf_sa_split ha with ⟨hr1, e1⟩ | ⟨hne, e, he, hc⟩
    · rcases cf_sa_split hb with ⟨hr2, e2⟩ | ⟨hne2, -⟩
      · rw [e1, e2]; exact ⟨hR.eq, hR.aff, P.ct⟩
      · exact absurd (hs ▸ hr1) hne2
    · rcases cf_sa_split hb with ⟨hr2, -⟩ | ⟨hne2, e', he', hc'⟩
      · exact absurd (hs.trans hr2) hne
      · obtain ⟨xs, xt, hks, hkt, hcl⟩ := P.cur
        rw [← hR.ct] at he' hc'
        obtain ⟨f1, f2, f3, -, -⟩ := enq_frame _ hks he
        obtain ⟨g1, g2, g3, -, -⟩ := enq_frame _ hkt he'
        obtain ⟨ea, eb, eq1, eq2⟩ := cf_enq aag l tcbSchedEnqueue (fun _ _ _ hz => enq_sub hz) hR.eq hR.aff P.qs P.qt hd hks hkt hcl he he'
        have hie : e.2.idleThread = e'.2.idleThread := f3.trans (P.idle.trans g3.symm)
        rcases hc with ⟨h1, hx⟩ | ⟨p, h1, hx⟩ <;> rcases hc' with ⟨h2, hy⟩ | ⟨p', h2, hy⟩
        · exact cf_cn_rr limit aag l ea eb eq1 eq2 hd hcls hie hx hy
        · cases (h1.symm.trans hs).trans h2
        · cases (h1.symm.trans hs).trans h2
        · have hpp : p = p' := by have := (h1.symm.trans hs).trans h2; cases this; rfl
          subst hpp
          rcases hcls u.curDomain with hr | hsil
          · obtain ⟨xp, hkp, hdp⟩ := P.sw p h1
            have hcs : u.curThread = e.2.idleThread ∨ (aag.canRead u.curThread ∧ ∃ xc, e.2.kheap u.curThread = some (.tcb xc) ∧
                e'.2.kheap u.curThread = some (.tcb xc)) := by
              by_cases hi : u.curThread = u.idleThread
              · exact Or.inl (hi.trans f3.symm)
              · obtain ⟨xc, hkc, hcd⟩ := P.cds
                have hrd : aag.canRead u.curThread := canRead_of_dom hd hr ((hcd.resolve_left hi) ▸ P.qs.dom _ xc hkc)
                have e0 := kheap_eq_sched hR.eq hrd
                rw [hks, hkt] at e0
                have hxx : xs = xt := KernelObject.tcb.inj (Option.some.inj e0)
                exact Or.inr ⟨hrd, xs, by rw [f1]; exact hks, by rw [g1, hxx]; exact hkt⟩
            rw [← P.bb hr, ← hdc, ← g3] at hy
            rw [← f3] at hx
            exact cf_cand_lock limit aag l hd hcls ea eb eq1 eq2 hie hr (by rw [f1]; exact hkp) hdp hcs hx hy
          · exact un hsil (P.nz (Or.inr ⟨p, h1⟩))
  · exact un (P.diff hs) (P.nz (Or.inl hs))

/-- **`fl4SelectThread` in two runs**: both runs end with `resumeCurThread`. -/
theorem cf_arm_rr (limit : Nat) (aag : PASA L) (l : L) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    {u v : State DetExt} (hR : SchedRel aag l u v) (P : ArmPreFQ aag l u v) {z z' : Unit × State DetExt}
    (hz : z ∈ ((fl4SelectThread limit : SMonad DetExt Unit) u).1) (hz' : z' ∈ ((fl4SelectThread limit : SMonad DetExt Unit) v).1) :
    SchedEq aag z.2 z'.2 ∧ AffectsEquiv aag l z.2 z'.2 ∧ z.2.schedulerAction = .resumeCurThread ∧ z'.2.schedulerAction = .resumeCurThread ∧
      CtOut aag l z.2.curThread z'.2.curThread := by
  unfold fl4SelectThread at hz hz'
  obtain ⟨a, ha, h1⟩ := bind_mem hz
  obtain ⟨b, hb, h1'⟩ := bind_mem hz'
  have ez : z = ((), { a.2 with schedulerAction := .resumeCurThread }) := h1
  have ez' : z' = ((), { b.2 with schedulerAction := .resumeCurThread }) := h1'
  obtain ⟨e1, e2, e3⟩ := cf_sa_core limit aag l hd hcls hR P ha hb
  rw [ez, ez']
  exact ⟨((e1.actUpd _).symm.actUpd _).symm, e2.schedUpd_any _ _, rfl, rfl, e3⟩

/-- **`sev_arm` for `fl4SelectThread`**: from the entry facts `sev_Pre` / `AwRel`. -/
theorem cf_sev_arm (limit : Nat) (aag : PASA L) (l : L) {s t a b u v : State DetExt} (hP : sev_Pre aag l s t) (hAw : AwRel aag l a b)
    (hRc : SchedRel aag l u v) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (fa : sfv_Fr s a) (fb : sfv_Fr t b) (fu : sfv_Fr a u) (fv : sfv_Fr b v)
    (ku : (isCurDomainExpired a ≠ true ∧ u.schedulerAction = a.schedulerAction) ∨ (isCurDomainExpired a = true ∧ u.schedulerAction = .chooseNewThread))
    (kv : (isCurDomainExpired b ≠ true ∧ v.schedulerAction = b.schedulerAction) ∨ (isCurDomainExpired b = true ∧ v.schedulerAction = .chooseNewThread))
    {z z' : Unit × State DetExt} (hz : z ∈ ((fl4SelectThread limit : SMonad DetExt Unit) u).1)
    (hz' : z' ∈ ((fl4SelectThread limit : SMonad DetExt Unit) v).1) :
    SchedEq aag z.2 z'.2 ∧ AffectsEquiv aag l z.2 z'.2 ∧ z.2.schedulerAction = .resumeCurThread ∧ z'.2.schedulerAction = .resumeCurThread ∧
      CtOut aag l z.2.curThread z'.2.curThread := by
  have qs := sev_chQV hP.qs (fa.trans fu)
  have qt := sev_chQV hP.qt (fb.trans fv)
  have cds := sev_ctDom hP.cds (fa.trans fu)
  have cdt := sev_ctDom hP.cdt (fb.trans fv)
  have iu : u.idleThread = s.idleThread := by rw [(fa.trans fu).eq]
  have iv : v.idleThread = t.idleThread := by rw [(fb.trans fv).eq]
  have idle : u.idleThread = v.idleThread := by rw [iu, iv]; exact hP.idle
  have exh : u.domainTime = 0 → u.schedulerAction = .chooseNewThread ∧ v.schedulerAction = .chooseNewThread := fun h0 => by
    have s0 : s.domainTime = 0 := by rw [(fa.trans fu).eq] at h0; exact h0
    have a0 : a.domainTime = 0 := by rw [fa.eq]; exact s0
    have b0 : b.domainTime = 0 := ((hAw.eq 0 .resumeCurThread).domainTime).symm.trans a0
    have ea : isCurDomainExpired a = true := decide_eq_true ⟨hP.dz s0, a0⟩
    have eb : isCurDomainExpired b = true := decide_eq_true ⟨hP.dz s0, b0⟩
    exact ⟨(ku.resolve_left fun h => h.1 ea).2, (kv.resolve_left fun h => h.1 eb).2⟩
  have cls : aag.canRead u.curThread ∨ Silent aag l u.curThread := by
    obtain ⟨x, hk, h | h⟩ := cds
    · exact Or.inr (h ▸ qs.idle)
    · rcases hcls u.curDomain with hr | hs
      · exact Or.inl (canRead_of_dom hd hr (h ▸ qs.dom _ x hk))
      · exact Or.inr (silent_of_dom qs.dom hs hk h)
  obtain ⟨xs, hks, hcd⟩ := cds
  obtain ⟨xt, hkt, -⟩ := cdt
  rw [← hRc.ct] at hkt
  have scr : ∀ p x sc, u.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead p → aag.canRead sc := fun p x sc hk =>
    hAw.hs.scRead p x sc (by rw [fu.eq] at hk; exact hk)
  have cur : (aag.canRead u.curThread ∧ schedulable u.curThread u = schedulable u.curThread v ∧ xs = xt) ∨ Silent aag l u.curThread := by
    refine cls.imp_left fun hr => ⟨hr, sev_schedulable hRc.eq scr hks hr, ?_⟩
    have e := kheap_eq_sched hRc.eq hr
    rw [hks, hkt] at e
    exact KernelObject.tcb.inj (Option.some.inj e)
  have bb : aag.canReadDomain u.curDomain → schedulable u.curThread u = schedulable u.curThread v := fun hr => by
    by_cases hi : u.curThread = u.idleThread
    · have eu : u.kheap = s.kheap := by rw [(fa.trans fu).eq]
      have ev : v.kheap = t.kheap := by rw [(fb.trans fv).eq]
      have k1 : s.kheap s.idleThread = some (.tcb xs) := by rw [← eu, ← iu, ← hi]; exact hks
      have k2 : t.kheap t.idleThread = some (.tcb xt) := by rw [← ev, ← iv, ← idle, ← hi]; exact hkt
      rw [sev_idle hks (hP.irs _ k1), sev_idle hkt (hP.irt _ k2)]
    · exact sev_schedulable hRc.eq scr hks (canRead_of_dom hd hr ((hcd.resolve_left hi) ▸ qs.dom _ xs hks))
  exact cf_arm_rr limit aag l hd hcls hRc
    { ct := Or.inl ⟨hRc.ct, cls⟩, qs := qs.cq, qt := qt.cq, idle := idle, cur := ⟨xs, xt, hks, hkt, cur⟩, bb := bb
      cds := ⟨xs, hks, hcd⟩, cdt := sev_ctDom hP.cdt (fb.trans fv), sw := sev_sw hAw.hs fu ku, swt := sev_sw hAw.ht fv kv
      nz := fun h h0 => by
        obtain ⟨e1, e2⟩ := exh h0
        rcases h with h | ⟨p, hp⟩
        · exact h (e1.trans e2.symm)
        · rw [e1] at hp; cases hp
      diff := fun h => sev_diff hAw fu ku kv h } hz hz'

end

end Fl4ProofsA64.P4
