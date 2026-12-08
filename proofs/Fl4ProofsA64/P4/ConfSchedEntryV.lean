/-
P4 (DESIGN.md §9), confidentiality **C11-A2, P2: `schedule` with VCPUs from facts at its entry** (`scheduleV_rr2`).
`sev_Pre` replaces `scheduleV_rr`'s `hArm`; `hChk` is not needed (`sev_chk_rr` does `checkDomainTime` without `ChkPre`). Two single-run facts are [S]: an exhausted domain
has more than one domain (`dz`), and the idle thread is not runnable (`irs`/`irt`). `hSc` is unchanged. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedFrameV

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- What `scheduleV_rr2` assumes of the two states `schedule` starts from, besides `AwRel`. -/
structure sev_Pre (aag : PASA L) (l : L) (s t : State DetExt) : Prop where
  qs : ChQV aag l s
  qt : ChQV aag l t
  vr : VRel aag s t
  idle : s.idleThread = t.idleThread
  cds : CtDom s s.curThread
  cdt : CtDom t t.curThread
  /-- [S] -/
  dz : s.domainTime = 0 → 1 < numDomains
  /-- [S] -/
  irs : ∀ x, s.kheap s.idleThread = some (.tcb x) → runnable x.tcbState = false
  /-- [S] -/
  irt : ∀ x, t.kheap t.idleThread = some (.tcb x) → runnable x.tcbState = false

theorem sev_chQV {aag : PASA L} {l : L} {σ σ' : State DetExt} (h : ChQV aag l σ) (f : sfv_Fr σ σ') : ChQV aag l σ' := by
  have k : σ'.kheap = σ.kheap := by rw [f.eq]
  have a : σ'.archState = σ.archState := by rw [f.eq]
  have m : σ'.machineState = σ.machineState := by rw [f.eq]
  have d : σ'.curDomain = σ.curDomain := by rw [f.eq]
  have i : σ'.idleThread = σ.idleThread := by rw [f.eq]
  exact { dom := by rw [k]; exact h.dom, qdom := f.qdom h.qdom, v := h.v.frame k a m d
          fpu := by unfold FpuDom; rw [a, k, d]; exact h.fpu, idle := by rw [i]; exact h.idle }

theorem sev_ctDom {σ σ' : State DetExt} (h : CtDom σ σ.curThread) (f : sfv_Fr σ σ') : CtDom σ' σ'.curThread := by
  have k : σ'.kheap = σ.kheap := by rw [f.eq]
  have d : σ'.curDomain = σ.curDomain := by rw [f.eq]
  have i : σ'.idleThread = σ.idleThread := by rw [f.eq]
  have c : σ'.curThread = σ.curThread := by rw [f.eq]
  unfold CtDom
  rw [k, d, i, c]
  exact h

theorem sev_idle {σ : State DetExt} {c : ObjRef} {x : Tcb} (hk : σ.kheap c = some (.tcb x)) (hr : runnable x.tcbState = false) :
    schedulable c σ = false := by
  unfold schedulable
  refine decide_eq_false fun h => ?_
  have h1 := h.1
  simp [optPred, optMapSome, optMap, Fl4SpecA64.tcbsOf, Fl4SpecA64.tcbsOfKh, Fl4SpecA64.tcbOf, hk, hr] at h1

/-- A readable thread is schedulable in both runs or in neither. -/
theorem sev_schedulable {aag : PASA L} {u v : State DetExt} (hS : SchedEq aag u v)
    (hsc : ∀ t x sc, u.kheap t = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead t → aag.canRead sc)
    {c : ObjRef} {x : Tcb} (hk : u.kheap c = some (.tcb x)) (hr : aag.canRead c) : schedulable c u = schedulable c v := by
  have hkv : v.kheap c = some (.tcb x) := by rw [← kheap_eq_sched hS hr]; exact hk
  have e : u.releaseQueue.filter (fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) =
      v.releaseQueue.filter (fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) := (hS 0 .resumeCurThread).releaseQueue
  have d : decide (SubjectReads aag.policy aag.subject (aag.objAbs c)) = true := decide_eq_true hr
  have hm : c ∈ u.releaseQueue ↔ c ∈ v.releaseQueue := by
    have := congrArg (fun q => c ∈ q) e
    simpa [List.mem_filter, d] using this
  have hs : ∀ sc, x.tcbSchedContext = some sc → v.kheap sc = u.kheap sc := fun sc h =>
    (kheap_eq_sched hS (hsc c x sc hk h hr)).symm
  unfold schedulable
  refine decide_eq_decide.mpr (and_congr ?_ (and_congr ?_ (not_congr hm)))
  · simp [optPred, optMapSome, optMap, Fl4SpecA64.tcbsOf, Fl4SpecA64.tcbsOfKh, Fl4SpecA64.tcbOf, hk, hkv]
  · cases h : x.tcbSchedContext with
    | none => simp [optPred, optMap, Fl4SpecA64.tcbsOf, Fl4SpecA64.tcbsOfKh, Fl4SpecA64.tcbOf, hk, hkv, h]
    | some sc => simp [optPred, optMap, Fl4SpecA64.tcbsOf, Fl4SpecA64.tcbsOfKh, Fl4SpecA64.tcbOf, Fl4SpecA64.scsOf, Fl4SpecA64.scsOfKh, Fl4SpecA64.scOf, hk, hkv, h, hs sc h]

/-- `checkDomainTime` in two runs after `awaken`, without `ChkPre`: a silent candidate is handled one run at a time. -/
theorem sev_chk_rr (aag : PASA L) (l : L) {s t : State DetExt} (hR : AwRel aag l s t) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {x y : Unit × State DetExt}
    (hx : x ∈ ((checkDomainTime : SMonad DetExt Unit) s).1) (hy : y ∈ ((checkDomainTime : SMonad DetExt Unit) t).1) :
    SchedRel aag l x.2 y.2 := by
  have re : ∀ {a b : Unit × State DetExt}, a ∈ ((rescheduleRequired : SMonad DetExt Unit) { s with reprogramTimer := true }).1 →
      b ∈ ((rescheduleRequired : SMonad DetExt Unit) { t with reprogramTimer := true }).1 → SchedRel aag l a.2 b.2 := fun {a b} ha hb => by
    have hR' := hR.toSchedRel.reprog true true
    by_cases hs : SilentAct aag l s
    · have ht : SilentAct aag l t := by
        rcases hR.act with h | h
        · exact fun p hp => hs p (h.trans hp)
        · exact silentAct_of_domSil hR.ht.dom hR.ht.swDom (hR.curDomain ▸ h)
      obtain ⟨e1, a1, c1, s1⟩ := rescheduleRequired_silent aag l (σ := { s with reprogramTimer := true }) hR.hs.dom hd hs ha
      obtain ⟨e2, a2, c2, s2⟩ := rescheduleRequired_silent aag l (σ := { t with reprogramTimer := true }) hR.ht.dom hd ht hb
      exact ⟨(e1.symm.trans hR'.eq).trans e2, (a1.symm.trans hR'.aff).trans a2, by rw [c1, c2]; exact hR'.ct, Or.inl (s1.trans s2.symm)⟩
    · have hsw : ∀ p, s.schedulerAction = .switchThread p → aag.canRead p ∨ Silent aag l p := fun p hp => by
        obtain ⟨z, hk, hz⟩ := hR.hs.swDom p hp
        rcases hcls s.curDomain with h | h
        · exact Or.inl (canRead_of_dom hd h (hz ▸ hR.hs.dom p z hk))
        · exact Or.inr (silent_of_dom hR.hs.dom h hk hz)
      refine rescheduleRequired_rel aag l hR' hR.hs.dom hR.ht.dom hd hsw (fun p z sc hp hk hsc => ?_) ha hb
      refine hR.hs.scRead p z sc hk hsc ?_
      rcases hsw p hp with h | h
      · exact h
      · refine absurd (fun q (hq : s.schedulerAction = .switchThread q) => ?_) hs
        have e : SchedulerAction.switchThread p = .switchThread q := Eq.trans (Eq.symm hp) hq
        cases e
        exact h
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
    exact re h3 g3
  · exact absurd (hexp ▸ hc) hc'
  · exact absurd (hexp ▸ hc') hc
  · rw [e, f]
    exact hR.toSchedRel

/-- The candidate after `checkDomainTime` is a thread of the current domain. -/
theorem sev_sw {aag : PASA L} {l : L} {a u : State DetExt} (hI : AwInv aag l a) (fu : sfv_Fr a u)
    (k : (isCurDomainExpired a ≠ true ∧ u.schedulerAction = a.schedulerAction) ∨ (isCurDomainExpired a = true ∧ u.schedulerAction = .chooseNewThread)) :
    ∀ p, u.schedulerAction = .switchThread p → ∃ x, u.kheap p = some (.tcb x) ∧ x.tcbDomain = u.curDomain := fun p hp => by
  rcases k with ⟨-, e⟩ | ⟨-, e⟩
  · rw [fu.eq]; exact hI.swDom p (e ▸ hp)
  · rw [e] at hp; cases hp

/-- Actions that differ after `checkDomainTime` differed after `awaken`, in a silent domain. -/
theorem sev_diff {aag : PASA L} {l : L} {a b u v : State DetExt} (hAw : AwRel aag l a b) (fu : sfv_Fr a u)
    (ku : (isCurDomainExpired a ≠ true ∧ u.schedulerAction = a.schedulerAction) ∨ (isCurDomainExpired a = true ∧ u.schedulerAction = .chooseNewThread))
    (kv : (isCurDomainExpired b ≠ true ∧ v.schedulerAction = b.schedulerAction) ∨ (isCurDomainExpired b = true ∧ v.schedulerAction = .chooseNewThread))
    (h : u.schedulerAction ≠ v.schedulerAction) : DomSil aag l u.curDomain := by
  have eab : isCurDomainExpired a = isCurDomainExpired b := by unfold isCurDomainExpired; rw [(hAw.eq 0 .resumeCurThread).domainTime]
  rcases ku with ⟨ne, e1⟩ | ⟨ex, e1⟩
  · have e2 := (kv.resolve_right fun k => ne (eab.trans k.1)).2
    have hc : u.curDomain = a.curDomain := by rw [fu.eq]
    rw [hc]
    exact hAw.act.resolve_left fun k => h (e1.trans (k.trans e2.symm))
  · exact absurd (e1.trans (kv.resolve_left fun k => k.1 (eab ▸ ex)).2.symm) h

/-- The dispatch in a silent current domain: no `ArmPreFV`, so the two runs may disagree on `schedulable` of the current thread. -/
theorem sev_silent (aag : PASA L) (l : L) {u v : State DetExt} (hRc : SchedRel aag l u v) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) (qs : ChQV aag l u) (qt : ChQV aag l v) (vr : VRel aag u v)
    (idle : u.idleThread = v.idleThread) (hsil : DomSil aag l u.curDomain) (cds : CtDom u u.curThread) (cdt : CtDom v v.curThread)
    {xs xt : Tcb} (hks : u.kheap u.curThread = some (.tcb xs)) (hkt : v.kheap u.curThread = some (.tcb xt))
    (cur : (aag.canRead u.curThread ∧ schedulable u.curThread u = schedulable u.curThread v ∧ xs = xt) ∨ Silent aag l u.curThread)
    (sw : ∀ p, u.schedulerAction = .switchThread p → ∃ x, u.kheap p = some (.tcb x) ∧ x.tcbDomain = u.curDomain)
    (swt : ∀ p, v.schedulerAction = .switchThread p → ∃ x, v.kheap p = some (.tcb x) ∧ x.tcbDomain = v.curDomain)
    (exh : u.domainTime = 0 → u.schedulerAction = .chooseNewThread ∧ v.schedulerAction = .chooseNewThread)
    {z z' : Unit × State DetExt}
    (hz : z ∈ (armK (fun _ => pure ()) u.curThread (schedulable u.curThread u) u.schedulerAction u).1)
    (hz' : z' ∈ (armK (fun _ => pure ()) v.curThread (schedulable v.curThread v) v.schedulerAction v).1) :
    SchedEq aag z.2 z'.2 ∧ AffectsEquiv aag l z.2 z'.2 ∧ z.2.schedulerAction = .resumeCurThread ∧ z'.2.schedulerAction = .resumeCurThread ∧
      CtOut aag l z.2.curThread z'.2.curThread := by
  have hdc : u.curDomain = v.curDomain := (hRc.eq 0 .resumeCurThread).curDomain
  have hdt : u.domainTime = v.domainTime := (hRc.eq 0 .resumeCurThread).domainTime
  by_cases h0 : u.domainTime = 0
  · obtain ⟨e1, e2⟩ := exh h0
    rw [e1] at hz
    rw [e2] at hz'
    obtain ⟨e, he, h1⟩ := bind_mem hz
    obtain ⟨f, hf, h2⟩ := bind_mem h1
    obtain ⟨e', he', h1'⟩ := bind_mem hz'
    obtain ⟨g, hg, h2'⟩ := bind_mem h1'
    have ez : z = f := h2
    have ez' : z' = g := h2'
    subst ez ez'
    rw [← hRc.ct] at he'
    obtain ⟨f1, f2, ct, sa1, sa2⟩ := choose_arm_rrV aag l hRc.eq hRc.aff qs qt vr hd hcls idle hks hkt cur he he' hf hg
    exact ⟨f1, f2, sa1, sa2, ct⟩
  · obtain ⟨a1, b1, s1, sa⟩ := arm_unaryV aag l hd qs hsil h0 cds sw hz
    obtain ⟨a2, b2, s2, sa'⟩ := arm_unaryV aag l hd qt (hdc ▸ hsil) (hdt ▸ h0) cdt swt hz'
    exact ⟨(a1.symm.trans hRc.eq).trans a2, (b1.symm.trans hRc.aff).trans b2, sa, sa', Or.inr ⟨s1, s2⟩⟩

/-- The dispatch after `checkDomainTime`, split on the class of the current domain. A silent domain needs no `ArmPreFV`. -/
theorem sev_arm (aag : PASA L) (l : L) {s t a b u v : State DetExt} (hP : sev_Pre aag l s t) (hAw : AwRel aag l a b) (hRc : SchedRel aag l u v)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (fa : sfv_Fr s a) (fb : sfv_Fr t b) (fu : sfv_Fr a u) (fv : sfv_Fr b v)
    (ku : (isCurDomainExpired a ≠ true ∧ u.schedulerAction = a.schedulerAction) ∨ (isCurDomainExpired a = true ∧ u.schedulerAction = .chooseNewThread))
    (kv : (isCurDomainExpired b ≠ true ∧ v.schedulerAction = b.schedulerAction) ∨ (isCurDomainExpired b = true ∧ v.schedulerAction = .chooseNewThread))
    {z z' : Unit × State DetExt}
    (hz : z ∈ (armK (fun _ => pure ()) u.curThread (schedulable u.curThread u) u.schedulerAction u).1)
    (hz' : z' ∈ (armK (fun _ => pure ()) v.curThread (schedulable v.curThread v) v.schedulerAction v).1) :
    SchedEq aag z.2 z'.2 ∧ AffectsEquiv aag l z.2 z'.2 ∧ z.2.schedulerAction = .resumeCurThread ∧ z'.2.schedulerAction = .resumeCurThread ∧
      CtOut aag l z.2.curThread z'.2.curThread := by
  have qs := sev_chQV hP.qs (fa.trans fu)
  have qt := sev_chQV hP.qt (fb.trans fv)
  have cds := sev_ctDom hP.cds (fa.trans fu)
  have cdt := sev_ctDom hP.cdt (fb.trans fv)
  have vr : VRel aag u v := hP.vr.frame (by rw [(fa.trans fu).eq]) (by rw [(fb.trans fv).eq]) (by rw [(fa.trans fu).eq]) (by rw [(fb.trans fv).eq])
  have iu : u.idleThread = s.idleThread := by rw [(fa.trans fu).eq]
  have iv : v.idleThread = t.idleThread := by rw [(fb.trans fv).eq]
  have idle : u.idleThread = v.idleThread := by rw [iu, iv]; exact hP.idle
  have sw := sev_sw hAw.hs fu ku
  have swt := sev_sw hAw.ht fv kv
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
  rcases hcls u.curDomain with hr | hsil
  · have bb : schedulable u.curThread u = schedulable u.curThread v := by
      by_cases hi : u.curThread = u.idleThread
      · have eu : u.kheap = s.kheap := by rw [(fa.trans fu).eq]
        have ev : v.kheap = t.kheap := by rw [(fb.trans fv).eq]
        have k1 : s.kheap s.idleThread = some (.tcb xs) := by rw [← eu, ← iu, ← hi]; exact hks
        have k2 : t.kheap t.idleThread = some (.tcb xt) := by rw [← ev, ← iv, ← idle, ← hi]; exact hkt
        rw [sev_idle hks (hP.irs _ k1), sev_idle hkt (hP.irt _ k2)]
      · exact sev_schedulable hRc.eq scr hks (canRead_of_dom hd hr ((hcd.resolve_left hi) ▸ qs.dom _ xs hks))
    refine arm_rrV aag l hd hcls hRc
      { ct := Or.inl ⟨hRc.ct, cls⟩, qs := qs, qt := qt, idle := idle, vr := vr, cur := ⟨xs, xt, hks, hkt, cur⟩, bb := bb
        cds := ⟨xs, hks, hcd⟩, cdt := sev_ctDom hP.cdt (fb.trans fv), sw := sw, swt := swt
        nz := fun h h0 => ?_, diff := fun h => ?_ } hz hz'
    · obtain ⟨e1, e2⟩ := exh h0
      rcases h with h | ⟨p, hp⟩
      · exact h (e1.trans e2.symm)
      · rw [e1] at hp; cases hp
    · exact sev_diff hAw fu ku kv h
  · exact sev_silent aag l hRc hd hcls qs qt vr idle hsil ⟨xs, hks, hcd⟩ (sev_ctDom hP.cdt (fb.trans fv)) hks hkt cur sw swt exh hz hz'

/-- **`schedule` in two runs with VCPUs, from its entry**: `scheduleV_rr` with `sev_Pre` for `hArm`, and no `hChk`. -/
theorem scheduleV_rr2 (aag : PASA L) (l : L) {s t : State DetExt} (hR : AwRel aag l s t) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) (hP : sev_Pre aag l s t)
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
  have hRc := sev_chk_rr aag l hAw hd hcls hc hdd
  obtain ⟨fu, ku⟩ := sfv_chk hc
  obtain ⟨fv, kv⟩ := sfv_chk hdd
  obtain ⟨z, hz, hxz⟩ := armK_split h
  obtain ⟨z', hz', hxz'⟩ := armK_split h'
  obtain ⟨e1, e2, e4, e5, e3⟩ := sev_arm aag l hP hAw hRc hd hcls (sfv_awaken hR.hs ha) (sfv_awaken hR.ht hb) fu fv ku kv hz hz'
  obtain ⟨xs, xt, scp, scp', k1, k2, k3, k4, k5, k6, k7⟩ := hSc a ha b hb c hc d hdd z hz z' hz'
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := scAndTimer_rr aag l e1 e2 k1 k2 k3 k4 k5 k6 k7 hxz hxz'
  exact ⟨r1, r2, r5.trans e4, r6.trans e5, by rw [r3, r4]; exact e3⟩

end

end Fl4ProofsA64.P4
