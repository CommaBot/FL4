/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: `schedule` in two runs from facts at its entry** (`scheduleX_rr2`; port of the A64
`scheduleV_rr2`), every scheduler action.

`xss_schedule_rr`'s `hChk` is not needed (`xsev_chk_rr`) and its `ArmSwPreX` is replaced by `sev_PreX` on the entry states. In a readable
domain the two dispatches run in lock step (`choose_arm_rrX`, `xss_branch_rr`); in a silent one each run is invisible on its own
(`xsev_arm_unary`), except when the domain time is exhausted, where both choose a new thread.

[S] `sev_PreX`; `hSc` (the `scAndTimer` premises, still on the intermediate states, as in the A64 version). [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfSchedEntryX
import Fl4Proofs.P4.ConfSchedSwitchThreadX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- What a related dispatch gives `scAndTimer`. -/
def xsev_Out (aag : PASX L) (l : L) (u v : State DetExt) : Prop :=
  SchedEqX aag u v ∧ AffectsEquivX aag l u v ∧ u.schedulerAction = .resumeCurThread ∧ v.schedulerAction = .resumeCurThread ∧
    CtOutX aag l u.curThread v.curThread

theorem xsev_armK_split {ct : ObjRef} {b : Bool} {act : SchedulerAction} {σ : State DetExt} {x : Unit × State DetExt}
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

/-- `chooseNewThread` in both runs. -/
theorem xsev_choose [X86HwP] (aag : PASX L) (l : L) {u v : State DetExt} (hRc : SchedRelX aag l u v) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d) (qs : ChQX aag l u) (qt : ChQX aag l v) (idle : u.idleThread = v.idleThread)
    {xs xt : Tcb} (hks : u.kheap u.curThread = some (.tcb xs)) (hkt : v.kheap u.curThread = some (.tcb xt))
    (cur : (aag.canRead u.curThread ∧ schedulable u.curThread u = schedulable u.curThread v ∧ xs = xt) ∨ SilentX aag l u.curThread)
    {z z' : Unit × State DetExt}
    (hz : z ∈ (armK (fun _ => pure ()) u.curThread (schedulable u.curThread u) .chooseNewThread u).1)
    (hz' : z' ∈ (armK (fun _ => pure ()) v.curThread (schedulable v.curThread v) .chooseNewThread v).1) : xsev_Out aag l z.2 z'.2 := by
  obtain ⟨e, he, h1⟩ := bind_mem hz
  obtain ⟨f, hf, h2⟩ := bind_mem h1
  obtain ⟨e', he', h1'⟩ := bind_mem hz'
  obtain ⟨g, hg, h2'⟩ := bind_mem h1'
  have ez : z = f := h2
  have ez' : z' = g := h2'
  rw [← hRc.ct] at he'
  obtain ⟨f1, f2, ct, sa1, sa2⟩ := choose_arm_rrX aag l hRc.eq hRc.aff qs qt hd hcls idle hks hkt cur he he' hf hg
  rw [ez, ez']
  exact ⟨f1, f2, sa1, sa2, ct⟩

/-- **The dispatch after `checkDomainTime`**, from the facts at the entry of `schedule`. -/
theorem xsev_arm [X86HwP] (aag : PASX L) (l : L) {s t a b u v : State DetExt} (hP : sev_PreX aag l s t) (hAw : AwRelX aag l a b)
    (hRc : SchedRelX aag l u v) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (fa : sfx_Fr s a) (fb : sfx_Fr t b) (fu : sfx_Fr a u) (fv : sfx_Fr b v)
    (ku : (isCurDomainExpired a ≠ true ∧ u.schedulerAction = a.schedulerAction) ∨
      (isCurDomainExpired a = true ∧ u.schedulerAction = .chooseNewThread))
    (kv : (isCurDomainExpired b ≠ true ∧ v.schedulerAction = b.schedulerAction) ∨
      (isCurDomainExpired b = true ∧ v.schedulerAction = .chooseNewThread))
    {z z' : Unit × State DetExt}
    (hz : z ∈ (armK (fun _ => pure ()) u.curThread (schedulable u.curThread u) u.schedulerAction u).1)
    (hz' : z' ∈ (armK (fun _ => pure ()) v.curThread (schedulable v.curThread v) v.schedulerAction v).1) :
    xsev_Out aag l z.2 z'.2 := by
  have su := fa.trans fu
  have tv := fb.trans fv
  obtain ⟨uk, -, -, ui, -, ut⟩ := xsev_fr su
  obtain ⟨vk, -, -, vi, -, -⟩ := xsev_fr tv
  have qs := xsev_chQ hP.qs su
  have qt := xsev_chQ hP.qt tv
  have cds := xsev_ctDom hP.cds su
  have cdt := xsev_ctDom hP.cdt tv
  have idle : u.idleThread = v.idleThread := by rw [ui, vi]; exact hP.idle
  have sw := xsev_swDom hAw.hs fu ku
  have swt := xsev_swDom hAw.ht fv kv
  have hdc : u.curDomain = v.curDomain := (hRc.eq 0 .resumeCurThread).curDomain
  have hdt : u.domainTime = v.domainTime := (hRc.eq 0 .resumeCurThread).domainTime
  have exh : u.domainTime = 0 → u.schedulerAction = .chooseNewThread ∧ v.schedulerAction = .chooseNewThread := fun h0 => by
    have s0 : s.domainTime = 0 := ut.symm.trans h0
    have a0 : a.domainTime = 0 := (xsev_fr fa).2.2.2.2.2.trans s0
    have b0 : b.domainTime = 0 := ((hAw.eq 0 .resumeCurThread).domainTime).symm.trans a0
    have ea : isCurDomainExpired a = true := decide_eq_true ⟨hP.dz s0, a0⟩
    have eb : isCurDomainExpired b = true := decide_eq_true ⟨hP.dz s0, b0⟩
    exact ⟨(ku.resolve_left fun h => h.1 ea).2, (kv.resolve_left fun h => h.1 eb).2⟩
  have cls : aag.canRead u.curThread ∨ SilentX aag l u.curThread := by
    obtain ⟨x, hk, h | h⟩ := cds
    · exact Or.inr (h ▸ qs.idle)
    · rcases hcls u.curDomain with hr | hs
      · exact Or.inl (xsev_canRead hd hr (h ▸ qs.dom _ x hk))
      · exact Or.inr (silent_of_domX qs.dom hs hk h)
  obtain ⟨xs, hks, hcd⟩ := id cds
  obtain ⟨xt, hkt, -⟩ := id cdt
  rw [← hRc.ct] at hkt
  have scr : ∀ p x sc, u.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead p → aag.canRead sc :=
    fun p x sc hk => hAw.hs.scRead p x sc (by rw [(xsev_fr fu).1] at hk; exact hk)
  have cur : (aag.canRead u.curThread ∧ schedulable u.curThread u = schedulable u.curThread v ∧ xs = xt) ∨
      SilentX aag l u.curThread := by
    refine cls.imp_left fun hr => ⟨hr, xsev_schedulable hRc.eq scr hr, ?_⟩
    have e := kheap_eq_schedX hRc.eq hr
    rw [hks, hkt] at e
    exact KernelObject.tcb.inj (Option.some.inj e)
  rcases hcls u.curDomain with hr | hsil
  swap
  · by_cases h0 : u.domainTime = 0
    · obtain ⟨e1, e2⟩ := exh h0
      rw [e1] at hz
      rw [e2] at hz'
      exact xsev_choose aag l hRc hd hcls qs qt idle hks hkt cur hz hz'
    · obtain ⟨a1, b1, s1, sa⟩ := xsev_arm_unary aag l hd qs hsil h0 cds sw hz
      obtain ⟨a2, b2, s2, sa'⟩ := xsev_arm_unary aag l hd qt (hdc ▸ hsil) (hdt ▸ h0) cdt swt hz'
      exact ⟨(a1.symm.trans hRc.eq).trans a2, (b1.symm.trans hRc.aff).trans b2, sa, sa', Or.inr ⟨s1, s2⟩⟩
  have act : u.schedulerAction = v.schedulerAction := by
    by_contra h
    exact (xsev_diff hAw fu ku kv h).1 hr
  cases hca : u.schedulerAction with
  | resumeCurThread =>
    have hva : v.schedulerAction = .resumeCurThread := act.symm.trans hca
    rw [hca] at hz
    rw [hva] at hz'
    have ez : z = ((), u) := hz
    have ez' : z' = ((), v) := hz'
    rw [ez, ez']
    exact ⟨hRc.eq, hRc.aff, hca, hva, Or.inl ⟨hRc.ct, cls⟩⟩
  | chooseNewThread =>
    have hva : v.schedulerAction = .chooseNewThread := act.symm.trans hca
    rw [hca] at hz
    rw [hva] at hz'
    exact xsev_choose aag l hRc hd hcls qs qt idle hks hkt cur hz hz'
  | switchThread p =>
    have hva : v.schedulerAction = .switchThread p := act.symm.trans hca
    rw [hca] at hz
    rw [hva] at hz'
    obtain ⟨f, hf, h2⟩ := bind_mem hz
    obtain ⟨g, hg, h2'⟩ := bind_mem hz'
    have ez : z = f := h2
    have ez' : z' = g := h2'
    rw [← hRc.ct] at hg
    obtain ⟨xp, hkp, hdp⟩ := sw p hca
    have hrd : aag.canRead p := xsev_canRead hd hr (hdp ▸ qs.dom p xp hkp)
    have hkp' : v.kheap p = some (.tcb xp) := (kheap_eq_schedX hRc.eq hrd).symm.trans hkp
    have hcl : (aag.canRead u.curThread ∧ schedulable u.curThread u = schedulable u.curThread v ∧ xs = xt) ∨
        (u.curThread = u.idleThread ∧ schedulable u.curThread u = false ∧ schedulable u.curThread v = false) := by
      by_cases hi : u.curThread = u.idleThread
      · have k1 : s.kheap s.idleThread = some (.tcb xs) := by rw [← uk, ← ui, ← hi]; exact hks
        have k2 : t.kheap t.idleThread = some (.tcb xt) := by rw [← vk, ← vi, ← idle, ← hi]; exact hkt
        exact Or.inr ⟨hi, xsev_idle hks (hP.irs _ k1), xsev_idle hkt (hP.irt _ k2)⟩
      · have hrc : aag.canRead u.curThread := xsev_canRead hd hr ((hcd.resolve_left hi) ▸ qs.dom _ xs hks)
        exact Or.inl (cur.resolve_right fun h => h.1 hrc)
    obtain ⟨f1, f2, ct, sa1, sa2⟩ := xss_branch_rr aag l hRc.eq hRc.aff qs qt hd hcls idle hr hks hkt hcl hkp hkp' hrd hf hg
    rw [ez, ez']
    exact ⟨f1, f2, sa1, sa2, ct⟩

/-- **`schedule` in two runs, from its entry.** -/
theorem scheduleX_rr2 [X86HwP] (aag : PASX L) (l : L) {s t : State DetExt} (hR : AwRelX aag l s t) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d) (hP : sev_PreX aag l s t)
    (hSc : ∀ u ∈ ((awaken : SMonad DetExt Unit) s).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) t).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1,
      ScPreX aag l z.2 z'.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((schedule : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedule : SMonad DetExt Unit) t).1) :
    xsev_Out aag l x.2 y.2 := by
  obtain ⟨a, ha, c, hc, h⟩ := schedule_split hx
  obtain ⟨b, hb, d, hdd, h'⟩ := schedule_split hy
  have hAw := awaken_rrX aag l hR hd ha hb
  have hRc := xsev_chk_rr aag l hAw hd hcls hc hdd
  obtain ⟨fu, ku⟩ := sfx_chk hc
  obtain ⟨fv, kv⟩ := sfx_chk hdd
  have rq : ∀ σ : State DetExt, AwInvX aag l σ → RqTcb σ := fun σ h t ht => by
    obtain ⟨x, sc, -, -, hk, hs, -⟩ := h.rqOk t ht
    exact ⟨x, hk, by rw [hs]; exact Option.some_ne_none _⟩
  obtain ⟨z, hz, hxz⟩ := xsev_armK_split h
  obtain ⟨z', hz', hxz'⟩ := xsev_armK_split h'
  obtain ⟨e1, e2, e4, e5, e3⟩ := xsev_arm aag l hP hAw hRc hd hcls (sfx_awaken (rq s hR.hs) ha).1 (sfx_awaken (rq t hR.ht) hb).1
    fu fv ku kv hz hz'
  obtain ⟨xs, xt, scp, scp', k1, k2, k3, k4, k5, k6, k7⟩ := hSc a ha b hb c hc d hdd z hz z' hz'
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := scAndTimer_rr aag l e1 e2 k1 k2 k3 k4 k5 k6 k7 hxz hxz'
  exact ⟨r1, r2, r5.trans e4, r6.trans e5, by rw [r3, r4]; exact e3⟩

end

end Fl4Proofs.P4
