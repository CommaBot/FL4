/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: `chooseThread` and `scheduleChooseNewThread` in two runs** at the `SchedEqX` level:
`chooseThread` runs in lock-step in a readable domain and to its own start in a silent one. Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.ConfSchedLiftX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]


/-! ### `ChInX` survives the domain switch -/

theorem xfe_upd_inv {f : Tcb → Tcb} {p : Option ObjRef} {K : ObjRef → Option KernelObject} {t : ObjRef} {x' : Tcb}
    (h : xfe_upd f p K t = some (.tcb x')) (hf : ∀ y, (f y).tcbDomain = y.tcbDomain) :
    ∃ x, K t = some (.tcb x) ∧ x'.tcbDomain = x.tcbDomain := by
  unfold xfe_upd at h
  split_ifs at h
  · rcases hk : K t with _ | ko
    · simp [hk] at h
    · cases ko <;> simp [hk, xfe_obj] at h
      next t0 =>
        subst h
        exact ⟨t0, rfl, hf t0⟩
  · exact ⟨x', h, rfl⟩

theorem xfe_heap_inv {σ : State DetExt} {new : Option ObjRef} {t : ObjRef} {x' : Tcb} (h : xfe_heap σ new t = some (.tcb x')) :
    ∃ x, σ.kheap t = some (.tcb x) ∧ x'.tcbDomain = x.tcbDomain := by
  unfold xfe_heap at h
  obtain ⟨x1, h1, d1⟩ := xfe_upd_inv h (fun _ => rfl)
  obtain ⟨x2, h2, d2⟩ := xfe_upd_inv h1 (fun _ => rfl)
  obtain ⟨x3, h3, d3⟩ := xfe_upd_inv h2 (fun _ => rfl)
  exact ⟨x3, h3, d1.trans (d2.trans d3)⟩

theorem ChInX.prep [X86HwP] {aag : PASX L} {l : L} {σ : State DetExt} (h : ChInX aag l σ) {y : Unit × State DetExt}
    (hy : y ∈ ((archPrepareNextDomain : SMonad DetExt Unit) σ).1) : ChInX aag l (wuResetX (ndFX y.2)) := by
  obtain ⟨M, ex, -, -⟩ := xfe_switch (new := none) hy
  rw [ex]
  exact
    { dom := fun p x' hk => by
        obtain ⟨x, hx, hd⟩ := xfe_heap_inv (σ := σ) (new := none) hk
        rw [hd]
        exact h.dom p x hx
      pick := fun d hne => by
        obtain ⟨x, hx, hdx⟩ := h.pick d hne
        obtain ⟨x', hx', hd', -⟩ := xfe_heap_tcb (new := none) hx
        exact ⟨x', hx', hd'.trans hdx⟩
      fpu := fun o ho => absurd ho (by simp [wuResetX, ndFX, xfe_post])
      idle := h.idle }

/-! ### `chooseThread` in two runs -/

/-- The current thread after a scheduling step: the same readable-or-silent thread in both runs, or silent in both. -/
def CtOutX (aag : PASX L) (l : L) (a b : ObjRef) : Prop := (a = b ∧ (aag.canRead a ∨ SilentX aag l a)) ∨ (SilentX aag l a ∧ SilentX aag l b)

/-- **`chooseThread` in a readable domain, two runs**: equal queues, so the same thread (or the same idle thread) is picked. -/
theorem choose_lockX [X86HwP] (aag : PASX L) (l : L) {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    (hIs : ChInX aag l s) (hIt : ChInX aag l t) (hd : aag.DomainsDistinct) (hdr : aag.canReadDomain s.curDomain)
    (hidle : s.idleThread = t.idleThread) {x y : Unit × State DetExt} (hx : x ∈ ((chooseThread : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((chooseThread : SMonad DetExt Unit) t).1) :
    SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ (x.2.curThread = y.2.curThread ∧ (aag.canRead x.2.curThread ∨ SilentX aag l x.2.curThread)) ∧
      x.2.curSc = s.curSc ∧ y.2.curSc = t.curSc ∧ x.2.consumedTime = s.consumedTime ∧ y.2.consumedTime = t.consumedTime ∧
      x.2.reprogramTimer = s.reprogramTimer ∧ y.2.reprogramTimer = t.reprogramTimer := by
  have hdt : s.curDomain = t.curDomain := (hS 0 .resumeCurThread).curDomain
  have hq : s.readyQueues s.curDomain = t.readyQueues t.curDomain := by
    obtain ⟨l', hm, hr'⟩ := hdr
    rw [← hdt]
    exact ((hS 0 .resumeCurThread).states l' hr').readyQueues s.curDomain ⟨l', hm, rfl⟩
  rcases chooseThread_casesX hx with ⟨he, h1⟩ | ⟨hne, h1⟩ <;> rcases chooseThread_casesX hy with ⟨he', h2⟩ | ⟨hne', h2⟩
  · obtain ⟨c1, e1⟩ := idle_evalX h1
    obtain ⟨c2, e2⟩ := idle_evalX h2
    rw [e1, e2]
    exact ⟨(show SchedEqX aag (xcb_setCr3 s c1) (xcb_setCr3 t c2) from fun c0 a0 => xcb_reads_cr3 (hS c0 a0) c1 c2).ctBoth _ _,
      (xcb_affects_cr3 hA c1 c2).ctBoth _ _, ⟨hidle, Or.inr hIs.idle⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd (fun prio => by rw [← hq]; exact he prio) hne'
  · exact absurd (fun prio => by rw [hq]; exact he' prio) hne
  · obtain ⟨xs, hks, hdxs⟩ := hIs.pick _ hne
    obtain ⟨xt, hkt, hdxt⟩ := hIt.pick _ hne'
    have hp : the (maxNonEmptyQueue (s.readyQueues s.curDomain)).head? = the (maxNonEmptyQueue (t.readyQueues t.curDomain)).head? := by
      rw [hq]
    rw [hp] at hks h1
    have hrd : aag.canRead (the (maxNonEmptyQueue (t.readyQueues t.curDomain)).head?) := by
      obtain ⟨l0, e0⟩ := hd s.curDomain
      obtain ⟨l', hm, hr'⟩ := hdr
      have m1 := hIs.dom _ xs hks
      rw [hdxs, e0] at m1
      rw [e0] at hm
      show SubjectReads aag.policy aag.subject _
      rw [Set.mem_singleton_iff.mp m1, ← Set.mem_singleton_iff.mp hm]
      exact hr'
    have hxx : xs = xt := by
      have e := kheap_eq_schedX hS hrd
      rw [hks, hkt] at e
      exact KernelObject.tcb.inj (Option.some.inj e)
    subst hxx
    obtain ⟨hdxs', z1, hz1, e1⟩ := guardedSwitchTo_evalX hks h1
    obtain ⟨hdxt', z2, hz2, e2⟩ := guardedSwitchTo_evalX hkt h2
    obtain ⟨hsw, hAsw⟩ := xas_switch_sched hS hA hd ⟨hIs.fpu, hIs.dom⟩ ⟨hIt.fpu, hIt.dom⟩ hks hdxs' hkt hdxt' (fun _ => rfl) hz1 hz2
    have f1 := (arch_factsX hks hz1).2
    have f2 := (arch_factsX hkt hz2).2
    rw [e1, e2]
    exact ⟨(rqMap_equiv hsw hAsw xs.tcbDomain xs.tcbPriority (tcbSchedDequeue _)).1.ctBoth _ _,
      (rqMap_equiv hsw hAsw xs.tcbDomain xs.tcbPriority (tcbSchedDequeue _)).2.ctBoth _ _, ⟨rfl, Or.inl hrd⟩, f1.2.1, f2.2.1,
      f1.2.2.1, f2.2.2.1, f1.2.2.2.2.1, f2.2.2.2.2.1⟩

/-- **`chooseThread` in two runs**: lock-step in a readable domain, each run to its own start in a silent one. -/
theorem choose_rrX [X86HwP] (aag : PASX L) (l : L) {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    (hIs : ChInX aag l s) (hIt : ChInX aag l t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hidle : s.idleThread = t.idleThread) {c c' : Unit × State DetExt} (hc : c ∈ ((chooseThread : SMonad DetExt Unit) s).1)
    (hc' : c' ∈ ((chooseThread : SMonad DetExt Unit) t).1) :
    SchedEqX aag c.2 c'.2 ∧ AffectsEquivX aag l c.2 c'.2 ∧ CtOutX aag l c.2.curThread c'.2.curThread ∧ c.2.curSc = s.curSc ∧
      c'.2.curSc = t.curSc ∧ c.2.consumedTime = s.consumedTime ∧ c'.2.consumedTime = t.consumedTime ∧
      c.2.reprogramTimer = s.reprogramTimer ∧ c'.2.reprogramTimer = t.reprogramTimer := by
  rcases hcls s.curDomain with hr | hsil
  · obtain ⟨e, a, ct, cs, cs', cn, cn', rp, rp'⟩ := choose_lockX aag l hS hA hIs hIt hd hr hidle hc hc'
    exact ⟨e, a, Or.inl ct, cs, cs', cn, cn', rp, rp'⟩
  · have hdt : s.curDomain = t.curDomain := (hS 0 .resumeCurThread).curDomain
    have hsil' : DomSilX aag l t.curDomain := by rw [← hdt]; exact hsil
    obtain ⟨e1, a1, s1, -, cs1, cn1, -, rp1⟩ := choose_unaryX aag l hIs hsil hc
    obtain ⟨e2, a2, s2, -, cs2, cn2, -, rp2⟩ := choose_unaryX aag l hIt hsil' hc'
    exact ⟨(e1.symm.trans hS).trans e2, (a1.symm.trans hA).trans a2, Or.inr ⟨s1, s2⟩, cs1, cs2, cn1, cn2, rp1, rp2⟩

theorem StatesEquivForX.saR {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (a a' : SchedulerAction) :
    StatesEquivForX P Q R S T { s with schedulerAction := a } { t with schedulerAction := a' } :=
  { kheap := h.kheap, machine := h.machine, cdt := h.cdt, cdtList := h.cdtList, isOriginal := h.isOriginal,
    irqStates := h.irqStates, irqNode := h.irqNode, x64Irq := h.x64Irq, irqMasks := h.irqMasks, ioPorts := h.ioPorts,
    readyQueues := h.readyQueues, asids := h.asids, fpu := h.fpu, releaseQueue := h.releaseQueue }

/-- **`scheduleChooseNewThread` in two runs**: the domain switch in lock-step when the (equal) domain time is up, then `chooseThread`. -/
theorem scn_rrX [X86HwP] (aag : PASX L) (l : L) {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    (hIs : ChInX aag l s) (hIt : ChInX aag l t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hidle : s.idleThread = t.idleThread) {x y : Unit × State DetExt}
    (hx : x ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) s).1) (hy : y ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) t).1) :
    SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ CtOutX aag l x.2.curThread y.2.curThread ∧ x.2.schedulerAction = .resumeCurThread ∧
      y.2.schedulerAction = .resumeCurThread ∧ x.2.curSc = s.curSc ∧ y.2.curSc = t.curSc ∧ x.2.consumedTime = s.consumedTime ∧
      y.2.consumedTime = t.consumedTime ∧ x.2.reprogramTimer = (if s.domainTime = 0 then true else s.reprogramTimer) ∧
      y.2.reprogramTimer = (if t.domainTime = 0 then true else t.reprogramTimer) := by
  have hdtm : s.domainTime = t.domainTime := (hS 0 .resumeCurThread).domainTime
  unfold scheduleChooseNewThread at hx hy
  obtain ⟨a1, ha1, h1⟩ := bind_mem hx
  obtain ⟨b1, hb1, g1⟩ := bind_mem hy
  have e1 : a1 = (s.domainTime, s) := ha1
  have f1 : b1 = (t.domainTime, t) := hb1
  rw [e1] at h1
  rw [f1] at g1
  dsimp only at h1 g1
  obtain ⟨a2, ha2, h2⟩ := bind_mem h1
  obtain ⟨b2, hb2, g2⟩ := bind_mem g1
  obtain ⟨c, hc, h3⟩ := bind_mem h2
  obtain ⟨c', hc', g3⟩ := bind_mem g2
  have ex : x = ((), { c.2 with schedulerAction := .resumeCurThread }) := h3
  have ey : y = ((), { c'.2 with schedulerAction := .resumeCurThread }) := g3
  have fin : SchedEqX aag c.2 c'.2 → AffectsEquivX aag l c.2 c'.2 → SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := fun e a => by
    rw [ex, ey]
    exact ⟨fun c0 a0 => e c0 a0, fun hc => (a hc).saR _ _⟩
  have fin2 : ∀ e a, SchedEqX aag c.2 c'.2 → AffectsEquivX aag l c.2 c'.2 → CtOutX aag l c.2.curThread c'.2.curThread →
      c.2.curSc = s.curSc → c'.2.curSc = t.curSc → c.2.consumedTime = s.consumedTime → c'.2.consumedTime = t.consumedTime →
      c.2.reprogramTimer = e → c'.2.reprogramTimer = a →
      SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ CtOutX aag l x.2.curThread y.2.curThread ∧ x.2.schedulerAction = .resumeCurThread ∧
        y.2.schedulerAction = .resumeCurThread ∧ x.2.curSc = s.curSc ∧ y.2.curSc = t.curSc ∧ x.2.consumedTime = s.consumedTime ∧
        y.2.consumedTime = t.consumedTime ∧ x.2.reprogramTimer = e ∧ y.2.reprogramTimer = a :=
    fun e a se af ct cs cs' cn cn' rp rp' => by
      obtain ⟨f1, f2⟩ := fin se af
      rw [ex, ey] at f1 f2 ⊢
      exact ⟨f1, f2, ct, rfl, rfl, cs, cs', cn, cn', rp, rp'⟩
  have pf : ∀ {σ : State DetExt} {p : Unit × State DetExt}, p ∈ ((archPrepareNextDomain : SMonad DetExt Unit) σ).1 →
      (wuResetX (ndFX p.2)).idleThread = σ.idleThread ∧ (wuResetX (ndFX p.2)).curSc = σ.curSc ∧
        (wuResetX (ndFX p.2)).consumedTime = σ.consumedTime ∧ (wuResetX (ndFX p.2)).reprogramTimer = true := fun {σ p} h => by
    obtain ⟨M, ex, -, -⟩ := xfe_switch (new := none) h
    rw [ex]
    exact ⟨rfl, rfl, rfl, by first | rfl | simp [wuResetX, ndFX, xfe_post]⟩
  by_cases hz : s.domainTime = 0
  · have hz' : t.domainTime = 0 := hdtm ▸ hz
    obtain ⟨-, hb⟩ := (when_memS ha2).resolve_right (fun h => h.1 hz)
    obtain ⟨-, hb'⟩ := (when_memS hb2).resolve_right (fun h => h.1 hz')
    obtain ⟨p1, hp1, hp2⟩ := bind_mem hb
    obtain ⟨q1, hq1, hq2⟩ := bind_mem hb'
    obtain ⟨hP, hPA⟩ := prepare_schedX hS hA hd ⟨hIs.fpu, hIs.dom⟩ ⟨hIt.fpu, hIt.dom⟩ hp1 hq1
    obtain ⟨hi1, hc1, hn1, hr1⟩ := pf hp1
    obtain ⟨hi2, hc2, hn2, hr2⟩ := pf hq1
    have en := nextDomain_evalX hp2
    have en' := nextDomain_evalX hq2
    rw [en] at hc
    rw [en'] at hc'
    obtain ⟨e, a, ct, cs, cs', cn, cn', rp, rp'⟩ := choose_rrX aag l hP.nd2 hPA.nd2 (hIs.prep hp1) (hIt.prep hq1) hd hcls
      (hi1.trans (hidle.trans hi2.symm)) hc hc'
    rw [if_pos hz, if_pos hz']
    exact fin2 true true e a ct (cs.trans hc1) (cs'.trans hc2) (cn.trans hn1) (cn'.trans hn2) (rp.trans hr1) (rp'.trans hr2)
  · have hz' : ¬ t.domainTime = 0 := fun h => hz (hdtm ▸ h)
    obtain ⟨-, e2⟩ := (when_memS ha2).resolve_left (fun h => hz h.1)
    obtain ⟨-, e2'⟩ := (when_memS hb2).resolve_left (fun h => hz' h.1)
    rw [e2] at hc
    rw [e2'] at hc'
    obtain ⟨e, a, ct, cs, cs', cn, cn', rp, rp'⟩ := choose_rrX aag l hS hA hIs hIt hd hcls hidle hc hc'
    rw [if_neg hz, if_neg hz']
    exact fin2 _ _ e a ct cs cs' cn cn' rp rp'

end

end Fl4Proofs.P4
