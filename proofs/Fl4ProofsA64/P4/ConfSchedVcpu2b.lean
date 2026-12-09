/-
P4 (DESIGN.md §9), confidentiality **C10-V5, stage 2b: `chooseThread` and `scheduleChooseNewThread` in two runs, with VCPUs** (`choose_rr`,
`scn_rr` with `ChInV` and `VRel` instead of the VCPU-free scope). No new premise. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedVcpu2a

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- `archPrepareNextDomain` keeps the scheduler fields. -/
theorem v5_prepSK {σ : State DetExt} {p : Unit × State DetExt} (hp : p ∈ ((archPrepareNextDomain : SMonad DetExt Unit) σ).1) :
    v5_SK p.2 = v5_SK σ := by
  unfold archPrepareNextDomain at hp
  obtain ⟨y, hy, h1⟩ := bind_mem hp
  obtain ⟨mr, e⟩ := switchLocalFpuOwner_none_eval h1
  rw [e]
  exact v5_kpFlush (P := fun s => v5_SK s = v5_SK σ) ⟨fun _ _ h => h, fun _ _ _ _ _ h _ => h⟩ (fun _ _ h => h) σ rfl y hy

/-- **`chooseThread` in a silent domain, one run** (`choose_unary` with VCPUs). -/
theorem choose_unaryV (aag : PASA L) (l : L) {σ : State DetExt} (hI : ChInV aag l σ) (hd : DomSil aag l σ.curDomain) {r : Unit × State DetExt}
    (hr : r ∈ ((chooseThread : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ r.2 ∧ AffectsEquiv aag l σ r.2 ∧ Silent aag l r.2.curThread ∧ r.2.curDomain = σ.curDomain ∧ r.2.curSc = σ.curSc ∧
      r.2.consumedTime = σ.consumedTime ∧ r.2.schedulerAction = σ.schedulerAction ∧ r.2.reprogramTimer = σ.reprogramTimer := by
  rcases chooseThread_cases hr with ⟨-, h⟩ | ⟨hne, h⟩
  · obtain ⟨z, hz, e, F⟩ := v5_idleEval h
    simp only [v5_SK, Prod.mk.injEq] at F
    obtain ⟨f1, f2, f3, f4, f5, -⟩ := F
    obtain ⟨a, b⟩ := v5_idleSil hI.v hI.dom hd hz
    rw [e]
    exact ⟨a.ctR _, b.ctR _, hI.idle, f1, f2, f3, f4, f5⟩
  · obtain ⟨x, hk, hdx⟩ := hI.pick _ hne
    obtain ⟨-, z, hz, e⟩ := guardedSwitchToV_eval hk h
    rw [e]
    have hs := silent_of_dom hI.dom hd hk hdx
    obtain ⟨a1, b1⟩ := v5_switchSil hI.v hI.fpu hI.dom hd hk hdx hz
    obtain ⟨a2, b2⟩ := rqMap_silent (aag := aag) (l := l) (σ := z.2) (d := x.tcbDomain) (by rw [hdx]; exact hd.1)
      (by rw [hdx]; exact hd.2) x.tcbPriority (tcbSchedDequeue (the (maxNonEmptyQueue (σ.readyQueues σ.curDomain)).head?))
    exact ⟨(a1.sched.trans a2).ctR _, (b1.trans b2).ctR _, hs, (v5_archFacts hk hz).2⟩

/-- **`chooseThread` in a readable domain, two runs** (`choose_lock` with VCPUs). -/
theorem choose_lockV (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hIs : ChInV aag l s)
    (hIt : ChInV aag l t) (hV : VRel aag s t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) (hdr : aag.canReadDomain s.curDomain) (hidle : s.idleThread = t.idleThread)
    {x y : Unit × State DetExt} (hx : x ∈ ((chooseThread : SMonad DetExt Unit) s).1) (hy : y ∈ ((chooseThread : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ (x.2.curThread = y.2.curThread ∧ (aag.canRead x.2.curThread ∨ Silent aag l x.2.curThread)) ∧
      x.2.curDomain = s.curDomain ∧ y.2.curDomain = t.curDomain ∧
      x.2.curSc = s.curSc ∧ y.2.curSc = t.curSc ∧ x.2.consumedTime = s.consumedTime ∧ y.2.consumedTime = t.consumedTime ∧
      x.2.schedulerAction = s.schedulerAction ∧ y.2.schedulerAction = t.schedulerAction ∧ x.2.reprogramTimer = s.reprogramTimer ∧
      y.2.reprogramTimer = t.reprogramTimer := by
  have hdt : s.curDomain = t.curDomain := (hS 0 .resumeCurThread).curDomain
  have hq : s.readyQueues s.curDomain = t.readyQueues t.curDomain := by
    obtain ⟨l', hm, hr'⟩ := hdr
    rw [← hdt]
    exact ((hS 0 .resumeCurThread).states l' hr').readyQueues s.curDomain ⟨l', hm, rfl⟩
  rcases chooseThread_cases hx with ⟨he, h1⟩ | ⟨hne, h1⟩ <;> rcases chooseThread_cases hy with ⟨he', h2⟩ | ⟨hne', h2⟩
  · obtain ⟨z1, hz1, e1, F1⟩ := v5_idleEval h1
    obtain ⟨z2, hz2, e2, F2⟩ := v5_idleEval h2
    obtain ⟨hsw, hAsw⟩ := archSwitchToIdleThreadV_rr hS hA hIs.v hIt.v hV hIs.dom hIt.dom hd hcls hz1 hz2
    simp only [v5_SK, Prod.mk.injEq] at F1 F2
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := F1
    obtain ⟨b1, b2, b3, b4, b5, -⟩ := F2
    rw [e1, e2]
    exact ⟨hsw.ctBoth _ _, hAsw.ctBoth _ _, ⟨hidle, Or.inr hIs.idle⟩, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5⟩
  · exact absurd (fun prio => by rw [← hq]; exact he prio) hne'
  · exact absurd (fun prio => by rw [hq]; exact he' prio) hne
  · obtain ⟨xs, hks, hdxs⟩ := hIs.pick _ hne
    obtain ⟨xt, hkt, hdxt⟩ := hIt.pick _ hne'
    have hp : the (maxNonEmptyQueue (s.readyQueues s.curDomain)).head? = the (maxNonEmptyQueue (t.readyQueues t.curDomain)).head? := by rw [hq]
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
      have e := kheap_eq_sched hS hrd
      rw [hks, hkt] at e
      exact KernelObject.tcb.inj (Option.some.inj e)
    subst hxx
    obtain ⟨hdxs', z1, hz1, e1⟩ := guardedSwitchToV_eval hks h1
    obtain ⟨hdxt', z2, hz2, e2⟩ := guardedSwitchToV_eval hkt h2
    obtain ⟨hsw, hAsw⟩ := archSwitchToThreadV_rr hS hA hIs.v hIt.v hV hIs.fpu hIt.fpu hIs.dom hIt.dom hd hcls hks hkt (Or.inl rfl) hdxs' hdxt' hz1 hz2
    have f1 := (v5_archFacts hks hz1).2
    have f2 := (v5_archFacts hkt hz2).2
    rw [e1, e2]
    refine ⟨(show SchedEq aag _ _ from fun c0 a0 => (rqMap_equiv (hsw c0 a0) (hAsw.setCA c0 a0) xs.tcbDomain xs.tcbPriority (tcbSchedDequeue _)).1).ctBoth _ _,
      (hAsw.rqMapA xs.tcbDomain xs.tcbPriority (tcbSchedDequeue _)).ctBoth _ _, ⟨rfl, Or.inl hrd⟩, f1.1, f2.1, f1.2.1, f2.2.1, f1.2.2.1, f2.2.2.1,
      f1.2.2.2.1, f2.2.2.2.1, f1.2.2.2.2, f2.2.2.2.2⟩

/-- **`chooseThread` in two runs** (`choose_rr` with VCPUs). -/
theorem chooseV_rr (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hIs : ChInV aag l s)
    (hIt : ChInV aag l t) (hV : VRel aag s t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) (hidle : s.idleThread = t.idleThread)
    {c c' : Unit × State DetExt} (hc : c ∈ ((chooseThread : SMonad DetExt Unit) s).1) (hc' : c' ∈ ((chooseThread : SMonad DetExt Unit) t).1) :
    SchedEq aag c.2 c'.2 ∧ AffectsEquiv aag l c.2 c'.2 ∧ CtOut aag l c.2.curThread c'.2.curThread ∧ c.2.curSc = s.curSc ∧ c'.2.curSc = t.curSc ∧
      c.2.consumedTime = s.consumedTime ∧ c'.2.consumedTime = t.consumedTime ∧ c.2.reprogramTimer = s.reprogramTimer ∧
      c'.2.reprogramTimer = t.reprogramTimer := by
  rcases hcls s.curDomain with hr | hsil
  · obtain ⟨e, a, ct, -, -, cs, cs', cn, cn', -, -, rp, rp'⟩ := choose_lockV aag l hS hA hIs hIt hV hd hcls hr hidle hc hc'
    exact ⟨e, a, Or.inl ct, cs, cs', cn, cn', rp, rp'⟩
  · have hdt : s.curDomain = t.curDomain := (hS 0 .resumeCurThread).curDomain
    have hsil' : DomSil aag l t.curDomain := by rw [← hdt]; exact hsil
    obtain ⟨e1, a1, s1, -, cs1, cn1, -, rp1⟩ := choose_unaryV aag l hIs hsil hc
    obtain ⟨e2, a2, s2, -, cs2, cn2, -, rp2⟩ := choose_unaryV aag l hIt hsil' hc'
    exact ⟨(e1.symm.trans hS).trans e2, (a1.symm.trans hA).trans a2, Or.inr ⟨s1, s2⟩, cs1, cs2, cn1, cn2, rp1, rp2⟩

/-- **`scheduleChooseNewThread` in two runs** (`scn_rr` with VCPUs). -/
theorem scnV_rr (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hIs : ChInV aag l s)
    (hIt : ChInV aag l t) (hV : VRel aag s t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) (hidle : s.idleThread = t.idleThread)
    {x y : Unit × State DetExt} (hx : x ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ CtOut aag l x.2.curThread y.2.curThread ∧ x.2.schedulerAction = .resumeCurThread ∧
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
  have fields : ∀ {c c' : Unit × State DetExt} {u u' : State DetExt}, x = ((), { c.2 with schedulerAction := .resumeCurThread }) →
      y = ((), { c'.2 with schedulerAction := .resumeCurThread }) → SchedEq aag u u' → AffectsEquiv aag l u u' → ChInV aag l u → ChInV aag l u' →
      VRel aag u u' → u.idleThread = u'.idleThread → c ∈ ((chooseThread : SMonad DetExt Unit) u).1 → c' ∈ ((chooseThread : SMonad DetExt Unit) u').1 →
      SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ CtOut aag l x.2.curThread y.2.curThread ∧ x.2.schedulerAction = .resumeCurThread ∧
        y.2.schedulerAction = .resumeCurThread ∧ x.2.curSc = u.curSc ∧ y.2.curSc = u'.curSc ∧ x.2.consumedTime = u.consumedTime ∧
        y.2.consumedTime = u'.consumedTime ∧ x.2.reprogramTimer = u.reprogramTimer ∧ y.2.reprogramTimer = u'.reprogramTimer :=
    fun {c c' u u'} ex' ey' a b q1 q2 v i k k' => by
      obtain ⟨e, a, ct, cs, cs', cn, cn', rp, rp'⟩ := chooseV_rr aag l a b q1 q2 v hd hcls i k k'
      rw [ex', ey']
      exact ⟨((e.actUpd _).symm.actUpd _).symm, a.schedUpd_any _ _, ct, rfl, rfl, cs, cs', cn, cn', rp, rp'⟩
  by_cases hz : s.domainTime = 0
  · have hz' : t.domainTime = 0 := hdtm ▸ hz
    obtain ⟨-, hb⟩ := (when_memS ha2).resolve_right (fun h => h.1 hz)
    obtain ⟨-, hb'⟩ := (when_memS hb2).resolve_right (fun h => h.1 hz')
    obtain ⟨p1, hp1, hp2⟩ := bind_mem hb
    obtain ⟨q1, hq1, hq2⟩ := bind_mem hb'
    obtain ⟨hsw, hAsw⟩ := archPrepareNextDomainV_rr hS hA hIs.v hIt.v hV hIs.dom hIt.dom hd hcls hp1 hq1
    have P1 := SchedV.prepare hIs.v hp1
    have P2 := SchedV.prepare hIt.v hq1
    have F1 := v5_prepSK hp1
    have F2 := v5_prepSK hq1
    simp only [v5_SK, Prod.mk.injEq] at F1 F2
    obtain ⟨-, s1, n1, -, -, i1⟩ := F1
    obtain ⟨-, s2, n2, -, -, i2⟩ := F2
    have N1 := ChInV.nd2 hIs hp1 hp2
    have N2 := ChInV.nd2 hIt hq1 hq2
    have en := congrArg Prod.snd (nextDomain_eval hp2)
    have en' := congrArg Prod.snd (nextDomain_eval hq2)
    dsimp only at en en'
    rw [en] at hc N1
    rw [en'] at hc' N2
    have V : VRel aag (wuReset (ndF p1.2)) (wuReset (ndF q1.2)) := VRel.frame hV P1.2.2.1 P2.2.2.1 P1.2.2.2.1 P2.2.2.2.1
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ :=
      fields ex ey hsw.nd2 hAsw.nd2 N1 N2 V (i1.trans (hidle.trans i2.symm)) hc hc'
    rw [if_pos hz, if_pos hz']
    exact ⟨f1, f2, f3, f4, f5, f6.trans s1, f7.trans s2, f8.trans n1, f9.trans n2, f10, f11⟩
  · have hz' : ¬ t.domainTime = 0 := fun h => hz (hdtm ▸ h)
    obtain ⟨-, e2⟩ := (when_memS ha2).resolve_left (fun h => hz h.1)
    obtain ⟨-, e2'⟩ := (when_memS hb2).resolve_left (fun h => hz' h.1)
    rw [e2] at hc
    rw [e2'] at hc'
    rw [if_neg hz, if_neg hz']
    exact fields ex ey hS hA hIs hIt hV hidle hc hc'

end

end Fl4ProofsA64.P4
