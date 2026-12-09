/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: facts at the entry of `schedule`** (port of the A64 `ConfSchedEntryV`, first half).

`sev_PreX` is what `scheduleX_rr2` asks of the two states `schedule` starts from, besides `AwRelX`; it replaces `hChk` and `ArmSwPreX`, which
were asked of the states after `awaken` and after `checkDomainTime`. Here: it survives those two steps (`sfx_Fr`), and `checkDomainTime`
relates the runs without `ChkPreX` (a silent switch candidate is handled one run at a time).

[S] in `sev_PreX`: `dz` (an exhausted domain time means there is more than one domain), `irs` / `irt` (the idle thread is not runnable).
No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfSchedUnaryX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- What `scheduleX_rr2` asks of the two states `schedule` starts from, besides `AwRelX`. -/
structure sev_PreX (aag : PASX L) (l : L) (s t : State DetExt) : Prop where
  qs : ChQX aag l s
  qt : ChQX aag l t
  idle : s.idleThread = t.idleThread
  cds : xsev_CtDom s s.curThread
  cdt : xsev_CtDom t t.curThread
  /-- [S] -/
  dz : s.domainTime = 0 → 1 < numDomains
  /-- [S] -/
  irs : ∀ x, s.kheap s.idleThread = some (.tcb x) → runnable x.tcbState = false
  /-- [S] -/
  irt : ∀ x, t.kheap t.idleThread = some (.tcb x) → runnable x.tcbState = false

/-- The fields a step of `awaken` / `checkDomainTime` leaves alone. -/
theorem xsev_fr {σ σ' : State DetExt} (f : sfx_Fr σ σ') :
    σ'.kheap = σ.kheap ∧ σ'.archState = σ.archState ∧ σ'.curDomain = σ.curDomain ∧ σ'.idleThread = σ.idleThread ∧
      σ'.curThread = σ.curThread ∧ σ'.domainTime = σ.domainTime := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [f.eq]

theorem xsev_chQ {aag : PASX L} {l : L} {σ σ' : State DetExt} (h : ChQX aag l σ) (f : sfx_Fr σ σ') : ChQX aag l σ' := by
  obtain ⟨k, a, d, i, -, -⟩ := xsev_fr f
  exact { dom := by rw [k]; exact h.dom, qdom := f.qdom h.qdom, fpu := by unfold XasFpuDom; rw [a, k, d]; exact h.fpu,
          idle := by rw [i]; exact h.idle }

theorem xsev_ctDom {σ σ' : State DetExt} (h : xsev_CtDom σ σ.curThread) (f : sfx_Fr σ σ') : xsev_CtDom σ' σ'.curThread := by
  obtain ⟨k, -, d, i, c, -⟩ := xsev_fr f
  unfold xsev_CtDom
  rw [k, d, i, c]
  exact h

/-- A thread that is not runnable is not schedulable. -/
theorem xsev_idle {σ : State DetExt} {c : ObjRef} {x : Tcb} (hk : σ.kheap c = some (.tcb x)) (hr : runnable x.tcbState = false) :
    schedulable c σ = false := by
  unfold schedulable
  refine decide_eq_false fun h => ?_
  have h1 := h.1
  simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4Spec.tcbOf, hk, hr] at h1

/-- A readable thread is schedulable in both runs or in neither. -/
theorem xsev_schedulable {aag : PASX L} {u v : State DetExt} (hS : SchedEqX aag u v)
    (hsc : ∀ t x sc, u.kheap t = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead t → aag.canRead sc)
    {c : ObjRef} (hr : aag.canRead c) : schedulable c u = schedulable c v :=
  schedulable_agreeX (hS 0 .resumeCurThread) hr (fun x sc hk e => hsc c x sc hk e hr)

/-- A thread of a readable domain is readable. -/
theorem xsev_canRead {aag : PASX L} {d : Domain} (hd : aag.DomainsDistinct) (hr : aag.canReadDomain d) {p : ObjRef}
    (hm : aag.objAbs p ∈ aag.domainAbs d) : aag.canRead p := by
  obtain ⟨l0, e⟩ := hd d
  obtain ⟨l', hl', r⟩ := hr
  rw [e] at hl' hm
  have h1 : l' = l0 := hl'
  have h2 : aag.objAbs p = l0 := hm
  show SubjectReads aag.policy aag.subject (aag.objAbs p)
  rw [h2, ← h1]; exact r

/-- `checkDomainTime` in two runs after `awaken`, without `ChkPreX`. -/
theorem xsev_chk_rr (aag : PASX L) (l : L) {s t : State DetExt} (hR : AwRelX aag l s t) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d) {x y : Unit × State DetExt}
    (hx : x ∈ ((checkDomainTime : SMonad DetExt Unit) s).1) (hy : y ∈ ((checkDomainTime : SMonad DetExt Unit) t).1) :
    SchedRelX aag l x.2 y.2 := by
  have re : ∀ {a b : Unit × State DetExt}, a ∈ ((rescheduleRequired : SMonad DetExt Unit) { s with reprogramTimer := true }).1 →
      b ∈ ((rescheduleRequired : SMonad DetExt Unit) { t with reprogramTimer := true }).1 → SchedRelX aag l a.2 b.2 :=
    fun {a b} ha hb => by
      have hR' := hR.toSchedRel.reprog true true
      by_cases hs : SilentActX aag l s
      · have ht : SilentActX aag l t := by
          rcases hR.act with h | h
          · exact fun p hp => hs p (h.trans hp)
          · have e : s.curDomain = t.curDomain := (hR.eq 0 .resumeCurThread).curDomain
            exact silentAct_of_domSilX hR.ht (e ▸ h)
        obtain ⟨e1, a1, c1, s1⟩ := rescheduleRequired_silentX aag l (σ := { s with reprogramTimer := true }) hR.hs.dom hd hs ha
        obtain ⟨e2, a2, c2, s2⟩ := rescheduleRequired_silentX aag l (σ := { t with reprogramTimer := true }) hR.ht.dom hd ht hb
        exact ⟨(e1.symm.trans hR'.eq).trans e2, (a1.symm.trans hR'.aff).trans a2, by rw [c1, c2]; exact hR'.ct,
          Or.inl (s1.trans s2.symm)⟩
      · have hsw : ∀ p, s.schedulerAction = .switchThread p → aag.canRead p ∨ SilentX aag l p := fun p hp => by
          obtain ⟨z, hk, hz⟩ := hR.hs.swDom p hp
          rcases hcls s.curDomain with h | h
          · exact Or.inl (xsev_canRead hd h (hz ▸ hR.hs.dom p z hk))
          · exact Or.inr (silent_of_domX hR.hs.dom h hk hz)
        refine rescheduleRequired_relX aag l hR' hR.hs.dom hR.ht.dom hd hsw (fun p z sc hp hk hsc => ?_) ha hb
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
  have hexp : isCurDomainExpired s = isCurDomainExpired t := by
    have h : s.domainTime = t.domainTime := (hR.eq 0 .resumeCurThread).domainTime
    unfold isCurDomainExpired; rw [h]
  rw [← hexp] at g1
  unfold NonDet.when at h1 g1
  split_ifs at h1 g1
  · obtain ⟨a1, ha1, h3⟩ := bind_mem h1
    obtain ⟨b1, hb1, g3⟩ := bind_mem g1
    have ea : a1 = ((), { s with reprogramTimer := true }) := ha1
    have fb : b1 = ((), { t with reprogramTimer := true }) := hb1
    rw [ea] at h3
    rw [fb] at g3
    exact re h3 g3
  · rw [pure_mem h1, pure_mem g1]
    exact hR.toSchedRel

/-- A switch candidate after `checkDomainTime` is a thread of the current domain. -/
theorem xsev_swDom {aag : PASX L} {l : L} {a u : State DetExt} (hI : AwInvX aag l a) (fu : sfx_Fr a u)
    (k : (isCurDomainExpired a ≠ true ∧ u.schedulerAction = a.schedulerAction) ∨
      (isCurDomainExpired a = true ∧ u.schedulerAction = .chooseNewThread)) :
    ∀ p, u.schedulerAction = .switchThread p → ∃ x, u.kheap p = some (.tcb x) ∧ x.tcbDomain = u.curDomain := fun p hp => by
  obtain ⟨kh, -, d, -, -, -⟩ := xsev_fr fu
  rcases k with ⟨-, e⟩ | ⟨-, e⟩
  · rw [kh, d]; exact hI.swDom p (e ▸ hp)
  · rw [e] at hp; cases hp

/-- Actions that differ after `checkDomainTime` differed after `awaken`, in a silent domain. -/
theorem xsev_diff {aag : PASX L} {l : L} {a b u v : State DetExt} (hAw : AwRelX aag l a b) (fu : sfx_Fr a u)
    (ku : (isCurDomainExpired a ≠ true ∧ u.schedulerAction = a.schedulerAction) ∨
      (isCurDomainExpired a = true ∧ u.schedulerAction = .chooseNewThread))
    (kv : (isCurDomainExpired b ≠ true ∧ v.schedulerAction = b.schedulerAction) ∨
      (isCurDomainExpired b = true ∧ v.schedulerAction = .chooseNewThread))
    (h : u.schedulerAction ≠ v.schedulerAction) : DomSilX aag l u.curDomain := by
  have eab : isCurDomainExpired a = isCurDomainExpired b := by
    have h : a.domainTime = b.domainTime := (hAw.eq 0 .resumeCurThread).domainTime
    unfold isCurDomainExpired; rw [h]
  rcases ku with ⟨ne, e1⟩ | ⟨ex, e1⟩
  · have e2 := (kv.resolve_right fun k => ne (eab.trans k.1)).2
    rw [(xsev_fr fu).2.2.1]
    exact hAw.act.resolve_left fun k => h (e1.trans (k.trans e2.symm))
  · exact absurd (e1.trans (kv.resolve_left fun k => k.1 (eab ▸ ex)).2.symm) h

end

end Fl4Proofs.P4
