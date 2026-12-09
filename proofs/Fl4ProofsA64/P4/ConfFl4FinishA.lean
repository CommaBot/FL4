/-
P4 (DESIGN.md §9), AArch64 confidentiality **W11-S5, stage S2b: FL4's finish in two runs** (`fl4Finish_rr`; prefix `cff_`).
`fl4Finish limit timer = fl4Schedule limit timer; fl4FinishAfterSchedule` (`Ext/Entry`), the exit shared by every kernel entry.
* `cff_schedule_rr`: `fl4Schedule` = `fl4Awaken` (`cfl4_awaken_rr`, `cfl4_NoBound`), `awaken`, `checkDomainTime` (`awaken_rr`, `sev_chk_rr`),
  `fl4SelectThread` (`cf_sev_arm`), `fl4ScAndTimer` (`cfc_scAndTimer_rr`): the conclusion of `scheduleV_rr2`.
* `cff_act_sub`, `cff_finish_sub`: on a current thread with a TCB, no YieldTo and no `runningVM` state, the outcomes of
  `fl4ActivateThread` / `fl4FinishAfterSchedule` are those of l4v's `activateThread` (`fl4ActivateState_eq`, `fl4VcpuCheck_not_runningVM`).
* `cff_finishAfter_rr`: `activate_stage` for `fl4FinishAfterSchedule`; `fl4Finish_rr`: the exit relation `KernOut`.
Named premises ([S], single-run, guarded by the run): `cfl4_NoBound` at the entry of `fl4Awaken`; `AwInv`, `sev_Pre`, `ScPre` + the current
context is a context object (as `scheduleV_rr2`); `ActOne`; no `runningVM` state at the current thread after the schedule (`NoExtObjects.noRunningVM`; after the activation it follows: `cff_hN1`);
[S] constants `hl`, `hm` (`Ext/SchedBudget`). No [J]/[P]/[W]. New module.
-/
import Fl4ProofsA64.P4.ConfFl4ScA
import Fl4ProofsA64.P4.ConfTopKernel

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- **`fl4Schedule` in two runs**: the conclusion of `scheduleV_rr2`, from the entry of the TCB timer step. -/
theorem cff_schedule_rr (limit : Nat) (timer : State DetExt → Fl4TimerView) (hl : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hm : fl4MinBudget = MIN_BUDGET) (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hNs : cfl4_NoBound s) (hNt : cfl4_NoBound t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hAw : ∀ x ∈ ((fl4Awaken : SMonad DetExt Unit) s).1, AwInv aag l x.2) (hAwT : ∀ y ∈ ((fl4Awaken : SMonad DetExt Unit) t).1, AwInv aag l y.2)
    (hSev : ∀ x ∈ ((fl4Awaken : SMonad DetExt Unit) s).1, ∀ y ∈ ((fl4Awaken : SMonad DetExt Unit) t).1, sev_Pre aag l x.2 y.2)
    (hSc : ∀ x ∈ ((fl4Awaken : SMonad DetExt Unit) s).1, ∀ y ∈ ((fl4Awaken : SMonad DetExt Unit) t).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ ((fl4SelectThread limit : SMonad DetExt Unit) u'.2).1, ∀ z' ∈ ((fl4SelectThread limit : SMonad DetExt Unit) v'.2).1,
      ScPre aag l z.2 z'.2 ∧ (∃ sc n, z.2.kheap z.2.curSc = some (.schedContext sc n)) ∧
        (∃ sc n, z'.2.kheap z'.2.curSc = some (.schedContext sc n)))
    {x y : Unit × State DetExt} (hx : x ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.schedulerAction = .resumeCurThread ∧ y.2.schedulerAction = .resumeCurThread ∧
      CtOut aag l x.2.curThread y.2.curThread := by
  unfold fl4Schedule at hx hy
  obtain ⟨a0, ha0, h0⟩ := bind_mem hx
  obtain ⟨b0, hb0, g0⟩ := bind_mem hy
  obtain ⟨a, ha, h1⟩ := bind_mem h0
  obtain ⟨b, hb, g1⟩ := bind_mem g0
  obtain ⟨c, hc, h2⟩ := bind_mem h1
  obtain ⟨d, hdd, g2⟩ := bind_mem g1
  obtain ⟨z, hz, h3⟩ := bind_mem h2
  obtain ⟨z', hz', g3⟩ := bind_mem g2
  obtain ⟨hI0, hA0⟩ := cfl4_awaken_rr aag l hI hA hNs hNt ha0 hb0
  have hR := awRel_of_reads hI0 hA0 (hAw a0 ha0) (hAwT b0 hb0)
  have hAw' := awaken_rr aag l hR hd ha hb
  have hRc := sev_chk_rr aag l hAw' hd hcls hc hdd
  obtain ⟨fu, ku⟩ := sfv_chk hc
  obtain ⟨fv, kv⟩ := sfv_chk hdd
  obtain ⟨e1, e2, e4, e5, e3⟩ := cf_sev_arm limit aag l (hSev a0 ha0 b0 hb0) hAw' hRc hd hcls (sfv_awaken hR.hs ha) (sfv_awaken hR.ht hb) fu fv ku kv hz hz'
  obtain ⟨⟨xs, xt, scp, scp', k1, k2, k3, k4, k5, k6, k7⟩, hsx, htx⟩ := hSc a0 ha0 b0 hb0 a ha b hb c hc d hdd z hz z' hz'
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := cfc_scAndTimer_rr timer hl hm aag l e1 e2 k1 k2 k3 k4 k5 k6 k7 hsx htx h3 g3
  exact ⟨r1, r2, r5.trans e4, r6.trans e5, by rw [r3, r4]; exact e3⟩

/-- On a thread with a TCB, no YieldTo and no `runningVM` state, `fl4ActivateThread` is l4v's `activateThread`. -/
theorem cff_act_sub {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hy : x.tcbYieldTo = none)
    (hs : x.tcbState ≠ .ext .runningVM) {r : Unit × State DetExt} (hr : r ∈ ((fl4ActivateThread : SMonad DetExt Unit) σ).1) :
    r ∈ ((activateThread : SMonad DetExt Unit) σ).1 := by
  unfold fl4ActivateThread at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (σ.curThread, σ) := hy1
  subst e1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨x2, hk2, e2⟩ := threadGet_memZ hy2
  have hx2 : x2 = x := KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans hk))
  subst hx2
  subst e2
  dsimp only at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : y3 = ((), σ) := by
    rcases when_memS hy3 with ⟨hc, -⟩ | ⟨-, e⟩
    · exact absurd hy hc
    · exact e
  subst e3
  dsimp only at h3
  rw [fl4ActivateState_eq hk hs] at h3
  unfold activateThread
  refine ⟨(σ.curThread, σ), rfl, ?_⟩
  dsimp only
  refine ⟨(x2.tcbYieldTo, σ), by show _ ∈ (threadGet Tcb.tcbYieldTo σ.curThread σ).1; rw [threadGet_det _ hk]; exact rfl, ?_⟩
  dsimp only
  refine ⟨((), σ), by unfold NonDet.when; rw [if_neg (by simp [hy])]; exact rfl, ?_⟩
  exact h3

/-- **`fl4FinishAfterSchedule` is `activateThread`** when the thread is not `runningVM` before and after the activation. -/
theorem cff_finish_sub {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hy : x.tcbYieldTo = none)
    (hs : x.tcbState ≠ .ext .runningVM)
    (hN : ∀ y ∈ ((activateThread : SMonad DetExt Unit) σ).1, ∃ tcb, y.2.kheap y.2.curThread = some (.tcb tcb) ∧ tcb.tcbState ≠ .ext .runningVM)
    {r : Unit × State DetExt} (hr : r ∈ ((fl4FinishAfterSchedule : SMonad DetExt Unit) σ).1) :
    r ∈ ((activateThread : SMonad DetExt Unit) σ).1 := by
  unfold fl4FinishAfterSchedule at hr
  obtain ⟨y, hy1, h1⟩ := bind_mem hr
  obtain ⟨y', hy', h'⟩ := bind_mem h1
  have e : y' = (y.2.curThread, y.2) := hy'
  subst e
  dsimp only at h'
  have hya := cff_act_sub hk hy hs hy1
  obtain ⟨tcb, hk', hs'⟩ := hN y hya
  have e2 : r = ((), y.2) := by
    have := fl4VcpuCheck_not_runningVM hk' hs'
    rw [this] at h'
    exact h'
  rw [e2]
  exact hya

/-- The post-activation `runningVM` fact follows from the entry one: `activateThread` leaves the thread `running`, `idle` or as it was. -/
theorem cff_hN1 {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hy : x.tcbYieldTo = none)
    (hs : x.tcbState ≠ .ext .runningVM) :
    ∀ y ∈ ((activateThread : SMonad DetExt Unit) σ).1, ∃ tcb, y.2.kheap y.2.curThread = some (.tcb tcb) ∧ tcb.tcbState ≠ .ext .runningVM := by
  intro y hy'
  have e := activate_eval hk hy hy'
  have hc := activate_curThread hk hy hy'
  rw [hc, e]
  split_ifs
  · refine ⟨{ xNext x with tcbState := .running }, ?_, by simp⟩
    unfold actRes stsAct
    split_ifs <;> simp [updK]
  · exact ⟨x, hk, hs⟩

/-- **`fl4FinishAfterSchedule` in two runs**: `activate_stage`. -/
theorem cff_finishAfter_rr (aag : PASA L) (l : L) {s t : State DetExt} (hR : SchedEq aag s t) (hA : AffectsEquiv aag l s t)
    (hCt : CtOut aag l s.curThread t.curThread) (hact : s.schedulerAction = t.schedulerAction) (hs : ActOne aag s) (ht : ActOne aag t)
    (hNs : ∀ tcb, s.kheap s.curThread = some (.tcb tcb) → tcb.tcbState ≠ .ext .runningVM)
    (hNt : ∀ tcb, t.kheap t.curThread = some (.tcb tcb) → tcb.tcbState ≠ .ext .runningVM)
    (hNa : ∀ y ∈ ((activateThread : SMonad DetExt Unit) s).1, ∃ tcb, y.2.kheap y.2.curThread = some (.tcb tcb) ∧ tcb.tcbState ≠ .ext .runningVM)
    (hNb : ∀ y ∈ ((activateThread : SMonad DetExt Unit) t).1, ∃ tcb, y.2.kheap y.2.curThread = some (.tcb tcb) ∧ tcb.tcbState ≠ .ext .runningVM)
    {a b : Unit × State DetExt} (ha : a ∈ ((fl4FinishAfterSchedule : SMonad DetExt Unit) s).1)
    (hb : b ∈ ((fl4FinishAfterSchedule : SMonad DetExt Unit) t).1) : KernOut aag l a.2 b.2 := by
  obtain ⟨x, hxs, hxy, -⟩ := id hs
  obtain ⟨y, hyt, hyy, -⟩ := id ht
  exact activate_stage aag l hR hA hCt hact hs ht (cff_finish_sub hxs hxy (hNs x hxs) hNa ha) (cff_finish_sub hyt hyy (hNt y hyt) hNb hb)

/-- **`fl4Finish` in two runs**: the exit relation `KernOut`. -/
theorem fl4Finish_rr (limit : Nat) (timer : State DetExt → Fl4TimerView) (hl : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hm : fl4MinBudget = MIN_BUDGET) (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hNs : cfl4_NoBound s) (hNt : cfl4_NoBound t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hAw : ∀ x ∈ ((fl4Awaken : SMonad DetExt Unit) s).1, AwInv aag l x.2) (hAwT : ∀ y ∈ ((fl4Awaken : SMonad DetExt Unit) t).1, AwInv aag l y.2)
    (hSev : ∀ x ∈ ((fl4Awaken : SMonad DetExt Unit) s).1, ∀ y ∈ ((fl4Awaken : SMonad DetExt Unit) t).1, sev_Pre aag l x.2 y.2)
    (hSc : ∀ x ∈ ((fl4Awaken : SMonad DetExt Unit) s).1, ∀ y ∈ ((fl4Awaken : SMonad DetExt Unit) t).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ ((fl4SelectThread limit : SMonad DetExt Unit) u'.2).1, ∀ z' ∈ ((fl4SelectThread limit : SMonad DetExt Unit) v'.2).1,
      ScPre aag l z.2 z'.2 ∧ (∃ sc n, z.2.kheap z.2.curSc = some (.schedContext sc n)) ∧
        (∃ sc n, z'.2.kheap z'.2.curSc = some (.schedContext sc n)))
    (hAct : ∀ x ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) s).1, ActOne aag x.2)
    (hActT : ∀ y ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) t).1, ActOne aag y.2)
    (hN0 : ∀ x ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) s).1, ∀ tcb, x.2.kheap x.2.curThread = some (.tcb tcb) → tcb.tcbState ≠ .ext .runningVM)
    (hN0T : ∀ y ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) t).1, ∀ tcb, y.2.kheap y.2.curThread = some (.tcb tcb) → tcb.tcbState ≠ .ext .runningVM)
    {a b : Unit × State DetExt} (ha : a ∈ ((fl4Finish limit timer : SMonad DetExt Unit) s).1)
    (hb : b ∈ ((fl4Finish limit timer : SMonad DetExt Unit) t).1) : KernOut aag l a.2 b.2 := by
  unfold fl4Finish at ha hb
  obtain ⟨x, hx, ha1⟩ := bind_mem ha
  obtain ⟨y, hy, hb1⟩ := bind_mem hb
  obtain ⟨c1, c2, c3, c4, c5⟩ := cff_schedule_rr limit timer hl hm aag l hI hA hNs hNt hd hcls hAw hAwT hSev hSc hx hy
  exact cff_finishAfter_rr aag l c1 c2 c5 (c3.trans c4.symm) (hAct x hx) (hActT y hy) (hN0 x hx) (hN0T y hy)
    (by obtain ⟨tcb, hk, hy', -⟩ := hAct x hx; exact cff_hN1 hk hy' (hN0 x hx tcb hk))
    (by obtain ⟨tcb, hk, hy', -⟩ := hActT y hy; exact cff_hN1 hk hy' (hN0T y hy tcb hk)) ha1 hb1

end

end Fl4ProofsA64.P4
