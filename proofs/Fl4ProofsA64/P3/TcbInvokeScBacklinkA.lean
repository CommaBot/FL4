/-
P3 (AArch64): shared MCS resume at TCB call sites.
[J] The concrete ready-queue bit is clear after cancellation or binding.
The actual postpone operation supplies the scheduler successor on its branch.
-/
import Fl4ProofsA64.P3.TcbInvokeResumeA
import Fl4ProofsA64.P3.ScBindLinkA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64 Sched

noncomputable section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

set_option trace.profiler true in
/-- At the restart or bind resume site, the live TCB link identifies a
    reciprocal SC. The decoded queue exclusion discharges the MCS assert. -/
theorem tcbResumeSc_fromTargetA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) {t : U64}
    (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hQ : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (hm : Fl4MinBudgetAgreeA ar a)
    (R : S → State Unit → Prop) (hR : R s σ)
    (hp :
      let q := L.mem s (scA t)
      q ≠ 0#u64 → sched.postpone st s q ⦃ s' => ∃ σ',
        postpone (scNameA m q) σ = ({((), σ')}, False) ∧ R s' σ' ⦄) :
    schedcontext.resume st ar s a (L.mem s (scA t)) ⦃ r => r.2 = a ∧ ∃ σ',
      (do
        let p ← getTcbObjRef Tcb.tcbSchedContext (specPtr t)
        NonDet.maybeM fl4TcbResumeScBeforeJoin p) σ = ({((), σ')}, False) ∧ R r.1 σ' ⦄ := by
  obtain ⟨x, hkt, hx⟩ := H.sch.tcb t ht
  let q := L.mem s (scA t)
  have hx' : x.tcbSchedContext = optScA m q := hx
  have hRead : getTcbObjRef Tcb.tcbSchedContext (specPtr t) σ = ({(x.tcbSchedContext, σ)}, False) :=
    threadGet_eqSc _ hkt
  by_cases h0 : q = 0#u64
  · have hn : x.tcbSchedContext = none := by rw [hx', h0, optScA, if_pos rfl]
    change schedcontext.resume st ar s a q ⦃ _ ⦄
    rw [h0, tcbScResume_nullA, WP.spec_ok]
    refine ⟨rfl, σ, ?_, hR⟩
    rw [nd_bind_oneSc hRead, hn]
    rfl
  have ht0 : t ≠ 0#u64 := (tcb_ne01Sc (H.core.tcbs t ht)).1
  have hc : q ∈ Z.C := H.rest.scMem t ht h0
  have hxp : x.tcbSchedContext = some (scNameA m q) := by
    rw [hx', optScA, if_neg h0, scNameA_eq]
  obtain ⟨y, ny, hky, hym⟩ := H.scr.sc q hc
  obtain ⟨z, nz, hkz, hz⟩ := H.inv.back _ _ _ hkt hxp
  rw [hky] at hkz
  cases hkz
  have hTcbWord : L.mem s (scTcbA q) = t := by
    have he := hym.tcb
    rw [← scTcbA_eqSc, hz] at he
    by_cases h : L.mem s (scTcbA q) = 0#u64
    · rw [h, optRefS_zero] at he
      cases he
    · rw [optRefS_ne h] at he
      exact specPtr_inj (Option.some.inj he).symm
  have hScRead : obj.Sc.tcb st q s = ok t :=
    (eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s q)).trans (congrArg ok hTcbWord)
  have hnq : specPtr t ∉ σ.readyQueues x.tcbDomain x.tcbPriority := by
    obtain ⟨w, hkw, hd, _, hPriority⟩ := H.rest.prio t ht
    rw [hkt] at hkw
    cases hkw
    have hRp : BitVec.ofNat 8 (L.mem s (prioA t)).val = x.tcbPriority := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, hPriority]
      exact Nat.mod_eq_of_lt x.tcbPriority.isLt
    rw [hd, ← hRp, H.rest.rq _ (H.core.prio t ht), mem_map_specPtrSc, ← hon]
    exact fun h => (H.core.queued t ht).2 h hQ
  have hSchedEq := schedulable_eqA H ht (H.relOn ht hon) hst
  have hSched : sched.is_schedulable st s t = ok (schedulable (specPtr t) σ) := by
    rw [is_schedulable_eqA, hSchedEq]
  have hAct : schedulable (specPtr t) σ = true → scActive y = true := by
    intro h
    have hp0 := (of_decide_eq_true (hSchedEq.trans h)).2.2.1
    change L.rmax s q > 0#u64 at hp0
    rw [gt_iff_valSc, hym.max] at hp0
    change 0 < y.scRefillMax at hp0
    simpa only [scActive, activeSc, decide_eq_true_eq] using hp0
  change schedcontext.resume st ar s a q ⦃ _ ⦄
  refine WP.spec_mono (tcbScResume_fl4A H h0 ht0 hc hky hz hScRead hSched hkt hAct hnq hm R hR (hp h0)) ?_
  rintro r ⟨ha, σ', hr, hR'⟩
  refine ⟨ha, σ', ?_, hR'⟩
  rw [nd_bind_oneSc hRead, hxp]
  exact hr

set_option trace.profiler true in
/-- The same resume operation at Bind's named post-unblock state. The
    stored link written by Bind selects the direct SC argument. -/
theorem tcbBindSc_resumeFromLinksA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} (H : SchedSRN st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {t q : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hLink : L.mem s (scA t) = q) (h0 : q ≠ 0#u64)
    (hQ : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (hm : Fl4MinBudgetAgreeA ar a)
    (R : S → State Unit → Prop) (hR : R s σ)
    (hp : sched.postpone st s q ⦃ s' => ∃ σ', postpone (scNameA m q) σ = ({((), σ')}, False) ∧ R s' σ' ⦄) :
    schedcontext.resume st ar s a q ⦃ r => r.2 = a ∧ ∃ σ',
      fl4TcbResumeScBeforeJoin (scNameA m q) σ = ({((), σ')}, False) ∧ R r.1 σ' ⦄ := by
  have hPost : L.mem s (scA t) ≠ 0#u64 →
      sched.postpone st s (L.mem s (scA t)) ⦃ s' => ∃ σ',
        postpone (scNameA m (L.mem s (scA t))) σ = ({((), σ')}, False) ∧ R s' σ' ⦄ := by
    rw [hLink]
    exact fun _ => hp
  have hResume := tcbResumeSc_fromTargetA H hst ht hon hQ hm R hR hPost
  rw [hLink] at hResume
  obtain ⟨x, hkt, hx⟩ := H.sch.tcb t ht
  have hBound : x.tcbSchedContext = some (scNameA m q) := by
    rw [hx, hLink, optScA, if_neg h0, scNameA_eq]
  have hRead : getTcbObjRef Tcb.tcbSchedContext (specPtr t) σ = ({(some (scNameA m q), σ)}, False) := by
    change threadGet Tcb.tcbSchedContext (specPtr t) σ = _
    rw [threadGet_eqSc _ hkt, hBound]
  refine WP.spec_mono hResume ?_
  rintro r ⟨ea, σ', hr, hR'⟩
  rw [nd_bind_oneSc hRead] at hr
  exact ⟨ea, σ', hr, hR'⟩

set_option trace.profiler true in
/-- The stopped-target Resume reads the SC from the post-cancellation TCB.
    Each successor here is the result of the corresponding spec operation. -/
theorem tcbRestart_scContinuationA {σ σCancel σRestart σUnblock σResume σFinal : State Unit}
    {t : ObjRef} {before restarted : Tcb}
    (hkt : σ.kheap t = some (.tcb before)) (hStop : ¬runnable before.tcbState ∧ ¬idle before.tcbState)
    (hCancel : cancelIpc (Z := Unit) t σ = ({((), σCancel)}, False))
    (hRestart : setThreadState (Z := Unit) t .restart σCancel = ({((), σRestart)}, False))
    (hRead : σRestart.kheap t = some (.tcb restarted))
    (hUnblock : ifSporadicCurScTestRefillUnblockCheck (Z := Unit) restarted.tcbSchedContext σRestart =
      ({((), σUnblock)}, False))
    (hResume : NonDet.maybeM fl4TcbResumeScBeforeJoin restarted.tcbSchedContext σUnblock = ({((), σResume)}, False))
    (hSwitch : testPossibleSwitchTo (Z := Unit) t σResume = ({((), σFinal)}, False)) :
    fl4TcbRestart (Z := Unit) t σ = ({((), σFinal)}, False) := by
  unfold fl4TcbRestart
  rw [nd_bind_oneSc (Notif.getThreadState_eq hkt), NonDet.when, if_pos hStop,
    nd_bind_oneSc hCancel, nd_bind_oneSc hRestart]
  change (threadGet Tcb.tcbSchedContext t >>= _) σRestart = _
  rw [nd_bind_oneSc (threadGet_eqSc _ hRead), nd_bind_oneSc hUnblock, nd_bind_oneSc hResume]
  exact hSwitch

set_option trace.profiler true in
/-- SetSchedParams uses the MCS resume after writing both backlinks and
    running the unblock check, before enqueue and reschedule. -/
theorem tcbBindSc_continuationA {σ σUnblock σResume σFinal : State Unit}
    {p t : ObjRef} {x : Tcb} {sc : SchedContext} {n : Nat}
    (hks : σ.kheap p = some (.schedContext sc n)) (hkt : σ.kheap t = some (.tcb x))
    (hUnblock : ifSporadicActiveCurScTestRefillUnblockCheck (Z := Unit) (some p) (donStA σ p t sc n x) =
      ({((), σUnblock)}, False))
    (hResume : fl4TcbResumeScBeforeJoin p σUnblock = ({((), σResume)}, False))
    (hEnqueue : (do
      let eligible ← NonDet.gets (schedulable (Z := Unit) t)
      NonDet.when eligible (do tcbSchedAction tcbSchedEnqueue t; rescheduleRequired)) σResume =
      ({((), σFinal)}, False)) :
    fl4TcbBindSc (Z := Unit) p t σ = ({((), σFinal)}, False) := by
  unfold fl4TcbBindSc
  rw [← nd_bind_assocSc, nd_bind_oneSc (bind_links_specA hks hkt), nd_bind_oneSc hUnblock,
    nd_bind_oneSc hResume]
  exact hEnqueue

end
end Fl4ProofsA64.P3
