/-
P3 (AArch64): TCB unbind and unbind-all for a placed non-idle SC.
Ports x86 `ScUnbind.unbind_tcb_refines` and `unbind_all_tcbs_refines`.
The TCB-bound case uses the existing binding, locality, and non-stalling
selectors. An empty binding is a no-op. No named premises.
-/
import Fl4ProofsA64.P3.ScUnbTcbA
import Fl4ProofsA64.P3.ScUnbEmptyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section Spec
open Fl4SpecA64

theorem schedContextUnbindTcb_eqA {σ σ1 σ2 : State Unit} {N T : ObjRef} {xs : SchedContext} {ns : Nat} {xt : Tcb}
    (hks : σ.kheap N = some (.schedContext xs ns)) (hxt : xs.scTcb = some T)
    (hks2 : σ2.kheap N = some (.schedContext xs ns)) (hkt2 : σ2.kheap T = some (.tcb xt))
    (hrs : Fl4Spec.NonDet.when (T = σ.curThread) (rescheduleRequired (Z := Unit)) σ = ({((), σ1)}, False))
    (hdq : tcbSchedAction (Z := Unit) tcbSchedDequeue T σ1 = ({((), σ2)}, False)) :
    schedContextUnbindTcb (Z := Unit) N σ =
      ({((), unbStA (releaseRemoveStA σ2 T) N T xs ns xt)}, False) := by
  unfold schedContextUnbindTcb
  rw [nd_bind_oneSc (getSchedContext_eqA hks), hxt,
    nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some T) σ = ({(T, σ)}, False) from rfl),
    nd_gets_bindSc, nd_bind_oneSc hrs, nd_bind_oneSc hdq, nd_bind_oneSc (tcbReleaseRemove_eqA σ2 T)]
  have hne : N ≠ T := fun h => by rw [h, hkt2] at hks2; cases hks2
  have hkt3 : (releaseRemoveStA σ2 T).kheap T = some (.tcb xt) := hkt2
  rw [nd_bind_oneSc (threadSet_eqSc _ hkt3)]
  have hks3 : (updKSc (releaseRemoveStA σ2 T) T (.tcb { xt with tcbSchedContext := none })).kheap N =
      some (.schedContext xs ns) := by
    rw [updKSc_kheap, Function.update_of_ne hne]
    exact hks2
  exact updateSchedContext_eqA hks3 _

end Spec

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- SC bindings read from either related state agree if their TCB heaps agree. -/
theorem SchedSRA.scWordEqA {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (H' : SchedSRA st Z' m κ s' σ')
    (hk : σ'.kheap = σ.kheap) {t sc : U64} (ht : t ∈ Z.T) (ht' : t ∈ Z'.T) (hsc : L.mem s (scA t) = sc)
    (h0 : sc ≠ 0#u64) (hc : sc ∈ Z.C) : L.mem s' (scA t) = sc := by
  obtain ⟨x, hx, b⟩ := H.sch.tcb t ht
  obtain ⟨x', hx', b'⟩ := H'.sch.tcb t ht'
  rw [hk, hx] at hx'
  cases hx'
  have e := b'.symm.trans (b.trans (congrArg (optScA m) hsc))
  unfold optScA at e
  rw [if_neg h0] at e
  by_cases hz : L.mem s' (scA t) = 0#u64
  · rw [if_pos hz] at e
    cases e
  · rw [if_neg hz] at e
    exact scRenA_inj m (H'.sch.scOff _ (H'.rest.scMem t ht' hz)) (H.sch.scOff _ hc) (Option.some.inj e)

set_option maxHeartbeats 600000 in
/-- Current-thread reschedule in the TCB-unbind sequence. -/
theorem unbindRescheduleA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (t : U64) :
    (if t = L.curW s then sched.reschedule_required st s else ok s) ⦃ s' => ∃ σ' Q',
      Fl4Spec.NonDet.when (specPtr t = σ.curThread) (Fl4SpecA64.rescheduleRequired (Z := Unit)) σ =
        ({((), σ')}, False) ∧ σ'.kheap = σ.kheap ∧ SchedSRA st { Z with Q := Q' } m κ s' σ' ∧
      MFrA (st := st) Z m s s' σ σ' ⦄ := by
  by_cases h : t = L.curW s
  · rw [if_pos h]
    refine WP.spec_mono (reschedule_required_refinesA H hst) ?_
    rintro s' ⟨σ', Q', hr, hk, -, hw, H'⟩
    refine ⟨σ', Q', ?_, hk, H', MFrA.of_sw hk hw⟩
    unfold Fl4Spec.NonDet.when
    rw [if_pos (by rw [H.sch.curThread, h])]
    exact hr
  · rw [if_neg h, WP.spec_ok]
    refine ⟨σ, Z.Q, ?_, rfl, H, MFrA.refl Z m s σ⟩
    unfold Fl4Spec.NonDet.when
    rw [if_neg (fun e => h (specPtr_inj (e.trans H.sch.curThread)))]
    rfl

set_option maxHeartbeats 1800000 in
/-- Bound branch of TCB unbind with the affected thread on the calling core. -/
theorem sc_unbind_tcb_localA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {sc t : U64} (hsc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (ht : t ∈ Z.T) (htw : L.mem s (scTcbA sc) = t) (hts : L.mem s (scA t) = sc)
    (hon : L.mem s (affA t) = L.cpu s) :
    schedcontext.unbind_tcb st s sc ⦃ s' => ∃ σ' Q' R',
      Fl4SpecA64.schedContextUnbindTcb (Z := Unit) (scNameA m sc) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q', R := R' } m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  obtain ⟨xs, ns, hks, hx⟩ := H.scr.sc sc hsc
  obtain ⟨xt, hkt, -⟩ := H.sch.tcb t ht
  have ht0 := (tcb_ne01Sc (H.core.tcbs t ht)).1
  have hxs : xs.scTcb = some (specPtr t) := by
    rw [hx.tcb, ← scTcbA_eqSc, htw, optRefS_ne ht0]
  unfold schedcontext.unbind_tcb
  refine WP.spec_bind (obj.Sc.tcb.spec s sc) ?_
  rintro i rfl
  rw [htw]
  refine WP.spec_bind (obj.Tcb.is_null.spec t) ?_
  rintro b rfl
  rw [if_neg (by simpa using ht0)]
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  rintro ct rfl
  unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq
  simp only [bind_ok, decide_eq_true_eq]
  refine WP.spec_bind (unbindRescheduleA H hst t) ?_
  rintro s1 ⟨σ1, Q1, hr, hk1, H1, F1⟩
  have hon1 : L.mem s1 (affA t) = L.cpu s1 := by rw [H.aff_eq H1 ht ht, H.cpu_eq H1]; exact hon
  have hts1 := H.scWordEqA H1 hk1 ht ht hts hsc0 hsc
  refine WP.spec_bind (dequeue_refines_localA H1 ht hon1) ?_
  rintro s2 ⟨σ2, hdq, hk2, -, hsc2, H2, F2⟩
  have hnq := H1.ready_after_dequeueA ht H2
  have hon2 : L.mem s2 (affA t) = L.cpu s2 := by rw [H1.aff_eq H2 ht ht, H1.cpu_eq H2]; exact hon1
  refine WP.spec_bind (release_remove_refines_localA H2 ht hon2) ?_
  rintro s3 ⟨R3, hsc3, H3, F3⟩
  have hks2 : σ2.kheap (scNameA m sc) = some (.schedContext xs ns) := by rw [hk2, hk1]; exact hks
  have hkt2 : σ2.kheap (specPtr t) = some (.tcb xt) := by rw [hk2, hk1]; exact hkt
  have hts3 : L.mem s3 (scA t) = sc := (hsc3 t ht).trans ((hsc2 t ht).trans hts1)
  obtain ⟨H4, F4⟩ := H3.unbindRemovedA hsc ht hsc0 hts3 hnq (releaseRemoveStA_notMem σ2 (specPtr t)) hks2 hkt2
  refine WP.spec_bind (set_sc_specSc s3 t 0#u64) ?_
  rintro s4 rfl
  refine WP.spec_mono (set_tcb_specSc _ sc 0#u64) ?_
  rintro s5 rfl
  exact ⟨_, _, _, schedContextUnbindTcb_eqA hks hxs hks2 hkt2 hr hdq, H4,
    MFrA.trans (MFrA.trans (MFrA.trans F1 F2 rfl rfl) F3 rfl rfl) F4 rfl rfl⟩

set_option maxHeartbeats 1600000 in
/-- Unbind all TCBs for a non-idle SC. The bound branch is local and the
stall does nothing, as established by P1's `stall_none` and `stall_keepA`. -/
theorem sc_unbind_all_tcbs_localA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (a : A)
    {sc : U64} (hsc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hni : scNameA m sc ≠ Fl4SpecA64.idleScPtr)
    (hbind : ∀ t, L.mem s (scTcbA sc) = t → t ≠ 0#u64 →
      t ∈ Z.T ∧ L.mem s (scA t) = sc ∧ L.mem s (affA t) = L.cpu s ∧ L.mem s (core.num.U64.wrapping_add t 3664#u64) = 0#u64) :
    schedcontext.unbind_all_tcbs st ar s a sc ⦃ r => r.2 = a ∧ ∃ σ' Q' R',
      Fl4SpecA64.schedContextUnbindAllTcbs (Z := Unit) (scNameA m sc) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q', R := R' } m κ r.1 σ' ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  obtain ⟨xs, ns, hk, hx⟩ := H.scr.sc sc hsc
  let t := L.mem s (scTcbA sc)
  have hxT : xs.scTcb = optRefS t := by
    unfold t
    rw [scTcbA_eqSc]
    exact hx.tcb
  unfold schedcontext.unbind_all_tcbs
  refine WP.spec_bind (obj.Sc.tcb.spec s sc) ?_
  rintro i rfl
  change (if (t != 0#u64) = true then _ else _) ⦃ _ => _ ⦄
  by_cases ht0 : t = 0#u64
  · rw [if_neg (by simp [ht0]), WP.spec_ok]
    refine ⟨rfl, σ, Z.Q, Z.R, ?_, H, MFrA.refl Z m s σ⟩
    exact schedContextUnbindAllTcbs_noneA hk (by rw [hxT, ht0, optRefS_zero])
  · rw [if_pos (by simpa using ht0)]
    obtain ⟨ht, hts, hon, hv⟩ := hbind t rfl ht0
    have hstall := stall_keepA (ar := ar) a (H.core.tcbs t ht) hon hv
      (WritesIn.refl s fun _ => False) (by simp) (by simp)
    rw [hstall, bind_ok]
    refine WP.spec_bind (sc_unbind_tcb_localA H hst hsc hsc0 ht rfl hts hon) ?_
    rintro s' ⟨σ', Q', R', hu, H', F⟩
    rw [WP.spec_ok]
    refine ⟨rfl, σ', Q', R', ?_, H', F⟩
    unfold Fl4SpecA64.schedContextUnbindAllTcbs
    rw [nd_bind_oneSc (getSchedContext_eqA hk), hxT, optRefS_ne ht0]
    unfold Fl4Spec.NonDet.when
    rw [if_pos ⟨by simp, hni⟩]
    exact hu

end

end

end Fl4ProofsA64.P3.Sched
