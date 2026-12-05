/-
P3 (AArch64): execution of thread Bind on the current core.
[S] Both the TCB and the SC are local. This is the same-core branch of
seL4 c98d70ad, src/object/schedcontext.c:320.
[J] At the decoder entry the ready-queue exclusion is supplied by BoundInv.q.
-/
import Fl4ProofsA64.P3.ScBindExecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
local notation "wa" => core.num.U64.wrapping_add

private theorem bind_unblock_scA {m : McState} {σ σ' : State Unit} (H : ScInvA m σ)
    {p : ObjRef} {y : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext y n))
    (he : ifSporadicActiveCurScTestRefillUnblockCheck (Z := Unit) (some p) σ = ({((), σ')}, False)) :
    ∃ z, σ'.kheap p = some (.schedContext z n) ∧ z.scTcb = y.scTcb ∧ scActive z = scActive y := by
  rw [bind_unblock_guardA hk] at he
  split_ifs at he with hc
  · have hm : ((), σ') ∈ (refillUnblockCheck (Z := Unit) p σ).1 := by rw [he]; rfl
    rcases unblock_resultA hk (H.ne hk hc.2.1) hm with rfl | ⟨z, e, -, -, hz, -, -⟩
    · exact ⟨y, hk, rfl, rfl⟩
    · refine ⟨z, by rw [e, updKSc_kheap, Function.update_self], ?_, ?_⟩
      · rw [hz]
      · rw [hz]
  · have e := congrArg Prod.fst he
    have es := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 e)).2
    subst σ'
    exact ⟨y, hk, rfl, rfl⟩

private theorem result_bind_assocA {α β γ : Type} (r : Result α)
    (f : α → Result β) (g : β → Result γ) :
    Std.bind (Std.bind r f) g = Std.bind r (fun x => Std.bind (f x) g) := by
  cases r with
  | ret x => simp only [bind_ok]
  | vis i k => simp only [bind_vis]; congr 1; funext y; cases i; exact PEmpty.elim y
  | div => simp only [bind_div]

private theorem bind_bodyA {s : S} {a : A} {sc t : U64} :
    schedcontext.bind_tcb st ar s a sc t = (do
      let s1 ← obj.Tcb.set_sc st t s sc
      let s2 ← obj.Sc.set_tcb st sc s1 t
      let c ← obj.Sc.cpu st sc s2
      let (s3, a1) ← smp.migrate_tcb st ar s2 a t c
      let s4 ← bindUnblockA st s3 sc
      let (s5, a2) ← schedcontext.resume st ar s4 a1 sc
      let b ← sched.is_schedulable st s5 t
      if b then
        let s6 ← sched.enqueue st s5 t
        let s7 ← sched.reschedule_required st s6
        ok (s7, a2)
      else ok (s5, a2)) := by
  unfold schedcontext.bind_tcb bindUnblockA
  simp only [result_bind_assocA]

/-- Local thread Bind after decoding and setting the caller to Restart.
[S] Both the target affinity and SC core equal the current core.
[J] The caller supplies ready-queue exclusion for a runnable unbound TCB
from `BoundInv.q`. The blocked-target refill condition is checked by decode. -/
theorem sc_bind_tcb_localA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    (a : A) (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    {t sc : U64} (ht : t ∈ Z.T) (hc : sc ∈ Z.C) (h0 : sc ≠ 0#u64)
    (ht0 : L.mem s (scA t) = 0#u64) (hs0 : L.mem s (scTcbA sc) = 0#u64)
    (hon : L.mem s (affA t) = L.cpu s) (hcpu : L.mem s (scCoreA sc) = L.cpu s)
    (hni : NotIdleScA m (scNameA m sc))
    {xt : Tcb} {xs : SchedContext} {n : Nat}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (scNameA m sc) = some (.schedContext xs n))
    (hnq : runnable xt.tcbState = true → ∀ d p, specPtr t ∉ σ.readyQueues d p)
    (hb : runnable xt.tcbState = false → inClassRSc xt.tcbState xt.tcbFault →
      scActive xs = true → refillReady σ.curTime (refillHd xs) = true) :
    schedcontext.bind_tcb st ar s a sc t ⦃ r => r.2 = a ∧ ∃ σ' Q' R',
      schedContextBindTcb (Z := Unit) (scNameA m sc) (specPtr t) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q', R := R' } m κ r.1 σ' ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  let p := scNameA m sc
  let u := specPtr t
  let s2 := L.wr (L.wr s (scA t) sc) (scTcbA sc) t
  let σ2 := donStA σ p u xs n xt
  let y : SchedContext := { xs with scTcb := some u }
  let x : Tcb := { xt with tcbSchedContext := some p }
  have hne : p ≠ u := by
    intro e
    change σ.kheap p = _ at hks
    rw [e, hkt] at hks
    cases hks
  have hkt2 : σ2.kheap u = some (.tcb x) := by rw [donStA_kheap hne, if_pos rfl]
  have hks2 : σ2.kheap p = some (.schedContext y n) := by rw [donStA_kheap hne, if_neg hne, if_pos rfl]
  obtain ⟨H2, hst2, hlink, -, F2⟩ := bind_linksA H hst hc ht h0 hs0 ht0 hni hks hkt
  have H2' : SchedSRB st Z m κ s2 σ2 u := H2
  have hon2 : L.mem s2 (affA t) = L.cpu s2 := by
    have h := H.sch.aff t ht
    have h' := H2'.sch.aff t ht
    rw [h] at h'
    have e := UScalar.eq_of_val_eq (Option.some.inj h').symm
    have ec := UScalar.eq_of_val_eq (H2'.sch.core.symm.trans H.sch.core)
    exact e.trans (hon.trans ec.symm)
  have hc2 : L.mem s2 (scCoreA sc) = L.cpu s2 := by
    rw [H2'.scCore sc hc, ← H.scCore sc hc, hcpu]
    exact UScalar.eq_of_val_eq (H.sch.core.symm.trans H2'.sch.core)
  have hnq2 : ∀ d q, u ∉ σ2.readyQueues d q := by
    intro d q h
    obtain ⟨z, hz, hr⟩ := H.run.1 d q u h
    rw [hkt] at hz; cases hz
    exact hnq hr d q h
  have hnr2 : u ∉ σ2.releaseQueue := by
    intro h
    obtain ⟨z, p', _, _, hz, hp, -, -⟩ := H.inv.relSc u h
    obtain ⟨x', hx', hopt⟩ := H.sch.tcb t ht
    rw [hkt] at hx'; cases hx'
    rw [hkt] at hz; cases hz
    rw [hopt, ht0, optScA, if_pos rfl] at hp
    cases hp
  rw [bind_bodyA]
  refine WP.spec_bind (set_sc_specSc s t sc) ?_
  rintro s1 rfl
  refine WP.spec_bind (set_tcb_specSc _ sc t) ?_
  rintro s₂ rfl
  refine WP.spec_bind (obj.Sc.cpu.spec s2 sc) ?_
  rintro c rfl
  have e : L.mem s2 (scCoreA sc) = L.mem s2 (affA t) :=
    hc2.trans hon2.symm
  rw [e, sc_migrate_same_coreA (eq_of_spec_fd (obj.Tcb.affinity.spec s2 t)), bind_ok]
  refine WP.spec_bind (bind_unblockA H2' hc h0 hnr2 hni hks2 hkt2 rfl rfl) ?_
  rintro s4 ⟨σ4, he4, H4, F4, hread⟩
  obtain ⟨-, -, k⟩ := H2'.keepW F4.wr (o0 := layout.node.REPROGRAM)
    (by simp [layout.node.REPROGRAM]) (fun _ h => h)
  have hon4 : L.mem s4 (affA t) = L.cpu s4 := by
    rw [F4.wr.2.1, show affA t = wa t 3520#u64 from rfl, k t ht 3520#u64 (by simp) (by simp)]
    exact hon2
  have hst4 : StEqA Z.T (L.mem s4) σ4 := by
    intro b hb z hz
    obtain ⟨z0, hz0, -⟩ := H2'.sch.tcb b hb
    rw [F4.obj _ _ hz0 (fun _ _ h => by cases h)] at hz
    cases hz
    rw [stA_eq, k b hb 3328#u64 (by simp) (by simp), ← stA_eq]
    exact hst2 b hb _ hz0
  have k4 := F4.obj u (.tcb x) hkt2 (fun _ _ h => by cases h)
  have hc4 : L.mem s4 (scCoreA sc) = L.cpu s4 := by
    rw [H4.scCore sc hc, ← H2'.scCore sc hc, hc2, F4.wr.2.1]
  have ht4 : L.mem s4 (scA t) = sc := by
    change L.mem s4 (wa t 3464#u64) = sc
    rw [k t ht 3464#u64 (by simp) (by simp)]
    exact hlink
  obtain ⟨z, hz, hzt, hza⟩ := bind_unblock_scA H2'.inv hks2 he4
  refine WP.spec_bind (bind_resumeA H4 a hmb hc ht h0 hon4 hc4 hni k4 hz ht4 rfl hzt
    (by rw [F4.rq]; exact hnq2) (by rw [F4.rel]; exact hnr2) hst4
    (fun hr hC ha => hread (hb hr hC (hza ▸ ha)) _ _ hz)) ?_
  rintro ⟨s5, a2⟩ ⟨ea, σ5, R', he5, -, H5, hst5, F5⟩
  change a2 = a at ea
  subst a2
  have hon5 : L.mem s5 (affA t) = L.cpu s5 := by
    have h' := H5.sch.aff t ht
    rw [H4.sch.aff t ht] at h'
    exact (UScalar.eq_of_val_eq (Option.some.inj h').symm).trans
      (hon4.trans (UScalar.eq_of_val_eq (H4.sch.core.symm.trans H5.sch.core)))
  have enq := bind_enqueueA H5 ht hon5 hst5
  have hpost : ∀ σ', (do
      let b ← Fl4Spec.NonDet.gets (schedulable (Z := Unit) u)
      Fl4Spec.NonDet.when b (do
        tcbSchedAction tcbSchedEnqueue u
        rescheduleRequired)) σ5 = ({((), σ')}, False) →
      schedContextBindTcb (Z := Unit) p u σ = ({((), σ')}, False) := by
    intro σ' he
    unfold schedContextBindTcb
    rw [← nd_bind_assocSc, nd_bind_oneSc (bind_links_specA hks hkt),
      nd_bind_oneSc he4, nd_bind_oneSc he5]
    exact he
  change (do
    let b ← sched.is_schedulable st s5 t
    if b then
      let s6 ← sched.enqueue st s5 t
      let s7 ← sched.reschedule_required st s6
      ok (s7, a)
    else ok (s5, a)) ⦃ _ ⦄
  by_cases hs : schedulable u σ5 = true
  · rw [is_schedulable_eqA, bind_ok, schedulable_eqA H5.toSchedSRN ht (H5.relOn ht hon5) hst5, if_pos hs]
    rw [is_schedulable_eqA, bind_ok, schedulable_eqA H5.toSchedSRN ht (H5.relOn ht hon5) hst5, if_pos hs] at enq
    rw [← result_bind_assocA]
    refine WP.spec_bind enq ?_
    rintro s7 ⟨σ', Q', he, HF, F7⟩
    rw [WP.spec_ok]
    refine ⟨rfl, σ', Q', R', hpost σ' he, HF, ?_⟩
    exact (((F2.trans (F4.mfr H2'.toSchedSRN) rfl rfl).trans F5 rfl rfl).trans F7 rfl rfl)
  · rw [is_schedulable_eqA, bind_ok, schedulable_eqA H5.toSchedSRN ht (H5.relOn ht hon5) hst5, if_neg hs, WP.spec_ok]
    refine ⟨rfl, σ5, Z.Q, R', hpost σ5 ?_, H5, (F2.trans (F4.mfr H2'.toSchedSRN) rfl rfl).trans F5 rfl rfl⟩
    rw [nd_gets_bindSc, Fl4Spec.NonDet.when, if_neg hs]; rfl

end

end Fl4ProofsA64.P3.Sched
