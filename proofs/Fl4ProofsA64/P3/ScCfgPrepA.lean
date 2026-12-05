import Fl4ProofsA64.P3.ScCfgChargeA
import Fl4ProofsA64.P3.ScCfgPlatA
import Fl4ProofsA64.P3.ScDeqA
import Fl4ProofsA64.P3.ScRelRmA

/-! The local ConfigureFlags prelude removes the owner from both queues,
then commits its pending consumption when reconfiguring the current SC. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The prelude on the bound-owner arm. -/
def cfgPrepareA (t p : ObjRef) : SMonad Unit Unit := do
  tcbReleaseRemove t
  tcbSchedAction tcbSchedDequeue t
  let cur ← NonDet.gets fun s : State Unit => s.curSc
  NonDet.when (cur = p) fl4CommitTime

theorem SchedSRN.currentScA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) : σ.curSc = scNameA m (L.cscW s) := by
  rw [← H.sch.csc, H.sch.core]
  exact H.sch.curScOfW _ H.sch.cpuCs

theorem cfgPrepFrameA {Z : XSetsA} {m : McState} {s s' : S} {σ : State Unit}
    {sc : U64} (hc : sc ∈ Z.C) {x y : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) {σ' : State Unit}
    (h : σ'.kheap = (updKSc σ (scNameA m sc) (.schedContext y n)).kheap)
    (w : WritesIn st s s' (MWrA (st := st) Z m σ s)) :
    MFrA (st := st) Z m s s' σ σ' := by
  refine MFrA.ofParts w (SKeepA.of_obj ?_) (SSzA.of_upd hk h)
  intro q o hq ho
  have ne : q ≠ scNameA m sc := by
    intro e
    rw [e, hk] at hq
    exact ho x n (Option.some.inj hq.symm)
  rw [h, updKSc_kheap, Function.update_of_ne ne]
  exact hq

set_option maxHeartbeats 900000 in
theorem cfg_prepare_boundA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (a : A) {sc t : U64} (hc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s)
    (hstall : smp.remote_tcb_stall st ar s a t = ok (s, a))
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hown : x.scTcb = some (specPtr t)) (hni : NotIdleScA m (scNameA m sc))
    (I : CurInvA σ) (O : OffOKA σ) (R : OffReadyA σ)
    (hagree : fl4MinBudget = MIN_BUDGET) (hT : ScCfgTimeAgreeA ar a) :
    (do
      let (s2, a2) ← smp.remote_tcb_stall st ar s a t
      let s3 ← sched.release_remove st s2 t
      let s4 ← sched.dequeue st s3 t
      let s5 ← sched.cur_sc st s4
      let b ← obj.Sc.Insts.CoreCmpPartialEqSc.eq s5 sc
      let s6 ← if b then sched.commit_time st ar s4 a2 else ok s4
      ok (s6, a2)) ⦃ r => r.2 = a ∧ ∃ σ' Q' R' y,
      cfgPrepareA (specPtr t) (scNameA m sc) σ = ({((), σ')}, False) ∧
      SchedSRB st { Z with Q := Q', R := R' } m κ r.1 σ' (specPtr t) ∧
      σ'.kheap = (updKSc σ (scNameA m sc) (.schedContext y n)).kheap ∧
      y.scTcb = x.scTcb ∧ y.scYieldFrom = x.scYieldFrom ∧
      σ'.curSc = σ.curSc ∧ σ'.curThread = σ.curThread ∧ σ'.idleThread = σ.idleThread ∧
      σ'.curTime = σ.curTime ∧ σ'.schedulerAction = σ.schedulerAction ∧
      σ'.consumedTime = (if σ.curSc = scNameA m sc then 0 else σ.consumedTime) ∧
      (σ.curSc = scNameA m sc → refillReady σ.curTime (refillHd y) = true) ∧
      (refillReady σ.curTime (refillHd x) = true → refillReady σ.curTime (refillHd y) = true) ∧
      (∀ d p, specPtr t ∉ σ'.readyQueues d p) ∧ specPtr t ∉ σ'.releaseQueue ∧
      (∀ u ∈ σ'.releaseQueue, u ∈ σ.releaseQueue) ∧
      MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  rw [hstall]
  simp only [bind_ok, uncurry_apply_pair]
  refine WP.spec_bind (release_remove_refines_localA H ht hon) ?_
  rintro s1 ⟨R', -, H1, W1⟩
  let σ1 := releaseRemoveStA σ (specPtr t)
  have hCpu1 : L.cpu s1 = L.cpu s := W1.wr.2.1
  have hAff1 : L.mem s1 (affA t) = L.cpu s1 := by
    rw [hCpu1, ← hon]
    exact UScalar.eq_of_val_eq (Option.some.inj ((H1.sch.aff t ht).symm.trans (H.sch.aff t ht)))
  refine WP.spec_bind (dequeue_refines_nodeA H1.toSchedSRN ht hAff1) ?_
  rintro s2 ⟨σ2, hd, hk2, hr2, hf2, ha2, -, H2, W2⟩
  have hdq : ∀ d p, specPtr t ∉ σ2.readyQueues d p := H1.toSchedSRN.ready_after_dequeueA ht H2
  have hrel : specPtr t ∉ σ2.releaseQueue := by rw [hr2]; exact releaseRemoveStA_notMem σ _
  have hrelSub : ∀ u ∈ σ2.releaseQueue, u ∈ σ.releaseQueue := fun u hu => by
    rw [hr2] at hu
    exact (List.mem_filter.1 hu).1
  have H2' : SchedSRB st _ m κ s2 σ2 (specPtr t) := ⟨H2, fun u z hu hz hin => by
    rw [hk2] at hz
    have e := H1.rdEx u z hu hz hin
    intro x' p y' n' hx' hxp hy' hay hnr
    rw [hk2] at hx' hy'
    rw [hr2] at hnr
    unfold releasedSc at e ⊢
    rw [hf2.curTime]
    exact e x' p y' n' hx' hxp hy' hay hnr⟩
  have hK : σ2.kheap = σ.kheap := hk2
  have hc2 : σ2.curSc = σ.curSc := hf2.curSc
  have ht2 : σ2.curThread = σ.curThread := hf2.curThread
  have hi2 : σ2.idleThread = σ.idleThread := hf2.idleThread
  have hm2 : σ2.curTime = σ.curTime := hf2.curTime
  have hn2 : σ2.consumedTime = σ.consumedTime := hf2.consumedTime
  have ha2' : σ2.schedulerAction = σ.schedulerAction := ha2
  have noIPC : OffOKA σ2 := O.congr hc2 hm2 hn2 (by rw [hK])
  have ord : OffReadyA σ2 := by intro z k he; rw [hc2, hK] at he; rw [hm2, hn2]; exact R z k he
  have hUpdate : ∀ (σ' : State Unit), (NonDet.when (σ2.curSc = scNameA m sc) fl4CommitTime) σ2 =
      ({((), σ')}, False) → cfgPrepareA (specPtr t) (scNameA m sc) σ = ({((), σ')}, False) := by
    intro σ' h
    unfold cfgPrepareA
    rw [nd_bind_oneSc (tcbReleaseRemove_eqA σ _), nd_bind_oneSc hd, nd_gets_bindSc]
    exact h
  have hW := W1.trans W2 rfl rfl
  have hread : sched.cur_sc st s2 = ok (L.cscW s2) := eq_of_spec_fd (sched.cur_sc.spec s2)
  rw [hread, bind_ok]
  have eSc : obj.Sc.Insts.CoreCmpPartialEqSc.eq (L.cscW s2) sc = ok (decide (L.cscW s2 = sc)) := by
    unfold obj.Sc.Insts.CoreCmpPartialEqSc.eq
    simp
  rw [eSc, bind_ok]
  have eq : L.cscW s2 = sc ↔ σ.curSc = scNameA m sc :=
    ⟨fun he => by rw [← hc2, H2.currentScA, he],
      fun he => H2.scp.inj _ H2.cscC _ hc (H2.currentScA.symm.trans (hc2.trans he))⟩
  by_cases he : L.cscW s2 = sc
  · have hcur := eq.1 he
    have hk' : σ2.kheap (scNameA m sc) = some (.schedContext x n) := hK ▸ hk
    have hct' : σ2.curSc = scNameA m sc := hc2.trans hcur
    have ha : scActive x = true := I.active (by rw [hcur]; exact hni.1) x n (by rw [hcur]; exact hk)
    rw [decide_eq_true he]
    simp only [↓reduceIte]
    refine WP.spec_bind (cfg_commit_timeA H2' a hc he hct' hk' ha hni (Or.inr hown) hrel noIPC ord hagree hT.maxRelease hT.minBudget) ?_
    rintro s3 ⟨y, en, H3, fields, ready, W3⟩
    let σ3 := { updKSc σ2 (scNameA m sc) (.schedContext y n) with consumedTime := 0 }
    have wf : MFrA (st := st) _ m s2 s3 σ2 σ3 :=
      cfgPrepFrameA hc hk' rfl (W3.mono fun b hb => hb.elim (fun h => Or.inl ⟨sc, hc, x, n, hk', h⟩)
        (fun h => Or.inr (Or.inl (h ▸ H2.node_sks H2.sch.cpuCs (by unfold layout.node.CONSUMED; decide)))))
    rw [WP.spec_ok]
    refine ⟨rfl, σ3, _, R', y, hUpdate σ3 (by rw [NonDet.when, if_pos hct']; exact en), H3, ?_,
      ?_, ?_, hc2, ht2, hi2, hm2, ha2', ?_, fun _ => ?_, fun _ => ?_, hdq, hrel, hrelSub, hW.trans wf rfl rfl⟩
    · show Function.update σ2.kheap _ _ = Function.update σ.kheap _ _
      rw [hK]
    · have e := congrArg SchedContext.scTcb fields
      exact e
    · have e := congrArg SchedContext.scYieldFrom fields
      exact e
    · rw [if_pos hcur]
    · simpa only [hm2] using ready
    · simpa only [hm2] using ready
  · have hcur : σ.curSc ≠ scNameA m sc := fun h => he (eq.2 h)
    rw [decide_eq_false he]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
    refine ⟨True.intro, σ2, _, R', x, hUpdate σ2 (by rw [NonDet.when, if_neg (fun e => hcur (hc2.symm.trans e))]; rfl),
      H2', ?_, rfl, rfl, hc2, ht2, hi2, hm2, ha2', ?_, (fun e => (hcur e).elim),
      id, hdq, hrel, hrelSub, hW⟩
    · rw [updKSc_selfA hk]; exact hK
    · rw [if_neg hcur]; exact hn2

end

end Fl4ProofsA64.P3.Sched
