import Fl4ProofsA64.P3.ScCfgFinishA
import Fl4ProofsA64.P3.ScCfgHeaderA
import Fl4ProofsA64.P3.ScCfgSelectA

/-!
Local ConfigureFlags, including billing the current SC before reconfiguration.
[P] SC timer conversions and minimum agreement.
[J] Current timing and action predicates, with reciprocal SC ownership.
[S] Same-core control and a bound owner whose stall operation is an identity.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private def cfgPreOptionA (p : ObjRef) (owner : Option ObjRef) : SMonad Unit Unit :=
  NonDet.when (owner ≠ none) <| do
    let t ← NonDet.assertOpt owner
    cfgPrepareA t p

private def cfgResumeOptionA (p : ObjRef) (owner : Option ObjRef) : SMonad Unit Unit :=
  NonDet.when (owner ≠ none) <| do
    fl4SchedContextResume p
    let t ← NonDet.assertOpt owner
    let s ← getThreadState t
    let ct ← NonDet.gets fun σ : State Unit => σ.curThread
    if t = ct then rescheduleRequired
    else NonDet.when (runnable s) (possibleSwitchTo t)

private theorem cfgBindPureA {X Y : Type} (a : X) (f : X → SMonad Unit Y) :
    (NonDet.pure a >>= f) = f a := funext (nd_pure_bindSc a f)

private theorem cfgPreBoundEqA (p t : ObjRef) :
    cfgPreOptionA p (some t) = cfgPrepareA t p := by
  unfold cfgPreOptionA NonDet.when
  rw [if_pos (Option.some_ne_none t), NonDet.assertOpt, cfgBindPureA]

private theorem cfgResumeBoundEqA (p t : ObjRef) :
    cfgResumeOptionA p (some t) = cfgResumeBoundA p t := by
  unfold cfgResumeOptionA NonDet.when
  rw [if_pos (Option.some_ne_none t)]
  simp only [NonDet.assertOpt, cfgBindPureA, cfgResumeBoundA, NonDet.when]

private theorem cfgInvokePhasesA {σ σ1 σ2 σ3 σ4 : State Unit} {p : ObjRef} {x y1 : SchedContext}
    {n : Nat} (hk : σ.kheap p = some (.schedContext x n))
    (hs1 : σ1.kheap p = some (.schedContext y1 n)) (b per : Ticks)
    (num : Nat) (badge flags : U64)
    (h1 : cfgPreOptionA p x.scTcb σ = ({((), σ1)}, False))
    (h2 : cfgRefillSelectA p x.scTcb b per num σ1 = ({((), σ2)}, False))
    (h3 : cfgResumeOptionA p x.scTcb σ2 = ({((), σ3)}, False))
    (h4 : (do
      setScObjRef (Z := Unit) scBadgeUpdate p badge.bv
      setScObjRef scSporadicUpdate p (testBit flags.bv scSporadicFlag)) σ3 = ({((), σ4)}, False))
    (ht : ∀ t, x.scTcb = some t → ∃ z, σ1.kheap t = some (.tcb z)) :
    invokeFl4SchedControlConfigureFlags (.invokeSchedControlConfigureFlags p b per num badge.bv flags.bv) σ =
      ({((), σ4)}, False) := by
  have tail : ((do
      cfgResumeOptionA p x.scTcb
      setScObjRef scBadgeUpdate p badge.bv
      setScObjRef scSporadicUpdate p (testBit flags.bv scSporadicFlag)) : SMonad Unit Unit) σ2 =
        ({((), σ4)}, False) := by
    rw [nd_bind_oneSc h3]
    exact h4
  unfold invokeFl4SchedControlConfigureFlags
  dsimp only
  rw [nd_bind_oneSc (getSchedContext_eqA hk)]
  unfold cfgPreOptionA cfgPrepareA at h1
  rw [nd_bind_oneSc h1]
  unfold cfgRefillSelectA at h2
  unfold cfgResumeOptionA at tail
  by_cases e : per = b
  · rw [if_pos e] at h2 ⊢
    rw [nd_bind_oneSc h2]
    exact tail
  · rw [if_neg e] at h2 ⊢
    rw [nd_bind_oneSc (getScActive_eqA hs1)] at h2 ⊢
    split_ifs at h2 ⊢ with h
    · obtain ⟨t, he⟩ := Option.ne_none_iff_exists'.1 h.2
      obtain ⟨z, hz⟩ := ht t he
      rw [he, nd_bind_oneSc (show NonDet.assertOpt (some t) σ1 = ({(t, σ1)}, False) from rfl)] at h2 ⊢
      unfold getThreadState at h2 ⊢
      rw [nd_bind_oneSc (threadGet_eqSc Tcb.tcbState hz)] at h2 ⊢
      split_ifs at h2 ⊢ <;> rw [nd_bind_oneSc h2] <;> rw [he] at tail <;> exact tail
    · rw [nd_bind_oneSc h2]
      exact tail

private theorem cfgDoneFieldsA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (badge flags : U64) :
    (do
      setScObjRef (Z := Unit) scBadgeUpdate p badge.bv
      setScObjRef scSporadicUpdate p (testBit flags.bv scSporadicFlag)) σ =
      ({((), updKSc σ p (.schedContext
        { x with scBadge := badge.bv, scSporadic := testBit flags.bv scSporadicFlag } n))}, False) := by
  dsimp only [setScObjRef]
  rw [nd_bind_oneSc (updateSchedContext_eqA hk _),
    updateSchedContext_eqA (updKSc_same _ _ _) _, updKSc_updKSc]
  rfl

/-- [J]/[S] A bound ConfigureFlags owner has a reciprocal binding on this
core, and the approved local stall leaves both states unchanged. -/
def CfgOwnerLocalA (Z : XSetsA) (m : McState) (s : S) (a : A) (σ : State Unit)
    (sc : U64) : Prop :=
  let t := L.mem s (scTcbA sc)
  t ≠ 0#u64 → t ∈ Z.T ∧ L.mem s (affA t) = L.cpu s ∧
    L.mem s (scCoreA sc) = L.cpu s ∧
    (∀ z, σ.kheap (specPtr t) = some (.tcb z) → z.tcbSchedContext = some (scNameA m sc)) ∧
    smp.remote_tcb_stall st ar s a t = ok (s, a)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem cfg_configure_flagsA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (S0 : StEqA Z.T (L.mem s) σ)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ)
    (I : CurInvA σ) (O : OffOKA σ) (R : OffReadyA σ) (Ac : ActIdleA σ) (a : A)
    (hAgree : fl4MinBudget = MIN_BUDGET) (hT : ScCfgTimeAgreeA ar a)
    {sc cpu : U64} (hc : sc ∈ Z.C) (hnz : sc ≠ 0#u64) (hcpu : cpu = L.cpu s)
    (hni : NotIdleScA m (scNameA m sc)) (hLocal : CfgOwnerLocalA (st := st) (ar := ar) Z m s a σ sc)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (budget period num badge flags : U64)
    (hb : fl4MinBudget ≤ budget.bv) (hbp : budget.val ≤ period.val)
    (h2 : 2 ≤ num.val) (hm : num.val ≤ absMax (n + minSchedContextBits)) :
    schedcontext.configure_flags st ar s a sc cpu budget period num badge flags ⦃ r =>
      r.2 = a ∧ ∃ τ Q' R',
      invokeFl4SchedControlConfigureFlags
        (.invokeSchedControlConfigureFlags (scNameA m sc) budget.bv period.bv num.val badge.bv flags.bv)
        σ = ({((), τ)}, False) ∧
      SchedSRA st {Z with Q := Q', R := R'} m (Function.update κ sc cpu) r.1 τ ∧
      StEqA Z.T (L.mem r.1) τ ∧ McpRelA Z.T m (L.mem r.1) τ ∧ YieldRelA Z.T Z.C m (L.mem r.1) τ ∧
      CurInvA τ ∧ OffOKA τ ∧ OffReadyA τ ∧ ActIdleA τ ∧ τ.curThread = σ.curThread ∧ τ.curSc = σ.curSc ∧
      MFrA (st := st) Z m s r.1 σ τ ⦄ := by
  let p := scNameA m sc
  let t := L.mem s (scTcbA sc)
  let u := if t = 0#u64 then p else specPtr t
  let k' := Function.update κ sc cpu
  obtain ⟨x', n', h', R0⟩ := H.scr.sc sc hc
  rw [hk] at h'
  cases h'
  have hOwn : x.scTcb = optRefS t := by rw [R0.tcb, ← scTcbA_eqSc]
  have hBind : ∀ v z, x.scTcb = some v → σ.kheap v = some (.tcb z) → z.tcbSchedContext = some p := by
    intro v z hv hz
    by_cases h0 : t = 0#u64
    · rw [hOwn, h0, optRefS_zero] at hv; cases hv
    · rw [hOwn, optRefS_ne h0] at hv
      cases hv
      exact (hLocal h0).2.2.2.1 z hz
  unfold schedcontext.configure_flags
  rw [eq_of_spec_fd (obj.Sc.tcb.spec s sc), bind_ok, eq_of_spec_fd (obj.Tcb.is_null.spec t), bind_ok]
  have prep :
      (if decide (t = 0#u64) then ok (s, a) else do
        let (s2, a2) ← smp.remote_tcb_stall st ar s a t
        let s3 ← sched.release_remove st s2 t
        let s4 ← sched.dequeue st s3 t
        let s5 ← sched.cur_sc st s4
        let b ← obj.Sc.Insts.CoreCmpPartialEqSc.eq s5 sc
        let s6 ← if b then sched.commit_time st ar s4 a2 else ok s4
        ok (s6, a2)) ⦃ r => r.2 = a ∧ ∃ σ' Q' R' y,
        cfgPreOptionA p x.scTcb σ = ({((), σ')}, False) ∧
        SchedSRB st {Z with Q := Q', R := R'} m κ r.1 σ' u ∧
        σ'.kheap = (updKSc σ p (.schedContext y n)).kheap ∧
        y.scTcb = x.scTcb ∧ y.scYieldFrom = x.scYieldFrom ∧
        σ'.curSc = σ.curSc ∧ σ'.curThread = σ.curThread ∧ σ'.idleThread = σ.idleThread ∧
        σ'.curTime = σ.curTime ∧ σ'.schedulerAction = σ.schedulerAction ∧
        σ'.consumedTime = (if σ.curSc = p then 0 else σ.consumedTime) ∧
        (σ.curSc = p → refillReady σ.curTime (refillHd y) = true) ∧
        (refillReady σ.curTime (refillHd x) = true → refillReady σ.curTime (refillHd y) = true) ∧
        (∀ d p', u ∉ σ'.readyQueues d p') ∧ u ∉ σ'.releaseQueue ∧
        (∀ v ∈ σ'.releaseQueue, v ∈ σ.releaseQueue) ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
    by_cases h0 : t = 0#u64
    · have hx0 : x.scTcb = none := by rw [hOwn, h0, optRefS_zero]
      have hu : u = p := if_pos h0
      have ne : σ.curSc ≠ p := by
        intro e
        obtain ⟨z, hz, hb, -⟩ := I.tcb
        obtain ⟨y, j, hs, hy⟩ := H.inv.back _ _ _ hz hb
        rw [e, hk] at hs
        cases hs
        rw [hx0] at hy
        cases hy
      rw [decide_eq_true h0, if_pos rfl, WP.spec_ok]
      refine ⟨rfl, σ, Z.Q, Z.R, x, ?_, H.toB u, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
        id, ?_, ?_, fun _ h => h, MFrA.refl Z m s σ⟩
      · simp [hx0, cfgPreOptionA, NonDet.when]; rfl
      · rw [updKSc_selfA hk]
      · rw [if_neg ne]
      · exact fun e => (ne e).elim
      · intro d pr h
        rw [hu] at h
        obtain ⟨z, hz, -⟩ := H.run.1 d pr p h
        rw [hk] at hz
        cases hz
      · intro h
        rw [hu] at h
        obtain ⟨z, hz, -⟩ := H.run.2 p h
        rw [hk] at hz
        cases hz
    · obtain ⟨ht, hon, -, -, hstall⟩ := hLocal h0
      have hxT : x.scTcb = some (specPtr t) := hOwn.trans (optRefS_ne h0)
      have hu : u = specPtr t := if_neg h0
      rw [decide_eq_false h0, if_neg Bool.false_ne_true]
      refine WP.spec_mono (cfg_prepare_boundA H a hc ht hon hstall hk hxT hni I O R hAgree hT) ?_
      rintro r ⟨ea, σ', Q', R', y, e, H', hK, hy, hyf, hC, hCt, hI, hT', hA, hN,
        hr, hReady, hQ, hR, hSub, w⟩
      refine ⟨ea, σ', Q', R', y, ?_, hu ▸ H', hK, hy, hyf, hC, hCt, hI, hT', hA,
        hN, hr, hReady, fun d pr => hu ▸ hQ d pr, hu ▸ hR, hSub, w⟩
      · rw [hxT, cfgPreBoundEqA]; exact e
  refine WP.spec_bind prep ?_
  rintro ⟨s1, a1⟩ ⟨ea1, σ1, Q1, R1, y1, ePrep, H1, hK1, hOwn1, hY1, hC1, hCt1, hI1, hTime1, hA1,
    hUsed1, hCur1, hReady1, hQ1, hR1, hSub1, W1⟩
  change a1 = a at ea1
  subst a1
  simp only [uncurry_apply_pair]
  have hs1 : σ1.kheap p = some (.schedContext y1 n) := hK1 ▸ updKSc_same _ _ _
  have ht1 : ∀ v z, σ1.kheap v = some (.tcb z) ↔ σ.kheap v = some (.tcb z) := by
    intro v z
    rw [hK1]
    exact cfgTcbKeepA hk v z
  have S1 := cfgKeepStatesA H.toSchedSRN S0 W1 (fun v z => (ht1 v z).1)
  have hc1 : ∀ h : t ≠ 0#u64, t ∈ Z.T ∧ u = specPtr t ∧ L.mem s1 (scCoreA sc) = cpu := by
    intro h
    obtain ⟨ht, -, hco, -, -⟩ := hLocal h
    exact ⟨ht, if_neg h, (H1.scCore _ hc).trans ((H.scCore _ hc).symm.trans (hco.trans hcpu.symm))⟩
  have hb' : MIN_BUDGET ≤ budget.bv := hAgree ▸ hb
  refine WP.spec_bind (cfg_refill_select_refinesA H1 S1 hc hs1 hni t cpu budget period num
    (hOwn1.trans hOwn) hc1 hR1 hb' hbp h2 hm) ?_
  rintro s2 ⟨y2, eSel, H2, hOwn2, hY2, ha2, ready2, w2⟩
  let σ2 := updKSc σ1 p (.schedContext y2 n)
  have hs2 : σ2.kheap p = some (.schedContext y2 n) := updKSc_same _ _ _
  have ht2 (v z) : σ2.kheap v = some (.tcb z) ↔ σ.kheap v = some (.tcb z) :=
    (cfgTcbKeepA hs1 v z).trans (ht1 v z)
  have W2 : MFrA (st := st) {Z with Q := Q1, R := R1} m s1 s2 σ1 σ2 := cfgScFrameA hc hs1 w2
  have W12 := W1.trans W2 rfl rfl
  have ho2 : y2.scTcb = none ∨ y2.scTcb = some u := by
    rw [hOwn2, hOwn1, hOwn]
    by_cases h0 : t = 0#u64
    · left; rw [h0, optRefS_zero]
    · right; rw [optRefS_ne h0, (hc1 h0).2.1]
  refine WP.spec_bind (cfg_set_coreA H2 hc hs2 ha2 hni ho2 hR1 cpu) ?_
  rintro s3 ⟨H3, w3⟩
  have W3 : MFrA (st := st) {Z with Q := Q1, R := R1} m s2 s3 σ2 σ2 := by
    have F : MFrA (st := st) {Z with Q := Q1, R := R1} m s2 s3 σ2 (updKSc σ2 p (.schedContext y2 n)) :=
      cfgScFrameA (y := y2) hc hs2 w3
    rw [updKSc_selfA hs2] at F
    exact F
  have W13 := W12.trans W3 rfl rfl
  have S3 := cfgKeepStatesA H.toSchedSRN S0 W13 (fun v z => (ht2 v z).1)
  have hcpu3 : cpu = L.cpu s3 := hcpu.trans W13.wr.2.1.symm
  have hco3 : L.mem s3 (scCoreA sc) = L.cpu s3 := by
    rw [H3.scCore _ hc, Function.update_self, hcpu3]
  -- Restore schedulability on the bound arm before writing the two final fields.
  have hResume :
      (if decide (t = 0#u64) then ok (s3, a) else do
        let (s5, a3) ← smp.migrate_tcb st ar s3 a t cpu
        let (s6, a4) ← schedcontext.resume st ar s5 a3 sc
        let i1 ← st.cur_cpu s6
        let (s7, a5) ←
          if cpu = i1 then do
            let run ← sched.is_runnable st s6 t
            let s8 ← if run then do
              let ct ← sched.cur_thread st s6
              let b ← core.cmp.PartialEq.ne.trait_default obj.Tcb.Insts.CoreCmpPartialEqTcb t ct
              if b then sched.possible_switch_to st s6 t else ok s6
            else ok s6
            ok (s8, a4)
          else do
            let run ← sched.is_schedulable st s6 t
            if run then
              let s8 ← sched.enqueue st s6 t
              smp.remote_reschedule st ar s8 a4 cpu
            else
              let s8 ← sched.set_reprogram_on st s6 cpu
              smp.remote_reschedule st ar s8 a4 cpu
        let ct ← sched.cur_thread st s7
        let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t ct
        let s8 ← if b then sched.reschedule_required st s7 else ok s7
        ok (s8, a5)) ⦃ r => r.2 = a ∧ ∃ σ3 Q3 R3,
      cfgResumeOptionA p x.scTcb σ2 = ({((), σ3)}, False) ∧
      SchedSRA st {Z with Q := Q3, R := R3} m k' r.1 σ3 ∧
      σ3.kheap = σ2.kheap ∧ SFixA σ2 {σ3 with reprogramTimer := σ2.reprogramTimer} ∧
      (∀ v ∈ σ3.releaseQueue, v ∈ σ.releaseQueue ∨ x.scTcb = some v) ∧
      (∀ v, x.scTcb = some v → v ∈ σ3.releaseQueue →
        refillReady σ.curTime (refillHd y2) ≠ true) ∧
      (∀ v, σ3.schedulerAction = .switchThread v →
        σ.schedulerAction = .switchThread v ∨ ∃ z, σ.kheap v = some (.tcb z) ∧
          z.tcbSchedContext = some p ∧ runnable z.tcbState = true ∧ v ∉ σ3.releaseQueue) ∧
      MFrA (st := st) {Z with Q := Q1, R := R1} m s3 r.1 σ2 σ3 ⦄ := by
    by_cases h0 : t = 0#u64
    · have hx0 : x.scTcb = none := by rw [hOwn, h0, optRefS_zero]
      have hu : u = p := if_pos h0
      have rd : RelIfBoundSc σ2 u := by
        intro v q z j hv
        rw [hu, hs2] at hv; cases hv
      rw [decide_eq_true h0, if_pos rfl, WP.spec_ok]
      refine ⟨rfl, σ2, Q1, R1, ?_, H3.toA rd, rfl, SFixA.refl σ2,
        (fun v hv => Or.inl (hSub1 v hv)), ?_, ?_, MFrA.refl _ _ _ _⟩
      · simp [hx0, cfgResumeOptionA, NonDet.when]
        rfl
      · intro v hv
        rw [hx0] at hv; cases hv
      · intro v hv
        exact Or.inl (hA1.symm.trans hv)
    · have hxT : x.scTcb = some (specPtr t) := hOwn.trans (optRefS_ne h0)
      have hu : u = specPtr t := (hc1 h0).2.1
      have ht := (hc1 h0).1
      have H3' : SchedSRB st {Z with Q := Q1, R := R1} m k' s3 σ2 (specPtr t) := hu ▸ H3
      obtain ⟨z, hz, -⟩ := H3.sch.tcb t ht
      have hz0 := (ht2 _ _).1 hz
      have hzb := hBind _ _ hxT hz0
      have hon3 : L.mem s3 (affA t) = L.cpu s3 := by
        rw [W13.wr.2.1, ← (hLocal h0).2.1]
        exact UScalar.eq_of_val_eq (Option.some.inj ((H3.sch.aff t ht).symm.trans (H.sch.aff t ht)))
      have hmb := hT.minBudget
      simp only [hAgree] at hmb
      rw [decide_eq_false h0, if_neg Bool.false_ne_true]
      refine WP.spec_mono (cfg_resume_boundA H3' a hmb hAgree hc ht hnz hcpu3 hon3 hco3 hni hz hs2 hzb
        (hOwn2.trans (hOwn1.trans hxT)) ha2 (fun d pr => hu ▸ hQ1 d pr) (hu ▸ hR1) S3 ?_) ?_
      · intro hNot _ _
        exact ready2 (Or.inr fun v hv hRun => by
          have e : v = z := KernelObject.tcb.inj (Option.some.inj (((ht1 _ _).2 hz0).symm.trans hv)).symm
          exact Bool.false_ne_true (hNot.symm.trans (e ▸ hRun)))
      · rintro r ⟨ea, σ3, Q3, R3, eq, H4, hk3, fix, rel, late, act, W4⟩
        refine ⟨ea, σ3, Q3, R3, by rw [hxT, cfgResumeBoundEqA]; exact eq, H4, hk3, fix, ?_, ?_, ?_, W4⟩
        · intro v hv
          rcases rel v hv with e | e
          · exact Or.inl (hSub1 v e)
          · exact Or.inr (hxT.trans (congrArg some e.symm))
        · intro v hv e
          have h := Option.some.inj (hxT.symm.trans hv)
          subst v
          simpa only [show σ2.curTime = σ1.curTime from rfl, hTime1] using late e
        · intro v hv
          rcases act v hv with h | ⟨rfl, hr, hn⟩
          · exact Or.inl (hA1 ▸ h)
          · exact Or.inr ⟨z, hz0, hzb, hr, hn⟩
  refine WP.spec_bind hResume ?_
  rintro ⟨s4, a2⟩ ⟨ea2, σ3, Q3, R3, eRes, H4, hK3, fix, hRel, hLate, hAct, W4⟩
  change a2 = a at ea2
  subst a2
  simp only [uncurry_apply_pair]
  have hs3 : σ3.kheap p = some (.schedContext y2 n) := hK3 ▸ hs2
  have cfgTail :
      (do
        let s5 ← obj.Sc.set_badge st sc s4 badge
        if flags &&& fl4_abi.consts.sc_flag.SPORADIC != 0#u64 then obj.Sc.set_sporadic st sc s5 1#u64
        else obj.Sc.set_sporadic st sc s5 0#u64) ⦃ s' =>
        let y := { y2 with scBadge := badge.bv, scSporadic := testBit flags.bv scSporadicFlag }
        SchedSRA st {Z with Q := Q3, R := R3} m k' s' (updKSc σ3 p (.schedContext y n)) ∧
        WritesIn st s4 s' (ScObjA sc n) ⦄ :=
    cfg_badge_flagsA H4 hc hs3 ha2 badge flags
  have eTail : ((do
        let s5 ← obj.Sc.set_badge st sc s4 badge
        let v ← lift (flags &&& fl4_abi.consts.sc_flag.SPORADIC)
        if v != 0#u64 then
          let s6 ← obj.Sc.set_sporadic st sc s5 1#u64
          ok (s6, a)
        else
          let s6 ← obj.Sc.set_sporadic st sc s5 0#u64
          ok (s6, a)) : Result (S × A)) =
      (do
        let s5 ← (do
          let s6 ← obj.Sc.set_badge st sc s4 badge
          if flags &&& fl4_abi.consts.sc_flag.SPORADIC != 0#u64 then obj.Sc.set_sporadic st sc s6 1#u64
          else obj.Sc.set_sporadic st sc s6 0#u64)
        ok (s5, a)) := by
    simp only [cfgResultAssocA, lift, bind_ok]
    by_cases e : ((flags &&& fl4_abi.consts.sc_flag.SPORADIC) != 0#u64) = true
    · simp only [if_pos e]
    · simp only [if_neg e]
  rw [eTail]
  refine WP.spec_bind cfgTail ?_
  rintro s5 ⟨H5, w5⟩
  rw [WP.spec_ok]
  let y := { y2 with scBadge := badge.bv, scSporadic := testBit flags.bv scSporadicFlag }
  let τ := updKSc σ3 p (.schedContext y n)
  have W5 : MFrA (st := st) {Z with Q := Q3, R := R3} m s4 s5 σ3 τ := cfgScFrameA hc hs3 w5
  have W := (W13.trans W4 rfl rfl).trans W5 rfl rfl
  have hFinal : τ.kheap = (updKSc σ p (.schedContext y n)).kheap := by
    simp only [τ, updKSc_kheap, hK3, σ2, hK1]
    rw [Function.update_idem, Function.update_idem]
  have tb (v z) : τ.kheap v = some (.tcb z) ↔ σ.kheap v = some (.tcb z) := by
    rw [hFinal]
    exact cfgTcbKeepA hk v z
  have eInvoke : invokeFl4SchedControlConfigureFlags
        (.invokeSchedControlConfigureFlags p budget.bv period.bv num.val badge.bv flags.bv) σ =
      ({((), τ)}, False) := by
    refine cfgInvokePhasesA hk hs1 budget.bv period.bv num.val badge flags ePrep
      (by rw [← hOwn1]; exact eSel) eRes (cfgDoneFieldsA hs3 badge flags) ?_
    intro v hv
    by_cases h0 : t = 0#u64
    · rw [hOwn, h0, optRefS_zero] at hv; cases hv
    · rw [hOwn, optRefS_ne h0] at hv
      cases hv
      obtain ⟨z, hz, -⟩ := H1.sch.tcb t (hc1 h0).1
      exact ⟨z, hz⟩
  have mp := yieldFrameA M Y
    (fun v hv => ⟨yieldWordKeepA H.toSchedSRN H.curT (W.wr.mono (fun _ e => Or.inl e)) hv (Or.inr (Or.inl rfl)),
      yieldFlagsKeepA H.toSchedSRN H.curT (W.wr.mono (fun _ e => Or.inl e)) hv⟩)
    (fun v hv => yieldWordKeepA H.toSchedSRN H.curT (W.wr.mono (fun _ e => Or.inl e)) hv (Or.inr (Or.inr rfl)))
    (fun v _ z hz => ⟨z, (tb _ _).2 hz, rfl, rfl, rfl⟩) (by
      intro c cc
      obtain ⟨z, j, hz, -⟩ := H.scr.sc c cc
      by_cases e : scNameA m c = p
      · rw [e, hk] at hz
        cases hz
        refine ⟨x, n, y, by rw [e]; exact hk, ?_, hY2.trans hY1⟩
        rw [e, hFinal]
        exact updKSc_same _ _ _
      · refine ⟨z, j, z, hz, ?_, rfl⟩
        rw [hFinal, updKSc_kheap, Function.update_of_ne e]
        exact hz)
  have timing := cfgTimingAfterA H I O R Ac hk hFinal hBind hni.1 ha2
    (fix.curThread.trans hCt1) (fix.idleThread.trans hI1) (fix.curSc.trans hC1)
    (fix.curTime.trans hTime1) (fix.consumedTime.trans hUsed1)
    (fun e => by rw [← hTime1]; exact ready2 (Or.inl (by rw [hTime1]; exact hCur1 e)))
    (fun e => by rw [← hTime1]; exact ready2 (Or.inl (by rw [hTime1]; exact hReady1 e)))
    hRel hLate hAct
  exact ⟨rfl, τ, Q3, R3, eInvoke, H5, cfgKeepStatesA H.toSchedSRN S0 W (fun v z => (tb v z).1),
    mp.1, mp.2, timing.1, timing.2.1, timing.2.2.1, timing.2.2.2, fix.curThread.trans hCt1, fix.curSc.trans hC1, W⟩

end

end Fl4ProofsA64.P3.Sched
