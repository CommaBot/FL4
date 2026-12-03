/-
P3 (aarch64, A64-P3 Stage 3, J8): **the preemption point refinement**, generic over the loop invariant `R`.
-/
import Fl4ProofsA64.P3.UtFrA
open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

/-! ## Membership in `ExceptT` runs -/

section runE
variable {σ ε α β : Type}

theorem runE_bindA {m : NonDetE σ ε α} {f : α → NonDetE σ ε β} {s s1 : σ} {a : α} {z : Except ε β × σ}
    (h1 : (Except.ok a, s1) ∈ (m.run s).1) (h2 : z ∈ ((f a).run s1).1) : z ∈ ((m >>= f).run s).1 := by
  rw [ExceptT.run_bind]
  exact ⟨_, h1, h2⟩

theorem runE_bind_errA {m : NonDetE σ ε α} {f : α → NonDetE σ ε β} {s s1 : σ} {e : ε}
    (h1 : (Except.error e, s1) ∈ (m.run s).1) : (Except.error e, s1) ∈ ((m >>= f).run s).1 := by
  rw [ExceptT.run_bind]
  exact ⟨_, h1, rfl⟩

theorem runE_liftA {m : NonDet σ α} {s s1 : σ} {a : α} (h : (a, s1) ∈ (m s).1) :
    (Except.ok a, s1) ∈ ((NonDetE.liftE m : NonDetE σ ε α).run s).1 :=
  ⟨_, h, rfl⟩

theorem runE_pureA {s : σ} (a : α) : (Except.ok a, s) ∈ ((pure a : NonDetE σ ε α).run s).1 := rfl

theorem runE_throwA {s : σ} (e : ε) : (Except.error e, s) ∈ ((throw e : NonDetE σ ε α).run s).1 := rfl

end runE

theorem doExt_unitA (eop : DetExtMonad Unit) (σ : State Unit) : ((), σ) ∈ (doExtendedOp (Z := Unit) eop σ).1 := by
  simp [doExtendedOp, StateExt.wrapExtOp, NonDet.mkEf, NonDet.selectF, NonDet.modify, NonDet.get, NonDet.pure,
    Bind.bind, NonDet.bind]

theorem choice_unitA (c : DetExtMonad Bool) (σ : State Unit) (b : Bool) :
    ∃ σ' : State Unit, σ' = σ ∧ True := ⟨σ, rfl, trivial⟩

theorem pp_spec_shortA (σ : State Unit) : (Except.ok (), σ) ∈ ((preemptionPoint (Z := Unit)).run σ).1 := by
  unfold preemptionPoint
  refine runE_bindA (a := ()) (s1 := σ) (runE_liftA (doExt_unitA _ σ)) ?_
  unfold orChoiceE
  refine runE_bindA (a := σ) (s1 := σ) (runE_liftA rfl) ?_
  refine runE_bindA (a := (false, σ)) (s1 := σ) (runE_liftA ?_) ?_
  · simp [StateExt.wrapExtBool, NonDet.select, NonDet.selectF, NonDet.mkEf, NonDet.mkEf]
  · exact runE_pureA ()

/-- The long branch of the spec preemption point: after the timestamp (`σ1`) and the interrupt poll (`σ2`), it throws
exactly when an interrupt is pending, the domain is expired or the current SC is inactive or insufficient. -/
theorem pp_spec_longA {σ σ1 σ2 : State Unit} {o : Option Irq} {act : Bool}
    (h1 : ((), σ1) ∈ (updateTimeStamp (Z := Unit) σ).1)
    (h2 : (o, σ2) ∈ (doMachineOp (getActiveIRQ true) σ1).1)
    (hact : readScActive (Z := Unit) σ2.curSc σ2 = some act) :
    ((¬ o = none ∨ isCurDomainExpired σ2 = true ∨
        ¬(act = true ∧ readScRefillSufficient (Z := Unit) σ2.curSc σ2.consumedTime σ2 = some true)) →
      (Except.error (), σ2) ∈ ((preemptionPoint (Z := Unit)).run σ).1) ∧
    (¬ (¬ o = none ∨ isCurDomainExpired σ2 = true ∨
        ¬(act = true ∧ readScRefillSufficient (Z := Unit) σ2.curSc σ2.consumedTime σ2 = some true)) →
      (Except.ok (), σ2) ∈ ((preemptionPoint (Z := Unit)).run σ).1) := by
  have key : ∀ z : Except Unit Unit × State Unit,
      (z ∈ ((NonDetE.whenE (¬ o = none ∨ isCurDomainExpired σ2 = true ∨
        ¬(act = true ∧ readScRefillSufficient (Z := Unit) σ2.curSc σ2.consumedTime σ2 = some true))
        (NonDetE.throwError ()) : NonDetE (State Unit) Unit Unit).run σ2).1 → z = (Except.error (), σ2) ∨ z = (Except.ok (), σ2)) →
      True := fun _ _ => trivial
  have chain : ∀ z : Except Unit Unit × State Unit,
      z ∈ (((NonDetE.whenE (¬ o = none ∨ isCurDomainExpired σ2 = true ∨
        ¬(act = true ∧ readScRefillSufficient (Z := Unit) σ2.curSc σ2.consumedTime σ2 = some true))
        (NonDetE.throwError ()) : NonDetE (State Unit) Unit Unit)).run σ2).1 →
      z ∈ ((preemptionPoint (Z := Unit)).run σ).1 := by
    intro z hz
    unfold preemptionPoint
    refine runE_bindA (a := ()) (s1 := σ) (runE_liftA (doExt_unitA _ σ)) ?_
    unfold orChoiceE
    refine runE_bindA (a := σ) (s1 := σ) (runE_liftA rfl) ?_
    refine runE_bindA (a := (true, σ)) (s1 := σ) (runE_liftA ?_) ?_
    · simp [StateExt.wrapExtBool, NonDet.select, NonDet.selectF, NonDet.mkEf]
    dsimp only
    rw [if_pos rfl]
    refine runE_bindA (a := ()) (s1 := σ) (runE_liftA (doExt_unitA _ σ)) ?_
    refine runE_bindA (a := ()) (s1 := σ1) (runE_liftA h1) ?_
    refine runE_bindA (a := o) (s1 := σ2) (runE_liftA h2) ?_
    refine runE_bindA (a := isCurDomainExpired σ2) (s1 := σ2) (runE_liftA rfl) ?_
    refine runE_bindA (a := σ2.curSc) (s1 := σ2) (runE_liftA rfl) ?_
    refine runE_bindA (a := σ2.consumedTime) (s1 := σ2) (runE_liftA rfl) ?_
    refine runE_bindA (a := act) (s1 := σ2) (runE_liftA ?_) ?_
    · unfold getScActive NonDet.getsThe
      rw [hact]; rfl
    refine runE_bindA (a := readScRefillSufficient (Z := Unit) σ2.curSc σ2.consumedTime σ2) (s1 := σ2)
      (runE_liftA rfl) ?_
    exact hz
  constructor
  · intro hb
    refine chain _ ?_
    unfold NonDetE.whenE
    rw [if_pos hb]
    exact runE_throwA ()
  · intro hb
    refine chain _ ?_
    unfold NonDetE.whenE
    rw [if_neg hb]
    exact runE_pureA ()

/-- Spec membership (opaque to `simp` / `dsimp`). -/
def ppMemA (σ : State Unit) (e : Except Unit Unit) (σ' : State Unit) : Prop :=
  (e, σ') ∈ ((preemptionPoint (Z := Unit)).run σ).1

section main
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **The preemption point refines `preemptionPoint`, generically over the loop invariant `R`** (J8, Architect 08:17Z
option (b)). The spec's work-unit operations are no-ops on `Z = Unit` and the choice is nondeterministic, so no
work-unit relation is needed: the closure hypotheses are

* `hW` [J]: `R` and the caps of `OS` survive FL4's `WORK_UNITS` write (both writes);
* `hTs` [J/P]: the timestamp step takes the spec `updateTimeStamp` and keeps `R` and the caps of `OS`;
* `hIrq` [P]: `irq_pending` is the spec's interrupt poll (`getActiveIRQ true`) and keeps `R`;
* `hAct`, `hSuf` [J]: `sc_active` / `sufficient` of the current SC agree with the spec's `readScActive` /
  `readScRefillSufficient` at the post-poll state;
* `hnd` [P]: one domain, so `is_cur_domain_expired` is false on both sides.

The post is `PPHypUtA`'s own (`Rp := R`). -/
theorem preemption_point_mainA (OS : Set U64) (R : S → A → State Unit → Prop)
    (hnd : numDomains = 1)
    (hW : ∀ s a σ v s1, R s a σ → obj.ks_set st s layout.ks.WORK_UNITS v = ok s1 →
      R s1 a σ ∧ ∀ y ∈ OS, capA st s1 y = capA st s y)
    (hTs : ∀ s a σ, R s a σ → sched.update_timestamp st ar s a ⦃ r => ∃ σ1,
      ((), σ1) ∈ (updateTimeStamp (Z := Unit) σ).1 ∧ R r.1 r.2 σ1 ∧ ∀ y ∈ OS, capA st r.1 y = capA st s y ⦄)
    (hIrq : ∀ s a σ, R s a σ → ar.irq_pending a ⦃ r => ∃ o σ2,
      (o, σ2) ∈ (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧ R s r.2 σ2 ⦄)
    (hAct : ∀ s a σ, R s a σ → sporadic.sc_active st s (L.cscW s) ⦃ b =>
      readScActive (Z := Unit) σ.curSc σ = some b ⦄)
    (hSuf : ∀ s a σ, R s a σ → sporadic.sufficient st ar s a (L.cscW s)
      (L.mem s (L.nodeA s layout.node.CONSUMED)) ⦃ ok1 =>
      (ok1 = true ↔ readScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = some true) ⦄) :
    ∀ (s : S) (a : A) (σ : State Unit), R s a σ →
      sched.preemption_point st ar s a ⦃ r =>
        (∀ y ∈ OS, capA st r.2.1 y = capA st s y) ∧ ∃ σ',
          (r.1 = .Ok () ∧ ppMemA σ (.ok ()) σ' ∧ R r.2.1 r.2.2 σ') ∨
          (r.1 = .Err .Preempted ∧ ppMemA σ (.error ()) σ' ∧ R r.2.1 r.2.2 σ') ⦄ := by
  intro s a σ hR
  unfold sched.preemption_point
  obtain ⟨i, hi⟩ : ∃ i, obj.ks_get st s layout.ks.WORK_UNITS = ok i := ⟨_, eq_of_spec_fd (obj.ks_get.spec s _)⟩
  rw [hi, bind_ok]
  simp only [lift, bind_ok]
  generalize core.num.U64.wrapping_add i 1#u64 = w
  obtain ⟨s1, h1⟩ : ∃ s1, obj.ks_set st s layout.ks.WORK_UNITS w = ok s1 :=
    ⟨_, eq_of_spec_fd (obj.ks_set.spec s _ _)⟩
  rw [h1, bind_ok]
  obtain ⟨hR1, hc1⟩ := hW s a σ w s1 hR h1
  split
  · obtain ⟨s2, h2⟩ : ∃ s2, obj.ks_set st s1 layout.ks.WORK_UNITS 0#u64 = ok s2 :=
      ⟨_, eq_of_spec_fd (obj.ks_set.spec s1 _ _)⟩
    rw [h2, bind_ok]
    obtain ⟨hR2, hc2⟩ := hW s1 a σ 0#u64 s2 hR1 h2
    refine WP.spec_bind (hTs s2 a σ hR2) ?_
    rintro ⟨s3, a1⟩ ⟨σ1, hσ1, hR3, hc3⟩
    refine WP.spec_bind (hIrq s3 a1 σ1 hR3) ?_
    rintro ⟨irq, a2⟩ ⟨o, σ2, hσ2, hirq, hR4⟩
    dsimp only at hR4 hirq
    rw [eq_of_spec_fd (sched.cur_sc.spec s3)]
    simp only [bind_ok]
    rw [eq_of_spec_fd (sched.consumed.specA s3)]
    simp only [bind_ok]
    refine WP.spec_bind (hAct s3 a2 σ2 hR4) ?_
    intro b hb
    have capsAll : ∀ y ∈ OS, capA st s3 y = capA st s y := fun y hy => by
      rw [hc3 y hy, hc2 y hy, hc1 y hy]
    have hdom : isCurDomainExpired σ2 = false := by
      unfold isCurDomainExpired; simp [hnd]
    have L1 := pp_spec_longA hσ1 hσ2 hb
    rw [hdom] at L1
    by_cases hb' : b = true
    · rw [if_pos hb']
      refine WP.spec_bind (hSuf s3 a2 σ2 hR4) ?_
      intro ok1 hok1
      by_cases hirq' : irq = true
      · rw [if_pos hirq', WP.spec_ok]
        refine ⟨capsAll, σ2, Or.inr ⟨rfl, L1.1 (Or.inl (fun h => ?_)), hR4⟩⟩
        · exact absurd (hirq.1 hirq') (by simpa using h)
      · rw [if_neg hirq']
        rw [is_cur_domain_expired_eqA]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        by_cases hk : ok1 = true
        · rw [if_pos hk, WP.spec_ok]
          have hs := hok1.1 hk
          refine ⟨capsAll, σ2, Or.inl ⟨rfl, L1.2 ?_, hR4⟩⟩
          rintro (h | h | h)
          · exact hirq' (hirq.2 h)
          · simp [hdom] at h
          · exact h ⟨hb', hs⟩
        · rw [if_neg hk, WP.spec_ok]
          refine ⟨capsAll, σ2, Or.inr ⟨rfl, L1.1 (Or.inr (Or.inr fun h => hk (hok1.2 h.2))), hR4⟩⟩
    · have hbf : b = false := by simpa using hb'
      rw [if_neg hb', bind_ok]
      by_cases hirq' : irq = true
      · rw [if_pos hirq', WP.spec_ok]
        refine ⟨capsAll, σ2, Or.inr ⟨rfl, L1.1 (Or.inl (fun h => ?_)), hR4⟩⟩
        exact absurd (hirq.1 hirq') (by simpa using h)
      · rw [if_neg hirq']
        rw [is_cur_domain_expired_eqA]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        rw [WP.spec_ok]
        refine ⟨capsAll, σ2, Or.inr ⟨rfl, L1.1 (Or.inr (Or.inr fun h => hb' h.1)), hR4⟩⟩
  · rw [WP.spec_ok]
    exact ⟨hc1, σ, Or.inl ⟨rfl, pp_spec_shortA σ, hR1⟩⟩

theorem preemption_point_refinesA (OS : Set U64) (R : S → A → State Unit → Prop)
    (hnd : numDomains = 1)
    (hW : ∀ s a σ v s1, R s a σ → obj.ks_set st s layout.ks.WORK_UNITS v = ok s1 →
      R s1 a σ ∧ ∀ y ∈ OS, capA st s1 y = capA st s y)
    (hTs : ∀ s a σ, R s a σ → sched.update_timestamp st ar s a ⦃ r => ∃ σ1,
      ((), σ1) ∈ (updateTimeStamp (Z := Unit) σ).1 ∧ R r.1 r.2 σ1 ∧ ∀ y ∈ OS, capA st r.1 y = capA st s y ⦄)
    (hIrq : ∀ s a σ, R s a σ → ar.irq_pending a ⦃ r => ∃ o σ2,
      (o, σ2) ∈ (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧ R s r.2 σ2 ⦄)
    (hAct : ∀ s a σ, R s a σ → sporadic.sc_active st s (L.cscW s) ⦃ b =>
      readScActive (Z := Unit) σ.curSc σ = some b ⦄)
    (hSuf : ∀ s a σ, R s a σ → sporadic.sufficient st ar s a (L.cscW s)
      (L.mem s (L.nodeA s layout.node.CONSUMED)) ⦃ ok1 =>
      (ok1 = true ↔ readScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = some true) ⦄) :
    PPHypUtA st ar OS R R :=
  fun s a σ hR => preemption_point_mainA OS R hnd hW hTs hIrq hAct hSuf s a σ hR

end main

end
end Fl4ProofsA64.P3.Sched
