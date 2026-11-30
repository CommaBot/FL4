/-
P3 (aarch64, A64-P3-MCS gen 2): **`charge_budget`'s head, and `check_budget` / `check_budget_restart` on the
sufficient branch**, on `ScStateRelA` (x86 `P3/ScCharge6`'s `chargeHead` / `charge_head_refines`, `P3/ScCharge7`'s
`check_budget_refines` / `check_budget_restart_refines` on their sufficient branch; ported), and their `JAtZA` forms.

FL4's AArch64 `sched::{charge_budget, check_budget, check_budget_restart, is_cur_domain_expired}` are the x86 text
(extraction diffed: SAME); `Fl4SpecA64.chargeBudget` differs from the x86 port only in its idle test (the constant
`idle_sc_ptr` for x86's `idle_sc` field), so:
* **`chargeHeadA`** / `chargeTailA` / `chargeBudget_eqA` (x86 `chargeHead` / `chargeTail` / `chargeBudget_eq`):
  `charge_budget` is its head (the SC charge, up to the consumed-time reset) then its tail.
* **`charge_head_refinesA`** (x86 `charge_head_refines`, the SC part): FL4's head (after the idle test, `b`) is
  `chargeHeadA`: a round-robin SC is `refill_reset_rr` (`rr_reset_refinesA`), any other `refill_budget_check`
  (`budget_check_refinesA`), then the consumed update (`consumed_refinesA`); single spec outcome, `ScStateRelA` /
  `ScPlacedA` after, writes inside the SC's object. **`idle_testA`**: FL4's test `CUR_SC ≠ IDLE_SC` is the spec's
  `cur_sc ≠ idle_sc_ptr` (`hidle` / `hoff`: `SchedRelA.idleScOf` / `.scOff` at `JAtZA`).
* **`check_budget_sufficientA`** / **`check_budget_restart_sufficientA`** (x86 `check_budget_refines` /
  `check_budget_restart_refines`, sufficient branch): when the spec's head refill is sufficient for the consumed
  time (`hsuf`, the case selector), FL4's `check_budget` returns `true` with the state unchanged, as the spec.
* **`…J`** forms at `JAtZA`: the current SC, the consumed time and the idle SC come from `SchedRelA` / `SchedRestA`.

No named premise. Hypotheses as x86's: the case selectors (`b`, `hsuf`), `hact` (a non-idle current SC is active,
l4v `cur_sc_active`), `hpos` / `hsum` / `hmin` (l4v `valid_refills` of the current SC, for `refill_budget_check`),
`hkt` (the current thread is a TCB), and the platform facts `hmrt` / `hmb` / `hnd` (x86's `numDomains = 1`: FL4 is
built with one domain), all three for the `[P]` platform record at the join.
-/
import Fl4ProofsA64.P3.ScBudgetA
import Fl4ProofsA64.P3.ScJoinA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-! ## The spec side -/

section
variable {σ α β γ : Type}

theorem nd_bind_assocSc (m : Fl4Spec.NonDet σ α) (f : α → Fl4Spec.NonDet σ β) (g : β → Fl4Spec.NonDet σ γ)
    (s : σ) : ((m >>= f) >>= g) s = (m >>= fun a => f a >>= g) s := by
  simp only [nd_bind_applySc]
  refine Prod.ext (Set.ext fun r => ?_) (propext ?_)
  · simp only [Set.mem_setOf_eq]; constructor
    · rintro ⟨x, ⟨y, hy, hx⟩, hr⟩; exact ⟨y, hy, x, hx, hr⟩
    · rintro ⟨y, hy, x, hx, hr⟩; exact ⟨x, ⟨y, hy, hx⟩, hr⟩
  · simp only [Set.mem_setOf_eq]; constructor
    · rintro ((h | ⟨y, hy, h⟩) | ⟨x, ⟨y, hy, hx⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, hy, Or.inl h⟩
      · exact Or.inr ⟨y, hy, Or.inr ⟨x, hx, h⟩⟩
    · rintro (h | ⟨y, hy, h | ⟨x, hx, h⟩⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨y, hy, h⟩)
      · exact Or.inr ⟨x, ⟨y, hy, hx⟩, h⟩

end

section Spec
open Fl4SpecA64

/-- `charge_budget` up to the consumed-time reset (x86 `chargeHead`; the idle test reads `idle_sc_ptr`). -/
def chargeHeadA (consumed : Ticks) : SMonad Unit Unit := do
  let cscPtr ← Fl4Spec.NonDet.gets fun s : State Unit => s.curSc
  Fl4Spec.NonDet.when (cscPtr ≠ idleScPtr) <| do
    let robin ← isRoundRobin cscPtr
    if robin
    then refillResetRr cscPtr
    else refillBudgetCheck consumed
    updateSchedContext cscPtr (fun sc => { sc with scConsumed := sc.scConsumed + consumed })

/-- The rest of `charge_budget` (x86 `chargeTail`). -/
def chargeTailA (canTimeout : Bool) : SMonad Unit Unit := do
  Fl4Spec.NonDet.modify fun s : State Unit => { s with consumedTime := 0 }
  let ct ← Fl4Spec.NonDet.gets fun s : State Unit => s.curThread
  let sched ← Fl4Spec.NonDet.gets (schedulable ct)
  Fl4Spec.NonDet.when sched <| do
    endTimeslice canTimeout
    rescheduleRequired
    Fl4Spec.NonDet.modify fun s : State Unit => { s with reprogramTimer := true }

/-- `charge_budget` is its head then its tail (x86 `chargeBudget_eq`). -/
theorem chargeBudget_eqA (consumed : Ticks) (can : Bool) (σ : State Unit) :
    chargeBudget (Z := Unit) consumed can σ = (chargeHeadA consumed >>= fun _ => chargeTailA can) σ := by
  unfold chargeHeadA chargeBudget
  simp only [nd_bind_assocSc, nd_gets_bindSc]
  all_goals rfl

theorem threadGet_eqSc {γ : Type} {σ : State Unit} {t : ObjRef} {x : Tcb} (f : Tcb → γ)
    (hk : σ.kheap t = some (.tcb x)) : threadGet (Z := Unit) f t σ = ({(f x, σ)}, False) := by
  unfold threadGet
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) by
    simp [Fl4Spec.NonDet.getsThe, getTcb, readObject, hk, Fl4Spec.NonDet.assertOpt]; rfl)]
  rfl

end Spec

/-! ## FL4's reads -/

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

theorem sched.idle_sc.specA (s : S) :
    sched.idle_sc st s ⦃ v => v = L.mem s (L.nodeA s layout.node.IDLE_SC) ⦄ := by
  unfold sched.idle_sc
  refine WP.spec_bind (LawfulStore.cur_cpu_spec s) ?_
  rintro c rfl
  first
  | exact obj.node_get.spec s _ _
  | exact WP.spec_bind (obj.node_get.spec s _ _) fun v hv => (WP.spec_ok _).2 hv

theorem sched.consumed.specA (s : S) :
    sched.consumed st s ⦃ v => v = L.mem s (L.nodeA s layout.node.CONSUMED) ⦄ := by
  unfold sched.consumed
  refine WP.spec_bind (LawfulStore.cur_cpu_spec s) ?_
  rintro c rfl
  first
  | exact obj.node_get.spec s _ _
  | exact WP.spec_bind (obj.node_get.spec s _ _) fun v hv => (WP.spec_ok _).2 hv

theorem sc_ne_eqA (a b : obj.Sc) :
    core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc a b = ok (decide (a ≠ b)) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp [obj.Sc.Insts.CoreCmpPartialEqSc.eq]
  exact ⟨fun e => e ▸ rfl, UScalar.eq_of_val_eq⟩

/-- FL4 is built with one domain (x86 `is_cur_domain_expired_eq`). -/
theorem is_cur_domain_expired_eqA (s : S) : sched.is_cur_domain_expired st s = ok false := by
  unfold sched.is_cur_domain_expired
  rw [show layout.NUM_DOMAINS = 1#u64 by unfold layout.NUM_DOMAINS fl4_abi.config.NUM_DOMAINS; rfl]
  rfl

/-- **FL4's idle test is the spec's**: `CUR_SC ≠ IDLE_SC` iff the renamed current SC is not `idle_sc_ptr`. -/
theorem idle_testA {m : Fl4SpecA64.McState} {s : S} {sc : U64}
    (hidle : m.idleScOf m.curCore = specPtr (L.mem s (L.nodeA s layout.node.IDLE_SC)))
    (hoff : specPtr sc ≠ m.idleScOf m.curCore → specPtr sc ≠ Fl4SpecA64.idleScPtr) :
    decide (sc ≠ L.mem s (L.nodeA s layout.node.IDLE_SC)) = decide (scNameA m sc ≠ Fl4SpecA64.idleScPtr) := by
  apply decide_eq_decide.2
  unfold scNameA
  by_cases e : specPtr sc = m.idleScOf m.curCore
  · rw [if_pos e]
    have : sc = L.mem s (L.nodeA s layout.node.IDLE_SC) := specPtr_inj (by rw [e, hidle])
    exact ⟨fun h => absurd this h, fun h => absurd rfl h⟩
  · rw [if_neg e]
    exact ⟨fun _ => hoff e, fun _ h => e (by rw [h, hidle])⟩

/-! ## `charge_budget`'s head -/

/-- **`charge_budget`'s head refines `chargeHeadA`** (x86 `charge_head_refines`, on `ScStateRelA`). -/
theorem charge_head_refinesA {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s : S} (a : A)
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) (P : ScPlacedA th ksb C m σ) {sc : U64}
    (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc) (hc : sc ∈ C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hact : scNameA m sc ≠ Fl4SpecA64.idleScPtr → Fl4SpecA64.scActive x = true)
    (hmrt : sporadic.max_release_time ar a ⦃ mrt => mrt.bv = Fl4SpecA64.MAX_RELEASE_TIME ⦄)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hpos : PosA (L.refills s sc)) (hsum : lsumA (L.refills s sc) < 2 ^ 64)
    (hmin : Fl4SpecA64.MIN_BUDGET.toNat ≤ lsumA (L.refills s sc)) (used : U64) (b : Bool)
    (hb : b = decide (scNameA m sc ≠ Fl4SpecA64.idleScPtr)) :
    (if b then do
      let b1 ← sporadic.is_round_robin st s sc
      let s3 ← if b1 then do
          let hi ← obj.Sc.refill_head st sc s
          let ti ← obj.Sc.refill_tail st sc s
          let h ← sporadic.get st s sc hi
          let t ← sporadic.get st s sc ti
          let i ← lift (core.num.U64.wrapping_add h.amount t.amount)
          let s4 ← sporadic.put st s sc hi { h with amount := i }
          sporadic.put st s4 sc ti { t with amount := 0#u64 }
        else sporadic.budget_check st ar s a used
      let i ← obj.Sc.consumed st sc s3
      let total ← lift (core.num.U64.wrapping_add i used)
      obj.Sc.set_consumed st sc s3 total
    else ok s) ⦃ s2 => ∃ σ2, chargeHeadA used.bv σ = ({((), σ2)}, False) ∧
      ScStateRelA st C m s2 σ2 ∧ ScPlacedA th ksb C m σ2 ∧ WritesIn st s s2 (ScObjA sc n) ⦄ := by
  have hspec : chargeHeadA used.bv σ = Fl4Spec.NonDet.when (scNameA m sc ≠ Fl4SpecA64.idleScPtr) (do
      let robin ← Fl4SpecA64.isRoundRobin (Z := Unit) (scNameA m sc)
      if robin
      then Fl4SpecA64.refillResetRr (scNameA m sc)
      else Fl4SpecA64.refillBudgetCheck used.bv
      Fl4SpecA64.updateSchedContext (scNameA m sc)
        (fun y => { y with scConsumed := y.scConsumed + used.bv })) σ := by
    unfold chargeHeadA; rw [nd_gets_bindSc, hcur]
  by_cases hid : scNameA m sc ≠ Fl4SpecA64.idleScPtr
  · have hb' : b = true := by rw [hb]; simpa using hid
    simp only [hb', ↓reduceIte]
    obtain ⟨x', n', hk', hxw⟩ := h.sc sc hc
    rw [hk] at hk'; cases hk'
    have hx := hxw.strong (hact hid)
    refine WP.spec_bind (is_round_robin_refinesA h hc hk) ?_
    intro rr hrrS
    -- the consumed update, from the state after the refill update
    have fin : ∀ (s3 : S) (σ3 : Fl4SpecA64.State Unit) (y : Fl4SpecA64.SchedContext),
        (if rr = true then Fl4SpecA64.refillResetRr (Z := Unit) (scNameA m sc)
          else Fl4SpecA64.refillBudgetCheck used.bv) σ = ({((), σ3)}, False) →
        ScStateRelA st C m s3 σ3 → ScPlacedA th ksb C m σ3 →
        σ3.kheap (scNameA m sc) = some (.schedContext y n) → WritesIn st s s3 (ScObjA sc n) →
        (do
          let i ← obj.Sc.consumed st sc s3
          let total ← lift (core.num.U64.wrapping_add i used)
          obj.Sc.set_consumed st sc s3 total) ⦃ s2 => ∃ σ2, chargeHeadA used.bv σ = ({((), σ2)}, False) ∧
          ScStateRelA st C m s2 σ2 ∧ ScPlacedA th ksb C m σ2 ∧ WritesIn st s s2 (ScObjA sc n) ⦄ := by
      intro s3 σ3 y h3 hS3 hP3 hk3 hw3
      refine WP.spec_mono (consumed_refinesA hS3 hP3 hc hk3 used) ?_
      rintro s2 ⟨σ2, e2, hS2, hP2, hw2⟩
      refine ⟨σ2, ?_, hS2, hP2, (hw3.trans hw2).mono fun b hb => hb.elim id id⟩
      rw [hspec, Fl4Spec.NonDet.when, if_pos hid, nd_bind_oneSc hrrS]
      rcases Bool.eq_false_or_eq_true rr with hr | hr <;> subst hr <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> rw [nd_bind_oneSc h3] <;> exact e2
    rcases Bool.eq_false_or_eq_true rr with hr | hr <;> subst hr
    · simp only [↓reduceIte]
      refine WP.spec_bind (rr_reset_refinesA h P hc hk (hact hid)) ?_
      rintro s3 ⟨σ3, e3, hS3, hP3, hw3⟩
      have e3' := e3
      rw [refillResetRr_eqA hk hx.refills (refills_neL hx.wf)] at e3'
      simp only [Prod.mk.injEq, Set.singleton_eq_singleton_iff, and_true, true_and] at e3'
      subst e3'
      exact fin s3 _ _ (by rw [if_pos rfl]; exact e3) hS3 hP3 (updKSc_same _ _ _) hw3
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hper : x.scPeriod ≠ 0 := by
        intro e0; rw [isRoundRobin_eqA hk, e0] at hrrS; simp at hrrS
      have hrr : L.rperiod s sc ≠ 0#u64 := by
        intro e; apply hper; rw [hx.period, e]; rfl
      refine WP.spec_bind (budget_check_refinesA a h P hcs hcur hc hk (hact hid) hmrt hmb hrr hpos hsum hmin
        used) ?_
      rintro s3 ⟨σ3, e3, hS3, hP3, hw3, hpost⟩
      obtain ⟨y', rfl, -, -⟩ := hpost x n hk
      exact fin s3 _ y' (by rw [if_neg (by simp)]; exact e3) hS3 hP3 (updKSc_same _ _ _) hw3
  · have hb' : b = false := by rw [hb]; simpa using hid
    simp only [hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨σ, ?_, h, P, WritesIn.refl _ _⟩
    rw [hspec]; unfold Fl4Spec.NonDet.when; rw [if_neg hid]; rfl

/-! ## `check_budget` on the sufficient branch -/

/-- **`check_budget` with a sufficient head refill** (x86 `check_budget_refines`, sufficient branch): FL4 returns
`true` and keeps its state, as `check_budget` does. -/
theorem check_budget_sufficientA {C : Set U64} {m : Fl4SpecA64.McState} {s : S} (a : A)
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) {sc : U64} (hc : sc ∈ C) (hcs : L.cscW s = sc)
    (hcur : σ.curSc = scNameA m sc)
    (hcons : σ.consumedTime = (L.mem s (L.nodeA s layout.node.CONSUMED)).bv)
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : Fl4SpecA64.scActive x = true)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) (hnd : Fl4SpecA64.numDomains = 1)
    (hsuf : Fl4SpecA64.getScRefillSufficient (Z := Unit) (scNameA m sc) σ.consumedTime σ = ({(true, σ)}, False)) :
    sched.check_budget st ar s a ⦃ r => r = (true, s, a) ∧
      Fl4SpecA64.checkBudget (Z := Unit) σ = ({(true, σ)}, False) ⦄ := by
  unfold sched.check_budget
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  rintro c hc'
  obtain rfl : c = sc := by rw [hc']; exact hcs
  refine WP.spec_bind (sched.consumed.specA s) ?_
  rintro u hu
  refine WP.spec_bind (sufficient_refinesA a h hc hk ha u hmb) ?_
  intro b hb
  have hub : u.bv = σ.consumedTime := by rw [hu, hcons]
  rw [hub, hsuf] at hb
  simp only [Prod.mk.injEq, Set.singleton_eq_singleton_iff, and_true] at hb
  subst hb
  simp only [↓reduceIte, is_cur_domain_expired_eqA, bind_ok, WP.spec_ok]
  refine ⟨by simp, ?_⟩
  unfold Fl4SpecA64.checkBudget
  rw [nd_gets_bindSc, nd_gets_bindSc, hcur, nd_bind_oneSc hsuf, if_pos rfl, nd_gets_bindSc]
  simp only [Fl4SpecA64.isCurDomainExpired, hnd]
  rfl

/-- **`check_budget_restart` with a sufficient head refill** (x86 `check_budget_restart_refines`, sufficient
branch): `true`, nothing restarted. -/
theorem check_budget_restart_sufficientA {C : Set U64} {m : Fl4SpecA64.McState} {s : S} (a : A)
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) {sc : U64} (hc : sc ∈ C) (hcs : L.cscW s = sc)
    (hcur : σ.curSc = scNameA m sc)
    (hcons : σ.consumedTime = (L.mem s (L.nodeA s layout.node.CONSUMED)).bv)
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : Fl4SpecA64.scActive x = true)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) (hnd : Fl4SpecA64.numDomains = 1)
    (hsuf : Fl4SpecA64.getScRefillSufficient (Z := Unit) (scNameA m sc) σ.consumedTime σ = ({(true, σ)}, False))
    {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap σ.curThread = some (.tcb xt)) :
    sched.check_budget_restart st ar s a ⦃ r => r = (true, s, a) ∧
      Fl4SpecA64.checkBudgetRestart (Z := Unit) σ = ({(true, σ)}, False) ⦄ := by
  unfold sched.check_budget_restart
  refine WP.spec_bind (check_budget_sufficientA a h hc hcs hcur hcons hk ha hmb hnd hsuf) ?_
  rintro ⟨r, s1, a1⟩ ⟨e, hcb⟩
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  step with sched.cur_thread.spec as ⟨ct, _hct⟩
  simp only [↓reduceIte, WP.spec_ok]
  refine ⟨trivial, ?_⟩
  unfold Fl4SpecA64.checkBudgetRestart
  rw [nd_bind_oneSc hcb, nd_gets_bindSc, nd_bind_oneSc (show Fl4SpecA64.getThreadState (Z := Unit) σ.curThread σ =
    ({(xt.tcbState, σ)}, False) from threadGet_eqSc _ hkt)]
  simp only [Fl4Spec.NonDet.when, not_true_eq_false, false_and, ↓reduceIte]
  exact (nd_pure_bindSc () (fun _ => pure true) σ).trans rfl

end

/-! ## At `JAtZA` -/

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The current core is one of `Z.Cs`, and its node words are the view's (`SchedRelA.core` / `.cpuCs`). -/
theorem idleScW_J {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (J : JAtZA (L := L) AR Z s a σ m) :
    m.idleScOf m.curCore = specPtr (L.mem s (L.nodeA s layout.node.IDLE_SC)) := by
  rw [J.sch.core]; exact J.sch.idleScOf _ J.sch.cpuCs

/-- **`charge_budget`'s head at `JAtZA`**: FL4's head from the current SC read is `chargeHeadA`. -/
theorem charge_head_refinesJ {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} (a : A) {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (J : JAtZA (L := L) AR Z s a σ m) (h : ScStateRelA st Z.C m s σ)
    (P : ScPlacedA Z.th (L.ksb s) Z.C m σ) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m (L.cscW s)) = some (.schedContext x n))
    (hact : scNameA m (L.cscW s) ≠ Fl4SpecA64.idleScPtr → Fl4SpecA64.scActive x = true)
    (hmrt : sporadic.max_release_time ar a ⦃ mrt => mrt.bv = Fl4SpecA64.MAX_RELEASE_TIME ⦄)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hpos : PosA (L.refills s (L.cscW s))) (hsum : lsumA (L.refills s (L.cscW s)) < 2 ^ 64)
    (hmin : Fl4SpecA64.MIN_BUDGET.toNat ≤ lsumA (L.refills s (L.cscW s))) (used : U64) :
    (do
      let sc ← sched.cur_sc st s
      let s1 ← sched.idle_sc st s
      let b ← core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc sc s1
      if b then do
        let b1 ← sporadic.is_round_robin st s sc
        let s3 ← if b1 then do
            let hi ← obj.Sc.refill_head st sc s
            let ti ← obj.Sc.refill_tail st sc s
            let h ← sporadic.get st s sc hi
            let t ← sporadic.get st s sc ti
            let i ← lift (core.num.U64.wrapping_add h.amount t.amount)
            let s4 ← sporadic.put st s sc hi { h with amount := i }
            sporadic.put st s4 sc ti { t with amount := 0#u64 }
          else sporadic.budget_check st ar s a used
        let i ← obj.Sc.consumed st sc s3
        let total ← lift (core.num.U64.wrapping_add i used)
        obj.Sc.set_consumed st sc s3 total
      else ok s) ⦃ s2 => ∃ σ2, chargeHeadA used.bv σ = ({((), σ2)}, False) ∧
        ScStateRelA st Z.C m s2 σ2 ∧ ScPlacedA Z.th (L.ksb s) Z.C m σ2 ∧
        WritesIn st s s2 (ScObjA (L.cscW s) n) ⦄ := by
  have hc : L.cscW s ∈ Z.C := J.cscC _ J.sch.cpuCs
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  rintro c hc'
  obtain rfl : c = L.cscW s := hc'
  refine WP.spec_bind (sched.idle_sc.specA s) ?_
  rintro i hi
  rw [sc_ne_eqA, bind_ok, hi, idle_testA (idleScW_J J) (J.sch.scOff _ hc)]
  exact charge_head_refinesA a h P rfl J.sch.curScW hc hk hact hmrt hmb hpos hsum hmin used _ rfl

/-- **`check_budget` with a sufficient head refill, at `JAtZA`.** -/
theorem check_budget_sufficientJ {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} (a : A)
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (J : JAtZA (L := L) AR Z s a σ m)
    (h : ScStateRelA st Z.C m s σ) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m (L.cscW s)) = some (.schedContext x n)) (ha : Fl4SpecA64.scActive x = true)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) (hnd : Fl4SpecA64.numDomains = 1)
    (hsuf : Fl4SpecA64.getScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(true, σ)}, False)) :
    sched.check_budget st ar s a ⦃ r => r = (true, s, a) ∧
      Fl4SpecA64.checkBudget (Z := Unit) σ = ({(true, σ)}, False) ⦄ :=
  check_budget_sufficientA (sc := L.cscW s) a h (J.cscC _ J.sch.cpuCs) rfl J.sch.curScW J.rest.consumed hk ha
    hmb hnd (by rw [show scNameA m (L.cscW s) = σ.curSc from J.sch.curScW.symm]; exact hsuf)

end

end

end Fl4ProofsA64.P3.Sched
