/-
P4 (DESIGN.md §9), confidentiality **C10-B2, `ConfWitScEdgeC`: `commitTime` with consumed time, both refill loops iterating**.

On `yS false` (`ConfWitInvSc`; the runs differ only in the hidden notification `3`) the current context `7` gets period `100`, three
refill slots and the refills `[⟨0, MIN_BUDGET⟩, ⟨5, 1⟩]`, with `consumedTime = MIN_BUDGET`. `commitTime` runs `refillBudgetCheck`:
`handleOverrun` iterates once (the head is used up and rescheduled behind the tail, no merge), the left-over usage is `0`, and
`headInsufficientLoop` iterates once (the head `1` is below `MIN_BUDGET` and is merged). The context ends with `[⟨99, MIN_BUDGET + 1⟩]`.
The two-run facts are `commit_rr`'s. The timer constants are opaque; the needed bounds follow from the spec's `timeConsts` fields.

Not covered: a left-over usage (`usage' > 0`), a full refill list, the merge in `scheduleUsed`, round robin. No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitInvSc
import Fl4ProofsA64.P4.ConfSchedSc
import Fl4ProofsA64.P4.ConfWitSched2

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section

/-! ### The timer constants -/

theorem scec_budget : (1 : Time) < MIN_BUDGET ∧ ¬ (MIN_BUDGET + 1 : Time) < MIN_BUDGET := by
  have h : (0 : Ticks) < 2 * usToTicks kernelWCETUs := MIN_BUDGET_pos'
  unfold MIN_BUDGET kernelWCETTicks
  generalize usToTicks kernelWCETUs = k at h ⊢
  have hk := k.isLt
  have e : (0 : Ticks).toNat = 0 ∧ (1 : Ticks).toNat = 1 ∧ (2 : Ticks).toNat = 2 := ⟨rfl, rfl, rfl⟩
  simp only [BitVec.lt_def, BitVec.toNat_mul, BitVec.toNat_add, e.1, e.2.1, e.2.2] at h ⊢
  omega

theorem scec_release : (0 : Time) < MAX_RELEASE_TIME := by
  have b : 5 * unat MAX_PERIOD_US * unat ticksPerTimerUnit < unat (maxTime : Time) := getCurrentTime_buffer_bound
  have le : MAX_PERIOD.toNat ≤ unat MAX_PERIOD_US * unat ticksPerTimerUnit := by
    show (MAX_PERIOD_US * ticksPerTimerUnit / timerUnit).toNat ≤ MAX_PERIOD_US.toNat * ticksPerTimerUnit.toNat
    rw [BitVec.toNat_udiv, BitVec.toNat_mul]
    exact Nat.le_trans (Nat.div_le_self _ _) (Nat.mod_le _ _)
  have m : (maxTime : Time).toNat = 18446744073709551615 := by decide
  rw [show unat (maxTime : Time) = 18446744073709551615 from m, Nat.mul_assoc] at b
  generalize unat MAX_PERIOD_US * unat ticksPerTimerUnit = q at b le
  unfold MAX_RELEASE_TIME
  generalize MAX_PERIOD = P at le ⊢
  have h : 5 * P.toNat < 18446744073709551615 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 5 le) b
  have e5 : (5 * P : Time).toNat = 5 * P.toNat := by
    rw [BitVec.toNat_mul, show (5 : Time).toNat = 5 from rfl]
    exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))
  have lt : (5 * P : Time).toNat < (maxTime : Time).toNat := by rw [e5, m]; exact h
  rw [BitVec.lt_def, BitVec.toNat_sub_of_le (BitVec.le_def.2 (Nat.le_of_lt lt))]
  exact Nat.sub_pos_of_lt lt

/-! ### The context and its reads -/

/-- Context `7` with the refills `rs` and the consumed total `k`. -/
def scec_C (rs : List Refill) (k : Time) : SchedContext :=
  { scT with scPeriod := 100, scRefillMax := 3, scRefills := rs, scConsumed := k }

def scec_at (σ : State DetExt) (rs : List Refill) (k : Time) : State DetExt := updK σ 7 (.schedContext (scec_C rs k) 0)

theorem scec_k (σ : State DetExt) (rs : List Refill) (k : Time) : (scec_at σ rs k).kheap 7 = some (.schedContext (scec_C rs k) 0) := by
  simp [scec_at, updK_kheap]

theorem scec_at_at (σ : State DetExt) (rs rs' : List Refill) (k k' : Time) : scec_at (scec_at σ rs k) rs' k' = scec_at σ rs' k' := by
  simp [scec_at, updK, Function.update_idem]

theorem scec_one {α : Type} {m : SMonad DetExt α} {σ σ' : State DetExt} {a : α} (h : m σ = ({(a, σ')}, False)) : (a, σ') ∈ (m σ).1 := by
  rw [h]; exact Set.mem_singleton _

variable {σ : State DetExt} {c : SchedContext} {r : Refill} {rs : List Refill}

theorem scec_rd (hk : σ.kheap 7 = some (.schedContext c 0)) : readSchedContext (Z := DetExt) 7 σ = some c := by
  have gen : ∀ p, σ.kheap p = some (.schedContext c 0) → readSchedContext (Z := DetExt) p σ = some c := fun p h => by
    unfold readSchedContext readObject; simp [Bind.bind, ReaderT.bind, Option.bind, h, Lookup.oreturn]
  exact gen 7 hk

theorem scec_head (hk : σ.kheap 7 = some (.schedContext c 0)) (hr : c.scRefills = r :: rs) :
    readRefillHead (Z := DetExt) 7 σ = some r := by
  show Option.bind (readSchedContext 7 σ) (fun sc => Option.bind (Lookup.oassert (sc.scRefills ≠ []) σ)
    (fun _ => Lookup.oreturn (refillHd sc) σ)) = _
  rw [scec_rd hk]
  simp [Lookup.oassert, Lookup.oreturn, refillHd, hr]; rfl

theorem scec_tail (hk : σ.kheap 7 = some (.schedContext c 0)) (hr : c.scRefills = [r]) :
    readRefillTail (Z := DetExt) 7 σ = some r := by
  show Option.bind (readSchedContext 7 σ) (fun sc => Option.bind (Lookup.oassert (sc.scRefills ≠ []) σ)
    (fun _ => Lookup.oreturn (refillTl sc) σ)) = _
  rw [scec_rd hk]
  simp [Lookup.oassert, Lookup.oreturn, refillTl, hr]; rfl

theorem scec_getHead (hk : σ.kheap 7 = some (.schedContext c 0)) (hr : c.scRefills = r :: rs) :
    (r, σ) ∈ ((getRefillHead 7 : SMonad DetExt Refill) σ).1 := by
  unfold getRefillHead; exact gt_mem (scec_head hk hr)

theorem scec_robin {rs : List Refill} {k : Time} (hk : σ.kheap 7 = some (.schedContext (scec_C rs k) 0)) :
    (false, σ) ∈ ((isRoundRobin 7 : SMonad DetExt Bool) σ).1 := by
  refine scec_one ?_
  unfold isRoundRobin
  rw [nd_bind_one (getSchedContext_eq' hk)]
  show ({(decide ((100 : Time) = 0), σ)}, False) = _
  rw [decide_eq_false (by decide)]

theorem scec_upd (hk : σ.kheap 7 = some (.schedContext c 0)) (f : SchedContext → SchedContext) :
    ((), updK σ 7 (.schedContext (f c) 0)) ∈ ((updateSchedContext 7 f : SMonad DetExt Unit) σ).1 :=
  scec_one (updateSchedContext_eq f hk)

theorem scec_pop {rs : List Refill} {k : Time} (hk : σ.kheap 7 = some (.schedContext (scec_C (r :: rs) k) 0)) :
    (r, scec_at σ rs k) ∈ ((refillPopHead 7 : SMonad DetExt Refill) σ).1 := by
  unfold refillPopHead
  exact bind_mem' ⟨(r, σ), scec_getHead hk rfl, bind_mem' ⟨((), scec_at σ rs k), scec_upd hk _, Set.mem_singleton _⟩⟩

/-! ### The two loop bodies -/

/-- `handleOverrun`'s body on `[⟨0, MIN_BUDGET⟩, ⟨5, 1⟩]`: the head is used up and added behind the tail. -/
theorem scec_charge (hk : σ.kheap 7 = some (.schedContext (scec_C [⟨0, MIN_BUDGET⟩, ⟨5, 1⟩] 0) 0)) :
    ((0 : Time), scec_at σ [⟨5, 1⟩, ⟨0 + 100, MIN_BUDGET⟩] 0) ∈ ((chargeEntireHeadRefill 7 MIN_BUDGET : SMonad DetExt Ticks) σ).1 := by
  have k1 := scec_k σ [⟨5, 1⟩] 0
  have sched : ((), scec_at σ [⟨5, 1⟩, ⟨0 + 100, MIN_BUDGET⟩] 0) ∈
      ((scheduleUsed 7 ⟨0 + 100, MIN_BUDGET⟩ : SMonad DetExt Unit) (scec_at σ [⟨5, 1⟩] 0)).1 := by
    unfold scheduleUsed
    refine bind_mem' ⟨([⟨5, 1⟩], scec_at σ [⟨5, 1⟩] 0), ?_, ?_⟩
    · unfold getRefills
      exact bind_mem' ⟨(_, _), scec_one (getSchedContext_eq' k1), Set.mem_singleton _⟩
    refine bind_mem' ⟨((), scec_at σ [⟨5, 1⟩] 0), ⟨by simp, rfl⟩, ?_⟩
    refine bind_mem' ⟨(⟨5, 1⟩, scec_at σ [⟨5, 1⟩] 0), by unfold getRefillTail; exact gt_mem (scec_tail k1 rfl), ?_⟩
    dsimp only
    rw [if_neg (show ¬ canMergeRefill ⟨5, 1⟩ ⟨0 + 100, MIN_BUDGET⟩ by unfold canMergeRefill; decide)]
    refine bind_mem' ⟨(false, scec_at σ [⟨5, 1⟩] 0), ?_, ?_⟩
    · unfold refillFull
      exact bind_mem' ⟨(_, _), scec_one (getSchedContext_eq' k1), Set.mem_singleton _⟩
    dsimp only
    rw [if_pos (by simp)]
    unfold refillAddTail
    have := scec_upd k1 (scRefillsUpdate fun l => l ++ [⟨0 + 100, MIN_BUDGET⟩])
    rwa [show scec_at σ [⟨5, 1⟩, ⟨0 + 100, MIN_BUDGET⟩] 0 = scec_at (scec_at σ [⟨5, 1⟩] 0) [⟨5, 1⟩, ⟨0 + 100, MIN_BUDGET⟩] 0
      from (scec_at_at _ _ _ _ _).symm]
  unfold chargeEntireHeadRefill
  refine bind_mem' ⟨(⟨0, MIN_BUDGET⟩, σ), scec_getHead hk rfl, ?_⟩
  refine bind_mem' ⟨(_, σ), scec_one (getSchedContext_eq' hk), ?_⟩
  refine bind_mem' ⟨(false, σ), ?_, ?_⟩
  · unfold refillSingle refillSize getRefills
    exact bind_mem' ⟨(2, σ), bind_mem' ⟨(_, σ), bind_mem' ⟨(_, σ), scec_one (getSchedContext_eq' hk), Set.mem_singleton _⟩,
      Set.mem_singleton _⟩, Set.mem_singleton _⟩
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine bind_mem' ⟨(⟨0, MIN_BUDGET⟩, scec_at σ [⟨5, 1⟩] 0), scec_pop hk, bind_mem' ⟨((), _), sched, ?_⟩⟩
  show ((0 : Time), _) ∈ ({(MIN_BUDGET - MIN_BUDGET, _)} : Set (Time × State DetExt))
  rw [BitVec.sub_self]
  exact Set.mem_singleton _

/-- `headInsufficientLoop`'s body: the small head is merged into the next refill. -/
theorem scec_merge (hk : σ.kheap 7 = some (.schedContext (scec_C [⟨5, 1⟩, ⟨0 + 100, MIN_BUDGET⟩] 0) 0)) :
    ((), scec_at σ [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] 0) ∈ ((mergeNonoverlappingHeadRefill 7 : SMonad DetExt Unit) σ).1 := by
  unfold mergeNonoverlappingHeadRefill
  refine bind_mem' ⟨(⟨5, 1⟩, scec_at σ [⟨0 + 100, MIN_BUDGET⟩] 0), scec_pop hk, ?_⟩
  refine bind_mem' ⟨((), scec_at σ [⟨0 + 100, MIN_BUDGET + 1⟩] 0), ?_, ?_⟩
  · unfold updateRefillHd
    rw [← scec_at_at σ [⟨0 + 100, MIN_BUDGET⟩] [⟨0 + 100, MIN_BUDGET + 1⟩] 0 0]
    exact scec_upd (scec_k _ _ _) _
  unfold updateRefillHd
  rw [← scec_at_at σ [⟨0 + 100, MIN_BUDGET + 1⟩] [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] 0 0]
  exact scec_upd (scec_k _ _ _) _

/-! ### The loop guards and the run -/

theorem scec_overrun (hk : σ.kheap 7 = some (.schedContext c 0)) (hr : c.scRefills = r :: rs) (u : Time) :
    the (headRefillOverrun (Z := DetExt) 7 u σ) = decide (r.rAmount ≤ u ∧ r.rTime < MAX_RELEASE_TIME) := by
  have : headRefillOverrun (Z := DetExt) 7 u σ = some (decide (r.rAmount ≤ u ∧ r.rTime < MAX_RELEASE_TIME)) := by
    show Option.bind (readRefillHead 7 σ) (fun h => Lookup.oreturn (decide (h.rAmount ≤ u ∧ h.rTime < MAX_RELEASE_TIME)) σ) = _
    rw [scec_head hk hr]; rfl
  rw [this]; rfl

theorem scec_insuff (hk : σ.kheap 7 = some (.schedContext c 0)) (hr : c.scRefills = r :: rs) :
    the (refillHeadInsufficient (Z := DetExt) 7 σ) = decide (r.rAmount < MIN_BUDGET) := by
  have : refillHeadInsufficient (Z := DetExt) 7 σ = some (decide (r.rAmount < MIN_BUDGET)) := by
    show Option.bind (readRefillHead 7 σ) (fun h => Lookup.oreturn (decide (h.rAmount < MIN_BUDGET)) σ) = _
    rw [scec_head hk hr]; rfl
  rw [this]; rfl

/-- The state `commitTime` reaches. -/
def scec_out (σ : State DetExt) : State DetExt :=
  { scec_at σ [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] (0 + MIN_BUDGET) with consumedTime := 0 }

theorem scec_run (hk : σ.kheap 7 = some (.schedContext (scec_C [⟨0, MIN_BUDGET⟩, ⟨5, 1⟩] 0) 0)) (hcs : σ.curSc = 7)
    (hct : σ.consumedTime = MIN_BUDGET) : ((), scec_out σ) ∈ ((commitTime : SMonad DetExt Unit) σ).1 := by
  let σ2 := scec_at σ [⟨5, 1⟩, ⟨0 + 100, MIN_BUDGET⟩] 0
  let σ5 := scec_at σ [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] 0
  have k2 : σ2.kheap 7 = some (.schedContext (scec_C [⟨5, 1⟩, ⟨0 + 100, MIN_BUDGET⟩] 0) 0) := scec_k _ _ _
  have k5 : σ5.kheap 7 = some (.schedContext (scec_C [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] 0) 0) := scec_k _ _ _
  have pos : (0 : Time) < MIN_BUDGET := MIN_BUDGET_pos'
  have n0 : ¬ (1 : Time) ≤ 0 := by decide
  have over : ((0 : Time), σ2) ∈ ((handleOverrun 7 MIN_BUDGET : SMonad DetExt Ticks) σ).1 := by
    refine NonDet.WhileResults.step ?_ (scec_charge hk) (NonDet.WhileResults.done ?_)
    · show the (headRefillOverrun 7 MIN_BUDGET σ) = true
      rw [scec_overrun hk rfl]
      exact decide_eq_true ⟨BitVec.le_refl _, scec_release⟩
    · show ¬ the (headRefillOverrun 7 0 σ2) = true
      rw [scec_overrun k2 rfl, decide_eq_false (fun h => n0 h.1)]
      simp
  have ins : ((), σ5) ∈ ((headInsufficientLoop 7 : SMonad DetExt Unit) σ2).1 := by
    have m := scec_merge k2
    rw [show scec_at σ2 [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] 0 = σ5 from scec_at_at _ _ _ _ _] at m
    refine NonDet.WhileResults.step ?_ m (NonDet.WhileResults.done ?_)
    · show the (refillHeadInsufficient 7 σ2) = true
      rw [scec_insuff k2 rfl]
      exact decide_eq_true scec_budget.1
    · show ¬ the (refillHeadInsufficient 7 σ5) = true
      rw [scec_insuff k5 rfl, decide_eq_false scec_budget.2]
      simp
  have check : ((), σ5) ∈ ((refillBudgetCheck MIN_BUDGET : SMonad DetExt Unit) σ).1 := by
    unfold refillBudgetCheck
    refine bind_mem' ⟨(σ.curSc, σ), Set.mem_singleton _, ?_⟩
    dsimp only
    rw [hcs]
    refine bind_mem' ⟨(false, σ), scec_robin hk, bind_mem' ⟨((), σ), ⟨by simp, rfl⟩, bind_mem' ⟨(0, σ2), over, ?_⟩⟩⟩
    refine bind_mem' ⟨(⟨5, 1⟩, σ2), scec_getHead k2 rfl, bind_mem' ⟨((), σ2), ?_, ins⟩⟩
    unfold NonDet.when
    rw [if_neg (fun h => absurd (show (0 : Time) < 0 from h.1) (by decide))]
    exact Set.mem_singleton _
  unfold commitTime
  refine bind_mem' ⟨(σ.curSc, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  rw [hcs]
  refine bind_mem' ⟨(true, σ), gt_mem ((rsa_eq hk).trans (congrArg some (by decide))), ?_⟩
  dsimp only
  refine bind_mem' ⟨((), scec_at σ [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] (0 + MIN_BUDGET)), ?_, Set.mem_singleton _⟩
  unfold NonDet.when
  simp only [show (true = true ∧ (7 : ObjRef) ≠ idleScPtr) from ⟨rfl, idle7⟩, ↓reduceIte]
  refine bind_mem' ⟨(σ.consumedTime, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  rw [hct]
  refine bind_mem' ⟨((), σ5), ?_, ?_⟩
  · simp only [pos, ↓reduceIte]
    exact bind_mem' ⟨(false, σ), scec_robin hk, by simp only [Bool.false_eq_true, ↓reduceIte]; exact check⟩
  rw [show scec_at σ [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] (0 + MIN_BUDGET) = scec_at σ5 [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] (0 + MIN_BUDGET)
    from (scec_at_at _ _ _ _ _).symm]
  exact scec_upd k5 _

/-! ### The pair -/

def scec_in : List Refill := [⟨0, MIN_BUDGET⟩, ⟨5, 1⟩]

def scec_S (o : Notification) : State DetExt :=
  updF (scec_at (yS false o) scec_in 0) false MIN_BUDGET 7 s0.machineState.machineStateRest

theorem scec_Sk (o : Notification) : (scec_S o).kheap 7 = some (.schedContext (scec_C scec_in 0) 0) := scec_k (yS false o) scec_in 0

theorem scec_refined (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (scec_S o) := by
  have h : PasRefined wAagS (scec_at (yS false o) scec_in 0) :=
    (y_refined false o ho).of_scPol (p := 7) (s' := scec_C scec_in 0) (yS_k7 false o) (Or.inl rfl)
  exact h.of_same rfl rfl rfl rfl

theorem scec_outRefined (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (scec_out (scec_S o)) := by
  have h := (scec_refined o ho).of_scPol (p := 7) (s' := scec_C [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] (0 + MIN_BUDGET))
    (scec_Sk o) (Or.inl rfl)
  exact h.of_same rfl rfl rfl rfl

/-- **`commitTime` with consumed time, `handleOverrun` and `headInsufficientLoop` each iterating once, in two runs.** -/
theorem scec_witness (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (scec_S o) ∧ PasRefined wAagS (scec_S o') ∧ scec_S o ≠ scec_S o' ∧
    ReadsEquiv wAagS (scec_S o) (scec_S o') ∧ AffectsEquiv wAagS ExL.lo (scec_S o) (scec_S o') ∧
    0 < (scec_S o).consumedTime ∧ the (headRefillOverrun 7 (scec_S o).consumedTime (scec_S o)) = true ∧
    (scec_S o).kheap 7 = some (.schedContext (scec_C scec_in 0) 0) ∧
    ∃ x y : Unit × State DetExt,
      x ∈ ((commitTime : SMonad DetExt Unit) (scec_S o)).1 ∧ y ∈ ((commitTime : SMonad DetExt Unit) (scec_S o')).1 ∧
      PasRefined wAagS x.2 ∧ PasRefined wAagS y.2 ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 ∧
      x.2.kheap 7 = some (.schedContext (scec_C [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] (0 + MIN_BUDGET)) 0) ∧ x.2.consumedTime = 0 := by
  have h7 : wAagS.canRead 7 := y_read (Or.inr (Or.inr (Or.inl rfl)))
  have Q := write2_equiv (y_pair false o o' hne).1 (y_pair false o o' hne).2.1 7
    (NonArch.schedContext (scec_C scec_in 0) 0) (NonArch.schedContext (scec_C scec_in 0) 0) fun _ => rfl
  have hI : ReadsEquiv wAagS (scec_S o) (scec_S o') :=
    (Q.1.sched.updF false false rfl (cs := 7) (cs' := 7) (fun _ => rfl) s0.machineState.machineStateRest
      s0.machineState.machineStateRest).reads rfl rfl
  have hA : AffectsEquiv wAagS ExL.lo (scec_S o) (scec_S o') :=
    Q.2.updF false false MIN_BUDGET MIN_BUDGET 7 7 s0.machineState.machineStateRest s0.machineState.machineStateRest
  have ne3 : ∀ f g : State DetExt, f.kheap 3 = some (.notification o) → g.kheap 3 = some (.notification o') → f ≠ g :=
    fun f g a b e => hne (by rw [e, b] at a; exact (KernelObject.notification.inj (Option.some.inj a)).symm)
  have k3 : ∀ o, (scec_S o).kheap 3 = some (.notification o) := fun o => by simp [scec_S, updF, scec_at, updK_kheap, yS]
  have o3 : ∀ o, (scec_out (scec_S o)).kheap 3 = some (.notification o) := fun o => by
    show (scec_at (scec_S o) [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] (0 + MIN_BUDGET)).kheap 3 = _
    unfold scec_at
    rw [updK_kheap, Function.update_of_ne (by decide)]
    exact k3 o
  have run : ∀ o, ((), scec_out (scec_S o)) ∈ ((commitTime : SMonad DetExt Unit) (scec_S o)).1 :=
    fun o => scec_run (scec_Sk o) rfl rfl
  obtain ⟨-, -, -, -, hS', hA'⟩ := commit_rr wAagS ExL.lo hI.sched hA (Or.inl ⟨h7, rfl⟩) ⟨_, _, scec_Sk o⟩ ⟨_, _, scec_Sk o'⟩
    (run o) (run o')
  refine ⟨wAagS_wfNI, scec_refined o ho, scec_refined o' ho', ne3 _ _ (k3 o) (k3 o'), hI, hA, MIN_BUDGET_pos', ?_, scec_Sk o,
    _, _, run o, run o', scec_outRefined o ho, scec_outRefined o' ho', hS'.reads rfl rfl, hA', ne3 _ _ (o3 o) (o3 o'),
    scec_k (scec_S o) [⟨0 + 100 - 1, MIN_BUDGET + 1⟩] (0 + MIN_BUDGET), rfl⟩
  rw [scec_overrun (scec_Sk o) rfl]
  exact decide_eq_true ⟨BitVec.le_refl _, scec_release⟩

end
end Fl4ProofsA64.P4
