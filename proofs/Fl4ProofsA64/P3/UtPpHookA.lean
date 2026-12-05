/-
P3 (aarch64, A64-P3 Untyped, J8): **the preemption point's loop hook for the reset**, from
`preemption_point_refinesA` and the four `UtRstInvA` steps.

* `UtPpTimeA`: what the invariant carries beside `UtRstInvA` for the preemption point: the timing facts, the clock
  relation and an active current SC.
* `UtPpTimeA.cnStep`: it survives a chunk step (`utReset_loopA`'s `hT` for `T := UtPpTimeA Clock`).
* **`utPp_hookA`**: `PPHypUtA` for `R := UtRstInvA ∧ UtPpTimeA`.

Named premises (each over every state of `R`):
* [J] `hvp`: no VSpace word of `utVsPtA` (Pp, Tb), and no ASID-table word, is a preemption-point word.
* [P] `hC` (executor 49, ruling 13:24Z: the raw counter oracle is monotone; `CounterStepA` itself is carried in
  `UtPpTimeA.cs`, it was an over-quantified `∀ σ, ValidMachineTimeA σ → CounterStepA σ`), `hNow` (the raw counter read is `getCurrentTime`), `hAr` (the arch relation after the
  timestamp), `hirq` (`irq_pending` is an outcome of `getActiveIRQ true`; it keeps the spec memory, the last machine
  time, the clock relation and the arch relation), `hmb` (the minimum budget), `P` (`NowAgreeA`), `hrc` (the clock
  relation across the interrupt poll's `getActiveIRQ`, inside `hirq`), `hnd` (one domain).

New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtPpWuA
import Fl4ProofsA64.P3.UtPpScA
import Fl4ProofsA64.P3.UtPpTsA
import Fl4ProofsA64.P3.Stage3PreemptA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-- **What the preemption point needs beside the reset's invariant** (module docstring). -/
structure UtPpTimeA {A : Type} (Clock : A → MachineState → Prop) (a : A) (σ : State Unit) : Prop where
  valid : ValidMachineTimeA σ
  cur : CurInvA σ
  off : OffReadyA σ
  act : ActIdleA σ
  clk : Clock a σ.machineState
  scAct : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → scActive y = true
  /-- (executor 49) The raw counter's next sample is not below the last one (`CounterStepA`). -/
  cs : CounterStepA σ

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {m : McState} {Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {p sb x i : U64}

/-- `UtPpTimeA` survives a CNode write that keeps the machine state (`utReset_loopA`'s `hT`). -/
theorem UtPpTimeA.cnStep {B : Type} {Clock : B → MachineState → Prop} {a : B} {σ σ' : State Unit}
    (T : UtPpTimeA Clock a σ) (H : UtCnStepA σ σ') (hms : σ'.machineState = σ.machineState) :
    UtPpTimeA Clock a σ' := by
  have kT : ∀ p y, σ.kheap p = some (.tcb y) → σ'.kheap p = some (.tcb y) := fun p y h =>
    H.keep h (fun _ _ e => by cases e)
  have bS : ∀ p y k, σ'.kheap p = some (.schedContext y k) → σ.kheap p = some (.schedContext y k) :=
    fun p y k h => H.back h (fun _ _ e => by cases e)
  have et : tcbsOf σ' = tcbsOf σ := by
    funext p
    show Fl4Spec.optMap σ'.kheap tcbOf p = Fl4Spec.optMap σ.kheap tcbOf p
    unfold Fl4Spec.optMap
    rcases H.kh p with h | ⟨r, cs, cs', h1, h2⟩
    · rw [h]
    · rw [h1, h2]; rfl
  have es : scsOf σ' = scsOf σ := by
    funext p
    show Fl4Spec.optMap σ'.kheap scOf p = Fl4Spec.optMap σ.kheap scOf p
    unfold Fl4Spec.optMap
    rcases H.kh p with h | ⟨r, cs, cs', h1, h2⟩
    · rw [h]
    · rw [h1, h2]; rfl
  have sch : ∀ t, schedulable t σ' = schedulable t σ := fun t => by
    unfold schedulable
    rw [et, es, H.rls]
  refine
    { valid := ?_
      cur := ?_
      off := fun y k h => ?_
      act := ?_
      clk := by rw [hms]; exact T.clk
      scAct := fun y k h => ?_
      cs := by unfold CounterStepA; rw [hms]; exact T.cs }
  · show σ'.curTime ≤ σ'.machineState.lastMachineTime
    rw [H.time, hms]
    exact T.valid
  · obtain ⟨y, h1, h2, h3⟩ := T.cur.tcb
    obtain ⟨c, k, hc⟩ := T.cur.sc
    refine ⟨⟨y, by rw [H.cur]; exact kT _ _ h1, by rw [H.csc]; exact h2, h3⟩,
      ⟨c, k, by rw [H.csc]; exact H.keep hc (fun _ _ e => by cases e)⟩, fun ne c' k' h => ?_,
      by rw [H.cur, H.rls]; exact T.cur.notRel⟩
    rw [H.csc] at ne h
    exact T.cur.active ne c' k' (bS _ _ _ h)
  · rw [H.cons, H.time]
    rw [H.csc] at h
    exact T.off y k (bS _ _ _ h)
  · obtain ⟨h1, y, h2, h3, h4, h5⟩ := T.act
    refine ⟨fun t ht => ?_, y, by rw [H.idle]; exact kT _ _ h2, h3, h4, by rw [H.idle, H.rls]; exact h5⟩
    rw [H.act] at ht
    rw [sch]
    exact h1 t ht
  · rw [H.csc] at h
    exact T.scAct y k (bS _ _ _ h)

/-- **`PPHypUtA` for the reset loop** (module docstring). -/
theorem utPp_hookA (ar : machine.Arch A) (hnd : numDomains = 1) {Clock : A → MachineState → Prop}
    (P : NowAgreeA ar Clock)
    (hvp : ∀ (s : S) (a : A) (σ : State Unit),
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m →
      SActA σ → (∀ u, σ.schedulerAction ≠ .switchThread u) →
      ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ ¬ PPW st s b)
    (hC : ∀ i, fl4RawCounterOracle i ≤ fl4RawCounterOracle (i + 1))
    (hNow : ∀ σ : State Unit, fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : ∀ (s : S) (a : A), AR a Z.hw → sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄)
    (hirq : ∀ (a : A) (σ : State Unit), AR a Z.hw → Clock a σ.machineState →
      ar.irq_pending a ⦃ r => ∃ o ms, (o, { σ with machineState := ms }) ∈
        (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧
        ms.underlyingMemory = σ.machineState.underlyingMemory ∧
        ms.lastMachineTime = σ.machineState.lastMachineTime ∧ ms.timeState = σ.machineState.timeState ∧
        Clock r.2 ms ∧ AR r.2 Z.hw ⦄)
    (hmb : ∀ a : A, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) :
    PPHypUtA st ar OS
      (fun s a σ => UtRstInvA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i ∧
        UtPpTimeA Clock a σ)
      (fun s a σ => UtRstInvA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i ∧
        UtPpTimeA Clock a σ) := by
  refine preemption_point_refinesA OS _ hnd ?_ ?_ ?_ ?_ ?_
  · rintro s a σ v s1 ⟨I, T⟩ h
    have hv : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ wa (L.ksb s) layout.ks.WORK_UNITS := fun b hb =>
      ⟨(hvp s a σ I.rec_ I.sact I.noSwitch b hb).1, fun e => (hvp s a σ I.rec_ I.sact I.noSwitch b hb).2 (Or.inl e)⟩
    obtain ⟨I1, k⟩ := I.workUnitsA hv h
    exact ⟨⟨I1, T⟩, k⟩
  · rintro s a σ ⟨I, T⟩
    have har : AR a Z.hw := I.rec_.j.1.ar
    refine WP.spec_mono (I.timestampA (hvp s a σ I.rec_ I.sact I.noSwitch) P T.clk hnd T.valid T.cs T.cur T.off T.act (hNow σ)
      (hAr s a har)) ?_
    rintro r ⟨σ1, h1, I1, k, v, c, o, ac, cl⟩
    obtain ⟨now, -, e⟩ : ∃ now : Ticks, True ∧
        σ1.kheap = σ.kheap ∧ σ1.curSc = σ.curSc ∧ σ1.machineState = rawStateA σ.machineState := by
      have h2 := h1
      rw [← fl4UpdateTimestamp_eq_l4vA σ hnd (hNow σ), fl4UpdateTimestamp_eqA σ] at h2
      have e2 := (Prod.mk.inj (Set.mem_singleton_iff.1 h2)).2
      exact ⟨0, trivial, by rw [e2]; rfl, by rw [e2]; rfl, by rw [e2]; rfl⟩
    refine ⟨σ1, h1, ⟨I1, v, c, o, ac, cl, fun y k hk => ?_, ?_⟩, k⟩
    · rw [e.1, e.2.1] at hk
      exact T.scAct y k hk
    · unfold CounterStepA rawNextA
      rw [e.2.2]
      exact hC _
  · rintro s a σ ⟨I, T⟩
    have har : AR a Z.hw := I.rec_.j.1.ar
    refine WP.spec_mono (hirq a σ har T.clk) ?_
    rintro r ⟨o, ms, h1, h2, h3, h4, h4t, h5, h6⟩
    refine ⟨o, _, h1, h2, I.machineA h3 h6, ?_⟩
    refine ⟨?_, ⟨T.cur.tcb, T.cur.sc, T.cur.active, T.cur.notRel⟩, T.off, T.act, h5, T.scAct, ?_⟩
    · show σ.curTime ≤ ms.lastMachineTime
      rw [h4]
      exact T.valid
    · show ms.lastMachineTime ≤ fl4RawCounterOracle (ms.timeState + 1)
      rw [h4, h4t]
      exact T.cs
  · rintro s a σ ⟨I, -⟩
    exact I.scActiveA
  · rintro s a σ ⟨I, T⟩
    exact I.sufficientA (hmb a) T.scAct

end

end

end Fl4ProofsA64.P3
