/-
P3 (aarch64, A64-P3 Untyped, J8): **the preemption point's loop hook for the reset**, from
`preemption_point_refinesA` and the four `UtRstInvA` steps.

* `UtPpTimeA`: what the invariant carries beside `UtRstInvA` for the preemption point: the timing facts, the clock
  relation and an active current SC.
* **`utPp_hookA`**: `PPHypUtA` for `R := UtRstInvA ∧ UtPpTimeA`.

Named premises (each over every state of `R`):
* [J] `hvp`: no VSpace word of `Pp ∪ Tb`, and no ASID-table word, is a preemption-point word.
* [P] `hC` (`CounterStepA`), `hNow` (the raw counter read is `getCurrentTime`), `hAr` (the arch relation after the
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

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {m : McState} {Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {p sb x i : U64}

/-- **`PPHypUtA` for the reset loop** (module docstring). -/
theorem utPp_hookA (ar : machine.Arch A) (hnd : numDomains = 1) {Clock : A → MachineState → Prop}
    (P : NowAgreeA ar Clock)
    (hvp : ∀ s : S, ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    (hC : ∀ σ : State Unit, ValidMachineTimeA σ → CounterStepA σ)
    (hNow : ∀ σ : State Unit, fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : ∀ (s : S) (a : A), AR a Z.hw → sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄)
    (hirq : ∀ (a : A) (σ : State Unit), AR a Z.hw → Clock a σ.machineState →
      ar.irq_pending a ⦃ r => ∃ o ms, (o, { σ with machineState := ms }) ∈
        (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧
        ms.underlyingMemory = σ.machineState.underlyingMemory ∧
        ms.lastMachineTime = σ.machineState.lastMachineTime ∧ Clock r.2 ms ∧ AR r.2 Z.hw ⦄)
    (hmb : ∀ a : A, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) :
    PPHypUtA st ar OS
      (fun s a σ => UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i ∧
        UtPpTimeA Clock a σ)
      (fun s a σ => UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i ∧
        UtPpTimeA Clock a σ) := by
  refine preemption_point_refinesA OS _ hnd ?_ ?_ ?_ ?_ ?_
  · rintro s a σ v s1 ⟨I, T⟩ h
    have hv : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ b ≠ wa (L.ksb s) layout.ks.WORK_UNITS := fun b hb =>
      ⟨(hvp s b hb).1, fun e => (hvp s b hb).2 (Or.inl e)⟩
    obtain ⟨I1, k⟩ := I.workUnitsA hv h
    exact ⟨⟨I1, T⟩, k⟩
  · rintro s a σ ⟨I, T⟩
    have har : AR a Z.hw := I.rec_.j.1.ar
    refine WP.spec_mono (I.timestampA (hvp s) P T.clk hnd T.valid (hC σ T.valid) T.cur T.off T.act (hNow σ)
      (hAr s a har)) ?_
    rintro r ⟨σ1, h1, I1, k, v, c, o, ac, cl⟩
    refine ⟨σ1, h1, ⟨I1, v, c, o, ac, cl, ?_⟩, k⟩
    obtain ⟨now, -, e⟩ : ∃ now : Ticks, True ∧
        σ1.kheap = σ.kheap ∧ σ1.curSc = σ.curSc := by
      have h2 := h1
      rw [← fl4UpdateTimestamp_eq_l4vA σ hnd (hNow σ), fl4UpdateTimestamp_eqA σ] at h2
      have e2 := (Prod.mk.inj (Set.mem_singleton_iff.1 h2)).2
      exact ⟨0, trivial, by rw [e2]; rfl, by rw [e2]; rfl⟩
    intro y k hk
    rw [e.1, e.2] at hk
    exact T.scAct y k hk
  · rintro s a σ ⟨I, T⟩
    have har : AR a Z.hw := I.rec_.j.1.ar
    refine WP.spec_mono (hirq a σ har T.clk) ?_
    rintro r ⟨o, ms, h1, h2, h3, h4, h5, h6⟩
    refine ⟨o, _, h1, h2, I.machineA h3 h6, ?_⟩
    refine ⟨?_, ⟨T.cur.tcb, T.cur.sc, T.cur.active, T.cur.notRel⟩, T.off, T.act, h5, T.scAct⟩
    show σ.curTime ≤ ms.lastMachineTime
    rw [h4]
    exact T.valid
  · rintro s a σ ⟨I, -⟩
    exact I.scActiveA
  · rintro s a σ ⟨I, T⟩
    exact I.sufficientA (hmb a) T.scAct

end

end

end Fl4ProofsA64.P3
