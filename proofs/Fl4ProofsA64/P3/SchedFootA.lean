/-
P3 (aarch64, A64-P3 Stage-3 integration, D8/T1 step 2): **the write footprints of the endpoint scheduler operations**.

`SchedOpsEA` (`P3/SchedOpsA`, ratified) relates the scheduler operations on `EpStateRel ∧ SR` and drops what they write.
`SchedFootEA` is its footprint twin, kept apart so that no ratified statement changes: for a write-set function
`Wr σ s` (the scheduler words of the state `s` related to the spec state `σ`; `MWrA` at the instance) every operation
writes inside `Wr σ s`, and `Wr` is monotone backwards along steps that keep the SC sizes (`SSzA`) and the kernel-state
block (`back`), which is what lets the footprints of consecutive operations compose to the entry state.

No named premise.
-/
import Fl4ProofsA64.P3.SchedOpsA
import Fl4ProofsA64.P3.ScSWrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

noncomputable section

section Hyps
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]
  (T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (SR : S → Fl4SpecA64.State Unit → Prop)
  (Wr : Fl4SpecA64.State Unit → S → U64 → Prop)

/-- **The write footprints of the scheduler operations of the endpoint paths** (module docstring). The hypotheses
are those of the matching `SchedOpsEA` field. -/
structure SchedFootEA : Prop where
  /-- The write set of a later state is inside the write set of an earlier one, if the SC sizes and the kernel-state
  block are kept. -/
  back : ∀ {σ σ1 : Fl4SpecA64.State Unit} {s s1 : S} {b : U64}, SSzA σ σ1 → L.ksb s1 = L.ksb s → Wr σ1 s1 b → Wr σ s b
  /-- The spec's sporadic unblock keeps the SC sizes (a pure spec fact, `SPresInst`). -/
  unblockSz : ∀ (σ σ' : Fl4SpecA64.State Unit) (o : Option Fl4SpecA64.ObjRef),
    Fl4SpecA64.ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) o σ = ({((), σ')}, False) → SSzA σ σ'
  scheduleTcb : ∀ s σ (t : U64), EpStateRel T E R Bf (L.mem s) σ → SR s σ → t ∈ T →
    sched.schedule_tcb st s t ⦃ s' => WritesIn st s s' (Wr σ s) ⦄
  restartTail : ∀ s σ (t : U64) (x : Fl4SpecA64.Tcb), EpStateRel T E R Bf (L.mem s) σ → SR s σ → t ∈ T →
    σ.kheap (specPtr t) = some (.tcb x) → (x.tcbState = .running ∨ x.tcbState = .restart) →
    (∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) →
    L.mem s (affA t) = L.cpu s → NotQueued σ (specPtr t) →
    rustRestartTail st s t ⦃ s' => WritesIn st s s' (Wr σ s) ⦄
  reschedule : ∀ s σ, EpStateRel T E R Bf (L.mem s) σ → SR s σ →
    sched.reschedule_required st s ⦃ s' => WritesIn st s s' (Wr σ s) ⦄
  unblockSporadic : ∀ s σ (t : U64) (x : Fl4SpecA64.Tcb), EpStateRel T E R Bf (L.mem s) σ → SR s σ → t ∈ T →
    σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = false → NotQueued σ (specPtr t) →
    endpoint.unblock_sporadic st s t ⦃ s' => WritesIn st s s' (Wr σ s) ⦄
  switchTo : ∀ s σ (t : U64) (x : Fl4SpecA64.Tcb), EpStateRel T E R Bf (L.mem s) σ → SR s σ → t ∈ T →
    σ.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running →
    (∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) →
    L.mem s (affA t) = L.cpu s → NotQueued σ (specPtr t) →
    sched.possible_switch_to st s t ⦃ s' => WritesIn st s s' (Wr σ s) ⦄

/-- (Lift 2b) `SchedFootEA`'s `back` and `scheduleTcb` (the fields `SchedOpsE0A`'s users need). -/
structure SchedFootE0A : Prop where
  back : ∀ {σ σ1 : Fl4SpecA64.State Unit} {s s1 : S} {b : U64}, SSzA σ σ1 → L.ksb s1 = L.ksb s → Wr σ1 s1 b → Wr σ s b
  scheduleTcb : ∀ s σ (t : U64), EpStateRel T E R Bf (L.mem s) σ → SR s σ → t ∈ T →
    sched.schedule_tcb st s t ⦃ s' => WritesIn st s s' (Wr σ s) ⦄

variable {st T E R Bf SR Wr} in
theorem SchedFootEA.to0 (h : SchedFootEA st T E R Bf SR Wr) : SchedFootE0A st T E R Bf SR Wr :=
  ⟨h.back, h.scheduleTcb⟩

end Hyps

section Fp
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

variable (st T E R Bf Wr) in
/-- The footprint shape of the IPC posts: endpoint-code words or scheduler words of the entry state. -/
def FpA (σ : Fl4SpecA64.State Unit) (s s' : S) : Prop :=
  WritesIn st s s' (fun b => EWrite T E R Bf b ∨ Wr σ s b)

theorem FpA.refl (σ : Fl4SpecA64.State Unit) (s : S) : FpA st T E R Bf Wr σ s s := WritesIn.refl _ _

/-- A footprint of a later segment joins the earlier one. -/
theorem FpA.trans (F : SchedFootEA st T E R Bf SR Wr) {σ σ1 : Fl4SpecA64.State Unit} {s s1 s2 : S}
    (h1 : FpA st T E R Bf Wr σ s s1) (hz : SSzA σ σ1) (h2 : FpA st T E R Bf Wr σ1 s1 s2) :
    FpA st T E R Bf Wr σ s s2 :=
  (WritesIn.trans (st := st) h1 h2).mono fun _ hb => by
    rcases hb with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr (F.back hz h1.1 h)

theorem FpA.trans0 (F : SchedFootE0A st T E R Bf SR Wr) {σ σ1 : Fl4SpecA64.State Unit} {s s1 s2 : S}
    (h1 : FpA st T E R Bf Wr σ s s1) (hz : SSzA σ σ1) (h2 : FpA st T E R Bf Wr σ1 s1 s2) :
    FpA st T E R Bf Wr σ s s2 :=
  (WritesIn.trans (st := st) h1 h2).mono fun _ hb => by
    rcases hb with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr (F.back hz h1.1 h)

theorem FpA.of_ew {σ : Fl4SpecA64.State Unit} {s s' : S} (h : WritesIn st s s' (EWrite T E R Bf)) :
    FpA st T E R Bf Wr σ s s' := h.mono fun _ hb => Or.inl hb

theorem FpA.of_wr {σ : Fl4SpecA64.State Unit} {s s' : S} (h : WritesIn st s s' (Wr σ s)) :
    FpA st T E R Bf Wr σ s s' := h.mono fun _ hb => Or.inr hb

end Fp

end

end Fl4ProofsA64.P3.Endp
