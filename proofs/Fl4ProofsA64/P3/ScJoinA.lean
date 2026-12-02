/-
P3 (aarch64, A64-P3-MCS gen 1): **how `ScStateRelA` meets `JAtZA`** (no x86 counterpart; the IPC line's `NtfnJoinA`
shape). Imports `JointA`; nothing imports this module but the root, so `JointA` can still import `P3/ScRelA` at the
coordinated join.

* `scNameA_eq : scNameA = scRenA`, `optRefS_eq : optRefS = optRefA` (both `rfl`): the relation names SCs and
  pointer words as `SchedRelA` does.
* `scNameA_inj_of`: `ScPlacedA.inj` is `SchedRelA.scOff` (with `scRenA_inj`), so at `JAtZA` it is not new content.
* `ScStateRelA.schedSc` / `.refillMax`: `SchedRelA.sc` (each SC's `sc_tcb`) and `SchedRestA.refillMax` are
  projections of `ScStateRelA`: at the join they can be dropped from `SchedRelA` / `SchedRestA` (or kept and
  derived).
* `ScStateRelA.wr_th` / `.wr_ks`: a write to a word of an object of `th` (a TCB, a CNode slot) or of the
  kernel-state block (a node word) keeps the relation, by `ScPlacedA`; so every existing A64 leaf whose writes are in
  `th` objects or the kernel block keeps `ScStateRelA` once `FrameA`'s footprint carries it.
* `ready_refinesJ`: `ready_refinesA` at `JAtZA`, its clock hypothesis discharged by `SchedRelA.time`.

No named premise.
-/
import Fl4ProofsA64.P3.ScRefillA
import Fl4ProofsA64.P3.JointA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem scNameA_eq : scNameA = scRenA := rfl

theorem optRefS_eq : optRefS = optRefA := rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`ScPlacedA.inj` from the scheduler relation** (`SchedRelA.scOff`, `scRenA_inj`). -/
theorem scNameA_inj_of {T C Cs : Set U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (hS : SchedRelA (L := L) T C Cs curOf curScOf s σ m) :
    ∀ c ∈ C, ∀ c' ∈ C, scNameA m c = scNameA m c' → c = c' :=
  fun c hc c' hc' e => scRenA_inj m (hS.scOff c hc) (hS.scOff c' hc') e

/-- `SchedRelA.sc` is a projection of `ScStateRelA`. -/
theorem ScStateRelA.schedSc {C : Set U64} {m : Fl4SpecA64.McState} {s : S} {σ : Fl4SpecA64.State Unit}
    (h : ScStateRelA st C m s σ) :
    ∀ c ∈ C, ∃ y n, σ.kheap (scRenA m c) = some (.schedContext y n) ∧ y.scTcb = optRefA (L.mem s (wa c 24#u64)) :=
  fun c hc => by
    obtain ⟨x, n, hk, hx⟩ := h.sc c hc
    exact ⟨x, n, hk, hx.tcb⟩

/-- `SchedRestA.refillMax` is a projection of `ScStateRelA`. -/
theorem ScStateRelA.refillMax {C : Set U64} {m : Fl4SpecA64.McState} {s : S} {σ : Fl4SpecA64.State Unit}
    (h : ScStateRelA st C m s σ) :
    ∀ c ∈ C, ∃ y n, σ.kheap (scRenA m c) = some (.schedContext y n) ∧
      y.scRefillMax = (L.mem s (wa c 72#u64)).val :=
  fun c hc => by
    obtain ⟨x, n, hk, hx⟩ := h.sc c hc
    exact ⟨x, n, hk, by rw [← hx.max, LawfulStore.rmax, maxA_eqS]; rfl⟩

/-- **A write inside an object of `th` keeps the SC relation.** -/
theorem ScStateRelA.wr_th {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s : S}
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) (P : ScPlacedA th ksb C m σ) {p : U64} {k : ObjKindA}
    (hp : th p = some k) {b : U64} (hb : Aligned b) (hin : p.val ≤ b.val ∧ b.val < p.val + k.size) (v : U64) :
    ScStateRelA st C m (L.wr s b v) σ :=
  h.frameW (writesIn_wr hb) (fun a e hf => by subst e; rcases P.th_out hf hp with h1 | h1 <;> omega)
    (fun _ _ => rfl)

/-- **A write inside the kernel-state block keeps the SC relation.** -/
theorem ScStateRelA.wr_ks {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s : S}
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) (P : ScPlacedA th ksb C m σ) {b : U64}
    (hb : Aligned b) (hin : ksb.val ≤ b.val ∧ b.val < ksb.val + ksSizeA) (v : U64) :
    ScStateRelA st C m (L.wr s b v) σ :=
  h.frameW (writesIn_wr hb) (fun a e hf => by subst e; rcases P.ks_out hf with h1 | h1 <;> omega)
    (fun _ _ => rfl)

/-- **`ready` at `JAtZA`**: the clock hypothesis is `SchedRelA.time`. -/
theorem ready_refinesJ {A : Type} {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (J : JAtZA (L := L) AR Z s a σ m)
    (h : ScStateRelA st Z.C m s σ) {sc : obj.Sc} (hc : sc ∈ Z.C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (ha : Fl4SpecA64.scActive x = true) :
    sporadic.ready st s sc ⦃ b =>
      Fl4SpecA64.getScRefillReady (Z := Unit) (scNameA m sc) σ = ({(b, σ)}, False) ⦄ :=
  ready_refinesA h J.sch.time hc hk ha

end

end

end Fl4ProofsA64.P3.Sched
