/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b slice 3): **the current thread's SC words after the schedule tail**.

`JSyscallA.curSc` and the SC part of `JSyscallA.cur` at the post of `schedule`'s tail (`schedule_tail_refinesA`), from
two related states and the spec facts `fl4ScAndTimer` establishes (`P3/Stage3SchedActResA`: the current thread and every
TCB object are kept; `curSc` becomes the incoming SC):

* **`YieldQueueRelA.cur_sc_tail`**: with `H0` the relation before the tail (at `s0`, spec state `σ0`), `H1` after (at
  `s'`, `τ`), the current thread and TCB objects kept, `τ.curSc = scNameA m w0` (`w0` the current thread's SC word at
  `s0`, a related SC) and every related SC non-null: the current thread, its SC word and `cscW` at `s'` are those of `s0`,
  and `cscW s' = L.mem s' (scA (L.curW s'))`, `≠ 0`.

The release-queue bit of `JSyscallA.cur` needs F8(b) (pending record edit #5) and is not done here.

No premise; new module.
-/
import Fl4ProofsA64.P3.Stage3SchedActResA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The current thread's SC words across the schedule tail** (module docstring). -/
theorem YieldQueueRelA.cur_sc_tail {Z Z' : XSetsA} {m : McState} {κ : U64 → U64} {s0 s' : S} {σ0 τ : State Unit}
    (H0 : YieldQueueRelA (st := st) Z m κ s0 σ0) (H1 : YieldQueueRelA (st := st) Z' m κ s' τ)
    (hT : Z'.T = Z.T) (hC : Z'.C = Z.C) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    (hcur : τ.curThread = σ0.curThread) (htcb : ∀ p x, τ.kheap p = some (.tcb x) ↔ σ0.kheap p = some (.tcb x))
    (hw0 : L.mem s0 (scA (L.curW s0)) ∈ Z.C) (hcsc : τ.curSc = scNameA m (L.mem s0 (scA (L.curW s0)))) :
    L.curW s' = L.curW s0 ∧ L.mem s' (scA (L.curW s')) = L.mem s0 (scA (L.curW s0)) ∧
      L.cscW s' = L.mem s' (scA (L.curW s')) ∧ L.mem s' (scA (L.curW s')) ≠ 0#u64 := by
  have hc0 := H0.sched.sch.curThread
  have hc1 := H1.sched.sch.curThread
  have hw : L.curW s' = L.curW s0 := specPtr_inj (hc1.symm.trans (hcur.trans hc0))
  have ht0 := H0.sched.curT
  have ht1 := H1.sched.curT
  obtain ⟨x0, k0, e0⟩ := H0.sched.sch.tcb (L.curW s0) ht0
  obtain ⟨x1, k1, e1⟩ := H1.sched.sch.tcb (L.curW s') ht1
  rw [hw] at k1 e1
  have hx : x1 = x0 := by
    have k1' := (htcb _ _).1 k1
    rw [k0] at k1'
    injection k1' with k1'; injection k1' with k1'
    exact k1'.symm
  rw [hx, e0] at e1
  have nz0 : L.mem s0 (scA (L.curW s0)) ≠ 0#u64 := hC0 _ hw0
  have nz1 : L.mem s' (scA (L.curW s0)) ≠ 0#u64 := by
    intro e
    rw [optScA, if_neg nz0, optScA, if_pos e] at e1
    cases e1
  have mem1 : L.mem s' (scA (L.curW s0)) ∈ Z.C := by
    rw [← hC]; exact H1.sched.rest.scMem (L.curW s0) (by rw [hT]; exact ht0) nz1
  have names : scNameA m (L.mem s' (scA (L.curW s0))) = scNameA m (L.mem s0 (scA (L.curW s0))) := by
    rw [optScA, if_neg nz0, optScA, if_neg nz1] at e1
    exact (Option.some.inj e1).symm
  have word : L.mem s' (scA (L.curW s0)) = L.mem s0 (scA (L.curW s0)) :=
    H0.sched.scp.inj _ mem1 _ hw0 names
  have hcs : τ.curSc = scRenA m (L.cscW s') := by
    have := H1.sched.sch
    rw [← this.csc, this.core]; exact this.curScOfW _ this.cpuCs
  have cs1 : L.cscW s' ∈ Z.C := by rw [← hC]; exact H1.sched.cscC
  have hn : scNameA m (L.cscW s') = scNameA m (L.mem s0 (scA (L.curW s0))) := hcs.symm.trans hcsc
  have hcw : L.cscW s' = L.mem s0 (scA (L.curW s0)) := H0.sched.scp.inj _ cs1 _ hw0 hn
  rw [hw]
  exact ⟨rfl, word, hcw.trans word.symm, word ▸ nz0⟩

end

end Fl4ProofsA64.P3.Sched
