/-
P3 (aarch64, A64-P3-MCS gen 10): **the ruled `ScInvA.tcbScNotIdle` is false at boot** (ruling 01:39Z gen-10 item 2,
stop-first), and the one-line SC-name lemma it was meant to feed.

* **`boot_tcbSc_idleA`**: in the boot state `bootSA` (and the same in l4v's `init_A_st`, `Init_A`: the idle thread
  has `tcb_sched_context = Some idle_sc_ptr`) the idle thread of core 0 is a TCB bound to an idle SC. So "a
  TCB-bound SC is never an idle SC" is not an invariant (it fails at `w0`, so `boot_scInvA` would not close); it
  holds for the TCBs that are not idle threads (proposed restriction in the handoff).
* **`scNameA_eq_of_notIdle`**: an SC whose spec name is `NotIdleScA` is named by its address (`scNameA m sc =
  specPtr sc`); this is the one line the join glue needs for `TimeoutScOpA`, from `NotIdleScA` of the thread's SC.

Gen 11 (ruling 02:05Z): the restricted field is `ScInvA.tcbScNotIdle` (`P3/ScSchedA`); **`ScInvA.scName_of_notIdle`**
/ **`SchedSRA.scName_of_notIdle`** give `scNameA m sc = specPtr sc` for a thread that is no core's idle thread.

No named premise.
-/
import Fl4ProofsA64.P3.ScBootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

/-- **An SC whose spec name is not idle is named by its address** (module docstring). -/
theorem scNameA_eq_of_notIdle {m : Fl4SpecA64.McState} {sc : U64} (h : NotIdleScA m (scNameA m sc)) :
    scNameA m sc = specPtr sc := by
  unfold scNameA at h ⊢
  by_cases e : specPtr sc = m.idleScOf m.curCore
  · rw [if_pos e] at h; exact absurd rfl h.1
  · rw [if_neg e]

/-- **At boot a TCB is bound to an idle SC** (module docstring): the unrestricted `tcbScNotIdle` fails at `w0`. -/
theorem boot_tcbSc_idleA {kb ib now mt : U64} {nc : Nat} (hL : BootLayA ib nc)
    (hnc : nc ≤ Fl4SpecA64.fl4A64Platform.numNodes) :
    ∃ u x p, (bootSA kb ib nc now mt).kheap u = some (.tcb x) ∧ x.tcbSchedContext = some p ∧
      ¬ NotIdleScA (bootMA ib nc) p := by
  have hx := bootKA_tcb (kb := kb) (now := now) (mt := mt) hL hL.nc0
  obtain ⟨y, n, hy, -⟩ := bootKA_backA hL hx rfl
  exact ⟨_, _, _, hx, rfl, (bootKA_scA hnc hy).2.2⟩

/-- (gen 11, ruling 02:05Z) **A non-idle thread's bound SC is named by its address** (`ScInvA.tcbScNotIdle` with
`scNameA_eq_of_notIdle`). -/
theorem ScInvA.scName_of_notIdle {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} (h : ScInvA m σ)
    {u : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} {sc : U64} (hx : σ.kheap u = some (.tcb x))
    (hp : x.tcbSchedContext = some (scNameA m sc))
    (hi : ∀ c < Fl4SpecA64.fl4A64Platform.numNodes, u ≠ m.idleThreadOf c) : scNameA m sc = specPtr sc :=
  scNameA_eq_of_notIdle (h.tcbScNotIdle u x _ hx hp hi)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (gen 11) **The SC word of a related thread that is no idle thread names its SC by address** (the join glue's
`scNameA m sc = specPtr sc` for `TimeoutScOpA`, from `SchedSRA`). -/
theorem SchedSRA.scName_of_notIdle {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) (h0 : L.mem s (scA t) ≠ 0#u64)
    (hi : ∀ c < Fl4SpecA64.fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c) :
    scNameA m (L.mem s (scA t)) = specPtr (L.mem s (scA t)) := by
  obtain ⟨x, hx, hp⟩ := H.sch.tcb t ht
  refine H.inv.scName_of_notIdle hx ?_ hi
  rw [hp]; unfold optScA; rw [if_neg h0]; rfl

end

end

end Fl4ProofsA64.P3.Sched
