/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1d, the instance witness for the arch switch**: on `σX 0` / `σX 1` (the pair
that differs only in the hidden thread's priority) the entry facts of `xas_switch_pair` hold together, also with the FPU owned by
the observed thread `xwp_t1`, the candidate `xwp_t1` is a TCB of the current domain and is observed, and the hidden thread is not.
Not covered: the silent case (needs a current domain the subject cannot read) and a non-empty run of `archSwitchToThread`.
No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfArchSwX
import Fl4Proofs.P4.ConfWitEquivX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- The pair's states with the observed thread as FPU owner. -/
def xaw_own (σ : State DetExt) : State DetExt :=
  { σ with archState := { σ.archState with x64CurrentFpuOwner := some xwp_t1 } }

theorem xaw_t1 (q : Priority) : (σX (Z := DetExt) q).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := by
  simp [σX, xww_state, xww_objs]

theorem xaw_dom (q : Priority) : XasDom wAagSX (σX (Z := DetExt) q) :=
  { fpu := fun x hx => by
      have : (σX (Z := DetExt) q).archState.x64CurrentFpuOwner = none := rfl
      rw [this] at hx; cases hx
    domMap := (xww_refined (Z := DetExt) q).domMap }

theorem xaw_domOwn (q : Priority) : XasDom wAagSX (xaw_own (σX (Z := DetExt) q)) :=
  { fpu := fun x hx => by
      have e : x = xwp_t1 := (Option.some.inj hx).symm
      subst e
      exact ⟨_, xaw_t1 q, rfl⟩
    domMap := (xww_refined (Z := DetExt) q).domMap }

theorem xaw_witness : wAagSX.DomainsDistinct ∧ xwe_Joint (σX (Z := DetExt) 0) (σX 1) ∧
    XasDom wAagSX (σX (Z := DetExt) 0) ∧ XasDom wAagSX (σX (Z := DetExt) 1) ∧
    XasDom wAagSX (xaw_own (σX (Z := DetExt) 0)) ∧ XasDom wAagSX (xaw_own (σX (Z := DetExt) 1)) ∧
    (σX (Z := DetExt) 0).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) ∧
    (xww_tcb xwp_loD xwp_n1 xwp_s1 0).tcbDomain = (σX (Z := DetExt) 0).curDomain ∧
    xfr_obs wAagSX ExL.lo xwp_t1 ∧ ¬xfr_obs wAagSX ExL.lo xwp_t2 := by
  refine ⟨xwp_distinct, (xwe_witness).2.2.1, xaw_dom 0, xaw_dom 1, xaw_domOwn 0, xaw_domOwn 1, xaw_t1 0, rfl, ?_, ?_⟩
  · exact Or.inl (xwp_read (by decide))
  · intro h
    rcases h with h | h
    · exact (xwp_silent (p := xwp_t2) (by decide)).1 h
    · exact (xwp_silent (p := xwp_t2) (by decide)).2 h

end

end Fl4Proofs.P4
