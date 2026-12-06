/-
P3 (aarch64, A64 P6 guest-A, E1): **the guest-resume exit record produces the guest entry facts**.

`KExitVmAt` (`P3/Stage3KEntryFinishA`) is what the guest-resume `finish` leaves: the unified record `JStage3A`, the
entry timing facts, a current thread in `TS_RUNNING_VM` with a live run link, and the action `resumeCurThread`.
`KExitVmAt.toVcpuEntryA` closes the exit → entry loop: it gives `VcpuEntryA` (`P3/Stage3VcpuExitWireA`: `EntryBaseA`,
`ctAct`, `act`, `ctRun`), the facts a guest trap entry (`VcpuExitInA.en`) starts from.

Named premises: none (every field is a conjunct of `KExitVmAt`). New module.
-/
import Fl4ProofsA64.P3.Stage3VcpuExitWireA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {nA : U64} {m : McState} {s : S} {a : A} {σ : State Unit}

/-- **`KExitVmAt` gives the guest entry facts** (module docstring). -/
theorem KExitVmAt.toVcpuEntryA (h : KExitVmAt st ar AR nA m s a σ) : VcpuEntryA σ m := by
  obtain ⟨Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, J, ci, -, orr, ai, cn, -, -, ⟨x, hx, hs, hl⟩, act⟩ := h
  refine { curInv := ci, offReady := orr, actIdle := ai, curScNotIdle := cn, ctAct := ?_, act := act, ctRun := ?_ }
  · intro y hy
    rw [hx] at hy
    have := KernelObject.tcb.inj (Option.some.inj hy)
    subst this
    exact Or.inr (Or.inr (Or.inr (by rw [hs])))
  · intro y hy
    rw [hx] at hy
    have := KernelObject.tcb.inj (Option.some.inj hy)
    subst this
    exact Or.inr (Or.inr ⟨hs, hl⟩)

/-- **`KExitA` at a resuming exit gives the guest entry facts**, at a grown view. -/
theorem KExitA.vm_toVcpuEntryA {m' : McState}
    (h : KExitVmAt st ar AR nA m' s a σ) : VcpuEntryA σ m' := h.toVcpuEntryA

end

end

end Fl4ProofsA64.P3
