/-
Non-vacuity witness line (x86 VM Stage 3), finding 1: **a VM state with a running guest forces a virtualization
backend**. `virtKind` is an opaque platform constant (`Fl4Spec/Ext/VirtBackend`), and `VcpuRel` is `False` at
`.none`; so `VmState` (hence `VmEptState`, `VEAnyX`) with a TCB in `TS_RUNNING_VM` is only satisfiable where
`virtKind` is `.vmx` or `.svm`. A witness of such a state therefore needs that as a premise [P].

No sorry; no premises. New module; no existing statement changed.
-/
import Fl4Proofs.P3.VmState
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V : Set U64}

/-- A `VmState` with a TCB in `TS_RUNNING_VM` has the VMX or the SVM backend (module docstring). -/
theorem VmState.virtKind_of_runningVM (J : VmState (L := L) arI V AR Z H Cs Ac Lst D s a σ) {t : U64}
    (ht : Z.th t = some .tcb) (hr : L.mem s (P1.stA t) = 8#u64) :
    Fl4Spec.virtKind = .vmx ∨ Fl4Spec.virtKind = .svm := by
  rcases J.2.extv.bnd t ht with h | ⟨hv, -⟩
  · exact absurd h (J.2.rvm t ht hr)
  · obtain ⟨x, hx⟩ := J.2.vm.spec _ hv
    have R := J.2.vr _ hv x hx
    unfold Fl4Spec.VcpuRel at R
    revert R
    cases Fl4Spec.virtKind <;> simp

end

end Fl4Proofs.P3
