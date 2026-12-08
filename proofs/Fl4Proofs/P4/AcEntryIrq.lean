/-
P4 (DESIGN.md §9), X2 slice, x86: **the first x86 Rust-level entry top, the interrupt entry** (`kernelEntryIrq_integrity`):
`EntryIntegrityX aag (.irq a' w) s σ` (`P4/AcBridge`), i.e. every spec outcome the P3 relation `S3Ev.Out` allows for the interrupt
entry is integrity-related to the entry state.

`S3Ev.Out (.irq _ _)` is `fl4CallKernelVF onCore remoteCur true .interrupt σ`. On a state with no running VM (`NR σ`) under
`virtKind = .none`, `fl4CallKernelVF_eqNR8` (`P3/VirtF13`) turns it into the plain `fl4CallKernel true .interrupt σ` (the event is not a
syscall, so the route scope `ScopeE8` is vacuous), and `callKernel_interrupt_integrity` (`P4/AcIrqTop`) closes it.
Premises: [S] `virtKind = .none`, `NR σ`; those of `callKernel_interrupt_integrity`; `[X86HwP]`.
-/
import Fl4Proofs.P4.AcIrqTop
import Fl4Proofs.P4.AcBridge
import Fl4Proofs.P3.VirtF13

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical fl4_core Fl4Proofs.P1 Fl4Proofs.P3

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {Lb : Type} [HasIoAbs Lb] {aag : PASX Lb}
  {Sg : Set Fl4Spec.ObjRef}

/-- **The interrupt entry's integrity** (module docstring). -/
theorem kernelEntryIrq_integrity [X86HwP] (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate)
    (hfire : aag.mayFireTimers) (hsend : aag.maySendIrqs) (hvk : Fl4Spec.virtKind = .none) (a' : A) (w : U64) (s : S)
    (σ : Fl4Spec.State Unit) (hnr : Fl4Proofs.P3.VirtR7e.NR σ)
    (hP : ((SigInv aag Sg σ ∧ NodesIn Sg σ) ∧ ∀ x ∈ (Fl4Spec.updateTimeStamp σ).1, BudgetSuff x.2) ∧
      ∀ y ∈ ((irqBody >>= fun _ => Fl4Spec.fl4Awaken >>= fun _ => Fl4Spec.schedule : Fl4Spec.SMonad Unit Unit) σ).1, NoYt y.2) :
    EntryIntegrityX (st := st) aag (S3Ev.irq a' w) s σ := by
  intro σ' hout
  have hout' : ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) true .interrupt σ).1 := hout
  rw [Fl4Proofs.P3.VirtF13.fl4CallKernelVF_eqNR8 hvk (v3OnCore st s) (v3RemCur st s) true .interrupt hnr (fun c h => nomatch h)] at hout'
  exact (callKernel_interrupt_integrity (S := Sg) hm hact hfire hsend true σ hP ((), σ') hout').1

end

end Fl4Proofs.P4
