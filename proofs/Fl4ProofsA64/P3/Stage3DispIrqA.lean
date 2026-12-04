/-
P3 (aarch64, A64-P3 Lift 1a, T3 dispatch): **the IRQ dispatch group** (`Stage3DispBaseA`): `IRQAckIRQ` on an IRQ
handler cap (`P3/Stage3LiftMachA`'s `irqAckA`). IRQ control, `IRQSetIRQHandler` and `IRQClearIRQHandler` are not in
scope.

Named premises: [P] `VcpuArchKeepsA` (`mask_irq` keeps `AR`).
-/
import Fl4ProofsA64.P3.Stage3LiftMachA
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.IrqInvokePerformA
import Fl4ProofsA64.P3.IrqInvokeDispatchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Vcpu

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The IRQ arms in scope** (module docstring). -/
inductive IrqScopeA (AR : A → HwRootA → Prop) (OS : Set U64) (ar : machine.Arch A) (s : S)
    (σ : Fl4SpecA64.State Unit) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | ack
      (hv : VcpuArchKeepsA ar AR) (slot irq : U64) (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
      (hcap : capA st s slot = .IrqHandler irq) (len buf : U64) (blk call don fp : Bool)
      (extra : Aeneas.Std.Array obj.Slot 3#usize) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
      IrqScopeA AR OS ar s σ fl4_abi.label.IRQAckIRQ len slot blk call don fp buf extra
        (fun σ' => ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (Fl4SpecA64.fl4InvokeIrqHandler (Z := Unit) (.aCKIrq (BitVec.ofNat 13 irq.val)) σ1).1)

variable {st}

/-- FL4's Ack (`Ext/IrqSignal`, the unmask on every GIC version) has the ported Ack's outcomes. -/
theorem fl4InvokeIrqHandler_ackA (irq : Fl4SpecA64.Irq) :
    Fl4SpecA64.fl4InvokeIrqHandler (Z := Unit) (.aCKIrq irq) = Fl4SpecA64.invokeIrqHandler (.aCKIrq irq) :=
  (archInvokeIrqHandler_ackA irq).symm

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The IRQ group is sound.** -/
theorem IrqScopeA.sound
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : IrqScopeA st AR OS ar s σ lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar nA s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | ack hv _ irq hsl hcov hcap _ _ _ _ _ _ _ hext =>
    obtain ⟨⟨r, s', a'⟩, e, -, σ1, σ2, h1, h2, J2⟩ := spec_existsA (J.irqAckA hv hsl hcov irq extra hext)
    refine ⟨r, s', a', σ2, ?_, ⟨σ1, h1, (congrArg (fun f => ((), σ2) ∈ (f σ1).1) (fl4InvokeIrqHandler_ackA (BitVec.ofNat 13 irq.val))).mpr h2⟩, A64RelS3.ofJ J2⟩
    rw [hcap, decodeIrqHandler_programA]
    exact e

end

end

end Fl4ProofsA64.P3
