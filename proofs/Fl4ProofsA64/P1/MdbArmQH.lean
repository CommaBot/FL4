/-
P1 (aarch64, gen 149): **the entry-hypothesis bundle `ArmDecHyps` and the one evolving dispatcher `armQHAt`**
(Architect hygiene note 10:17Z: no numbered dispatcher ladder; the decode hypotheses that the entry layer discharges
from existing [P] facts are one flat structure, and one dispatcher over it is extended in place while `par/a64-next`
is local).

* **`ArmDecHyps st H s cap`** (record, at the decode's state `s`, `cap` the invoked cap): each field is a hypothesis
  of the decode tops that the entry layer discharges from an existing [P] fact of QueueDecTcb:
  - `mcp` (`TcbPlace.mcp`): every TCB's `MCP` word is below 256 (ruled gen 148, SetPriority / SetSchedParams);
  - `cs` (`TcbPlace.curSc`): the current thread's `SC` word is nonzero (ruled gen 148);
  - `fh` (`SspHyps.fh`, at the decode state itself, `s1 := s`): the fault-handler slot (TCB slot 3) of an invoked
    thread holds `Null` or an endpoint cap of the heap (ruled gen 149, SetSchedParams).
* **`DecArmQH`**: the arms the dispatcher covers (gen 149: MdbArmQZ3's `DecArmQZ3`; later arms are added here in
  place). Top **`syscall.decode_invocation.armQHAt`** (post `ArmQIAt ∧ TabKeepOrZero`, as `armQZ3At`), its `ArmQI` form
  **`armQH`**, and **`ArmDecHyps.armQZ3At`** (`armQZ3At` re-derived from the bundle; `armQZ3At` itself is unchanged).

Named premises: none. The record's fields are hypotheses discharged at the entry layer (above).
-/
import Fl4ProofsA64.P1.MdbArmQZ3
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The decode hypotheses discharged at the entry layer** (module docstring; one field per ruled hypothesis). -/
structure ArmDecHyps (st : machine.Store S) [L : LawfulStore st] (H : Heap) (s : S) (cap : capability.Cap) :
    Prop where
  /-- Every TCB's `MCP` (offset 3440) is a priority (QueueDecTcb's [P] `TcbPlace.mcp`; ruled gen 148). -/
  mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256
  /-- The current thread has an SC (QueueDecTcb's [P] `TcbPlace.curSc`; ruled gen 148). -/
  cs : L.mem s (scA (L.curW s)) ≠ 0#u64
  /-- An invoked thread's fault-handler slot holds `Null` or a heap endpoint cap (QueueDecTcb's [P] `SspHyps.fh` at
  `s1 := s`; ruled gen 149). -/
  fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))

/-- **The arms of the entry-hypothesis dispatcher** (module docstring; extended in place). -/
def DecArmQH (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmQZ3 cap lbl

/-- **`decode_invocation` to `ArmQIAt ∧ TabKeepOrZero` on every `DecArmQH` arm** (module docstring). -/
theorem syscall.decode_invocation.armQHAt (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQH cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (Hy : ArmDecHyps st H s cap)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  syscall.decode_invocation.armQZ3At hA I hKZ hPI D P B Y hcap hks a hc hIq hSC Hy.mcp Hy.cs len blk call don fp buf

/-- **`armQHAt` in `ArmQI` form** (`ArmQIAt.toQI`). -/
theorem syscall.decode_invocation.armQH (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQH cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (Hy : ArmDecHyps st H s cap)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.armQHAt hA I hKZ hPI D P B Y hcap hks a hc hIq hSC Hy len blk call don fp
    buf) fun _ h => ⟨h.1.toQI, h.2⟩

/-- **`armQZ3At` from the bundle**: its two hypotheses are the bundle's `mcp` / `cs`. -/
theorem ArmDecHyps.armQZ3At (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQZ3 cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (Hy : ArmDecHyps st H s cap)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  syscall.decode_invocation.armQHAt hA I hKZ hPI D P B Y hcap hks a hc hIq hSC Hy len blk call don fp buf

end ST
end R
end W7

end

end Fl4ProofsA64.P1
