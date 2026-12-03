/-
P1 (aarch64, gen 147): **the all-arm `TabKeepOrZero` dispatcher with TCB SetMCPriority, at the decode's own
`(H, OS)`** (gen-147 ruling item 1 and the Architect's 09:13Z ruling (a)).

* **`DecArmKQ2`**: MdbAllArmQ's `DecArmKQ` and TCB SetMCPriority (MdbMcpArm). **`DecArmQZ2`** :=
  `DecArmDelQ ∨ DecArmKQ2`.
* Tops **`syscall.decode_invocation.armKQ2At`** and **`syscall.decode_invocation.armQZ2At`**, posting MdbPoolA's
  `ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s'` (one `(H, OS)` across the step, for S1b / `EpochA`);
  **`syscall.decode_invocation.armQZ2`** its `ArmQI` form. Each case is the existing per-arm `…At` top (no body
  copied): `armKQAt` / `del_armQIAt` (MdbAllArmQ / MdbDelArmQ), `mcp_armQIKAt` (MdbMcpArm).

Named premises: none. Case facts: as MdbAllArmQ's `armQZ` (`DelIn`, `FinKZ`, `PoolIdx`, `hks`, `hIq`, `hSC`).
-/
import Fl4ProofsA64.P1.MdbAllArmQ
import Fl4ProofsA64.P1.MdbMcpArm
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **`DecArmKQ` and TCB SetMCPriority** (module docstring). -/
def DecArmKQ2 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmKQ cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetMCPriority

/-- **Every decode arm with an `ArmQIAt` top keeping or zeroing the table** (module docstring). -/
def DecArmQZ2 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmDelQ cap lbl ∨ DecArmKQ2 cap lbl

/-- **`decode_invocation` to `ArmQIAt ∧ TabKeepOrZero` on every `DecArmKQ2` arm** (module docstring). -/
theorem syscall.decode_invocation.armKQ2At (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmKQ2 cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  rcases hc with hc | ⟨t, rfl, hl⟩
  · exact syscall.decode_invocation.armKQAt hA I D P B Y hcap hks a hc len blk call don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.mcp_armQIKAt hA D P B Y I.del.vr a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1.toDel⟩

/-- **`decode_invocation` to `ArmQIAt ∧ TabKeepOrZero` on every `DecArmQZ2` arm** (module docstring). -/
theorem syscall.decode_invocation.armQZ2At (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQZ2 cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  rcases hc with hc | hc
  · exact syscall.decode_invocation.del_armQIAt hA I hKZ hPI D P B Y hcap a hc hIq hSC len blk call don fp buf
  · exact syscall.decode_invocation.armKQ2At hA I D P B Y hcap hks a hc len blk call don fp buf

/-- **`armQZ2At` in `ArmQI` form** (`ArmQIAt.toQI`). -/
theorem syscall.decode_invocation.armQZ2 (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQZ2 cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.armQZ2At hA I hKZ hPI D P B Y hcap hks a hc hIq hSC len blk call don fp
    buf) fun _ h => ⟨h.1.toQI, h.2⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
