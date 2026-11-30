/-
P1 (aarch64, gen 149): **the one evolving entry-hypothesis dispatcher `armQHAt`** (Architect hygiene note 10:17Z: one
dispatcher over MdbArmQH's `ArmDecHyps`, extended in place by new arms while `par/a64-next` is local; no numbered
`DecArmQZ4` / `armQZ4At`).

* **`DecArmQH`**: MdbArmQZ3's `DecArmQZ3` and (gen 149) TCB SetSchedParams (MdbSspArm); (gen 150) IRQ control,
  every label (MdbIrqCQ's `irqCtl_armQIAt`), Notification send (MdbSigQ's `ntfn_armQIAt`) and Endpoint send
  (MdbSendQ's `ep_armQIAt`).
* Top **`syscall.decode_invocation.armQHAt`** (post `ArmQIAt ∧ TabKeepOrZero`, as `armQZ3At`), its `ArmQI` form
  **`armQH`**, and **`ArmDecHyps.armQZ3At`** (`armQZ3At` from the bundle; `armQZ2At` / `armQZ3At` themselves are
  unchanged). Each case is an existing top (`armQZ3At`, `ssp_armQIAt`, `irqCtl_armQIAt`, `ntfn_armQIAt`, `ep_armQIAt`; no body
  copied). (gen 150) `armQHAt` / `armQH` take QueueDecIrq's [P] **`MaxSpi ar`** beside `P0.ArchTotal ar` (a pure
  arch-level platform contract, ruled gen 150; read by the IRQ control arm only); `ArmDecHyps.armQZ3At` now calls
  `armQZ3At` directly (statement unchanged).

Named premises: QueueDecIrq's [P] `MaxSpi` (gen 150, as the arch hypothesis `hM`). Hypotheses: `armQZ3At`'s, with `hmcp` / `hcs` replaced by the bundle **`ArmDecHyps`** (its
`mcp`, `cs`, and the gen-149 `fh`; all discharged at the entry layer from QueueDecTcb's [P] `TcbPlace` / `SspHyps`).
-/
import Fl4ProofsA64.P1.MdbSspArm
import Fl4ProofsA64.P1.MdbSendQ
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

/-- **The arms of the entry-hypothesis dispatcher** (module docstring; extended in place). -/
def DecArmQH (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmQZ3 cap lbl ∨ (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetSchedParams) ∨ cap = .IrqControl ∨
    (∃ n b sd rv, cap = .Notification n b sd rv) ∨ ∃ e b sd rv g gr, cap = .Endpoint e b sd rv g gr

/-- **`decode_invocation` to `ArmQIAt ∧ TabKeepOrZero` on every `DecArmQH` arm** (module docstring). -/
theorem syscall.decode_invocation.armQHAt (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S} {cap : capability.Cap}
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
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  rcases hc with hc | ⟨t, rfl, hl⟩ | rfl | ⟨n, b, sd, rv, rfl⟩ | ⟨e, b, sd, rv, g, gr, rfl⟩
  · exact syscall.decode_invocation.armQZ3At hA I hKZ hPI D P B Y hcap hks a hc hIq hSC Hy.mcp Hy.cs len blk call
      don fp buf
  · exact syscall.decode_invocation.ssp_armQIAt hA I hKZ hPI D P B Y hks hcap Hy a hl len blk call don fp buf
  · exact syscall.decode_invocation.irqCtl_armQIAt hA hM I D P B Y hcap a lbl len blk call don fp buf
  · exact syscall.decode_invocation.ntfn_armQIAt hA I D P B Y hks hcap a lbl len blk call don fp buf
  · exact syscall.decode_invocation.ep_armQIAt hA I D P B Y hks hcap a lbl len blk call don fp buf

/-- **`armQHAt` in `ArmQI` form** (`ArmQIAt.toQI`). -/
theorem syscall.decode_invocation.armQH (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S} {cap : capability.Cap}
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
  WP.spec_mono (syscall.decode_invocation.armQHAt hA hM I hKZ hPI D P B Y hcap hks a hc hIq hSC Hy len blk call don
    fp buf) fun _ h => ⟨h.1.toQI, h.2⟩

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
  syscall.decode_invocation.armQZ3At hA I hKZ hPI D P B Y hcap hks a hc hIq hSC Hy.mcp Hy.cs len blk call don fp buf

end ST
end R
end W7

end

end Fl4ProofsA64.P1
