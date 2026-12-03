/-
P1 (aarch64, gen 146): **one dispatcher top over every decode arm with an `ArmQI` top that keeps or zeroes the
table** (Architect ruling for gen 146, item 3), at the weakest common post `ArmQI ∧ TabKeepOrZero`. No body is
copied: every arm is an existing per-arm top, its `TabKeep` weakened by MdbTabKeep's `TabKeep.toDel`.

* **`DecArmKQ cap lbl`**: the non-deleting arms whose tops post `ArmQI ∧ TabKeep (∧ OSKeep)`: Domain (MdbArmDf
  `domain_armQIK`), IRQ handler AckIRQ (`irqAck_armQIK`), TCB SetTLSBase / SetPACKeys / SetFlags (`tls_armQIK`,
  `pac_armQIK`, `flags_armQIK`), VCPU ReadReg (`vcRead_armQIK`), TCB ReadFPU (MdbArmDfB `readFpu_armQIK`), TCB
  UnbindNotification, SchedContext Unbind / UnbindObject and Consumed (MdbArmDm `unbindN_armQIK`, `scUnbind_armQIK`,
  `scConsumed_armQIK`), CNode Copy / Mint / Move / Mutate / Rotate (MdbCnArmQ `cnode_armQIK`), and the rejected caps
  (MdbArmQR `rej_eq`: state unchanged).
* **`DecArmQZ`** := `DecArmDelQ ∨ DecArmKQ` (MdbDelArmQ's deletion-family arms or the above).
* Top **`syscall.decode_invocation.armQZ`**: `ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s'` on every
  `DecArmQZ` arm. `hvr` and `ScApart` are `DelIn.del.vr` / `DelIn.del.sca`; `hks : HeapKsOff H (ksb s)` is read as
  the ReadFPU / UnbindNotification / SchedContext tops read it.

Not in `DecArmQZ` (their tops post another form or are not yet proved): Untyped (`untyped_armQIV`, `ArmQIV`),
ASIDPool Assign (`assignQI`) and ASIDControl MakePool (`makePoolLI`) (they write the pool / table: `ArmQI` only),
IRQ control, the Signal / Endpoint / Reply sends, TCB Suspend / ReadRegisters (`hrv`), SetPriority /
SetMCPriority / SetSchedParams / WriteRegisters / CopyRegisters / Resume / BindNotification and
the remaining SchedContext / SchedControl / VSpace / VCPU / EPT arms.

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`syscall.decode_invocation.armKQAt`**,
**`syscall.decode_invocation.armQZAt`** post MdbPoolA's `ArmQIAt` (the same facts at the decode's own `(H, OS)`); each
is the body of the name without `At`, moved, and that name is now its `ArmQIAt.toQI` projection (statement unchanged).

Named premises: none. Case facts: as MdbDelArmQ, plus `hks` (S1aPlace's `HeapKsOff`, as the `…armQIK` tops).
-/
import Fl4ProofsA64.P1.MdbDelArmQ
import Fl4ProofsA64.P1.MdbArmDm
import Fl4ProofsA64.P1.MdbArmQR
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

/-- **The non-deleting arms with an `ArmQI ∧ TabKeep` top** (module docstring). -/
def DecArmKQ (cap : capability.Cap) (lbl : U64) : Prop :=
  cap = .Domain ∨
  (∃ irq, cap = .IrqHandler irq ∧ lbl = fl4_abi.label.IRQAckIRQ) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetTLSBase) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetPACKeys) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetFlags) ∨
  (∃ v, cap = .Vcpu v ∧ lbl = fl4_abi.label.ARMVCPUReadReg) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBReadFPU) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBUnbindNotification) ∨
  (∃ p b, cap = .SchedContext p b ∧
    (lbl = fl4_abi.label.SchedContextUnbindObject ∨ lbl = fl4_abi.label.SchedContextUnbind)) ∨
  (∃ p b, cap = .SchedContext p b ∧ lbl = fl4_abi.label.SchedContextConsumed) ∨
  (capFam cap = .cnode ∧ (lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨
    lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)) ∨
  (cap = .Null ∨ (∃ p t n, cap = .Zombie p t n) ∨ (∃ p b r g gr, cap = .Endpoint p b false r g gr) ∨
    ∃ p b r, cap = .Notification p b false r)

/-- **Every decode arm with an `ArmQI` top keeping or zeroing the table** (module docstring). -/
def DecArmQZ (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmDelQ cap lbl ∨ DecArmKQ cap lbl

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.armKQ` at the decode's own `(H, OS)`** (`ArmQIAt`; the body
moved here, `syscall.decode_invocation.armKQ` its projection). -/
theorem syscall.decode_invocation.armKQAt (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmKQ cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have hvr := I.del.vr
  have hSA := I.del.sca
  rcases hc with rfl | ⟨irq, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨v, rfl, hl⟩ |
    ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨p, b, rfl, hl⟩ | ⟨p, b, rfl, hl⟩ | ⟨hf, hl⟩ | hr
  · exact WP.spec_mono (syscall.decode_invocation.domain_armQIKAt hA D P B Y hvr a lbl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1.toDel⟩
  · exact WP.spec_mono (syscall.decode_invocation.irqAck_armQIKAt hA D P B Y hvr a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1.toDel⟩
  · exact WP.spec_mono (syscall.decode_invocation.tls_armQIKAt hA D P B Y hvr a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1.toDel⟩
  · exact WP.spec_mono (syscall.decode_invocation.pac_armQIKAt hA D P B Y hvr a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1.toDel⟩
  · exact WP.spec_mono (syscall.decode_invocation.flags_armQIKAt hA D P B Y hvr a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1.toDel⟩
  · exact WP.spec_mono (syscall.decode_invocation.vcRead_armQIKAt hA D P B Y hvr a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1.toDel⟩
  · exact WP.spec_mono (syscall.decode_invocation.readFpu_armQIKAt hA D P B Y hvr hks a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1.toDel⟩
  · exact WP.spec_mono
      (syscall.decode_invocation.unbindN_armQIKAt hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1.toDel⟩
  · exact WP.spec_mono
      (syscall.decode_invocation.scUnbind_armQIKAt hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1.toDel⟩
  · exact WP.spec_mono
      (syscall.decode_invocation.scConsumed_armQIKAt hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1.toDel⟩
  · exact WP.spec_mono (syscall.decode_invocation.cnode_armQIKAt D P B Y hvr a len blk call don fp buf hl hf hcap)
      fun _ h => ⟨h.1, h.2.1.toDel⟩
  · exact WP.spec_mono (syscall.decode_invocation.rej_eq hr a lbl len blk call don fp buf)
      fun ⟨_, s', _⟩ e => by
        subst e
        exact ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl _⟩

/-- **`decode_invocation` to `ArmQI ∧ TabKeepOrZero` on every non-deleting `DecArmKQ` arm** (module docstring). -/
theorem syscall.decode_invocation.armKQ (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmKQ cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.armKQAt hA I D P B Y hcap hks a hc len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.armQZ` at the decode's own `(H, OS)`** (`ArmQIAt`; the body
moved here, `syscall.decode_invocation.armQZ` its projection). -/
theorem syscall.decode_invocation.armQZAt (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQZ cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  rcases hc with hc | hc
  · exact syscall.decode_invocation.del_armQIAt hA I hKZ hPI D P B Y hcap a hc hIq hSC len blk call don fp buf
  · exact syscall.decode_invocation.armKQAt hA I D P B Y hcap hks a hc len blk call don fp buf

/-- **`decode_invocation` to `ArmQI ∧ TabKeepOrZero` on every `DecArmQZ` arm** (module docstring): MdbDelArmQ's
`del_armQI` on the deletion-family arms, `armKQ` on the others. -/
theorem syscall.decode_invocation.armQZ (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQZ cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.armQZAt hA I hKZ hPI D P B Y hcap hks a hc hIq hSC len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
