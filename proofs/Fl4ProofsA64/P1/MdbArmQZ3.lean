/-
P1 (aarch64, gen 148): **TCB SetPriority beside MdbArmQZ2's arms, at the decode's own `(H, OS)`** (gen-148 ruling,
item 3).

* **`DecArmKQ3`**: MdbArmQZ2's `DecArmKQ2` and TCB SetPriority (MdbPrioArm).
* Top **`syscall.decode_invocation.armKQ3At`**, posting MdbPoolA's `ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero
  st s s'`. Each case is an existing top (`armKQ2At`, `prio_armQIKAt`; no body copied).
* (gen 151, Architect 11:49Z) `DecArmQZ3` / `armQZ3At` / `armQZ3` retired: MdbArmQHD's `DecArmQH` / `armQHAt` carry
  their arms (`DecArmDelQ ∨ DecArmKQ3`) directly.

Named premises: none. Hypotheses as `armKQ2At`'s, plus (ruled gen 148, discharged at the entry layer from
QueueDecTcb's **[P]** `TcbPlace.mcp` / `TcbPlace.curSc`) **`hmcp`** (every TCB's `MCP` below 256) and **`hcs`** (the
current thread's `SC` word nonzero), read by the SetPriority arm only.
-/
import Fl4ProofsA64.P1.MdbPrioArm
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

/-- **`DecArmKQ2` and TCB SetPriority** (module docstring). -/
def DecArmKQ3 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmKQ2 cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetPriority

/-- **`decode_invocation` to `ArmQIAt ∧ TabKeepOrZero` on every `DecArmKQ3` arm** (module docstring). -/
theorem syscall.decode_invocation.armKQ3At (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64) (a : A)
    {lbl : U64} (hc : DecArmKQ3 cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  rcases hc with hc | ⟨t, rfl, hl⟩
  · exact syscall.decode_invocation.armKQ2At hA I D P B Y hcap hks a hc len blk call don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.prio_armQIKAt hA D P B Y I.del.vr hks I.del.sca hcap hmcp hcs a
      hl len blk call don fp buf) fun _ h => ⟨h.1, h.2.1.toDel⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
