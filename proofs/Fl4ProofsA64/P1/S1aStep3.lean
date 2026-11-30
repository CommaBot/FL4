/-
P1 (aarch64, A64-S1A gen 13): **the S1a tops over a64's `DecArmQZ3` (TCB SetPriority added)** (Architect ruling for
gen 13, item 3; a64 gen 148's MdbArmQZ3 `armQZ3At` with `hmcp` / `hcs`, MdbPrioArm's `prio_armQIKAt`).

* **`DecArmKK3`** := S1aArmZ2's `DecArmKK ∨ TCB SetPriority` (the non-deleting arms that keep the `OS` words).
* **Dispatcher top `syscall.decode_invocation.armQZ3_s1a`**: a64's `armQZ3At` hypotheses verbatim (`hmcp`, `hcs`
  included), post S1aArmZ2's `S1aZ2 … (DecArmKK3 cap lbl) s s'`. Cases: `DecArmKK` by S1aArmZ2's `armKKAt` +
  `S1aZ2.ofK`; SetPriority by a64's `prio_armQIKAt` (`ArmQIAt ∧ TabKeep ∧ OSKeep`) + `S1aZ2.ofK`; every other arm by
  `armQZ3At` + `S1aZ2.ofZ`. `armQZ2_s1a` is unchanged.
* **`DecArmS1a3`** := `DecArmQZ3 ∨ DecArmS1a`; top **`syscall.decode_invocation.s1aStep3`**: S1aStep's
  `s1aStep` hypotheses plus `hmcp` / `hcs`, post S1aStep's common `S1aStep` (`DecArmQZ3` by `armQZ3_s1a` as
  `s1aStep` does for `DecArmQZ2`; the rest by `s1aStep`). `s1aStep` is unchanged.

Named premises: none. Case facts: none new (`hmcp` / `hcs` are a64's ruled `armQZ3At` hypotheses, [P]
`TcbPlace.mcp` / `.curSc` at the entry layer).
-/
import Fl4ProofsA64.P1.S1aStep
import Fl4ProofsA64.P1.MdbArmQZ3
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vq Vc Ub : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- **`DecArmKK` and TCB SetPriority** (module docstring). -/
def DecArmKK3 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmKK cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetPriority

variable {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The dispatcher-level S1a top over a64's `armQZ3At`** (module docstring). -/
theorem syscall.decode_invocation.armQZ3_s1a (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Ub' : Set U64}
    (I : DelIn st ar H Cs OS Vq Ub' Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQZ3 cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aZ2 st H Cs OS Vq Vc Ub ia ie (DecArmKK3 cap lbl) s s' ⦄ := by
  by_cases hk : DecArmKK cap lbl
  · exact WP.spec_mono (syscall.decode_invocation.armKKAt hA I D P B Y hcap hks a hk len blk call don fp buf)
      fun r d => by
        obtain ⟨_, _, _⟩ := r
        exact S1aZ2.ofK d
  by_cases hp : ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetPriority
  · obtain ⟨t, rfl, hl⟩ := hp
    exact WP.spec_mono (syscall.decode_invocation.prio_armQIKAt hA D P B Y I.del.vr hks I.del.sca hcap hmcp hcs a
      hl len blk call don fp buf) fun r d => by
        obtain ⟨_, _, _⟩ := r
        exact S1aZ2.ofK d
  · exact WP.spec_mono
      (syscall.decode_invocation.armQZ3At hA I hKZ hPI D P B Y hcap hks a hc hIq hSC hmcp hcs len blk call don fp
        buf)
      fun r d => by
        obtain ⟨_, _, _⟩ := r
        exact S1aZ2.ofZ d fun h => h.elim hk hp

/-- **The arms of the S1a step top with SetPriority** (module docstring). -/
def DecArmS1a3 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmQZ3 cap lbl ∨ DecArmS1a cap lbl

variable {Uq : Set U64}

/-- **The S1a step top with SetPriority** (module docstring). -/
theorem syscall.decode_invocation.s1aStep3 (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (hfm : A64FrameMasks st s) (hPN : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b) (a : A)
    {lbl : U64} (hc : DecArmS1a3 cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aStep st Cs Ub ia ie s' ⦄ := by
  rcases hc with hc | hc
  · refine WP.spec_mono (syscall.decode_invocation.armQZ3_s1a (Vc := Vc) (Ub := Ub) hA I hKZ hPI D P B Y hcap hks
      a hc hIq hSC hmcp hcs len blk call don fp buf) fun r d => ?_
    obtain ⟨_, _, _⟩ := r
    obtain ⟨Ub', hsub, hC, hK⟩ := (d.2.2.1 C).2
    exact ⟨H, OS, Vc, Ub', d.1.1, d.1.2.1, hsub, d.1.2.2.2.1 I.vcc, hC, hK⟩
  · exact syscall.decode_invocation.s1aStep hA I hKZ hPI D P B Y hcap hks hfm hPN C Kc hal a hc hIq hSC len blk call
      don fp buf

end ST
end R
end W7

end

end Fl4ProofsA64.P1
