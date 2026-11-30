/-
P1 (aarch64, A64-S1A gen 2): **`TcbSlotsOS` across retype: a stop-first finding** (Architect ruling 03:05Z, item 3).

MdbDomQ's `TcbSlotsOS H.tcbs OS` (the ruled case fact `hTS`, S1b's `PlaceA.tslot`) cannot be carried by
`untyped::decode` at the slot set its tops return. MdbLiveU's `untyped.decode.sysL*` give `∃ H' OS', SysL … ∧ I H' OS'`
with `OS' = OS1` of the creation's `UtEnd`: a subset of the decode's `OS` (`UtEnd.os`) lying off the hole
(`UtEnd.off`), while a new TCB lies inside the hole (`UtEnd.wh`, `WKA 1`). So its slot 0 (the TCB's own base,
`slotIdx0`) is not an `OS1` slot:

* **`UtEnd.tcbSlots_new`**: at a RAM TCB retype with a nonempty window, if the grown heap holds the new objects
  (`hHn`, `live0I`'s hypothesis shape), `TcbSlotsOS H'.tcbs OS1` is false.

Carrying it needs the slot set grown by the new TCBs' seven slots, `OS1 ∪ {slotIdx t i | t new, i < 7}`, with `SysL`
at the grown set (MdbTreeK's `OSOK.union` / MdbVU's `OSOK.growV` cover `OSOK` only; `TreeA`, `SlotTy`, the `CapInv`
fields and `LiveNamed` over the new null slots have no lemma; MdbPoolG's `SysL.growO` grows the heap only). Not coded.

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.S1aVcH
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS : Set U64}

namespace W7
namespace R
namespace ST

/-- **A TCB retype's end falsifies `TcbSlotsOS` at the returned slot set** (module docstring). -/
theorem UtEnd.tcbSlots_new {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S} {slot p sb : U64}
    {dev : Bool} {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hHn : dev = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    (hd : dev = false) (h1 : nt.val = 1) (hw : 0 < win.val) : ¬ TcbSlotsOS H'.tcbs OS1 := by
  intro hT
  have ht : H' (bjA aligned (zA nt.val us) 0) = some .tcb := hHn hd 0 hw _ (by rw [h1]; simp [newKind])
  have hx := hT _ ht 0#u64 (by simp)
  rw [slotIdx0] at hx
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
  obtain ⟨e1, e2⟩ := bj_facts hw hfit
  obtain ⟨g1, g2⟩ := U.wh (Or.inl h1)
  have := @Nat.one_le_two_pow (zA nt.val us).val
  exact U.off _ hx ⟨by rw [e1]; omega, by omega⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
