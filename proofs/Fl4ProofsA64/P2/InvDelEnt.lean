-- GENERATED from Fl4Proofs/P2/InvDelEnt.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line stpost, generation 13): the entry facts of the CNodeDelete-no-PTE arm

The interface between the plan side (what `localinv.plan` decided at the entry: `InvSeen`) and the decode
block (`InvBlk`): `DelEnt` collects, at the entry state `s`, the invoked CNode cap at the plan's slot, the target
slot `dest` its lookup finds from the first two message registers, `dest`'s cap (a small RAM frame, unmapped or
with ASID 0: no PTE), the walk's closure `C` (with the invoked CNode in it), `dest` a capability slot outside the
objects, and the locks the glue holds on `dest` and its CDT neighbours (each a capability slot).

* `slot_word_val`, **`IoPre.lockSlot`**: a word of a capability slot whose lock the glue holds is in `IoRS`; it is
  in `IoWS` at offsets `≥ 16`, and at offsets `< 16` when the slot is not a TCB's own and holds a Null / Frame cap;
* `nof_of_frame`: a slot decoding to a frame cap holds a `NullOrFrame` word 0;
* `DelEnt` (definition), `InvLk` (the plan's slot is the `CAP` lookup's), `InvQF` (`InvQ ∧ InvLk`);
* the two [J] layout facts the plan side uses, as definitions: `InvMapJ` (a mapped small RAM frame cap with a
  non-zero ASID has a page-table entry `small_page_entry` finds, non-zero) and `InvCdtJ` (a capability slot's
  CDT neighbours are capability slots).

No existing statement changes; no `kernel_entry_reach*` is touched.

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessIoOwn  -- a64: x86_64 P2.InvVs
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK GateField TimerField NullOrFrame TcbSlot
  slotOwner)

section lock
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}
variable {Locks : S → U64 → Prop}

-- a64: not ported slot_word_val

-- a64: not ported IoPre.lockSlot

-- a64: not ported nof_of_frame

-- a64: not ported nof_of_frame_slot

/-- (stpost gen 13) **A capability-slot word is not written by the local entry's prefix** (`PreW`: the current
thread's `FAULT_IP`, a TCB word, and the core's `CUR_TIME` / `CONSUMED`, node words): the regions differ. -/
theorem IoPre.slot_notPreW (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {q b : U64} (hq : q ∈ K.slots)
    (hb : InW q 32 b) : ¬ PreW (L := L) s (L.curW s) b := by
  have hr := P.lay.slotw q hq b hb
  rintro (⟨k, hk, e⟩ | e | e)
  · have ht := P.lay.tcbw _ (P.hT _ P.cT) k (by omega) (by omega)
    unfold fld at ht
    rw [← e, hr] at ht
    cases ht
  · have hn := P.lay.node _ _ (P.inNode layout.node.CUR_TIME (by simp [layout.node.CUR_TIME]))
    have hn' : region K b = OwnMap.Region.node (L.cpu s) := by rw [e]; exact hn
    rw [hr] at hn'
    cases hn'
  · have hn := P.lay.node _ _ (P.inNode layout.node.CONSUMED (by simp [layout.node.CONSUMED]))
    have hn' : region K b = OwnMap.Region.node (L.cpu s) := by rw [e]; exact hn
    rw [hr] at hn'
    cases hn'

/-- (stpost gen 13) **Capability-slot words survive the prefix.** -/
theorem IoPre.slot_keep (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {s2 : S}
    (w : WritesIn st s s2 (PreW (L := L) s (L.curW s))) {q b : U64} (hq : q ∈ K.slots) (hb : InW q 32 b)
    (ha : Aligned b) : L.mem s2 b = L.mem s b :=
  w.2.2 b ha (P.slot_notPreW hq hb)

/-- The words `0`, `8`, `16`, `24` of a capability slot lie in it. -/
theorem slot_inW {q o : U64} (hq : q.val + 32 ≤ 2 ^ 64) (ho : o.val < 32) :
    InW q 32 (core.num.U64.wrapping_add q o) := by
  have hv := slot_word_val hq ho
  exact ⟨by rw [hv]; omega, by rw [hv]; omega⟩

end lock

section ent
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

-- a64: not ported DelEnt

-- a64: not ported InvLk

-- a64: not ported InvQF

-- a64: not ported InvMapJ

-- a64: not ported InvCdtJ

end ent

end Fl4ProofsA64.P2.PathObl
