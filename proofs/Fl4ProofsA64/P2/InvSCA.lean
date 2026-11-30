-- GENERATED from Fl4Proofs/P2/InvSC.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line hpzg, generation 7): `hSC` of the frame-cap invocation path discharged (`InvSC`)

`inv_pathsKDG2` (`P2/InvLPG.lean`) left one premise of the program family, [J] `hSC : InvSlotCNK`: at the path's
`Pre`, the plan's slot `p.slot` is a capability slot of the layout holding a CNode cap. Both halves come from what
`localinv.plan` decided at the entry:

* the CNode cap: `InvQ`'s plan (`InvPlanD`: `plan_with` of the current label on `p.slot`) at the label `InvQ`'s arm
  fixes (`InvArm`: `CNodeDelete`), and `plan_with`'s Delete branch returns a plan only for a CNode cap
  (`planDel_cnode`);
* `p.slot ∈ K.slots`: `p.slot` is the slot `localinv.plan`'s lookup of the caller's `CAP` register found (the plan's
  lookup, `hlk` below: exactly stpost gen 13's `InvLk`), and `IoPre.fin` places that lookup's slot in `K.slots`.

So for every `Q` giving `InvQ` and the plan's lookup (stpost gen 13's `InvQF := InvQ ∧ InvLk` gives it by `id`):

* `planDel_cnode`, `invQ_cnode`, **`invQ_slotCN`**, **`invSlotCNK_of`** (`InvSlotCNK` from `hQ`);
* **`inv_pathsKDG3`** / **`inv_pathsKDG3_startAt`**: `inv_pathsKDG2` with `hSC` (and `hPE`, which `InvQ`'s
  `IoPre` gives) discharged. Premises: `hA`, `hm` [P], `Q`, `hQ` (`Q` gives `InvQ` and the plan's lookup: by `id` for
  `InvQF`), `hacc` [W], `hSeen` [J], `hmv` [W], `huf` [J].

No statement of an existing declaration changes; no `kernel_entry_reach*` is touched.

AArch64 copy (P2-A64I gen 3, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` marks a declaration left out (the chain-state
members); the prefix writes `NEXT_IP - 4`; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.InvLPG
import Fl4ProofsA64.P2.InvJA  -- a64: x86_64 P3.StPostInvAcc
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 4000000 in
/-- **`plan_with` at `CNodeDelete` returns a plan only for a CNode cap** at the slot it is given. -/
theorem planDel_cnode {s : S} {t : obj.Tcb} {sl : obj.Slot} {ex : Array obj.Slot 3#usize} {p : localinv.Plan}
    (h : localinv.plan_with st s t fl4_abi.label.CNodeDelete sl ex = ok (some p)) :
    ∃ x y z w, obj.Slot.cap st sl s = ok (.CNode x y z w) := by
  unfold localinv.plan_with at h
  obtain ⟨q, -, h⟩ := bind_eq_ok h
  obtain ⟨cap, hc, h⟩ := bind_eq_ok h
  rw [if_neg lbl_del_ne_copy, if_neg lbl_del_ne_mint, if_pos rfl] at h
  obtain ⟨b, eb, h⟩ := bind_eq_ok h
  cases b
  · rw [if_neg Bool.false_ne_true] at h
    cases ok_inj_ff h
  · cases cap <;> first
      | exact ⟨_, _, _, _, hc⟩
      | (cases ok_inj_ff eb)

variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop}

/-- The CNode cap at the plan's slot, from `InvQ`. -/
theorem invQ_cnode {p : localinv.Plan} {K : KLayout} {m : U64 → U64} {s : S}
    (hq : InvQ st Cs Ω Sg Ac Locks p K m s) :
    ∃ x y z w, obj.Slot.cap st p.slot s = ok (.CNode x y z w) := by
  obtain ⟨-, ⟨t, info, ex, ht, hi, hpw⟩, harm, -⟩ := hq
  rw [(harm t info ht hi).1] at hpw
  exact planDel_cnode hpw

/-- **`InvSlotCN` at a state of `InvQ` with the plan's lookup** (`hlk`: the lookup of the caller's `CAP` register
found `p.slot`). -/
theorem invQ_slotCN {p : localinv.Plan} {K : KLayout} {m : U64 → U64} {s : S}
    (hq : InvQ st Cs Ω Sg Ac Locks p K m s)
    (hlk : ∃ x, cspace.lookup_slot st s (L.curW s) (L.mem s (regA (L.curW s) layout.reg.CAP)) = ok (.Ok x) ∧
      x.slot = p.slot) :
    p.slot ∈ K.slots ∧ ∃ x y z w, obj.Slot.cap st p.slot s = ok (.CNode x y z w) := by
  obtain ⟨x, hx, e⟩ := hlk
  refine ⟨?_, invQ_cnode hq⟩
  rw [← e]
  exact (hq.1.1.fin x hx).1

-- a64: not ported invSlotCNK_of

variable {A : Type}

-- a64: not ported inv_pathsKDG3

-- a64: not ported inv_pathsKDG3_startAt

end

end Fl4ProofsA64.P2.PathObl
