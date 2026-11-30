-- GENERATED from Fl4Proofs/P2/PteLockRS.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line pte, gen 8): the PTE-lock read set — shared by the PageMap arm (pte) and the Delete PTE arm (invj)

Both local paths that write a leaf page-table entry under fl4-sync's 8-byte PTE lock (`local_invocation`, plan
`localinv.rs` `add_pte`) find the entry by the same walk: `localinv.page_entry root vaddr` (PageMap; and the Delete
arm's `small_page_entry asid vaddr` after `find_vspace_for_asid`) = `vspace.lookup_pt_slot` for a user address. This
module holds what both need.

**1. The walk's read set** (namespace `PathObl`). With P3's page-table relation `PtRel L4 L3 L2 L1` at a state `s`:
* **`UpAg L4 L3 L2 x s`**: `x` and `s` agree on every entry of the upper three levels' tables (the leaf tables
  `L1`, which the locked paths write, are not asked);
* `lookup_pdpt_slot_up` / `lookup_pd_slot_up` / **`lookup_pt_slot_up`**, **`page_entry_up`**: the walk answers alike
  at two `UpAg` states (the `lookup_pt_slot` read-set lemma: only upper-level entries are read; sharper than P3's
  `lookup_pt_slot_ag`, whose `VsAg` asks every VSpace word);
* **`page_entry_ptw`** / **`page_entry_ptw_ag`**: a walk from a PML4 of `L4` that finds an entry finds a leaf entry
  (`PtW L1 e`, `lookup_pt_slot_rel`'s landing clause), also at a state agreeing with `s` on the upper levels;
* **`ptw_up_ne`**: a leaf entry is no upper-level entry (4 KiB-aligned tables; a table is of one kind).

**0. The plan builder** (namespace `PathObl`; the one copy for both lines, statements and proofs as invj's
`InvDelPte` f4dbf5ac3): `plan_add_at` (one `Plan.add`: a zero address keeps the plan; otherwise the address is
`locks[n]` and `n` grows, from below `MAX_LOCKS`), `plan_add_n4` (`n ≤ 4` is kept).

**2. Ownership under `ownP` with a leaf PTE set** (namespace `E2EP`; the ptesE convention, nscope `E2EPJEp2`, with
the leaf choice of `pteConv_of`: `K.ptes ⊆ {b | PtW Zx.L1 b}`), at a bundle state of `K.toKLayout` with ghost `Zx`:
* **`gateW_up`**: every upper-level entry is `GateW` (region `.none` by `region_none_ptw`, off `K.ptes` by
  `ptw_up_ne`): unchanged in the epoch (`exec_epoch`), readable by every local path (**`rpermP_gate`**);
* **`upAg_of_gate`**: two states agreeing on aligned `GateW` words are `UpAg` for the ghost's levels;
* **`ptesE_leaf`**: a leaf entry that is no ASID word of `m` is in `ptesE K {PtW Zx.L1} m`;
* the leaf entry's owner is `.lock e` (`OwnMapPte.ownP_pte`), written / read when its lock is held
  (`wpermP_pte` / `rpermP_pte`): the existing facts, not restated.

No named premise. New module; no existing statement changes; no `kernel_entry_reach*` touched.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.InvSeen
open Aeneas Aeneas.Std Result


/-! ## 0. The plan builder -/

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section plan
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **One `Plan.add`**, exactly: a zero address keeps the plan; otherwise the address is `locks[n]` and `n` grows. -/
theorem plan_add_at {q : localinv.Plan} {a : U64} {x : Bool × localinv.Plan}
    (h : localinv.Plan.add q a = ok x) (ht : x.1 = true) :
    (a = 0#u64 → x.2 = q) ∧
      (a ≠ 0#u64 → x.2.locks.val[q.n.val]? = some a ∧ x.2.n.val = q.n.val + 1 ∧ q.n.val < 4) := by
  unfold localinv.Plan.add at h
  by_cases h0 : a = 0#u64
  · rw [if_pos h0] at h
    cases ok_inj_ff h
    exact ⟨fun _ => rfl, fun hn => absurd h0 hn⟩
  rw [if_neg h0] at h
  by_cases h1 : q.n >= localinv.MAX_LOCKS
  · rw [if_pos h1] at h
    cases ok_inj_ff h
    simp at ht
  rw [if_neg h1] at h
  have hn : q.n.val < 4 := by
    have h2 : ¬ localinv.MAX_LOCKS.val ≤ q.n.val := fun hc => h1 hc
    rw [maxLocks_val] at h2; omega
  have hlen : q.locks.val.length = 4 := by have hp := q.locks.property; simpa using hp
  have hl : q.n.val < q.locks.length := by
    simp only [Aeneas.Std.Array.length]; omega
  obtain ⟨a1, ea1, h⟩ := bind_eq_ok h
  obtain ⟨n1, en1, h⟩ := bind_eq_ok h
  rw [eq_of_spec_fd (Aeneas.Std.Array.update_spec q.locks q.n a hl)] at ea1
  have ha1 : q.locks.set q.n a = a1 := ok_inj_ff ea1
  obtain ⟨z, ze, zv⟩ := spec_ex_fd (Usize.add_spec (x := q.n) (y := 1#usize) (by scalar_tac))
  rw [ze] at en1
  have hz : z = n1 := ok_inj_ff en1
  subst hz ha1
  cases ok_inj_ff h
  have hzv : z.val = q.n.val + 1 := by simpa using zv
  refine ⟨fun e => absurd e h0, fun _ => ⟨?_, hzv, hn⟩⟩
  simp only [Aeneas.Std.Array.set_val_eq]
  rw [List.getElem?_set_self (by omega)]

-- a64: not ported plan_add_n4

end plan

end Fl4ProofsA64.P2.PathObl

-- a64: not ported: the walk / gate sections (x86_64 P3 `Vs` / `E2EP` based)
