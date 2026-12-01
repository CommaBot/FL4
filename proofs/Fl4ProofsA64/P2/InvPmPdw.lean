-- GENERATED from Fl4Proofs/P2/InvPmPdw.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line pte, generation 13): `pdw` of the PageMap slot — the plan survives a user write

Gen 12's [J] `pdw` (`PmPdw`): at a `PmPreF` state, `InvPlanD` (`plan_with` at `X86PageMap` gives the plan) holds
after an aligned user-word write. `plan_with`'s PageMap arm reads

* the invoked slot's cap (twice: the arm's `cap` and `Plan.read_cap`): a capability slot (`IoPre.cap_userWr`,
  `planReadCap_userWr`);
* `extra[0]`'s cap: **a capability slot only if `extra[0]` is one** — new start fact **`PmEx`** (`extra[0]` is a slot
  the current thread's `lookup_slot` finds), satisfiable from the glue's plan (**`pmEx_of_plan`**: `lookup_extra_caps`
  puts only `lookup_slot` results or `0` into the array, `lookup_extra_loop_slot`, and the arm needs `extra[0] ≠ 0`),
  stable under user writes (`pmEx_wr`, `lookup_slot_back`), and in `K.slots` (`pmEx_slots`, the CSpace walk set);
* the message registers `R10` / `R9` (TCB words, `tcbReg_wr`);
* the page-table walk `page_entry root vaddr` from the PML4 cap's `root`. P3 puts `root` in `Zx.L4` only while the ASID
  table reaches it (`VsCapW` for a mapped PML4 cap: `(mp = false → p ∈ L4)`; deleting an ASID pool's last cap leaves
  an orphaned mapped PML4 behind, KENTRY-PLAN jc4), and the walk from a table outside the VSpace sets may read any
  word (entries of an orphaned PML4 are not cleared when a PDPT under it is deleted, since the unmap's ASID lookup
  fails; the freed PDPT may become a user frame). So **`pdw` is not true at every `PmPreF` state**; it is true where
  the PML4 cap is not orphaned: new start fact **`PmRoot`** (the cap's ASID finds `root`, exactly what
  `check_vspace` in `decode_page_map` tests), stable under user writes (`pmRoot_wr`, `find_vspace_for_asid_ag`).
  With it `root ∈ Zx.L4` (`find_vspace_for_asid_L4`) and the walk reads only `VObj` words, none of them a user word
  (`pageEntry_userWr`, from P3's `lookup_pt_slot_ag` / `JAtZ.userNotVObj`).

**Coverage**: `PmRoot` is not implied by the plan (the plan does not look at the ASID table): a PageMap whose PML4
cap is orphaned is planned, then fails in `check_vspace`; the narrowed start fact leaves those runs out.

* **`planMap_userWr`**: `plan_with` at `X86PageMap` answers alike after a user write (given the arm's PML4 cap and
  `PmRoot`);
* **`PmPreG`** = `PmPreF ∧ PmEx ∧ PmRoot`, **`pm_pdwG`**: `InvPlanD` after a user write at a `PmPreG` state (gen 12's
  `pdw`, no premise).

No named premise. New module; no existing statement changes.

AArch64 copy (P2-A64I gen 7, `xtask/scripts/port_p2_a64.py`): `PmEx`, `pmEx_slots`, `PmRoot`, `PmPreG` only; `PmPreG`
also holds **[J] `PmVs`** (the VSpace layout `VsLayA` at the start state, `P2/PteReachV.lean`, and no page table
at address 0; x86_64 reads both off its P3 bundle) and (gen 12) **[J] `VcKsA`**, **[J] `VcTabA`** (no VCPU word
among the kernel globals, the ASID table in no VCPU; `P2/InvPmUb.lean`), as `GateEp` carries no `K.vcpus = ∅`. Left out (`-- a64: not ported`): the user-write stability
half (`pmEx_wr`, `vsAg_userWr`, `pageEntry_userWr`, `pmRoot_wr`, `planMap_userWr`, `pm_pdwG`: P3 `SlJAt` / `VsAg`
facts; the AArch64 path keeps `huf` [J]) and `LkOr0` / `lookup_extra_*` / `pmEx_of_plan` (P3 `Ipc.exAt` helpers).
-/
import Fl4ProofsA64.P2.InvPmU
import Fl4ProofsA64.P2.InvTrunc8C  -- a64: x86_64 P2.InvPD
import Fl4ProofsA64.P2.PteReachV  -- a64: x86_64 P3.IpcGrant
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP

noncomputable section

/-! ## The extra caps -/

section extra
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

-- a64: not ported LkOr0

-- a64: not ported lookup_extra_loop_slot

-- a64: not ported lookup_extra_slot

variable (st) in
/-- **The arm's `extra[0]` is a slot the current thread's `lookup_slot` finds** (start fact). -/
def PmEx (p : localinv.Plan) (s : S) : Prop :=
  ∃ x, Array.index_usize p.extra 0#usize = ok x ∧ ∃ c r1, cspace.lookup_slot st s (L.curW s) c = ok (.Ok r1) ∧
    r1.slot = x

-- a64: not ported pmEx_of_plan

end extra

/-! ## Stability under a user write -/

section wr
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : OwnMap.KLayout} {s : S} {b : U64}
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}

/-- `PmEx`'s slot is a capability slot (the CSpace walk set). -/
theorem pmEx_slots (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {p : localinv.Plan} (h : PmEx st p s) :
    ∃ x, Array.index_usize p.extra 0#usize = ok x ∧ x ∈ K.slots := by
  obtain ⟨x, hx, c, r1, hl, hs⟩ := h
  obtain ⟨C, hroot, hcl, hC⟩ := P.walk
  obtain ⟨q0, r0, m0, y0, hq0, hm0, hs0⟩ := lookup_slot_cn hroot hcl hl
  exact ⟨x, hx, by rw [← hs, hs0]; exact (hC q0 r0 m0 y0 hq0 hm0).1⟩

-- a64: not ported pmEx_wr

-- a64: not ported vsAg_userWr

-- a64: not ported pageEntry_userWr

variable (st) in
/-- **The arm's PML4 cap is not orphaned** (start fact): its ASID finds its root (what `check_vspace` tests). -/
def PmRoot (p : localinv.Plan) (s : S) : Prop :=
  ∀ x root rasid, Array.index_usize p.extra 0#usize = ok x → obj.Slot.cap st x s = ok (.Pml4 root true rasid) →
    vspace.find_vspace_for_asid st s rasid = ok (.Ok root)

-- a64: not ported pmRoot_wr

-- a64: not ported sarg2_reg

-- a64: not ported planMap_userWr

end wr

/-! ## `pdw` at the narrowed start fact -/

section pdw
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop}

variable (st) in
/-- (a64) [J] **The VSpace layout at the start state** (`VsLayA`, `P2/PteReachV.lean`; x86_64 reads it off its P3
bundle `SlJAtZ`), with no page table at address 0 (x86_64: `SlJAtZ.spe_ne0`; the plan locks no leaf at 0). -/
def PmVs (K : KLayoutP) (s : S) : Prop :=
  ∃ (Pp Tb : Set U64) (Lv : U64 → Nat), VsLayA st K Pp Tb Lv s ∧ 0#u64 ∉ Tb

variable (st) in
/-- **The PageMap path's start fact with `PmEx` and `PmRoot`** (module docstring; a64: and [J] `PmVs`; gen 12: and the
[J] VCPU placements `VcKsA` / `VcTabA`, `P2/InvPmUb.lean`, in place of `GateEp`'s `K.vcpus = ∅`; P2-A64X gen 28: and
the entry's IPC-buffer placement `InvBufJ8`, last, so that `hbuf` at `PmPreG` is a lemma, `invBufJ8_pmPreG`). -/
def PmPreG (Cs Ω Sg Ac : Set U64) (Locks : S → U64 → Prop) (p : localinv.Plan) (K : KLayoutP) (m : U64 → U64)
    (s : S) : Prop :=
  PmPreF st Cs Ω Sg Ac Locks p K m s ∧ PmEx st p s ∧ PmRoot st p s ∧ PmVs st K s ∧  -- a64: [J] `PmVs`
    VcKsA K.toKLayoutV ∧ VcTabA K.toKLayoutV ∧  -- a64 (gen 12): [J] the VCPU placements
    InvBufJ8 st K.toKLayout s  -- a64 (P2-A64X gen 28): the entry's IPC-buffer placement

-- a64: not ported pm_pdwG

end pdw

end
end Fl4ProofsA64.P2.E2EP
