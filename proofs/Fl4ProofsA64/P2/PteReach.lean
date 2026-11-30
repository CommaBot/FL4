/-
# P2 (AArch64, line P2-A64I gen 5): the reachability convention for `K.ptes` (`ptesR`)

AArch64 only (hand-written), the counterpart of x86_64's `P2/PteReach.lean` (line pte gen 8) sections 1-2 over the
AArch64 walk. **The convention.** `K.ptes := ptesR K m` with `m` the epoch-start memory: the leaf entries the AArch64
walk reaches in `m` — a root `vspace.unmap_root` names (an ASID pool entry tagged `ROOT_S1`, or `ROOT_HIGH`: the
`ArmHighVSpace` windows, as ruled for rule 9), then the 4-level `vspace.lookup_pt_slot` (`lookup_pt_slot_loop`)
from it, ending at shift `PAGE_BITS` (a level-3 entry: what `vspace.small_page_entry` returns) — minus every word
such a walk reads before the leaf (`WalkW`: the ASID-table words, the named pools' entries, the upper-level entries
the loop reads at a level `> 0`), filtered by the layout facts the serial step asks (`region .none`, aligned, no user
word, in no VCPU, outside the kernel-state block). A function of the layout and the memory only.

The walk on a memory is the extracted walk at the **memory store** `memSt` (state: a memory and a kernel base; reads
read the memory, nothing writes): `lookup_pt_slot_mem`, `unmap_root_mem`, `spe_mem` (`vspace.small_page_entry`),
`lspe_mem` (`localinv.small_page_entry`), `lpe_mem` (`localinv.page_entry`): the extracted walks on a lawful store
are the walks at `memSt` on its memory. Unlike x86_64 there is no `USER_TOP` filter: the AArch64 Delete arm's
`small_page_entry` has none, and a high-window leaf lies above it.

* **`regionOKP_R`**, **`userOKP_R`**, `ptesR_ks`: by the filters, the serial step's PTE facts hold for any `m`;
* `GateW` / **`gateW_of_region`** (x86_64 `P2/E2EPJEp.lean`): a region-`.none` word off the PTE set is the gate's
  under `ownP` at a layout without VCPUs; `rpermP_gate` (x86_64 `P2/PteLockRS.lean`).

x86_64's section 3 (`GateAg`, `walk_agree`, `ptesR_sub`, `ptesR_of_run`) is over P3 bundle states (`SlJAtZ`) and is
not ported (no P3 on this line). No named premise; no existing statement changed.
-/
import Fl4ProofsA64.P2.OwnMapPte
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.OwnMapV Fl4ProofsA64.P2.OwnMapP

/-! ## 1. The walk on a memory -/

/-- **The memory store**: state = a memory and a kernel base; reads read the memory, writes change nothing. -/
def memSt : machine.Store ((U64 → U64) × U64) where
  frame_masks _ := ok (0#u64, 0#u64)
  read x a := ok (x.1 a)
  read_pair x a := ok (x.1 a, x.1 (core.num.U64.wrapping_add a 8#u64))
  write x _ _ := ok x
  fetch_and x a _ := ok (x.1 a, x)
  zero x _ _ := ok x
  clear_free x _ _ := ok x
  ks_base x := ok x.2
  cur_cpu _ := ok 0#u64

theorem memSt_read (m : U64 → U64) (k a : U64) : memSt.read (m, k) a = ok (m a) := rfl
theorem memSt_ks (m : U64 → U64) (k : U64) : memSt.ks_base (m, k) = ok k := rfl

section walk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`lookup_pt_slot` is the walk at `memSt` on the store's memory.** -/
theorem lookup_pt_slot_mem (s : S) (root va : U64) :
    vspace.lookup_pt_slot st s root va = vspace.lookup_pt_slot memSt (L.mem s, L.ksb s) root va := by
  simp only [vspace.lookup_pt_slot, vspace.lookup_pt_slot_loop, vspace.lookup_pt_slot_loop.body, L.read_eq,
    memSt_read]

/-- **`unmap_root` is the ASID lookup at `memSt` on the store's memory and kernel base.** -/
theorem unmap_root_mem (s : S) (asid : U64) :
    vspace.unmap_root st s asid = vspace.unmap_root memSt (L.mem s, L.ksb s) asid := by
  simp only [vspace.unmap_root, vspace.find_asid_raw, vspace.asid_table, obj.ks_get, L.read_eq, L.ks_base_eq,
    memSt_read, memSt_ks]

theorem spe_mem (s : S) (root va : U64) :
    vspace.small_page_entry st s root va = vspace.small_page_entry memSt (L.mem s, L.ksb s) root va := by
  simp only [vspace.small_page_entry, lookup_pt_slot_mem]

/-- The Delete arm's leaf (`localinv.small_page_entry`) at `memSt`. -/
theorem lspe_mem (s : S) (asid va : U64) :
    localinv.small_page_entry st s asid va = localinv.small_page_entry memSt (L.mem s, L.ksb s) asid va := by
  simp only [localinv.small_page_entry, unmap_root_mem, spe_mem]

/-- The PageMap arm's leaf (`localinv.page_entry`) at `memSt`. -/
theorem lpe_mem (s : S) (root va : U64) :
    localinv.page_entry st s root va = localinv.page_entry memSt (L.mem s, L.ksb s) root va := by
  simp only [localinv.page_entry, spe_mem]

end walk

/-! ## 2. The convention -/

/-- A root `unmap_root` names in memory `m` at kernel base `k` (a `ROOT_S1` or `ROOT_HIGH` pool entry). -/
def NamedM (m : U64 → U64) (k r : U64) : Prop := ∃ asid hi, vspace.unmap_root memSt (m, k) asid = ok (some (r, hi))

/-- One step of `lookup_pt_slot_loop` in memory `m` (the body continues from `x` to `y`). -/
def LoopStep (m : U64 → U64) (k va : U64) (x y : U64 × U64 × U64) : Prop :=
  vspace.lookup_pt_slot_loop.body memSt (m, k) va x.1 x.2.1 x.2.2 = ok (ControlFlow.cont y)

/-- A loop state the walk from root `r` reaches in memory `m`. -/
def LoopReach (m : U64 → U64) (k r va : U64) (x : U64 × U64 × U64) : Prop :=
  ∃ x0, vspace.entry_addr r va vspace.TOP_LEVEL_SHIFT = ok x0.2.1 ∧ x0.1 = vspace.TOP_LEVEL_SHIFT ∧ x0.2.2 = 3#u64 ∧
    Relation.ReflTransGen (LoopStep m k va) x0 x

/-- **The words a walk reads before the leaf**, in memory `m` at kernel base `k`: the ASID table (`128` words at
`ks::ASID_TABLE` = 772352), the entry of a non-zero pool `find_asid_raw` reads, and every entry the loop reads at a
level `> 0` from a named root. -/
def WalkW (k : U64) (m : U64 → U64) (b : U64) : Prop :=
  (∃ j : U64, j.val < 128 ∧ b.val = k.val + 772352 + 8 * j.val) ∨
  (∃ asid hi pool, asid >>> vspace.ASID_LOW_BITS = ok hi ∧ vspace.asid_table memSt (m, k) hi = ok pool ∧
    pool ≠ 0#u64 ∧ b = core.num.U64.wrapping_add pool (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) ∨
  (∃ r va sh lv, NamedM m k r ∧ LoopReach m k r va (sh, b, lv) ∧ lv ≠ 0#u64)

/-- **The reachability convention** (module docstring). -/
def ptesR (K : KLayoutP) (m : U64 → U64) : Set U64 :=
  {e | (∃ r, NamedM m K.ksb r ∧ ∃ va, vspace.lookup_pt_slot memSt (m, K.ksb) r va =
      ok { slot := e, shift := vspace.PAGE_BITS }) ∧ ¬ WalkW K.ksb m e ∧
    OwnMap.region K.toKLayout e = .none ∧ Aligned e ∧ e ∉ K.user ∧ (¬ ∃ v, InVcpu K.toKLayoutV v e) ∧
    ∀ o : U64, o.val < 223488 → e ≠ core.num.U64.wrapping_add K.ksb o}

/-- **The serial step's region facts hold for the convention, at any memory.** -/
theorem regionOKP_R {K : KLayoutP} {m : U64 → U64} (hK : RegionOKV K.toKLayoutV) (he : K.ptes = ptesR K m) :
    RegionOKP K :=
  ⟨hK, fun e h => by rw [he] at h; exact h.2.2.1, fun e h => by rw [he] at h; exact h.2.2.2.2.2.1⟩

/-- **The serial step's user facts hold for the convention, at any memory.** -/
theorem userOKP_R {K : KLayoutP} {m : U64 → U64} (hU : UserOKV K.toKLayoutV) (he : K.ptes = ptesR K m) :
    UserOKP K :=
  ⟨hU, fun e h => by rw [he] at h; exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩⟩

/-- No convention word lies in the kernel-state block. -/
theorem ptesR_ks {K : KLayoutP} {m : U64 → U64} {o : U64} (ho : o.val < 223488) :
    core.num.U64.wrapping_add K.ksb o ∉ ptesR K m :=
  fun h => h.2.2.2.2.2.2 o ho rfl

/-! ## Gate words -/

theorem not_inVcpu_empty {K : KLayoutV} (h : K.vcpus = ∅) {v b : U64} : ¬ InVcpu K v b := fun hv => by
  have h1 : v ∈ K.vcpus := hv.1
  rw [h] at h1
  simp at h1

/-- `x` is the gate's under `ownP K` at every memory. -/
def GateW (K : KLayoutP) (x : U64) : Prop := ∀ m, ownP K m x = .gate

/-- **A region-`.none` word off the PTE set is `GateW`** at a layout without VCPUs (no bound-guest word either: a
guest word lies in a TCB's region). -/
theorem gateW_of_region {K : KLayoutP} {x : U64} (hr : OwnMap.region K.toKLayout x = .none) (hp : x ∉ K.ptes)
    (nv : K.vcpus = ∅) : GateW K x := by
  intro m
  have hs : ¬ Special K.toKLayoutV x := by
    rintro (⟨v, hv⟩ | ⟨t, ht, -⟩)
    · exact not_inVcpu_empty nv hv
    · rw [hr] at ht; cases ht
  rw [ownP_off hp, OwnMapV.ownV_off hs]
  unfold OwnMap.own
  rw [hr]

/-- A gate word is readable by every local path. -/
theorem rpermP_gate {K : KLayoutP} {x c : U64} {lk : U64 → Prop} (h : GateW K x) (m : U64 → U64) :
    PathObl.RPerm (ownP K) c lk m x :=
  Or.inr (h m)

end Fl4ProofsA64.P2.E2EP
