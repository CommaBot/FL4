/-
P3 (aarch64, A64-P3 S3 gen 13, ruling 15:58Z item 2, first half): **the CSpace and CDT parts of the joint relation
at A64-Boot's post-`create_root_task` witness `w1`** (`P1/BootW1`: the store `bst`, the state `w1S kb ib nc r now
mt sl uw`, memory `w1M`, under `BootLay1`). The x86 counterpart is `JBoot`'s CSpace / CDT part of `w1`.

* **`w1ThA kb ib nc`** (the typed heap at `w1`): `w0`'s (`bootThA`: the idle TCBs, the IRQ node's one-slot CNodes),
  with the root CNode at `RR = PPTR_BASE + 2^40` (`cnode 13`, 8192 slots, `init_root_cnode`), the root TCB at `RT` and the root IPC-buffer frame at `IPb`
  (`.other 4096`, the object `IpcSchedPlacementA.buffer` needs).
* **`rootCsA nc`** (the spec root CNode's contents): slot `idx` holds `absCapA (capOf nc (blvA idx))`, A64-Boot's
  `capOf` (the fixed slots, the `SchedControl` caps, the three page tables, the 33 frames, the image frame, the RAM
  untyped); **`rtCapA i`** (the root TCB's seven caps: `CTABLE` / `VTABLE` / `BUFFER` as `init_root_thread`
  writes them, the rest null); **`w1OrigA nc`** (`is_original_cap`: the non-null root CNode slots, whose `NEXT` word
  has `REVOCABLE`, `mdbR`).
* **`W1CsA kb ib nc σ`**: what the CSpace / CDT relation reads of the spec state — the root CNode is `cnode 13
  (rootCsA nc)`, the root TCB's caps are `rtCapA`, the idle TCBs' caps are null, the IRQ node's CNodes are `w0`'s,
  no `cdt` edge, `is_original_cap = w1OrigA`. The full spec state `w1SA` (gen 14) is to be built from `bootSA` and
  proved to satisfy it; this module proves the relation for every such `σ`.
* **`w1OS_eqA`**: the slots of `w1ThA` are A64 P1's `w1OS` (so A64-Boot's `w1_treeA` / `w1_capS` read them).
* **`w1_stateRelA`** (`StateRelA`, from `cap_root` / `cap_rt` / `cap_idle`), **`w1_cdtRelA`** (`CdtRelA` at the
  ghost `⟨w1G nc, none⟩`: the tree is A64-Boot's `w1_treeA`, the revocable bits `mdbR` / `rtW`), **`w1_placeA`**
  (`PlaceA`: the two new objects above the block and the idle area, `BootLay1`), **`w1_cvA`** (`JAtZA.cv`: the
  root CNode cap and the thread cap name `w1ThA`'s objects).
* Cap facts: **`capOf_wfA`** / **`rtCapA_wf`** (`CapWfA` of every root cap; `SpNoOvA` for the frames and the untyped
  by **`spNoOvA_of`**: a window region within `2^46` of `PPTR_BASE` does not wrap at the shifted name),
  `capOf_validA`, `rtCapA_valid`.

Hypotheses: `BootLayA ib nc` / `BootKsA kb ib nc` (the w0 layouts, carrying `hsc` / `hsk`, closed at the concrete
layout as at `w0`) and `BootLay1`. Named premises: none. New module; no existing statement changed.

Note (gen 14, ruling 16:30Z Q4): the spec `cdt` at `w1` is empty (`W1CsA.cdt`), unlike l4v's `init_cdt`, which makes
the root TCB's caps CDT children of the root CNode's: FL4's `boot.rs` (`cdt::insert` with `is_cap_revocable` false) and
A64-Boot's `BootMdb1.w1_treeA` have no parent-child link.

(gen 15, ruling 16:55Z) A64-Boot gen 9 moved `w1`'s root-task objects into FL4's kernel window (`RR = PPTR_BASE +
2^40`, `P1/BootW1Win`), which resolves gen 14's stop-first finding: the three refutation theorems (`w1_tabE_bad`,
`w1_not_vsRelA`, `w1_not_jAtZA`) are dropped (false at the window addresses), and **`spNoOvA_of`** is restated for
window pointers (`PPTR_BASE ≤ p`, `p + 2^n ≤ PPTR_BASE + 2^46`: `specPtr p = p - PPTR_BASE + 2^39`). The full w1
witness is `P3/JBootW1SA` / `P3/JEntW1A`.
-/
import Fl4ProofsA64.P3.JBootW0A
import Fl4ProofsA64.P3.EmptyA
import Fl4ProofsA64.P3.LookupA
import Fl4ProofsA64.P1.BootMdb1
import Fl4ProofsA64.P1.MdbBootInvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The typed heap and the spec CSpace contents at `w1` -/

open Classical in
/-- **The typed heap at `w1`** (module docstring). -/
def w1ThA (kb ib : U64) (nc : Nat) : TypedHeapA := fun p =>
  if p = bwv RRb then some (.cnode 13) else if p = bwv RTb then some .tcb else
  if FrPg p.val then some (.other 4096) else bootThA kb ib nc p

/-- **The spec root CNode's contents** (module docstring). -/
def rootCsA (nc : Nat) : Fl4SpecA64.CnodeContents := fun idx =>
  if idx.length = 13 then some (absCapA (capOf nc (blvA idx))) else none

/-- **The root TCB's seven caps** (A64-Boot's `cap_rt`). -/
def rtCapA (i : Nat) : capability.Cap :=
  if i = 0 then .CNode (bwv RRb) 13#u64 51#u64 0#u64 else if i = 1 then .Pml4 (bwv VSb) true 1#u64 else
  if i = 2 then .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) else .Null

/-- **`is_original_cap` at `w1`**: exactly the non-null root CNode slots (`write_slot` sets `REVOCABLE`). -/
def w1OrigA (nc : Nat) (x : Fl4SpecA64.CslotPtr) : Bool :=
  if x.1 = specPtr (bwv RRb) ∧ x.2.length = 13 then decide (cw0 nc (blvA x.2) ≠ 0) else false

/-- Root TCB slot `i`, as the spec names it. -/
def w1RtSlotA (i : Nat) : Fl4SpecA64.CslotPtr := (specPtr (bwv RTb), Fl4SpecA64.tcbCnodeIndex i)

/-- Root CNode slot `j`, as the spec names it. -/
def w1RrSlotA (j : Nat) : Fl4SpecA64.CslotPtr := (specPtr (bwv RRb), bitsOfA j 13)

open Classical in
/-- **The spec CDT at `w1`** (R1, Architect 01:46Z): the root TCB's CNode, VSpace and buffer caps are CDT children of
root CNode slots 2, 3 and 10 (l4v's `init_cdt`; A64 P1's `w1Par`). -/
noncomputable def w1CdtA (sl : Fl4SpecA64.CslotPtr) : Option Fl4SpecA64.CslotPtr :=
  if sl = w1RtSlotA 0 then some (w1RrSlotA 2) else if sl = w1RtSlotA 1 then some (w1RrSlotA 3) else
  if sl = w1RtSlotA 2 then some (w1RrSlotA 10) else none

/-- **What the CSpace / CDT relation at `w1` reads of the spec state** (module docstring). -/
structure W1CsA (kb ib : U64) (nc : Nat) (σ : Fl4SpecA64.State Unit) : Prop where
  cn : σ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA nc))
  rt : ∃ x, σ.kheap (specPtr (bwv RTb)) = some (.tcb x) ∧
    ∀ i < tcbSlotsA, Fl4SpecA64.tcbCnodeMap x (Fl4SpecA64.tcbCnodeIndex i) = some (absCapA (rtCapA i))
  idle : ∀ c < nc, ∃ x, σ.kheap (specPtr (idleTA ib c)) = some (.tcb x) ∧
    ∀ i < tcbSlotsA, Fl4SpecA64.tcbCnodeMap x (Fl4SpecA64.tcbCnodeIndex i) = some .nullCap
  irq : ∀ q, IrqNodeA kb q → σ.kheap (specPtr q) = some (.cnode 0 (Fl4SpecA64.emptyCnode 0))
  cdt : ∀ x, σ.cdt x = w1CdtA x
  orig : ∀ x, σ.isOriginalCap x = w1OrigA nc x

theorem rootCsA_wf (nc : Nat) : Fl4SpecA64.wellFormedCnodeN 13 (rootCsA nc) := by
  unfold Fl4SpecA64.wellFormedCnodeN Fl4SpecA64.dom rootCsA
  ext x; by_cases h : x.length = 13 <;> simp [h]

/-! ## Cap well-formedness -/

/-- **A kernel-window region within `2^46` of `PPTR_BASE` does not wrap at the shifted name** (`SpNoOvA`; gen 15:
for window pointers, `specPtr p = p - PPTR_BASE + 2^39`). -/
theorem spNoOvA_of {p : U64} {n : Nat} (h0 : PPb ≤ p.val) (h : p.val + 2 ^ n ≤ PPb + 2 ^ 46) : SpNoOvA p n := by
  unfold SpNoOvA
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e1 : (1 : BitVec 64).toNat = 1 := rfl
  have hp : (specPtr p).toNat = p.val - PPb + 549755813888 := by
    rw [specPtr_toNat]
    have hb : p.val < 2 ^ 64 := p.bv.isLt
    omega
  have hs : ((1 : BitVec 64) <<< n).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e1, one_mul]; exact Nat.mod_eq_of_lt (by omega)
  have ha : (specPtr p + (1 : BitVec 64) <<< n).toNat = p.val - PPb + 549755813888 + 2 ^ n := by
    rw [BitVec.toNat_add, hp, hs]; exact Nat.mod_eq_of_lt (by omega)
  have hb : (specPtr p + (1 : BitVec 64) <<< n - 1).toNat = p.val - PPb + 549755813888 + 2 ^ n - 1 := by
    rw [BitVec.toNat_sub, ha, e1]; omega
  rw [BitVec.le_def, hb, hp]; omega

theorem pbSmallA : Fl4SpecA64.pageBitsForSize (frameSizeOfA .Small) = 12 := rfl

/-- A mapped root frame cap is well formed. -/
theorem frC_wfA {p v : Nat} (h0 : PPb ≤ p) (hp : p + 4096 ≤ PPb + 2 ^ 46) : CapWfA (frC p v) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [pbSmallA]
  exact spNoOvA_of (by rw [bwv_val (n := p) (by omega)]; omega) (by rw [bwv_val (n := p) (by omega)]; omega)

theorem utC_wfA : CapWfA (.Untyped (bwv UTb) 20#u64 0#u64 false) := by
  show SpNoOvA _ (20#u64 : U64).val
  rw [show (20#u64 : U64).val = 20 from rfl]
  exact spNoOvA_of (by rw [bwv_val (n := UTb) (by norm_num)]; norm_num)
    (by rw [bwv_val (n := UTb) (by norm_num)]; norm_num)

/-- **Every root CNode cap is well formed.** -/
theorem capOf_wfA (nc i : Nat) : CapWfA (capOf nc i) := by
  unfold capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]
    interval_cases i <;> first
      | exact trivial
      | exact ⟨by decide, by decide, by decide⟩
      | exact frC_wfA (by norm_num) (by norm_num)
      | exact (by decide : (1 : Nat) < 2 ^ 16)
      | exact (by decide : (0 : Nat) < 2 ^ 16 ∧ (0 : Nat) % 512 = 0)
      | exact (by decide : (7 : Nat) ≤ 7)
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]; exact trivial
  rw [slotC_hi (by omega)]
  generalize i - (16 + nc) = k
  by_cases h3 : k < 37
  · interval_cases k <;> first
      | exact trivial
      | exact utC_wfA
      | exact frC_wfA (by norm_num) (by norm_num)
      | exact (by decide : (1 : Nat) < 2 ^ 16)
  · rw [tailC_big (by omega)]; exact trivial

theorem rtCapA_wf (i : Nat) : CapWfA (rtCapA i) := by
  unfold rtCapA
  split_ifs
  · exact ⟨by decide, by decide, by decide⟩
  · exact (by decide : (1 : Nat) < 2 ^ 16)
  · refine ⟨by decide, by decide, by decide, ?_⟩
    rw [pbSmallA]
    exact spNoOvA_of (by rw [bwv_val (n := IPb) (by norm_num)]; norm_num)
      (by rw [bwv_val (n := IPb) (by norm_num)]; norm_num)
  · exact trivial

/-- (gen 18) A user address below `USER_TOP` is `VaOkE` (`CapValidA`'s frame arm at the root task's frames). -/
theorem vaOk_lowA {n : Nat} (h : n ≤ 0x7fffffffffff) : VaOkE (bwv n) :=
  Or.inl (by rw [bwv_val (by omega)]; exact h)

/-- **The root caps name `th`'s objects** (`CapValidA`): the root CNode cap and the thread cap; (gen 18) the root
task's mapped frames are at user addresses. -/
theorem capOf_validA {th : TypedHeapA} (hRR : th (bwv RRb) = some (.cnode 13)) (hRT : th (bwv RTb) = some .tcb)
    (nc i : Nat) : CapValidA th (capOf nc i) := by
  unfold capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]
    interval_cases i <;> first | exact trivial | exact ⟨hRR, by decide⟩ | exact hRT | exact fun h => absurd h (by decide) | exact fun _ _ => vaOk_lowA (by norm_num)
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]; exact trivial
  rw [slotC_hi (by omega)]
  generalize i - (16 + nc) = k
  by_cases h3 : k < 37
  · interval_cases k <;> first | exact trivial | exact fun h => absurd h (by decide) | exact fun _ _ => vaOk_lowA (by norm_num)
  · rw [tailC_big (by omega)]; exact trivial

theorem rtCapA_valid {th : TypedHeapA} (hRR : th (bwv RRb) = some (.cnode 13)) (i : Nat) :
    CapValidA th (rtCapA i) := by
  unfold rtCapA
  split_ifs
  · exact ⟨hRR, by decide⟩
  all_goals first | exact trivial | exact fun h => absurd h (by decide)

/-! ## The typed heap's objects -/

section heap
variable {kb ib : U64} {nc : Nat}

theorem w1ThA_cases {p : U64} {k : ObjKindA} (h : w1ThA kb ib nc p = some k) :
    (p = bwv RRb ∧ k = .cnode 13) ∨ (p = bwv RTb ∧ k = .tcb) ∨ (FrPg p.val ∧ k = .other 4096) ∨
      bootThA kb ib nc p = some k := by
  unfold w1ThA at h
  split_ifs at h with h1 h2 h3
  · cases h; exact Or.inl ⟨h1, rfl⟩
  · cases h; exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · cases h; exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rt_ne_rrA : bwv RTb ≠ bwv RRb := fun e => by
  have := congrArg UScalar.val e; rw [vRT, vRR] at this; omega

theorem w1ThA_rr : w1ThA kb ib nc (bwv RRb) = some (.cnode 13) := by unfold w1ThA; rw [if_pos rfl]

theorem w1ThA_rt : w1ThA kb ib nc (bwv RTb) = some .tcb := by
  unfold w1ThA; rw [if_neg rt_ne_rrA, if_pos rfl]

theorem ip_ne_rrA : bwv IPb ≠ bwv RRb := fun e => by
  have := congrArg UScalar.val e; rw [vIP, vRR] at this; omega

theorem ip_ne_rtA : bwv IPb ≠ bwv RTb := fun e => by
  have := congrArg UScalar.val e; rw [vIP, vRT] at this; omega

theorem w1ThA_fr {p : U64} (h : FrPg p.val) : w1ThA kb ib nc p = some (.other 4096) := by
  have h' := h
  unfold FrPg at h'
  unfold w1ThA
  rw [if_neg (fun e => by rw [e, vRR] at h'; omega), if_neg (fun e => by rw [e, vRT] at h'; omega), if_pos h]

theorem w1ThA_ip : w1ThA kb ib nc (bwv IPb) = some (.other 4096) :=
  w1ThA_fr (by unfold FrPg; exact Or.inr (Or.inl vIP))

theorem w1ThA_old {p : U64} (h : p.val < RRb) : w1ThA kb ib nc p = bootThA kb ib nc p := by
  unfold w1ThA
  rw [if_neg (fun e => by rw [e, vRR] at h; omega), if_neg (fun e => by rw [e, vRT] at h; omega),
    if_neg (fun e => by unfold FrPg at e; omega)]

theorem sp_ne_rrA {p : U64} (h : p.val ≠ RRb) : specPtr p ≠ specPtr (bwv RRb) := fun e => by
  have := congrArg UScalar.val (specPtr_inj e); rw [vRR] at this; exact h this

variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
include hL hK P

/-- `w0`'s objects lie below the root-server block. -/
theorem bootTh_ltA {p : U64} {k : ObjKindA} (h : bootThA kb ib nc p = some k) :
    p.val + k.size ≤ RRb ∧ 0 < k.size := by
  have h1 := P.ibR; have h2 := P.kbR
  rcases bootTh_loc hL hK h with ⟨c, hc, -, hv, -, hs⟩ | ⟨-, i, hi, hv, -, hs⟩ <;> rw [hs] <;>
    exact ⟨by omega, by omega⟩

/-- **The slots of `w1ThA` are A64 P1's `w1OS`.** -/
theorem w1OS_eqA : {a | IsSlotA (w1ThA kb ib nc) a} = w1OS kb ib nc := by
  ext x
  constructor
  · rintro ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩
    · rcases w1ThA_cases hr with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | hb
      · obtain rfl : r = 13 := ObjKindA.cnode.inj e
        norm_num at hi
        refine Or.inr ⟨i, hi, ?_⟩
        rw [slotAddrA_valN (by rw [vRR]; omega), vRR]
      · cases e
      · cases e
      · have hm : slotAddrA (specPtr p) (BitVec.ofNat 64 i) ∈ {a | IsSlotA (bootThA kb ib nc) a} :=
          ⟨p, Or.inl ⟨r, hb, i, hi, rfl⟩⟩
        rw [bootOS_eq hL hK] at hm
        exact Or.inl (Or.inl hm)
    · rcases w1ThA_cases ht with ⟨-, e⟩ | ⟨rfl, -⟩ | ⟨-, e⟩ | hb
      · cases e
      · unfold tcbSlotsA at hi
        refine Or.inl (Or.inr ⟨bwv i, by rw [bwv_val (n := i) (by omega)]; exact hi, ?_⟩)
        apply UScalar.eq_of_val_eq
        rw [slotAddrA_val (by rw [vRT]; omega), slotIdx_val (by rw [vRT]; norm_num)
          (by rw [bwv_val (n := i) (by omega)]; exact hi), bwv_val (n := i) (by omega), vRT]
      · cases e
      · have hm : slotAddrA (specPtr p) (BitVec.ofNat 64 i) ∈ {a | IsSlotA (bootThA kb ib nc) a} :=
          ⟨p, Or.inr ⟨hb, i, hi, rfl⟩⟩
        rw [bootOS_eq hL hK] at hm
        exact Or.inl (Or.inl hm)
  · rintro ((hb | ⟨i, hi, rfl⟩) | ⟨i, hi, hx⟩)
    · have hm : x ∈ {a | IsSlotA (bootThA kb ib nc) a} := by rw [bootOS_eq hL hK]; exact hb
      obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hm
      · exact ⟨p, Or.inl ⟨r, by rw [w1ThA_old (by have := bootTh_ltA hL hK P hr; omega)]; exact hr, i, hi, rfl⟩⟩
      · exact ⟨p, Or.inr ⟨by rw [w1ThA_old (by have := bootTh_ltA hL hK P ht; omega)]; exact ht, i, hi, rfl⟩⟩
    · refine ⟨bwv RTb, Or.inr ⟨w1ThA_rt, i.val, hi, ?_⟩⟩
      apply UScalar.eq_of_val_eq
      rw [slotAddrA_val (by rw [vRT]; omega), slotIdx_val (by rw [vRT]; norm_num) hi, vRT]
    · refine ⟨bwv RRb, Or.inl ⟨13, w1ThA_rr, i, by norm_num; exact hi, ?_⟩⟩
      apply UScalar.eq_of_val_eq
      rw [slotAddrA_valN (by rw [vRR]; omega), vRR, hx]

/-- A slot of `w0`'s objects is a `bootOS` slot. -/
theorem w1_bootOSA {y : U64} (hy : IsSlotA (bootThA kb ib nc) y) : y ∈ bootOS kb ib nc := by
  have hm : y ∈ {a | IsSlotA (bootThA kb ib nc) a} := hy
  rwa [bootOS_eq hL hK] at hm

/-- **`PlaceA` at `w1`.** -/
theorem w1_placeA : PlaceA (w1ThA kb ib nc) kb := by
  have hB : PlaceA (bootThA kb ib nc) kb :=
    boot_place hL (bootWordsA_w0 (r := 0#u64) (now := 0#u64) (mt := 0#u64) P.w0 hL.scOff hK.scOff)
  have s18 : (ObjKindA.cnode 13).size = 262144 := rfl
  have s12 : ObjKindA.tcb.size = 4096 := rfl
  have sip : (ObjKindA.other 4096).size = 4096 := rfl
  have r3 := vIP
  have r1 := vRR
  have r2 := vRT
  have hf : ksSizeA = 788736 := rfl
  have k1 := P.kbR
  have k2 := hK.fit
  refine ⟨fun p k h => ?_, fun p k h => ?_, fun p q kp kq hp hq hne => ?_, fun p k h hn => ?_, fun i hi => ?_,
    fun p k h => ?_⟩
  · rcases w1ThA_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hF, rfl⟩ | hb
    · rw [s18, r1]
    · rw [s12, r2]
    · rw [sip]; unfold FrPg at hF; omega
    · exact hB.align p k hb
  · rcases w1ThA_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hF, rfl⟩ | hb
    · rw [s18, r1]; norm_num
    · rw [s12, r2]; norm_num
    · have eB := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
      rw [sip]; unfold FrPg at hF; omega
    · exact hB.fit p k hb
  · have hne' : p.val ≠ q.val := fun h => hne (UScalar.eq_of_val_eq h)
    rcases w1ThA_cases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hF, rfl⟩ | hp' <;>
      rcases w1ThA_cases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hG, rfl⟩ | hq'
    all_goals (try unfold FrPg at *)
    all_goals first
      | exact absurd rfl hne
      | omega
      | exact hB.apart p q kp kq hp' hq' hne
      | (have := bootTh_ltA hL hK P hq'; omega)
      | (have := bootTh_ltA hL hK P hp'; omega)
  · rcases w1ThA_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hF, rfl⟩ | hb
    · omega
    · omega
    · unfold FrPg at hF; omega
    · exact hB.ks p k hb hn
  · rw [w1ThA_old (by rw [irqSlotA_val hK.fit hi]; omega)]
    exact hB.irq i hi
  · have h0 : (0#u64 : U64).val = 0 := rfl
    rcases w1ThA_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hF, rfl⟩ | hb
    · intro e; have := congrArg UScalar.val e; rw [r1, h0] at this; omega
    · intro e; have := congrArg UScalar.val e; rw [r2, h0] at this; omega
    · intro e; have := congrArg UScalar.val e; rw [h0] at this; unfold FrPg at hF; omega
    · exact hB.nz p k hb

end heap

/-! ## The memory at the slots -/

theorem aligned_wa8 {y : U64} (hy : y.val % 8 = 0) : Aligned (wa y 8#u64) := by
  show (wa y 8#u64).val % 8 = 0
  have h := y.hBounds
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, UScalar.size] at h ⊢
  omega

theorem aligned_wa24 {y : U64} (hy : y.val % 8 = 0) : Aligned (wa y 24#u64) := by
  show (wa y 24#u64).val % 8 = 0
  have h := y.hBounds
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, UScalar.size] at h ⊢
  omega

/-- **A cap word-pair at an aligned address reads the same from `w1M` and from the store `w1S`** (the store keeps only aligned
words). -/
theorem capAtA_w1S {kb ib : U64} {nc : Nat} {r now mt sl : U64} {uw : U64 → U64} (y : U64) (hy : y.val % 8 = 0) :
    capAtA (w1M kb ib nc r now mt sl uw) y = capA bst (w1S kb ib nc r now mt sl uw) y := by
  rw [capA_w, w1S_m hy, w1S_m (aligned_wa8 hy)]
  rfl

/-- **`capAtA` over the boot memory is `capA` at the boot store state** (every address: `bootS_mem`). -/
theorem capAtA_bootS {kb ib : U64} {nc : Nat} {r now mt : U64} (P : BootLay kb ib nc) (y : U64) :
    capAtA (bootM kb ib nc r now mt) y = capA bst (bootS kb ib nc r now mt) y := by
  rw [capA_w]
  show CapRt.decodeF (bootM kb ib nc r now mt y).bv (bootM kb ib nc r now mt (wa y 8#u64)).bv =
    CapRt.decodeF ((bootS kb ib nc r now mt).m y).bv ((bootS kb ib nc r now mt).m (wa y 8#u64)).bv
  rw [← bootS_mem P y, ← bootS_mem P (wa y 8#u64)]
  rfl

/-- **A slot of `w1OS` is 8-aligned.** -/
theorem w1OS_al {kb ib : U64} {nc : Nat} (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ w1OS kb ib nc) :
    x.val % 8 = 0 := by
  have h0 := P.w0.ib4k
  have h1 := P.w0.kb64
  rcases w1OS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩ <;> omega

section mem
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

/-- A `w0` slot's `NEXT` word is still zero at `w1`. -/
theorem w1_rev0A {y : U64} (hy : y ∈ bootOS kb ib nc) : w1M kb ib nc r now mt sl uw (wa y 24#u64) = 0#u64 := by
  have hw := P.w0.ibw
  have hk := P.w0.kbw
  rcases bootOS_val P.w0 hy with ⟨t, c, i, -, hc, et, hi, -, ey⟩ | ⟨j, hj, -, ey⟩
  · have hv : (wa y 24#u64).val = ib.val + c * 8192 + (i.val * 32 + 24) := by
      rw [wa_lit (show (24#u64 : U64).val = 24 from rfl) (by omega), ey, et]; omega
    rw [w1M_idle P (by omega) (by omega) (by omega), tcbV P.w0 hc (o := i.val * 32 + 24) (by omega) hv]
    exact tcbW_zero ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have hv : (wa y 24#u64).val = kb.val + (43232 + 32 * j.val + 24) := by
      rw [wa_lit (show (24#u64 : U64).val = 24 from rfl) (by omega), ey]; omega
    rw [w1M_ksOld P (o := 43232 + 32 * j.val + 24) (by omega) hv (by omega) (by omega) (by omega)]
    exact bootM_irqZ P.w0 (by omega) (by omega) hv

theorem w1_revBootA {y : U64} (hy : y ∈ bootOS kb ib nc) : revA (w1M kb ib nc r now mt sl uw) y = false := by
  unfold revA; rw [w1_rev0A P hy]; first | decide | rfl | simp

/-- **A root CNode slot by index**: its number, its address and its cap. -/
theorem rr_capA {idx : List Bool} (hl : idx.length = 13) :
    blvA idx < 8192 ∧ slotAddrA (specPtr (bwv RRb)) (Fl4SpecA64.ofBl idx) = rs (blvA idx) ∧
      capAtA (w1S kb ib nc r now mt sl uw).m (slotAddrA (specPtr (bwv RRb)) (Fl4SpecA64.ofBl idx)) =
        capOf nc (blvA idx) := by
  have hj : blvA idx < 8192 := by have := blvA_lt idx; rw [hl] at this; norm_num at this; exact this
  have ha : slotAddrA (specPtr (bwv RRb)) (Fl4SpecA64.ofBl idx) = rs (blvA idx) := by
    rw [ofBlA_eq (by omega)]
    apply UScalar.eq_of_val_eq
    rw [slotAddrA_valN (by rw [vRR]; omega), vRR, rs_val hj]
  refine ⟨hj, ha, ?_⟩
  rw [ha]
  exact cap_root P hj (rs_val hj)

omit P in
/-- A root TCB slot is A64-Boot's `slotIdx`. -/
theorem rtSlot_eqA {i : Nat} (hi : i < 7) :
    slotAddrA (specPtr (bwv RTb)) (BitVec.ofNat 64 i) = slotIdx (bwv RTb) (bwv i) := by
  apply UScalar.eq_of_val_eq
  rw [slotAddrA_val (by rw [vRT]; omega), slotIdx_val (by rw [vRT]; norm_num)
    (by rw [bwv_val (n := i) (by omega)]; exact hi), bwv_val (n := i) (by omega), vRT]

/-- **A root TCB slot's cap** (A64-Boot's `cap_rt`). -/
theorem rt_capA {i : Nat} (hi : i < tcbSlotsA) :
    capAtA (w1S kb ib nc r now mt sl uw).m (slotAddrA (specPtr (bwv RTb)) (BitVec.ofNat 64 i)) = rtCapA i := by
  unfold tcbSlotsA at hi
  have h2 := cap_rt (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := bwv i)
    (by rw [bwv_val (n := i) (by omega)]; exact hi)
  rw [bwv_val (n := i) (by omega)] at h2
  rw [rtSlot_eqA hi]
  exact h2

omit P in
theorem rtW_revA {i : Nat} (hi : i < 7) : rtW ib (i * 32 + 24) = 0#u64 := by
  interval_cases i <;> rfl

omit P in
theorem mdbR_revA (nc j : Nat) :
    ((mdbR nc j 24 &&& 281474976710656#u64) != 0#u64) = decide (cw0 nc j ≠ 0) := by
  unfold mdbR
  by_cases h : cw0 nc j = 0
  · rw [if_pos (Or.inr h), h]; decide
  · rw [if_neg (by omega), decide_eq_true h]
    split_ifs <;> decide

end mem

/-! ## The relations at `w1` -/

section rel
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} {σ : Fl4SpecA64.State Unit}
variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
include hL hK P

theorem w1_nullBootA {y : U64} (hy : IsSlotA (bootThA kb ib nc) y) :
    capAtA (w1S kb ib nc r now mt sl uw).m y = .Null :=
  cap_idle P (w1_bootOSA hL hK P hy)

/-- **`StateRelA` at `w1`** (module docstring). -/
theorem w1_stateRelA (C : W1CsA kb ib nc σ) :
    StateRelA (w1ThA kb ib nc) (w1S kb ib nc r now mt sl uw).m σ where
  cnode p r' h := by
    rcases w1ThA_cases h with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | hb
    · obtain rfl : r' = 13 := ObjKindA.cnode.inj e
      refine ⟨_, C.cn, rootCsA_wf nc, fun idx hl => ?_⟩
      obtain ⟨-, -, hc⟩ := rr_capA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hl
      refine ⟨absCapA (capOf nc (blvA idx)), by simp [rootCsA, hl], ?_⟩
      rw [hc]; exact CapRelA.of_abs (capOf_wfA nc _) rfl
    · cases e
    · cases e
    · rcases bootTh_loc hL hK hb with ⟨-, -, -, -, e, -⟩ | ⟨hn, -, -, -, e, -⟩
      · cases e
      · cases e
        refine ⟨_, C.irq p hn, emptyCnode_wf 0, fun idx hl => ?_⟩
        obtain rfl : idx = [] := List.eq_nil_of_length_eq_zero hl
        refine ⟨.nullCap, by simp [Fl4SpecA64.emptyCnode], ?_⟩
        rw [slotAddrA_nil, w1_nullBootA hL hK P ⟨p, Or.inl ⟨0, hb, 0, by norm_num, (slotAddrA_zero p).symm⟩⟩]
        exact CapRelA.null
  tcb t h := by
    rcases w1ThA_cases h with ⟨-, e⟩ | ⟨rfl, -⟩ | ⟨-, e⟩ | hb
    · cases e
    · obtain ⟨x, hx, hs⟩ := C.rt
      refine ⟨x, hx, fun i hi => ⟨_, hs i hi, ?_⟩⟩
      rw [rt_capA P hi]; exact CapRelA.of_abs (rtCapA_wf i) rfl
    · cases e
    · obtain ⟨c, hc, rfl⟩ := bootThA_tcb hL hK hb
      obtain ⟨x, hx, hs⟩ := C.idle c hc
      refine ⟨x, hx, fun i hi => ⟨_, hs i hi, ?_⟩⟩
      rw [w1_nullBootA hL hK P ⟨_, Or.inr ⟨hb, i, hi, rfl⟩⟩]; exact CapRelA.null

/-- **`is_original_cap` is the revocable bit at `w1`** (`CdtRelA.orig`). -/
theorem w1_origA (C : W1CsA kb ib nc σ) :
    ∀ x, AbsSlotA (w1ThA kb ib nc) x → σ.isOriginalCap x = revA (w1M kb ib nc r now mt sl uw) (cslotAddrA x) := by
  have hB : PlaceA (bootThA kb ib nc) kb :=
    boot_place hL (bootWordsA_w0 (r := 0#u64) (now := 0#u64) (mt := 0#u64) P.w0 hL.scOff hK.scOff)
  rintro ⟨q, idx⟩ ⟨p, e1, hcn | ⟨ht, i, hi, e2⟩⟩
  · simp only at e1
    subst e1
    rw [C.orig]
    show w1OrigA nc (specPtr p, idx) = revA (w1M kb ib nc r now mt sl uw) (slotAddrA (specPtr p) (Fl4SpecA64.ofBl idx))
    rcases w1ThA_cases hcn with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | hb
    · have hl : idx.length = 13 := ObjKindA.cnode.inj e
      obtain ⟨hj, ha, -⟩ := rr_capA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hl
      have e3 : w1M kb ib nc r now mt sl uw (wa (rs (blvA idx)) 24#u64) = mdbR nc (blvA idx) 24 := by
        have h24 : (24#u64 : U64).val = 24 := rfl
        have hv : (wa (rs (blvA idx)) 24#u64).val = RRb + (32 * blvA idx + 24) := by
          rw [wadd_val (by rw [rs_val hj, h24]; omega), rs_val hj, h24]; omega
        exact (w1S_m_val hv (by omega)).symm.trans (rs_md P hj (K := 24#u64) (k := 24) rfl (by omega) (by omega))
      rw [ha]
      unfold revA
      rw [e3, mdbR_revA]
      simp [w1OrigA, hl]
    · cases e
    · cases e
    · have hv := cn_slotV hB hb rfl
      have hm : slotAddrA (specPtr p) (Fl4SpecA64.ofBl idx) ∈ bootOS kb ib nc :=
        w1_bootOSA hL hK P ⟨p, Or.inl ⟨_, hb, blvA idx, hv.2.1, hv.1⟩⟩
      have hlt := bootTh_ltA hL hK P hb
      rw [w1_revBootA P hm]
      simp [w1OrigA, sp_ne_rrA (p := p) (by omega)]
  · simp only at e1 e2
    subst e1
    subst e2
    rw [C.orig]
    show w1OrigA nc (specPtr p, Fl4SpecA64.tcbCnodeIndex i) =
      revA (w1M kb ib nc r now mt sl uw) (slotAddrA (specPtr p) (Fl4SpecA64.ofBl (Fl4SpecA64.tcbCnodeIndex i)))
    have hi7 := hi
    unfold tcbSlotsA at hi7
    rw [ofBl_tcbIdx i (by omega)]
    rcases w1ThA_cases ht with ⟨-, e⟩ | ⟨rfl, -⟩ | ⟨-, e⟩ | hb
    · cases e
    · have e3 : w1M kb ib nc r now mt sl uw (wa (slotIdx (bwv RTb) (bwv i)) 24#u64) =
          rtW ib ((bwv i).val * 32 + 24) :=
        have h24 : (24#u64 : U64).val = 24 := rfl
        have hv : (wa (slotIdx (bwv RTb) (bwv i)) 24#u64).val = RTb + ((bwv i).val * 32 + 24) := by
          rw [wadd_val (by rw [slotRT (i := bwv i) (by rw [bwv_val (n := i) (by omega)]; exact hi7), h24, bwv_val (n := i) (by omega)]; omega),
            slotRT (i := bwv i) (by rw [bwv_val (n := i) (by omega)]; exact hi7), h24]; omega
        (w1S_m_val hv (by rw [bwv_val (n := i) (by omega)]; omega)).symm.trans
          (ts_w P (i := bwv i) (K := 24#u64) (k := 24) (by rw [bwv_val (n := i) (by omega)]; exact hi7) rfl (by omega))
      rw [bwv_val (n := i) (by omega), rtW_revA hi7] at e3
      rw [rtSlot_eqA hi7]
      unfold revA
      rw [e3]
      simp [w1OrigA, sp_ne_rrA (p := bwv RTb) (by rw [vRT]; omega)]
    · cases e
    · have hm : slotAddrA (specPtr p) (BitVec.ofNat 64 i) ∈ bootOS kb ib nc :=
        w1_bootOSA hL hK P ⟨p, Or.inr ⟨hb, i, hi, rfl⟩⟩
      have hlt := bootTh_ltA hL hK P hb
      rw [w1_revBootA P hm]
      simp [w1OrigA, sp_ne_rrA (p := p) (by omega)]

omit hL hK P in
theorem cslotAddr_rtA {i : Nat} (hi : i < 8) (u : U64) (hu : u.bv = BitVec.ofNat 64 i) :
    cslotAddrA (w1RtSlotA i) = ts u := by
  unfold cslotAddrA w1RtSlotA
  dsimp only
  rw [slotAddrA_sp, ofBl_tcbIdx i hi]
  apply eq_of_bv
  unfold ts slotIdx
  rw [core.num.U64.wrapping_add_bv_eq, core.num.U64.wrapping_mul_bv_eq, hu]
  rfl

omit hL hK P in
theorem cslotAddr_rt0A : cslotAddrA (w1RtSlotA 0) = ts 0#u64 := cslotAddr_rtA (by omega) _ rfl
omit hL hK P in
theorem cslotAddr_rt1A : cslotAddrA (w1RtSlotA 1) = ts 1#u64 := cslotAddr_rtA (by omega) _ rfl
omit hL hK P in
theorem cslotAddr_rt2A : cslotAddrA (w1RtSlotA 2) = ts 2#u64 := cslotAddr_rtA (by omega) _ rfl

omit hL hK P in
theorem bitsOfA_len' (x n : Nat) : (bitsOfA x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitsOfA, ih]

theorem cslotAddr_rrA {j : Nat} (hj : j < 8192) : cslotAddrA (w1RrSlotA j) = rs j := by
  have := (rr_capA (r := 0#u64) (now := 0#u64) (mt := 0#u64) (sl := 0#u64) (uw := fun _ => 0#u64) P (idx := bitsOfA j 13)
    (bitsOfA_len' j 13)).2.1
  have e : blvA (bitsOfA j 13) = j := by
    rw [blvA_bitsOfA]; exact Nat.mod_eq_of_lt (by norm_num; omega)
  rw [e] at this
  exact this

omit hL hK P in
/-- The root TCB slots `0..2` are abstract slots of `w1ThA`. -/
theorem w1RtSlotA_abs {i : Nat} (hi : i < 3) : AbsSlotA (w1ThA kb ib nc) (w1RtSlotA i) :=
  ⟨bwv RTb, rfl, Or.inr ⟨w1ThA_rt, i, by unfold tcbSlotsA; omega, rfl⟩⟩

omit hL hK P in
/-- Every root CNode slot is an abstract slot of `w1ThA`. -/
theorem w1RrSlotA_abs (j : Nat) : AbsSlotA (w1ThA kb ib nc) (w1RrSlotA j) :=
  ⟨bwv RRb, rfl, Or.inl (by simp only [w1RrSlotA, length_bitsOfA]; exact w1ThA_rr)⟩

/-- **`is_original_cap` at `w1`, read through the store `w1S`** (`w1_origA` through `capAtA_w1S`'s alignment: every slot address
of `w1ThA` is 8-aligned). -/
theorem w1_origS (C : W1CsA kb ib nc σ) :
    ∀ x, AbsSlotA (w1ThA kb ib nc) x →
      σ.isOriginalCap x = revA (bL.mem (w1S kb ib nc r now mt sl uw)) (cslotAddrA x) := by
  intro x hx
  rw [w1_origA hL hK P C x hx]
  have hs : cslotAddrA x ∈ w1OS kb ib nc := by
    rw [← w1OS_eqA hL hK P]; exact AbsSlotA.isSlot (w1_placeA hL hK P) hx
  have h0 := P.w0.ib4k
  have h1 := P.w0.kb64
  have hal : (cslotAddrA x).val % 8 = 0 := by
    rcases w1OS_val P hs with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩ <;> omega
  unfold revA
  show _ = ((((w1S kb ib nc r now mt sl uw).m (wa (cslotAddrA x) 24#u64)) &&& 281474976710656#u64) != 0#u64)
  rw [w1S_m (aligned_wa24 hal)]

/-- **`CdtRelA` at `w1`** (module docstring): A64-Boot's tree over the ghost `w1G nc` with the parent map `w1Par`. -/
theorem w1_cdtRelA (C : W1CsA kb ib nc σ) :
    CdtRelA (L := bL) bst (w1ThA kb ib nc) (w1S kb ib nc r now mt sl uw) σ ⟨w1G nc, w1Par⟩ where
  tree := by
    show TreeA bst {a | IsSlotA (w1ThA kb ib nc) a} (w1G nc) w1Par (w1S kb ib nc r now mt sl uw)
    rw [w1OS_eqA hL hK P]
    exact w1_treeA_par P
  cdt sl' hsl := by
    have hP := w1_placeA hL hK P
    change (σ.cdt sl').map cslotAddrA = w1Par (cslotAddrA sl')
    rw [C.cdt sl']
    unfold w1CdtA
    by_cases h0 : sl' = w1RtSlotA 0
    · rw [if_pos h0, h0, cslotAddr_rt0A, w1Par_ts0]; simp only [Option.map_some]; exact congrArg some (cslotAddr_rrA (j := 2) hL hK P (by omega))
    · by_cases h1 : sl' = w1RtSlotA 1
      · rw [if_neg h0, if_pos h1, h1, cslotAddr_rt1A, w1Par_ts1]; simp only [Option.map_some]; exact congrArg some (cslotAddr_rrA (j := 3) hL hK P (by omega))
      · by_cases h2 : sl' = w1RtSlotA 2
        · rw [if_neg h0, if_neg h1, if_pos h2, h2, cslotAddr_rt2A, w1Par_ts2]; simp only [Option.map_some]; exact congrArg some (cslotAddr_rrA (j := 10) hL hK P (by omega))
        · rw [if_neg h0, if_neg h1, if_neg h2]
          symm
          by_contra hne
          obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
          rcases w1Par_some_iff.1 hy with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
          · exact h0 (cslotAddrA_inj hP hsl (w1RtSlotA_abs (i := 0) (by omega)) (e.trans cslotAddr_rt0A.symm))
          · exact h1 (cslotAddrA_inj hP hsl (w1RtSlotA_abs (i := 1) (by omega)) (e.trans cslotAddr_rt1A.symm))
          · exact h2 (cslotAddrA_inj hP hsl (w1RtSlotA_abs (i := 2) (by omega)) (e.trans cslotAddr_rt2A.symm))
  cdt_slot x q h := by
    rw [C.cdt x] at h
    unfold w1CdtA at h
    by_cases h0 : x = w1RtSlotA 0
    · rw [if_pos h0] at h; obtain rfl := Option.some.inj h
      exact ⟨by rw [h0]; exact w1RtSlotA_abs (i := 0) (by omega), w1RrSlotA_abs _⟩
    · by_cases h1 : x = w1RtSlotA 1
      · rw [if_neg h0, if_pos h1] at h; obtain rfl := Option.some.inj h
        exact ⟨by rw [h1]; exact w1RtSlotA_abs (i := 1) (by omega), w1RrSlotA_abs _⟩
      · by_cases h2 : x = w1RtSlotA 2
        · rw [if_neg h0, if_neg h1, if_pos h2] at h; obtain rfl := Option.some.inj h
          exact ⟨by rw [h2]; exact w1RtSlotA_abs (i := 2) (by omega), w1RrSlotA_abs _⟩
        · rw [if_neg h0, if_neg h1, if_neg h2] at h; cases h
  orig := w1_origS hL hK P C
  par_slot a b e := by
    rcases w1Par_some_iff.1 e with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, w1RtSlotA_abs (i := 0) (by omega), cslotAddr_rt0A⟩
    · exact ⟨_, w1RtSlotA_abs (i := 1) (by omega), cslotAddr_rt1A⟩
    · exact ⟨_, w1RtSlotA_abs (i := 2) (by omega), cslotAddr_rt2A⟩
  prev a p e := (w1_mdbInvA P).orig a p e


/-- **Every slot's CNode / thread cap names a `w1ThA` object at `w1`** (`JAtZA.cv`). -/
theorem w1_cvA : ∀ y, IsSlotA (w1ThA kb ib nc) y →
    CapValidA (w1ThA kb ib nc) (capAtA (w1S kb ib nc r now mt sl uw).m y) := by
  intro y hy
  have hy' : y ∈ w1OS kb ib nc := by rw [← w1OS_eqA hL hK P]; exact hy
  show CapValidA _ (capA bst (w1S kb ib nc r now mt sl uw) y)
  rcases w1_capS P hy' with e | ⟨i, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨i, -, -, -, e⟩ <;> rw [e]
  · exact trivial
  · exact capOf_validA w1ThA_rr w1ThA_rt nc i
  · exact capOf_validA w1ThA_rr w1ThA_rt nc 2
  · exact capOf_validA w1ThA_rr w1ThA_rt nc 3
  · exact fun h => absurd h (by decide)
  · exact trivial

end rel

end

end Fl4ProofsA64.P3
