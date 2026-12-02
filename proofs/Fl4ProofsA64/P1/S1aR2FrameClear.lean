/-
P1 (aarch64): Unmap clears every active leaf backed by its invoked frame.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FrameUnmapWalk
import Fl4ProofsA64.P1.S1aR2MapRoots

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add
local notation "ws" => core.num.U64.wrapping_sub

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {s : S}
  {A : Type _} {ar : machine.Arch A}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {n tag asid addr va ptr shift : U64} {sz : capability.FrameSize}

private theorem vspace.unmap_root.native {raw : U64} (active : ActiveAsidRoot st Pp s asid raw)
    (kind : raw &&& 3#u64 = 0#u64) : vspace.unmap_root st s asid = ok (some (raw, false)) := by
  unfold vspace.unmap_root
  simp only [active.find, bind_ok, lift, vspace.ROOT_TAG, vspace.ROOT_S1, kind, ite_true]

private theorem vspace.unmap_root.high {raw : U64} (active : ActiveAsidRoot st Pp s asid raw)
    (kind : raw &&& 3#u64 = 2#u64) : vspace.unmap_root st s asid = ok (some (raw &&& ~~~3#u64, true)) := by
  unfold vspace.unmap_root
  simp only [active.find, bind_ok, lift, vspace.ROOT_TAG, vspace.ROOT_S1, vspace.ROOT_HIGH, kind,
    show (2#u64 : U64) ≠ 0#u64 by decide, ite_false, ite_true]

private theorem ept.find.ofActive {raw : U64} (active : ActiveAsidRoot st Pp s asid raw)
    (kind : raw &&& 3#u64 = 1#u64) : ept.find st s asid = ok (.Ok (raw &&& ~~~3#u64)) := by
  unfold ept.find
  rw [active.find, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, vspace.ROOT_TAG, vspace.ROOT_S2, kind]
  rfl

private theorem vspace.unmap_page.atSlot {root : U64} {high : Bool}
    (hA : P0.ArchTotal ar) (a : A)
    (rootOk : vspace.unmap_root st s asid = ok (some (root, high)))
    (walk : vspace.lookup_pt_slot st s root va ⦃ lu => lu.shift = shift ∧ lu.slot = addr ⦄)
    (size : sz.bits = ok shift) (valid : s1aLeafValid (L.mem s addr) shift.val)
    (target : s1aLeafTarget (L.mem s addr) shift.val = ptr) (aligned : Aligned addr) :
    vspace.unmap_page st ar s a sz asid va ptr ⦃ r => L.mem r.1 addr = 0#u64 ⦄ := by
  unfold vspace.unmap_page
  rw [rootOk, bind_ok]
  refine WP.spec_bind walk fun lu ⟨sh, loc⟩ => ?_
  rw [show vspace.page_shift sz = ok shift from size, bind_ok, sh, loc]
  have noDiff : (shift != shift) = false := by simp
  simp only [noDiff, Bool.false_eq_true, ite_false]
  rw [L.read_eq, bind_ok]
  refine WP.spec_bind (vspace.is_page.exact (L.mem s addr) shift) fun validBit iff => ?_
  rw [iff.mpr valid]
  simp only [ite_true, vspace.page_base.exact size target, eq_of_spec_fd (paddr_spec ptr), bind_ok]
  have same : (ws ptr layout.PPTR_BASE != ws ptr layout.PPTR_BASE) = false := by simp
  simp only [same, Bool.false_eq_true, ite_false]
  refine WP.spec_bind (LawfulStore.write_spec s addr 0#u64) fun q eq => ?_
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine WP.spec_bind (hA.invalidate_high_page a va) fun a' _ => ?_
    exact (WP.spec_ok _).2 (eq.symm ▸ L.mem_wr_same aligned)
  · refine WP.spec_bind (hA.invalidate_page a asid va) fun a' _ => ?_
    exact (WP.spec_ok _).2 (eq.symm ▸ L.mem_wr_same aligned)

private theorem S1aSlotAt.stage1Address
    (atSlot : S1aSlotAt st Pp n s tag asid va.val shift.val addr) :
    (tag = 0#u64 → va.val < 2 ^ 47) ∧
    (tag = 2#u64 → fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ va.val ∧ va.val < fl4_abi.consts.HIGH_VSPACE_TOP.val) := by
  obtain ⟨p, base, o, path, width, align, loc, bAligned, lo, hi, region⟩ := atSlot.entry
  change base + o.val / 8 * 2 ^ shift.val ≤ va.val at lo
  change va.val < base + o.val / 8 * 2 ^ shift.val + 2 ^ shift.val at hi
  constructor
  · intro kind
    rw [kind] at region
    change base + o.val / 8 * 2 ^ shift.val + 2 ^ shift.val ≤ fl4_abi.consts.USER_TOP.val + 1 at region
    rw [P0.Consts.fl4_abi.consts.USER_TOP.val_eq] at region
    omega
  · intro kind
    rw [kind] at region
    change fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ base + o.val / 8 * 2 ^ shift.val ∧
      base + o.val / 8 * 2 ^ shift.val + 2 ^ shift.val ≤ fl4_abi.consts.HIGH_VSPACE_TOP.val at region
    exact ⟨le_trans region.1 lo, lt_of_lt_of_le hi region.2⟩

set_option maxHeartbeats 3600000 in
/-- A Stage-1 frame that backs an active leaf causes that leaf to be zeroed,
whether its root is native or HighVSpace. -/
theorem vspace.unmap_page.clearsActiveLeaf (hA : P0.ArchTotal ar) (a : A)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (stage : tag = 0#u64 ∨ tag = 2#u64)
    (atSlot : S1aSlotAt st Pp n s tag asid va.val shift.val addr)
    (size : sz.bits = ok shift) (valid : s1aLeafValid (L.mem s addr) shift.val)
    (target : s1aLeafTarget (L.mem s addr) shift.val = ptr) (aligned : Aligned addr) :
    vspace.unmap_page st ar s a sz asid va ptr ⦃ r => L.mem r.1 addr = 0#u64 ⦄ := by
  obtain ⟨_, _, _, path, _⟩ := atSlot.entry
  obtain ⟨raw, active, rootTag⟩ := path.rootEntry
  obtain ⟨lowWindow, highWindow⟩ := atSlot.stage1Address
  rcases stage with rfl | rfl
  · refine vspace.unmap_page.atSlot hA a (vspace.unmap_root.native active rootTag) ?_ size valid target aligned
    refine WP.spec_mono (vspace.lookup_pt_slot.nativeStop (n := n) raw va (.native active rootTag) (lowWindow rfl)) ?_
    intro lu ⟨slot, stop⟩
    obtain ⟨eq, loc⟩ := atSlot.leafStop slot valid stop
    exact ⟨UScalar.eq_of_val_eq eq.symm, loc.symm⟩
  · obtain ⟨x, hx, cap⟩ := h.core.root.backed asid raw active
    rw [rootTag] at cap
    rcases cap with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
    · cases bad
    · cases bad
    let root := raw &&& ~~~3#u64
    have header := h.highHeaders x hx root true asid cap
    have ⟨lower, upper⟩ := highWindow rfl
    refine vspace.unmap_page.atSlot hA a (vspace.unmap_root.high active rootTag) ?_ size valid target aligned
    refine WP.spec_mono (vspace.lookup_pt_slot.highStop (n := n) root va header (.high active rootTag header) lower upper) ?_
    intro lu ⟨slot, stop⟩
    obtain ⟨eq, loc⟩ := atSlot.leafStop slot valid stop
    exact ⟨UScalar.eq_of_val_eq eq.symm, loc.symm⟩

set_option maxHeartbeats 2400000 in
/-- Stage-2 Unmap zeroes a backed active leaf at the hardware-normalized IPA. -/
theorem ept.unmap.clearsActiveLeaf (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (a : A)
    (atSlot : S1aSlotAt st Pp hPl.ipa s 1#u64 asid (s1aCapAddress 1#u64 hPl.ipa va) shift.val addr)
    (size : sz.bits = ok shift) (valid : s1aLeafValid (L.mem s addr) shift.val)
    (target : s1aLeafTarget (L.mem s addr) shift.val = ptr) (aligned : Aligned addr) :
    ept.unmap st ar s a asid va ptr shift false ⦃ r => L.mem r.1 addr = 0#u64 ⦄ := by
  obtain ⟨_, _, _, path, _⟩ := atSlot.entry
  obtain ⟨raw, active, rootTag⟩ := path.rootEntry
  unfold ept.unmap
  rw [ept.find.ofActive active rootTag, bind_ok, hPl.ipa_eq a]
  dsimp only
  rw [bind_ok]
  refine WP.spec_bind (ept.lookup_slot.exactStop (n := hPl.ipa) _ va (.stage2 active rootTag)) fun lu ⟨slot, stop⟩ => ?_
  obtain ⟨valEq, loc⟩ := atSlot.leafStop slot valid stop
  have sh : lu.shift = shift := UScalar.eq_of_val_eq valEq.symm
  rw [sh, ← loc]
  have noDiff : (shift != shift) = false := by simp
  simp only [noDiff, Bool.false_eq_true, ite_false]
  rw [L.read_eq, bind_ok]
  refine WP.spec_bind (ept.is_leaf.exact (L.mem s addr) shift) fun validBit iff => ?_
  rw [iff.mpr valid]
  simp only [ite_true, ept.leaf_base.exact size target, eq_of_spec_fd (paddr_spec ptr), bind_ok]
  have same : (ws ptr layout.PPTR_BASE != ws ptr layout.PPTR_BASE) = false := by simp
  simp only [same, Bool.false_eq_true, ite_false]
  refine WP.spec_bind (LawfulStore.write_spec s addr 0#u64) fun q eq => ?_
  refine WP.spec_bind (hA.invalidate_stage2_page a asid va) fun a' _ => ?_
  exact (WP.spec_ok _).2 (eq.symm ▸ L.mem_wr_same aligned)

end Fl4ProofsA64.P1.W7.R.ST
