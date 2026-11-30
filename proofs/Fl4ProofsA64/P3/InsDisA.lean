/-
P3 (aarch64, A64-P3 S3 gen 7, ruling 12:26Z item 2): **the call-site discharges of `cap_insert_jA`'s case
hypotheses** `hub` / `hsib` / `hno` (`CapObjOkA`) / `CapOkA` — the A64 counterpart of x86's `MdbInv.sib`
(`P3/MdbInvIns`) and of the discharges at x86's `cap_insert` call sites (`TcbCaps`, `CtlIns`, `UntypedUtFull`).

* The invariant is **`CdtRelA.prev`** (`P3/StateRelA`, gen 7; x86 `MdbInv.orig`): every ghost parent's slot has its
  revocable bit set; spec side `SpecPOA` / `CdtRelA.po` (every `cdt` parent is an original cap). It is a field of
  the CDT relation, so `JAtZAX` carries it; it is kept by `CdtRelA.removeA` / `moveA` / `swapA` / `insertA` (hence
  across all five CSpace leaves: `empty_slot_jA`, `cap_move_jA`, `cap_swap_jA`, `cap_swap_for_delete_jA`,
  `cap_insert_jA`) and holds at `w0` (`CdtRelA.empty`, no parent).
* **`CdtRelA.origOfDesc`** (x86 `MdbInv.sib`'s core, `orig`): a slot with a descendant is an original cap.
* **`insBA_of_orig`**: from an original source, `insBA` is `should_be_parent_of` at `original = true`;
  **`derivA_of`** proves that from l4v's `same_region_as` of the two caps and the badge relation (a badged source's
  copy keeps the badge; x86 `hsh` / `hbd`, stated on the spec caps); the arch part holds as `absCapA` makes no SGI /
  SMC cap.
* **`hsib_ofA`** (x86 `MdbInv.sib`): in the sibling case the source has no descendants. **`hub_ofA`**: an untyped
  source makes `dest` its child (A64 P1's `UtRev` in `SysL`: untyped slots are revocable, so original).
* **`CapObjOkA.of_shapeA`** (gen 9; gen 7's `of_kindA`): a cap of the source's shape names counted objects (from
  `JAtZAX.capObj`), including (gen 9) a CNode / thread cap naming a CNode of its radix / a TCB of `th` (`CapValidA`).
* `NodeOffA` / `NodeOffA.of_ctOff` (A64 P1's `CtOff` in `SysL`, slot 0) / `.of_shapeA`, **`offNode_ofA`** (a pointer
  off FL4's IRQ-node slots is off the spec's IRQ node, `IrqRelA.node`), **`capOk_insA`** (`CapOkA` for the
  destination: off the IRQ node or an IRQ cap, and the new cap names no IRQ-node CNode).
* **`cap_insert_dA`**: `cap_insert_jA` with `hub`, `hsib`, `hno` and `CapOkA` discharged from `JEntA`, the spec
  caps' `same_region_as`, the badge relation, the kind (`kindA`) and the destination off the IRQ node (or an IRQ
  cap): S4's call sites owe no `cap_insert` debt beyond these decode-path facts and the leaf's own `hk` / `CapWfA`
  (x86 parity, ruling 12:26Z item 3), `hut` (`ensure_no_children`) and P1's tree facts.

* (gen 8, ruling 12:48Z item 2) **`same_region_as` from the shape** (x86 `MdbSem.shape` / `srB_spec_self`): `shapeA`
  (the fields `same_region_as` ignores reset), `NoOvA` (an untyped's / frame's range does not wrap, as the spec
  states it) with **`noOvA_of`** (from A64 P1's `UtInvA.reg` and `EncWf`; `nowrapA`, `fbitsA`, `pbfsA`), and
  **`srA_shape`**: `shapeA d = shapeA c` ⇒ `same_region_as (absCapA c) (absCapA d)` for a non-null, non-zombie,
  `CapWfA` source with `NoOvA`. `cap_insert_dA` (statement changed) now takes `hsh : shapeA nc = shapeA src_cap`
  and `hz` (source not a zombie) instead of `hsr`, and any `AbsSlotA` source / destination (gen 8, TCB slots);
  `capOk_insA` takes any destination slot.
* (gen 9, ruling 13:20Z item 1) `cap_insert_dA` (statement changed): **`hkd` (`kindA nc = kindA src`) removed** —
  `hno` and `NodeOffA` now follow from `hsh` (`CapObjOkA.of_shapeA`, `NodeOffA.of_shapeA`); the decode call sites
  supply `hsh`, `hz`, `hbd`, `hdo` (+ the leaf's `hk`, `hwf`, `hw`, `hut`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.InsertA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

/-! ## The sibling fact (x86 `MdbInv.sib`) -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **A slot with a descendant is an original cap** (x86 `MdbInv.sib`'s core: `MdbInv.orig`). -/
theorem CdtRelA.origOfDesc {th : TypedHeapA} {s : S} {σ : State Unit} {G : MdbGhostA}
    (hC : CdtRelA st th s σ G) {src : CslotPtr} (hs : AbsSlotA th src) {y : U64}
    (hy : Fl4Proofs.P3.Mdb.Desc G.par y (cslotAddrA src)) : σ.isOriginalCap src = true := by
  obtain ⟨z, -, hz⟩ := Relation.TransGen.tail'_iff.1 hy
  rw [hC.orig src hs]
  exact hC.prev _ _ hz

open Classical in
/-- From an original source, `insBA` is l4v's parent test at `original = true`. -/
theorem insBA_of_orig {σ : State Unit} {src : CslotPtr} {a asc : Fl4SpecA64.Cap}
    (ho : σ.isOriginalCap src = true)
    (hd : Fl4SpecA64.shouldBeParentOf asc true a (decide (Fl4SpecA64.isCapRevocable a asc))) :
    insBA σ src a asc = true := by
  unfold insBA
  exact decide_eq_true (by rw [ho]; exact hd)

open Classical in
/-- **The sibling case leaves the source childless** (x86 `MdbInv.sib`, `hsib` of `cap_insert_jA`). -/
theorem hsib_ofA {th : TypedHeapA} {s : S} {σ : State Unit} {G : MdbGhostA} (hC : CdtRelA st th s σ G)
    {src : CslotPtr} (hs : AbsSlotA th src) {a asc : Fl4SpecA64.Cap}
    (hd : Fl4SpecA64.shouldBeParentOf asc true a (decide (Fl4SpecA64.isCapRevocable a asc))) :
    insBA σ src a asc = false → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc G.par y (cslotAddrA src) := by
  intro hb y hy
  rw [insBA_of_orig (hC.origOfDesc hs hy) hd] at hb
  cases hb

/-- A64 P1's `revocable` read as `revA`. -/
theorem revA_of_revocableA {s : S} {u : U64} (h : obj.Slot.revocable st u s = ok true) : revA (L.mem s) u = true := by
  rw [revocable_eqA] at h
  have e : (281474976710656#u64 : U64) = RVB := rfl
  unfold revA; rw [e]; exact okinj h

end

/-! ## The parent test from the spec caps -/

open Classical in
/-- **l4v's parent test at an original source** from `same_region_as` and the badge relation (x86 `sbp_eq` with
`isPF_self` / `isPF_child`): the arch part holds as `absCapA` makes no SGI / SMC cap. -/
theorem derivA_of (c d : capability.Cap) (hsr : Fl4SpecA64.sameRegionAs (absCapA c) (absCapA d))
    (hbd : ∀ r b rs, (absCapA c = .endpointCap r b rs ∨ absCapA c = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA d) = b) :
    Fl4SpecA64.shouldBeParentOf (absCapA c) true (absCapA d)
      (decide (Fl4SpecA64.isCapRevocable (absCapA d) (absCapA c))) := by
  refine ⟨rfl, hsr, ?_⟩
  cases c with
  | Endpoint p b s r g gr =>
    intro hb
    have e := hbd _ _ _ (Or.inl rfl) hb
    refine ⟨e, ?_⟩
    have hd : Fl4SpecA64.isEpCap (absCapA d) = true := hsr.1
    cases d <;> simp only [absCapA, Fl4SpecA64.isEpCap, Bool.false_eq_true] at hd
    simp only [absCapA, Fl4SpecA64.capEpBadge] at e
    simp [absCapA, Fl4SpecA64.isCapRevocable, Fl4SpecA64.capEpBadge, e]
  | Notification p b s r =>
    intro hb
    have e := hbd _ _ _ (Or.inr rfl) hb
    refine ⟨e, ?_⟩
    have hd : Fl4SpecA64.isNtfnCap (absCapA d) = true := hsr.1
    cases d <;> simp only [absCapA, Fl4SpecA64.isNtfnCap, Bool.false_eq_true] at hd
    simp only [absCapA, Fl4SpecA64.capEpBadge] at e
    simp [absCapA, Fl4SpecA64.isCapRevocable, Fl4SpecA64.capEpBadge, e]
  | _ => first | trivial | simp [absCapA, Fl4SpecA64.shouldBeArchParentOf, Fl4SpecA64.ArchCap.isSGISignalCap,
      Fl4SpecA64.ArchCap.isSMCCap]

/-! ## `same_region_as` from the caps' shape (gen 8, ruling 12:48Z item 2; x86 `MdbSem.shape`, `srB_spec_self`) -/

/-- **A cap with the fields `same_region_as` ignores reset** (x86 `shape`): rights, badges, mapping data, guards,
free indices and device bits. -/
def shapeA : capability.Cap → capability.Cap
  | .Untyped p sb _ _ => .Untyped p sb 0#u64 false
  | .Endpoint p _ _ _ _ _ => .Endpoint p 0#u64 false false false false
  | .Notification p _ _ _ => .Notification p 0#u64 false false
  | .Reply p _ => .Reply p false
  | .CNode p r _ _ => .CNode p r 0#u64 0#u64
  | .SchedControl _ => .SchedControl 0#u64
  | .Frame p sz _ _ _ _ _ _ => .Frame p sz 0#u64 false false false 0#u64 0#u64
  | .PageTable p _ _ _ => .PageTable p false 0#u64 0#u64
  | .Pml4 p _ _ => .Pml4 p false 0#u64
  | .Ept p level _ _ _ => .Ept p level false 0#u64 0#u64
  | .HighVSpace p _ _ => .HighVSpace p false 0#u64
  | .AsidPool p _ => .AsidPool p 0#u64
  | c => c

/-- **The no-overflow facts `same_region_as` of a cap with itself needs** (x86 `srB c c = true`): an untyped's and a
frame's last byte does not wrap, as the spec states it. -/
def NoOvA : capability.Cap → Prop
  | .Untyped p sb _ _ => p.bv ≤ p.bv + ((1 : BitVec 64) <<< sb.val) - 1
  | .Frame p sz _ _ _ _ _ _ =>
    p.bv ≤ p.bv + ((1 : BitVec 64) <<< Fl4SpecA64.pageBitsForSize (frameSizeOfA sz)) - 1
  | _ => True

/-- No wrap: `p ≤ p + (2^n - 1)` as words is the spec's `r ≤ r + (1 << n) - 1` (x86 `nowrap_spec`). -/
theorem nowrapA {p m : U64} {n : Nat} (hn : n < 64) (hm : m.val = 2 ^ n - 1)
    (h : p.val ≤ (core.num.U64.wrapping_add p m).val) : p.bv ≤ p.bv + ((1 : BitVec 64) <<< n) - 1 := by
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hp : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn
  have e : p.bv + ((1 : BitVec 64) <<< n) - 1 = (core.num.U64.wrapping_add p m).bv := by
    apply BitVec.eq_of_toNat_eq
    rw [core.num.U64.wrapping_add_bv_eq]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft]
    simp only [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.one_shiftLeft, Nat.mod_eq_of_lt hp]
    have hmv : m.bv.toNat = 2 ^ n - 1 := hm
    rw [hmv]
    have := p.bv.isLt
    omega
  rw [e]; exact h

/-- FL4's frame size bits (`FrameSize::bits`). -/
def fbitsA : capability.FrameSize → U64
  | .Small => 12#u64
  | .Large => 21#u64
  | .Huge => 30#u64

theorem fbitsA_lt (sz : capability.FrameSize) : (fbitsA sz).val < 64 := by
  cases sz <;> simp [fbitsA]

theorem pbfsA (sz : capability.FrameSize) : Fl4SpecA64.pageBitsForSize (frameSizeOfA sz) = (fbitsA sz).val := by
  cases sz <;> simp [fbitsA, frameSizeOfA, Fl4SpecA64.pageBitsForSize, Fl4SpecA64.pageBits,
    Fl4SpecA64.ptTranslationBits]

theorem physA_frA (p : U64) (sz : capability.FrameSize) (r : U64) (d m e : Bool) (asid va : U64) :
    physA (.Frame p sz r d m e asid va) = true := by
  have h := physA_eq (.Frame p sz r d m e asid va); simp only [objects.cap_is_physical] at h; exact (okinj h).symm

theorem ptrA_frA (p : U64) (sz : capability.FrameSize) (r : U64) (d m e : Bool) (asid va : U64) :
    ptrA (.Frame p sz r d m e asid va) = p := (okinj (ptrA_eq (.Frame p sz r d m e asid va))).symm

theorem sizeA_frA (p : U64) (sz : capability.FrameSize) (r : U64) (d m e : Bool) (asid va : U64) :
    sizeA (.Frame p sz r d m e asid va) = fbitsA sz := by
  have h := sizeA_eq (.Frame p sz r d m e asid va)
  cases sz <;> simp only [objects.cap_size_bits, capability.FrameSize.bits] at h <;> exact (okinj h).symm

/-- **`NoOvA` from A64 P1's `UtInvA.reg`** (a physical cap's range does not wrap) and the decoded cap's `EncWf`. -/
theorem noOvA_of {c : capability.Cap} (hw : CapRt.EncWf c) (hr : physA c = true → baseA c ≤ topA c) : NoOvA c := by
  cases c with
  | Untyped p b i d =>
    have h := hr (physA_ut p b i d)
    unfold baseA topA at h
    rw [ptrA_ut, sizeA_ut] at h
    exact nowrapA hw.2 (mskA_val hw.2) h
  | Frame p sz r d m e asid va =>
    have h := hr (physA_frA p sz r d m e asid va)
    unfold baseA topA at h
    rw [ptrA_frA, sizeA_frA] at h
    show p.bv ≤ p.bv + ((1 : BitVec 64) <<< Fl4SpecA64.pageBitsForSize (frameSizeOfA sz)) - 1
    rw [pbfsA sz]
    exact nowrapA (fbitsA_lt sz) (mskA_val (fbitsA_lt sz)) h
  | _ => trivial

set_option maxHeartbeats 4000000 in
/-- **A cap of the source's shape is in the source's region** (x86 `srB_spec_self`): l4v's `same_region_as` of the
abstract caps from `shapeA d = shapeA c`, the source's no-overflow facts and `CapWfA` (no x86-only cap), for a
non-null, non-zombie source. -/
theorem srA_shape {c d : capability.Cap} (hsh : shapeA d = shapeA c) (hov : NoOvA c) (hw : CapWfA c)
    (hn : c ≠ .Null) (hz : ∀ p t n, c ≠ .Zombie p t n) :
    Fl4SpecA64.sameRegionAs (absCapA c) (absCapA d) := by
  cases c <;> cases d <;> simp [shapeA] at hsh
  all_goals (try casesm* _ ∧ _)
  all_goals (try subst_vars)
  all_goals first
    | exact absurd rfl hn
    | exact absurd rfl (hz _ _ _)
    | exact (hw : False).elim
    | (simp only [absCapA, Fl4SpecA64.sameRegionAs, Fl4SpecA64.objSize, Fl4SpecA64.isPhysical,
        Fl4SpecA64.objRefOf]
       exact ⟨trivial, BitVec.le_refl _, hov, BitVec.le_refl _⟩)
    | simpa [NoOvA, absCapA, Fl4SpecA64.sameRegionAs, Fl4SpecA64.archSameRegionAs,
        Fl4SpecA64.ArchCap.isFrameCap, Fl4SpecA64.ArchCap.acapObj, Fl4SpecA64.ArchCap.acapFsize] using hov
    | simp [absCapA, Fl4SpecA64.sameRegionAs, Fl4SpecA64.isEpCap, Fl4SpecA64.isNtfnCap, Fl4SpecA64.objRefOf,
        Fl4SpecA64.isCnodeCap, Fl4SpecA64.bitsOf, Fl4SpecA64.isThreadCap, Fl4SpecA64.isSchedContextCap,
        Fl4SpecA64.archSameRegionAs, Fl4SpecA64.ExtArchCap.sameObject]

/-! ## Discharges at `JEntA` -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

open Classical in
/-- **An untyped source makes `dest` its child** (`hub` of `cap_insert_jA`): A64 P1's `UtRev` (in `SysL`) makes the
source revocable, hence original. -/
theorem hub_ofA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) {src : CslotPtr} (hs : AbsSlotA Z.th src)
    (hsO : cslotAddrA src ∈ OS) {nc : Fl4SpecA64.Cap}
    (hd : Fl4SpecA64.shouldBeParentOf (absCapA (capA st s (cslotAddrA src))) true nc
      (decide (Fl4SpecA64.isCapRevocable nc (absCapA (capA st s (cslotAddrA src)))))) :
    isUtA (capA st s (cslotAddrA src)) = true →
      insBA σ src nc (absCapA (capA st s (cslotAddrA src))) = true := fun hu =>
  insBA_of_orig (by rw [E.j.1.cdt.orig src hs]; exact revA_of_revocableA (E.sys.sysl.sys.stz.1.2.1 _ hsO hu)) hd

theorem ptrA_vcpuA (p : U64) : ptrA (.Vcpu p) = p := (okinj (ptrA_eq (.Vcpu p))).symm
theorem ptrA_eptA (p l : U64) (mp : Bool) (asid va : U64) : ptrA (.Ept p l mp asid va) = p :=
  (okinj (ptrA_eq (.Ept p l mp asid va))).symm
theorem ptrA_highA (p : U64) (mp : Bool) (asid : U64) : ptrA (.HighVSpace p mp asid) = p :=
  (okinj (ptrA_eq (.HighVSpace p mp asid))).symm
theorem ptrA_cnodeA (p r g b : U64) : ptrA (.CNode p r g b) = p := (okinj (ptrA_eq (.CNode p r g b))).symm

/-- **A cap of the source's shape names counted objects** (`hno` of `cap_insert_jA`, from `JAtZAX.capObj` of the
source; gen 9: from `shapeA`, which keeps the constructor, the pointer and a CNode's radix, so `CapValidA` carries
over; gen 7–8's `of_kindA` asked the kind and pointer). -/
theorem CapObjOkA.of_shapeA {Z : XSetsA} {d c : capability.Cap} (hsh : shapeA d = shapeA c)
    (h : CapObjOkA Z c) : CapObjOkA Z d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun p e => ?_, fun p l mp asid va e => ?_, fun p mp asid e => ?_, ?_⟩
  · subst e
    cases c <;> simp [shapeA] at hsh
    subst hsh; exact h1 _ rfl
  · subst e
    cases c <;> simp [shapeA] at hsh
    obtain ⟨rfl, rfl⟩ := hsh; exact h2 _ _ _ _ _ rfl
  · subst e
    cases c <;> simp [shapeA] at hsh
    subst hsh; exact h3 _ _ _ rfl
  · cases d with
    | CNode p r g b =>
      cases c <;> simp [shapeA] at hsh
      obtain ⟨rfl, rfl⟩ := hsh; exact h4
    | Thread p =>
      cases c <;> simp [shapeA] at hsh
      subst hsh; exact h4
    | _ => trivial

/-- A CNode cap off FL4's IRQ-node slots (A64 P1's `CtOffP` at slot 0). -/
def NodeOffA (kb : U64) (c : capability.Cap) : Prop := ∀ p r g b, c = .CNode p r g b → ¬ IslN kb p

theorem NodeOffA.of_ctOff {kb : U64} {c : capability.Cap} (h : CtOffP kb c) : NodeOffA kb c := by
  intro p r g b e
  have := h.1 p r g b e 0#u64 (by simp)
  rwa [slotIdx0] at this

/-- (gen 9: from the shape; gen 7–8's `of_kindA` asked the kind and pointer) -/
theorem NodeOffA.of_shapeA {kb : U64} {d c : capability.Cap} (hsh : shapeA d = shapeA c)
    (h : NodeOffA kb c) : NodeOffA kb d := by
  intro p r g b e
  subst e
  cases c <;> simp [shapeA] at hsh
  obtain ⟨rfl, rfl⟩ := hsh; exact h _ _ _ _ rfl

/-- **A pointer off FL4's IRQ-node slots is off the spec's IRQ node** (`IrqRelA.node`). -/
theorem offNode_ofA {mem : U64 → U64} {ksb : U64} {σ : State Unit} (hI : IrqRelA mem ksb σ) {p : U64}
    (h : ¬ IrqNodeA ksb p) : OffNodeA σ.interruptIrqNode p.bv := by
  intro irq hirq e
  have h1 : irq.toNat < 5376 := hirq
  have h2 : irq.toNat < 8192 := irq.isLt
  have hv : (⟨BitVec.ofNat 64 irq.toNat⟩ : U64).val = irq.toNat := by
    show (BitVec.ofNat 64 irq.toNat).toNat = _
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨i, hiv⟩ : ∃ i : U64, i.val = irq.toNat := ⟨_, hv⟩
  have hn := hI.node i (by rw [hiv]; exact h1)
  have hb : BitVec.ofNat 13 i.val = irq := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    first
    | (rw [hiv]; exact Nat.mod_eq_of_lt h2)
    | (simp only [UScalar.val] at hiv ⊢; rw [hiv]; exact Nat.mod_eq_of_lt h2)
    | (have := hiv; simp at this ⊢; omega)
  rw [hb] at hn
  exact h ⟨i, by rw [hiv]; exact h1, (UScalar.eq_equiv_bv_eq _ _).2 (e.trans hn)⟩

/-- **`CapOkA` for an inserted cap** (module docstring): the destination's object is off FL4's IRQ-node slots or the
cap is an IRQ cap, and the cap names no IRQ-node CNode (gen 8: any destination slot `sd`, its object `⟨sd.1⟩`). -/
theorem capOk_insA {mem : U64 → U64} {ksb : U64} {σ : State Unit} (hI : IrqRelA mem ksb σ) {sd : CslotPtr}
    {nc : capability.Cap} (hdo : ¬ IrqNodeA ksb ⟨sd.1⟩ ∨ IrqCapA (absCapA nc))
    (hno : NodeOffA ksb nc) : CapOkA σ.interruptIrqNode sd (absCapA nc) := by
  refine ⟨fun irq hirq e => ?_, fun ⟨irq, hirq, n, g, e⟩ => ?_⟩
  · rcases hdo with h | h
    · exact absurd e (offNode_ofA hI h irq hirq)
    · exact h
  · cases nc with
    | CNode p r gs g' =>
      simp only [absCapA, Fl4SpecA64.Cap.cnodeCap.injEq] at e
      exact offNode_ofA hI (hno p r gs g' rfl) irq hirq e.1
    | _ => simp [absCapA] at e

open Classical in
/-- **`cap_insert_jA` with its call-site debts discharged** (module docstring; ruling 12:26Z item 2). -/
theorem cap_insert_dA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {ss sd : CslotPtr} (hAs : AbsSlotA Z.th ss) (hAd : AbsSlotA Z.th sd)
    (hsn : capAtA (L.mem s) (cslotAddrA ss) ≠ .Null)
    (hdn : capAtA (L.mem s) (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} (hwf : CapWfA nc) (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hut : isUtA (capA st s (cslotAddrA ss)) = true →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hsh : shapeA nc = shapeA (capA st s (cslotAddrA ss)))
    (hz : ∀ p t n, capA st s (cslotAddrA ss) ≠ .Zombie p t n)
    (hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b)
    (hdo : ¬ IrqNodeA (L.ksb s) ⟨sd.1⟩ ∨ IrqCapA (absCapA nc)) :
    cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capInsert (Z := Unit) (absCapA nc) ss sd σ).1 ∧
        JAtZAX (L := L) AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
          (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } s' a σ' m ∧
        TreeA st OS (insG (cslotAddrA ss) (cslotAddrA sd) Z.G.chains)
          (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
            (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))).par s' ∧
        ∀ n, SInvXA σ m n → SInvXA σ' m n ⦄ := by
  have hsS : IsSlotA Z.th (cslotAddrA ss) := AbsSlotA.isSlot E.j.1.place hAs
  obtain ⟨_, -, hcr⟩ := E.j.1.st.getAbsA hAs
  have hov : NoOvA (capA st s (cslotAddrA ss)) :=
    noOvA_of (CapRt.decodeF_encWf (L.mem s (cslotAddrA ss)).bv
      (L.mem s (core.num.U64.wrapping_add (cslotAddrA ss) 8#u64)).bv) (E.j.1.cdt.tree.ut.reg _ hsS)
  have hd := derivA_of _ _ (srA_shape hsh hov hcr.1 hsn hz) hbd
  have hno : CapObjOkA Z nc := (E.j.capObj hsS).of_shapeA hsh
  have hoff : NodeOffA (L.ksb s) nc :=
    (NodeOffA.of_ctOff (E.sys.sysl.ct _ (hsub _ hsS))).of_shapeA hsh
  refine WP.spec_mono (cap_insert_jA E hT hsub hnul hAs hAd hsn hdn hdc hwf hw hn hal hk hut
    (hub_ofA E hAs (hsub _ hsS) hd) (hsib_ofA E.j.1.cdt hAs hd) hno) ?_
  rintro s' ⟨σ', hm, hJ, hT', hI⟩
  exact ⟨σ', hm, hJ, hT', hI (capOk_insA E.j.1.irq hdo hoff)⟩

end

end

end Fl4ProofsA64.P3
