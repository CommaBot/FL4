/-
P3 (aarch64, A64-P3 S3 gen 32, ruling 02:01Z items 1 and 3): **the VSpace-root, ASID-pool and ASID-control cap-kind
tops, at the labels that agree with the spec as written** — FL4's `syscall::decode_invocation` on a `Cap::Pml4`, a
`Cap::AsidPool` and `Cap::AsidControl` against the spec's `fl4ArchDecodeInvocation` at FL4's label, with
`P3/VsTopPtA`'s uniform outcome `VsTopPostA`. The x86 counterparts are `P3/VsDecTop`'s per-cap-kind tops.

* **The labels** (**`labNA_rootA`**: FL4's VSpace cache labels are 42..45, `ARMASIDControlMakePool` is 58,
  `ARMASIDPoolAssign` is 59; **`vsFlush_ofNA`**).
* **The spec's decoder**: **`dec_vsOtherA`** (a VSpace root cap at a label that is no VSpace cache label),
  **`dec_poolOtherA`** (an ASID pool cap at a label other than `ARMASIDPoolAssign`, whatever the extra caps),
  **`dec_ctlOtherA`** (the ASID control cap at a label other than `ARMASIDControlMakePool`): `IllegalOperation`, state
  unchanged.
* **FL4's decoder**: **`decode_vs_otherA`**, **`decode_pool_otherA`**, **`decode_ctl_otherA`** (the same labels:
  `IllegalOperation`, nothing written).
* **The tops** **`decInv_vspace_jA`**, **`decInv_asidPool_jA`**, **`decInv_asidControl_jA`**: the illegal-label
  fallthrough, under the label selector `hLbl`.

**Case selectors (not named premises).** `hLbl` excludes, for now, the labels whose arm does not meet `VsTopPostA`
against the spec as written (gen-32 findings, handoff `# A64-P3 S3 gen 32`):
* `decInv_vspace_jA`: the four VSpace cache labels 42..45 (`decode_vspace_flush`). FL4 implements seL4's EL1
  (`#ifndef CONFIG_ARM_HYPERVISOR_SUPPORT`) path — write rights required for `ARMVSpaceInvalidate_Data`, no kernel-window
  check on `pstart` — while l4v's `decode_vs_inv_flush` (`Fl4SpecA64/Decode.lean` `decodeVsInvFlush`) is the EL2 path
  (no rights check, `pstart + (end - start) > paddrTop` → `IllegalOperation`, `paddrTop = 2^39 - 2^30`).
* `decInv_asidPool_jA`: `ARMASIDPoolAssign` (l4v picks the free ASID with `select_ext` over the free set, which at
  `StateExt Unit` is a nondeterministic `select`; `VsTopPostA` asks for a single decode outcome).
* `decInv_asidControl_jA`: `ARMASIDControlMakePool` (the same `select_ext` over the free ASID-table set, plus the
  retype).

No named premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.VsTopFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

/-! ## The labels -/

section lbl
open Fl4SpecA64

set_option maxRecDepth 8000 in
/-- FL4's VSpace cache labels are 42..45; `ARMASIDControlMakePool` is 58, `ARMASIDPoolAssign` 59. -/
theorem labNA_rootA : ∀ n, n < 74 →
    (isVSpaceFlushLabel (specInvA (labNA n)) = true → 42 ≤ n ∧ n ≤ 45) ∧
    (labNA n = archL .armASIDControlMakePool → n = 58) ∧ (labNA n = archL .armASIDPoolAssign → n = 59) := by
  decide

theorem vsFlush_ofNA {n : Nat} (h : n < 42 ∨ 45 < n) :
    isVSpaceFlushLabel (invocationType (specLabelWord (labNA n))) = false := by
  rw [invType_specA]
  cases hb : isVSpaceFlushLabel (specInvA (labNA n))
  · rfl
  exfalso
  by_cases hn : n < 74
  · have := (labNA_rootA n hn).1 hb; omega
  · rw [labNA_geA (by omega)] at hb; exact absurd hb (by decide)

end lbl

/-! ## The spec's decoder -/

section dec
open Fl4SpecA64

variable (calling : Bool) (args : List Data) (xSlot : CapRef) (cte : CslotPtr) (exs : List (Cap × CslotPtr))
  {σ : State Unit}

/-- **A VSpace root cap at a label that is no VSpace cache label: `IllegalOperation`** (module docstring). -/
theorem dec_vsOtherA (l : Fl4Label) (hf : isVSpaceFlushLabel (invocationType (specLabelWord l)) = false)
    (p : ObjRef) (mp : Option (Asid × VSpaceRef)) :
    (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (.pageTableCap p .vsRootPtT mp) exs).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  unfold fl4ArchDecodeInvocation
  dsimp only
  unfold Fl4Spec.NonDetE.liftME
  refine run_bind_errorD ?_ _
  unfold archDecodeInvocation
  dsimp only
  unfold decodeVspaceInvocation
  try dsimp only
  rw [hf]
  rfl

/-- **An ASID pool cap at a label other than `ARMASIDPoolAssign`: `IllegalOperation`** (module docstring). -/
theorem dec_poolOtherA (l : Fl4Label) (h : l ≠ archL .armASIDPoolAssign) (p : ObjRef) (b : Asid) :
    (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (.asidPoolCap p b) exs).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  have hsp : (Fl4Spec.NonDetE.liftME Fl4ArchInvocation.spec (archDecodeInvocation (Z := Unit) (specLabelWord l)
      args xSlot cte (.asidPoolCap p b) exs)).run σ = ({(.error .illegalOperation, σ)}, False) := by
    unfold Fl4Spec.NonDetE.liftME
    refine run_bind_errorD ?_ _
    unfold archDecodeInvocation
    dsimp only
    unfold decodeAsidPoolInvocation
    try dsimp only
    rw [if_neg (fun h' => h (invType_archA h'))]
    rfl
  unfold fl4ArchDecodeInvocation
  dsimp only
  split
  · rw [if_neg h]; exact hsp
  · exact hsp

/-- **The ASID control cap at a label other than `ARMASIDControlMakePool`: `IllegalOperation`** (module
docstring). -/
theorem dec_ctlOtherA (l : Fl4Label) (h : l ≠ archL .armASIDControlMakePool) :
    (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte .asidControlCap exs).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  unfold fl4ArchDecodeInvocation
  dsimp only
  unfold Fl4Spec.NonDetE.liftME
  refine run_bind_errorD ?_ _
  unfold archDecodeInvocation
  dsimp only
  unfold decodeAsidControlInvocation
  try dsimp only
  rw [if_neg (fun h' => h (invType_archA h'))]
  rfl

end dec

/-! ## FL4's decoder -/

section fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {s : S} {a : A}

/-- FL4's `decode_invocation` on a `Cap::Pml4` at a label outside 42..45: `IllegalOperation`, nothing written. -/
theorem decode_vs_otherA (ar : machine.Arch A) (lbl length : U64) (slot : obj.Slot) (ptr asid : U64) (mp : Bool)
    (block call cd fp : Bool) (buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (h : lbl.val < 42 ∨ 45 < lbl.val) :
    syscall.decode_invocation st ar s a lbl length slot (.Pml4 ptr mp asid) block call cd fp buf ex =
      ok (.Err (.Sys .IllegalOperation), s, a) := by
  have h42 : lbl ≠ fl4_abi.label.ARMVSpaceClean_Data := fun e => by
    subst e; simp [fl4_abi.label.ARMVSpaceClean_Data] at h
  have h43 : lbl ≠ fl4_abi.label.ARMVSpaceInvalidate_Data := fun e => by
    subst e; simp [fl4_abi.label.ARMVSpaceInvalidate_Data] at h
  have h44 : lbl ≠ fl4_abi.label.ARMVSpaceCleanInvalidate_Data := fun e => by
    subst e; simp [fl4_abi.label.ARMVSpaceCleanInvalidate_Data] at h
  have h45 : lbl ≠ fl4_abi.label.ARMVSpaceUnify_Instruction := fun e => by
    subst e; simp [fl4_abi.label.ARMVSpaceUnify_Instruction] at h
  unfold syscall.decode_invocation vspace.decode
  simp only [cur_thread_ok, bind_ok, h42, h43, h44, h45, ↓reduceIte, error.illegal]

/-- FL4's `decode_invocation` on a `Cap::AsidPool` at a label other than `ARMASIDPoolAssign`: `IllegalOperation`. -/
theorem decode_pool_otherA (ar : machine.Arch A) (lbl length : U64) (slot : obj.Slot) (ptr base : U64)
    (block call cd fp : Bool) (buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (h : lbl ≠ fl4_abi.label.ARMASIDPoolAssign) :
    syscall.decode_invocation st ar s a lbl length slot (.AsidPool ptr base) block call cd fp buf ex =
      ok (.Err (.Sys .IllegalOperation), s, a) := by
  have h' : (lbl != fl4_abi.label.ARMASIDPoolAssign) = true := bne_iff_ne.2 h
  unfold syscall.decode_invocation vspace.decode
  simp only [cur_thread_ok, bind_ok, h', ↓reduceIte, error.illegal]

/-- FL4's `decode_invocation` on `Cap::AsidControl` at a label other than `ARMASIDControlMakePool`:
`IllegalOperation`. -/
theorem decode_ctl_otherA (ar : machine.Arch A) (lbl length : U64) (slot : obj.Slot)
    (block call cd fp : Bool) (buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (h : lbl ≠ fl4_abi.label.ARMASIDControlMakePool) :
    syscall.decode_invocation st ar s a lbl length slot .AsidControl block call cd fp buf ex =
      ok (.Err (.Sys .IllegalOperation), s, a) := by
  have h' : (lbl != fl4_abi.label.ARMASIDControlMakePool) = true := bne_iff_ne.2 h
  unfold syscall.decode_invocation vspace.decode
  simp only [cur_thread_ok, bind_ok, h', ↓reduceIte, error.illegal]

end fl4

/-! ## The tops -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- **The VSpace-root cap-kind top** (module docstring; ruling 02:01Z item 1): `decode_invocation` on a `Cap::Pml4`
against `fl4ArchDecodeInvocation` at FL4's label, with `VsTopPostA`; the cache labels 42..45 excluded by `hLbl`. -/
theorem decInv_vspace_jA (ar : machine.Arch A) (cte : Fl4SpecA64.CslotPtr) (ptr asid : U64) (mp : Bool)
    (lbl length buf : U64) (block call cd fp calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hLbl : lbl.val < 42 ∨ 45 < lbl.val) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.Pml4 ptr mp asid) block call cd fp buf ex
      ⦃ res => VsTopPostA (L := L) AR Z OS m σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling
        (Fl4SpecA64.fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte
        (.pageTableCap (specPtr ptr) .vsRootPtT (mapDataA mp asid 0#u64)) exs).run σ) s a res ⦄ := by
  rw [decode_vs_otherA ar lbl length _ ptr asid mp block call cd fp buf ex hLbl,
    dec_vsOtherA calling _ xSlot cte exs _ (by rw [fl4LabelOf_bvA]; exact vsFlush_ofNA hLbl)]
  exact (WP.spec_ok _).2 ⟨rfl, rfl, .illegalOperation, rfl, Or.inl trivial⟩

/-- **The ASID-pool cap-kind top** (module docstring; ruling 02:01Z item 3): `ARMASIDPoolAssign` excluded by
`hLbl`. -/
theorem decInv_asidPool_jA (ar : machine.Arch A) (cte : Fl4SpecA64.CslotPtr) (ptr base : U64)
    (lbl length buf : U64) (block call cd fp calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hLbl : lbl ≠ fl4_abi.label.ARMASIDPoolAssign) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.AsidPool ptr base) block call cd fp buf ex
      ⦃ res => VsTopPostA (L := L) AR Z OS m σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling
        (Fl4SpecA64.fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte
        (.asidPoolCap (specPtr ptr) (asidOfA base)) exs).run σ) s a res ⦄ := by
  have hv : lbl.val ≠ 59 := fun e =>
    hLbl (UScalar.eq_of_val_eq (by rw [e]; simp [fl4_abi.label.ARMASIDPoolAssign]))
  rw [decode_pool_otherA ar lbl length _ ptr base block call cd fp buf ex hLbl,
    dec_poolOtherA calling _ xSlot cte exs _
      (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_rootA n hn).2.2) (by decide) hv)]
  exact (WP.spec_ok _).2 ⟨rfl, rfl, .illegalOperation, rfl, Or.inl trivial⟩

/-- **The ASID-control cap-kind top** (module docstring; ruling 02:01Z item 3): `ARMASIDControlMakePool` excluded by
`hLbl`. -/
theorem decInv_asidControl_jA (ar : machine.Arch A) (cte : Fl4SpecA64.CslotPtr)
    (lbl length buf : U64) (block call cd fp calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hLbl : lbl ≠ fl4_abi.label.ARMASIDControlMakePool) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) .AsidControl block call cd fp buf ex
      ⦃ res => VsTopPostA (L := L) AR Z OS m σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling
        (Fl4SpecA64.fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte .asidControlCap exs).run σ) s a res ⦄ := by
  have hv : lbl.val ≠ 58 := fun e =>
    hLbl (UScalar.eq_of_val_eq (by rw [e]; simp [fl4_abi.label.ARMASIDControlMakePool]))
  rw [decode_ctl_otherA ar lbl length _ block call cd fp buf ex hLbl,
    dec_ctlOtherA calling _ xSlot cte exs _
      (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_rootA n hn).2.1) (by decide) hv)]
  exact (WP.spec_ok _).2 ⟨rfl, rfl, .illegalOperation, rfl, Or.inl trivial⟩

end

end

end Fl4ProofsA64.P3
