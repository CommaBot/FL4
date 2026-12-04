/-
P3 (aarch64, A64-P3 S3 gen 33, ruling 02:15Z item 1): **the VSpace cache-maintenance labels and the total VSpace-root
top** — FL4's `decode_vspace_flush` (`crates/fl4-core/src/arch/aarch64/vspace.rs` 923–966) against the spec's EL1
decoder `decodeFl4VsInvFlush` (`Fl4SpecA64/Ext/VSpace` item 3, dispatched by `fl4ArchDecodeInvocation` on a
`VSRootPT_T` cap at the VSpace cache labels), with `P3/VsTopPtA`'s uniform outcome `VsTopPostA`. The x86 counterpart is
`P3/VsDecTop`'s PML4 cap-kind top (x86 has no VSpace cache labels; the shape is the frame tops').

* **The labels**: **`labNA_vsFlA`** (FL4's 42..45 are the VSpace cache labels, `Invalidate_Data` exactly 43),
  **`vsFlush_inNA`**, **`is_inv_vsA`** (FL4's `is_invalidate` there), **`decode_vs_flushA`** (`decode_invocation` on a
  `Cap::Pml4` at 42..45 is `decode_vspace_flush`).
* **The spec's decoder**: **`dec_vsFlushA`** (the dispatcher's arm), the runs of `decodeFl4VsInvFlush` — **`vsFl_truncA`**,
  **`vsFl_leA`**, **`vsFl_topA`**, **`vsFl_unmA`**, **`vsFl_bodyA`** (to the tail **`vsFlTailA`** after the
  `user_vtop` check and `check_vspace_root`), **`vsFlTail_errA`** / **`_neA`** / **`_okA`** (the ASID's root), the
  frame tail `fl4VsFlushFrame`'s **`vsFF_noneA`** / **`_rangeA`** / **`_rightsA`** / **`_okA`**, and
  **`lookupFramePte_atA`** (l4v's `lookup_frame` with the descriptor, from a found slot).
* **The descriptor**: **`rights_ofA`** (FL4's `rights_of` is read-write iff AP is 1), **`pteRights_rwA`** (the same for
  `pteRightsA`), **`page_cache_op_okA`**, `pbfs_lvA`, `mask_pgA`, `lvOf_lvA`.
* **The performs**: **`doFlush_okA`**, **`performFlush_okA`**, **`perfVs_memA`** (every VSpace invocation's perform has
  an outcome, `[]`, changing only the machine state).
* **The restart**: **`restart_onlyJA`** (the caller's restart with `JAtZAX`, the tree and `CarryA` after it),
  **`CarryA.of_tyA`** (`CarryA` across a spec step keeping the kinds).
* **`vs_flushJA`**: `decode_vspace_flush` at 42..45 against `liftME .spec (decodeFl4VsInvFlush …)`, every path: the
  front errors, the ASID's root (gen 19's `find_asid_findA` / `find_asid_tbA`), FL4's `lookup_pt_slot` against l4v's
  walk (`lookup_pt_slotA`), no page (restart, `vspaceNothing`), the page-crossing `RangeError`, the EL1 rights check, and
  the flush (restart, `ArchKeepsA.cacheOp`; l4v's `perform_flush`, `MsA`).
* **`decInv_vspace_jA`** (moved from `P3/VsTopRootA`, now total): the cache labels by `vs_flushJA`, every other label
  `IllegalOperation` (`decode_vs_otherA` / `dec_vsOtherA`).

Named premise: `ArchKeepsA` [P] (as the map / unmap tops). Decode-site hypotheses (standing): `RsSiteA`, the front
end's argument facts (`hlen`, `hargs`). **Changed statement**: `decInv_vspace_jA` (ruling: total) drops its selector
`hLbl` and takes `K`, `E`, `RS`, `hTr`, `hab`, `hcap`, `hlen`, `hargs` (the facts its flush arm reads), as
`decInv_pt_jA`. No new named premise.
-/
import Fl4ProofsA64.P3.VsTopRootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The labels -/

section lbl
open Fl4SpecA64

set_option maxRecDepth 8000 in
/-- FL4's VSpace cache labels 42..45: l4v's VSpace flush labels, `Invalidate_Data` exactly at 43. -/
theorem labNA_vsFlA : ∀ n, 42 ≤ n → n ≤ 45 →
    isVSpaceFlushLabel (specInvA (labNA n)) = true ∧
    (labelToFlushType (specLabelWord (labNA n)) = .invalidate ↔ n = 43) := by
  intro n h1 h2
  unfold labelToFlushType
  rw [invType_specA]
  interval_cases n <;> decide

theorem vsFlush_inNA {n : Nat} (h : 42 ≤ n ∧ n ≤ 45) :
    isVSpaceFlushLabel (invocationType (specLabelWord (labNA n))) = true := by
  rw [invType_specA]; exact (labNA_vsFlA n h.1 h.2).1

end lbl

section fl4lbl
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {s : S} {a : A}

theorem is_inv_vsA {lbl : U64} (hl : 42 ≤ lbl.val ∧ lbl.val ≤ 45) :
    vspace.is_invalidate lbl = ok (decide (lbl.val = 43)) := by
  have v52 : fl4_abi.label.ARMPageInvalidate_Data.val = 52 := by simp [fl4_abi.label.ARMPageInvalidate_Data]
  have v43 : fl4_abi.label.ARMVSpaceInvalidate_Data.val = 43 := by simp [fl4_abi.label.ARMVSpaceInvalidate_Data]
  unfold vspace.is_invalidate
  rw [if_neg (fun e => by rw [e, v52] at hl; omega)]
  congr 1
  exact decide_eq_decide.2 ⟨fun e => by rw [e, v43], fun e => UScalar.eq_of_val_eq (by rw [e, v43])⟩

/-- FL4's `decode_invocation` on a `Cap::Pml4` at a VSpace cache label is `decode_vspace_flush`. -/
theorem decode_vs_flushA (ar : machine.Arch A) (lbl length : U64) (slot : obj.Slot) (ptr asid : U64) (mp : Bool)
    (block call cd fp : Bool) (buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (h : 42 ≤ lbl.val ∧ lbl.val ≤ 45) :
    syscall.decode_invocation st ar s a lbl length slot (.Pml4 ptr mp asid) block call cd fp buf ex =
      vspace.decode_vspace_flush st ar s a lbl length (.Pml4 ptr mp asid) buf := by
  have v42 : fl4_abi.label.ARMVSpaceClean_Data.val = 42 := by simp [fl4_abi.label.ARMVSpaceClean_Data]
  have v43 : fl4_abi.label.ARMVSpaceInvalidate_Data.val = 43 := by
    simp [fl4_abi.label.ARMVSpaceInvalidate_Data]
  have v44 : fl4_abi.label.ARMVSpaceCleanInvalidate_Data.val = 44 := by
    simp [fl4_abi.label.ARMVSpaceCleanInvalidate_Data]
  have v45 : fl4_abi.label.ARMVSpaceUnify_Instruction.val = 45 := by
    simp [fl4_abi.label.ARMVSpaceUnify_Instruction]
  have ne : ∀ {x y : U64} {i j : Nat}, x.val = i → y.val = j → i ≠ j → x ≠ y := fun hx hy hij e => by
    subst e; exact hij (hx.symm.trans hy)
  have hc : lbl.val = 42 ∨ lbl.val = 43 ∨ lbl.val = 44 ∨ lbl.val = 45 := by omega
  unfold syscall.decode_invocation vspace.decode
  rcases hc with e | e | e | e
  · obtain rfl : lbl = fl4_abi.label.ARMVSpaceClean_Data := UScalar.eq_of_val_eq (by rw [e, v42])
    simp only [cur_thread_ok, bind_ok, ↓reduceIte]
  · obtain rfl : lbl = fl4_abi.label.ARMVSpaceInvalidate_Data := UScalar.eq_of_val_eq (by rw [e, v43])
    simp only [cur_thread_ok, bind_ok, ↓reduceIte, ne v43 v42 (by decide)]
  · obtain rfl : lbl = fl4_abi.label.ARMVSpaceCleanInvalidate_Data := UScalar.eq_of_val_eq (by rw [e, v44])
    simp only [cur_thread_ok, bind_ok, ↓reduceIte, ne v44 v42 (by decide), ne v44 v43 (by decide)]
  · obtain rfl : lbl = fl4_abi.label.ARMVSpaceUnify_Instruction := UScalar.eq_of_val_eq (by rw [e, v45])
    simp only [cur_thread_ok, bind_ok, ↓reduceIte, ne v45 v42 (by decide), ne v45 v43 (by decide),
      ne v45 v44 (by decide)]

end fl4lbl

/-! ## The spec's decoder -/

section spec
open Fl4Spec Fl4SpecA64

variable (calling : Bool) (xSlot : CapRef) (cte : CslotPtr) (exs : List (Cap × CslotPtr)) {σ : State Unit}

/-- **The dispatcher's VSpace cache arm** (module docstring). -/
theorem dec_vsFlushA (args : List Data) (l : Fl4Label)
    (hf : isVSpaceFlushLabel (invocationType (specLabelWord l)) = true) (p : ObjRef)
    (mp : Option (Asid × VSpaceRef)) :
    fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (.pageTableCap p .vsRootPtT mp) exs =
      NonDetE.liftME Fl4ArchInvocation.spec
        (decodeFl4VsInvFlush (specLabelWord l) args cte (.pageTableCap p .vsRootPtT mp) exs) := by
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_pos hf]

/-- `decodeFl4VsInvFlush` after the `user_vtop` check and `check_vspace_root` (module docstring). -/
def vsFlTailA (lab a0 a1 : Data) (pt : ObjRef) (asid : Asid) : SEMonad Unit ArchInvocation := do
  let vspace' ← lookupErrorOnFailure false <| findVspaceForAsid asid
  NonDetE.whenE (vspace' ≠ pt) <| NonDetE.throwError (.invalidCapability 0)
  let frameInfo ← NonDetE.liftE (NonDet.gets fun s : State Unit => lookupFramePte pt a0 (ptesOf s))
  fl4VsFlushFrame lab a0 a1 pt asid frameInfo

theorem vsFl_truncA (lab : Data) (args : List Data) (p : ObjRef) (md : Option (Asid × VSpaceRef))
    (h : ¬ args.length > 1) :
    (decodeFl4VsInvFlush (Z := Unit) lab args cte (.pageTableCap p .vsRootPtT md) exs).run σ =
      ({(.error .truncatedMessage, σ)}, False) := by
  simp only [decodeFl4VsInvFlush, if_neg h]; rfl

theorem vsFl_leA (lab a0 a1 : Data) (r : List Data) (p : ObjRef) (md : Option (Asid × VSpaceRef)) (h : a1 ≤ a0) :
    (decodeFl4VsInvFlush (Z := Unit) lab (a0 :: a1 :: r) cte (.pageTableCap p .vsRootPtT md) exs).run σ =
      ({(.error (.invalidArgument 1), σ)}, False) := by
  simp only [decodeFl4VsInvFlush, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, the, NonDetE.whenE, h, NonDetE.throwError,
    ndE_throw_bindA]
  rfl

theorem vsFl_topA (lab a0 a1 : Data) (r : List Data) (p : ObjRef) (md : Option (Asid × VSpaceRef))
    (h1 : ¬ a1 ≤ a0) (h2 : userVtop < a1) :
    (decodeFl4VsInvFlush (Z := Unit) lab (a0 :: a1 :: r) cte (.pageTableCap p .vsRootPtT md) exs).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  simp only [decodeFl4VsInvFlush, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, the, NonDetE.whenE, h1, h2, ndE_pure_bindA,
    NonDetE.returnOk, NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem vsFl_unmA (lab a0 a1 : Data) (r : List Data) (p : ObjRef) (h1 : ¬ a1 ≤ a0) (h2 : ¬ userVtop < a1) :
    (decodeFl4VsInvFlush (Z := Unit) lab (a0 :: a1 :: r) cte (.pageTableCap p .vsRootPtT none) exs).run σ =
      ({(.error (.invalidCapability 0), σ)}, False) := by
  simp only [decodeFl4VsInvFlush, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, the, NonDetE.whenE, h1, h2, ndE_pure_bindA,
    NonDetE.returnOk, checkVspaceRoot, NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem vsFl_bodyA (lab a0 a1 : Data) (r : List Data) (p : ObjRef) (asid : Asid) (x : VSpaceRef)
    (h1 : ¬ a1 ≤ a0) (h2 : ¬ userVtop < a1) :
    (decodeFl4VsInvFlush (Z := Unit) lab (a0 :: a1 :: r) cte (.pageTableCap p .vsRootPtT (some (asid, x))) exs).run σ =
      (vsFlTailA lab a0 a1 p asid).run σ := by
  simp only [decodeFl4VsInvFlush, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, the, NonDetE.whenE, h1, h2, ndE_pure_bindA,
    NonDetE.returnOk, checkVspaceRoot, vsFlTailA]
  try rfl

theorem vsFlTail_errA {lab a0 a1 : Data} {pt : ObjRef} {asid : Asid}
    (h : (findVspaceForAsid (Z := Unit) asid).run σ = ({(.error .invalidRoot, σ)}, False)) :
    (vsFlTailA lab a0 a1 pt asid).run σ = ({(.error (.failedLookup false .invalidRoot), σ)}, False) := by
  unfold vsFlTailA
  exact run_bind_errorA (lefo_errA h) _

theorem vsFlTail_neA {lab a0 a1 : Data} {pt w : ObjRef} {asid : Asid}
    (h : (lookupErrorOnFailure (Z := Unit) false (findVspaceForAsid asid)).run σ = ({(.ok w, σ)}, False))
    (hne : w ≠ pt) :
    (vsFlTailA lab a0 a1 pt asid).run σ = ({(.error (.invalidCapability 0), σ)}, False) := by
  unfold vsFlTailA
  rw [run_bind_okA h]
  simp only [NonDetE.whenE, hne, ne_eq, not_false_eq_true, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem vsFlTail_okA {lab a0 a1 : Data} {pt : ObjRef} {asid : Asid}
    (h : (lookupErrorOnFailure (Z := Unit) false (findVspaceForAsid asid)).run σ = ({(.ok pt, σ)}, False)) :
    (vsFlTailA lab a0 a1 pt asid).run σ =
      (fl4VsFlushFrame (Z := Unit) lab a0 a1 pt asid (lookupFramePte pt a0 (ptesOf σ))).run σ := by
  unfold vsFlTailA
  rw [run_bind_okA h, run_bind_okA (run_whenE_falseA (by simp) _ _)]
  exact run_bind_okA (liftE_runA (m := NonDet.gets _) rfl) _

variable {lab st en : Data} {pt : ObjRef} {asid : Asid}

theorem vsFF_noneA : (fl4VsFlushFrame (Z := Unit) lab st en pt asid none).run σ =
    ({(.ok (.invokeVSpace .vspaceNothing), σ)}, False) := rfl

theorem vsFF_rangeA {sz : VMPageSize} {pte : PTE} (h : pageBase st sz ≠ pageBase (en - 1) sz) :
    (fl4VsFlushFrame (Z := Unit) lab st en pt asid (some (sz, pte))).run σ =
      ({(.error (.rangeError st (pageBase st sz + mask (ptBitsLeft (levelOfVmsize sz)))), σ)}, False) := by
  unfold fl4VsFlushFrame
  dsimp only
  rw [if_pos h]
  rfl

theorem vsFF_rightsA {sz : VMPageSize} {pte : PTE} (h1 : pageBase st sz = pageBase (en - 1) sz)
    (h2 : labelToFlushType lab = .invalidate ∧ pte.pteRights ≠ vmReadWrite) :
    (fl4VsFlushFrame (Z := Unit) lab st en pt asid (some (sz, pte))).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  unfold fl4VsFlushFrame
  dsimp only
  rw [if_neg (fun h => h h1), if_pos h2]
  rfl

theorem vsFF_okA {sz : VMPageSize} {pte : PTE} (h1 : pageBase st sz = pageBase (en - 1) sz)
    (h2 : ¬ (labelToFlushType lab = .invalidate ∧ pte.pteRights ≠ vmReadWrite)) :
    (fl4VsFlushFrame (Z := Unit) lab st en pt asid (some (sz, pte))).run σ =
      ({(.ok (.invokeVSpace (.vspaceFlush (labelToFlushType lab) st (en - 1)
        (pteBaseAddr pte + (st &&& mask (ptBitsLeft (levelOfVmsize sz)))) pt asid)), σ)}, False) := by
  unfold fl4VsFlushFrame
  dsimp only
  rw [if_neg (fun h => h h1), if_neg h2]
  rfl

/-- **l4v's `lookup_frame` with the descriptor, from a found slot** (module docstring). -/
theorem lookupFramePte_atA {v : VSpaceRef} {lv : VmLevel} {sl : ObjRef} {pte : PTE}
    (hL : ptLookupSlot pt v (ptesOf σ) = some (lv, sl)) (hP : ptesOf σ (levelType lv) sl = some pte) :
    lookupFramePte pt v (ptesOf σ) =
      if pte.isPagePTE = true ∧ lv ≤ 2 then some (vmsizeOfLevel lv, pte) else none := by
  unfold lookupFramePte
  simp only [rbindA, hL, Option.bind, oapply2, hP]
  by_cases h1 : pte.isPagePTE = true <;> by_cases h2 : lv ≤ 2 <;>
    simp [h1, h2, rbindA, Lookup.oassert, Lookup.oreturn, Lookup.ofail]

/-! ### The performs -/

theorem doFlush_okA (t : FlushType) (v e p : Word) : NdOkA (fun _ _ => True) (doFlush t v e p) := by
  cases t
  · exact machineOpLift_okA _
  · exact machineOpLift_okA _
  · exact machineOpLift_okA _
  · exact NdOkA.bind triv_trans (machineOpLift_okA _) fun _ => NdOkA.bind triv_trans (machineOpLift_okA _) fun _ =>
      NdOkA.bind triv_trans (machineOpLift_okA _) fun _ => NdOkA.bind triv_trans (machineOpLift_okA _) fun _ =>
        machineOpLift_okA _

/-- l4v's `perform_flush` has an outcome and changes only the machine state. -/
theorem performFlush_okA (t : FlushType) (vs ve : VSpaceRef) (ps : Paddr) (sp : ObjRef) (asd : Asid) :
    NdOkA MsA (performFlush (Z := Unit) t vs ve ps sp asd) := by
  unfold performFlush
  refine NdOkA.bind msA_trans (NdOkA.pure msA_refl _) fun _ => NdOkA.bind msA_trans (NdOkA.pure msA_refl _) fun _ => ?_
  unfold NonDet.when
  split
  · exact doMachineOp_okA (doFlush_okA _ _ _ _)
  · exact NdOkA.pure msA_refl _

/-- **Every VSpace invocation's perform has an outcome `[]` changing only the machine state** (module docstring). -/
theorem perfVs_memA (iv : VSpaceInvocation) (σ1 : State Unit) :
    ∃ σ', (.ok ([] : List Data), σ') ∈ ((fl4ArchPerformInvocation (Z := Unit) (.spec (.invokeVSpace iv))).run σ1).1 ∧
      MsA σ1 σ' := by
  have h : NdOkA MsA (performVspaceInvocation (Z := Unit) iv) := by
    unfold performVspaceInvocation
    cases iv with
    | vspaceNothing => exact NdOkA.pure msA_refl _
    | vspaceFlush t vs ve ps sp asd => exact performFlush_okA t vs ve ps sp asd
  obtain ⟨-, ⟨⟨⟨⟩, σ'⟩, hx⟩, hq⟩ := h σ1
  exact ⟨σ', mem_liftED (mem_bind_ndD hx rfl), hq _ hx⟩

end spec

/-! ## The descriptor and the levels -/

section desc

theorem rights_ofA (e : U64) : ∃ r, vspace.rights_of e = ok r ∧ (r = capability.VM_READ_WRITE ↔ apA e = 1) := by
  have hv : ((⟨e.bv >>> (6#u64 : U64).val⟩ : U64) &&& 3#u64).val = apA e := by
    rw [and3_valA]
    show (e.bv >>> 6).toNat % 4 = (e.val / 64) % 4
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have h13 : capability.VM_READ_ONLY ≠ capability.VM_READ_WRITE := by
    unfold capability.VM_READ_ONLY capability.VM_READ_WRITE; decide
  have h12 : capability.VM_KERNEL_ONLY ≠ capability.VM_READ_WRITE := by
    unfold capability.VM_KERNEL_ONLY capability.VM_READ_WRITE; decide
  unfold vspace.rights_of vspace.D_AP_SHIFT
  rw [CapRt.shr_u64_eq e 6#u64 (by decide)]
  simp only [lift, bind_ok]
  by_cases h1 : apA e = 1
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [hv, h1]; rfl))]
    exact ⟨_, rfl, iff_of_true rfl h1⟩
  · rw [if_neg (fun h => h1 (by rw [← hv, h]; rfl))]
    split
    · exact ⟨_, rfl, iff_of_false h13 h1⟩
    · exact ⟨_, rfl, iff_of_false h12 h1⟩

theorem pteRights_rwA (w : U64) : pteRightsA w = Fl4SpecA64.vmReadWrite ↔ apA w = 1 := by
  unfold pteRightsA
  by_cases h1 : apA w = 1
  · rw [if_pos h1]; exact iff_of_true rfl h1
  · rw [if_neg h1]
    refine iff_of_false (fun h => ?_) h1
    have hw : Fl4SpecA64.Rights.allowWrite ∈ Fl4SpecA64.vmReadWrite := by simp [Fl4SpecA64.vmReadWrite]
    rw [← h] at hw
    split at hw <;> simp [Fl4SpecA64.vmReadOnly, Fl4SpecA64.vmKernelOnly] at hw

theorem page_cache_op_okA (lbl : U64) : ∃ c, vspace.page_cache_op lbl = ok c := by
  unfold vspace.page_cache_op
  split_ifs <;> exact ⟨_, rfl⟩

theorem pbfs_lvA {l : Nat} (h : l ≤ 2) : Fl4SpecA64.pageBitsForSize (Fl4SpecA64.vmsizeOfLevel (lvA l)) = 12 + 9 * l := by
  interval_cases l <;> decide

theorem lvOf_lvA {l : Nat} (h : l ≤ 2) : Fl4SpecA64.levelOfVmsize (Fl4SpecA64.vmsizeOfLevel (lvA l)) = lvA l := by
  interval_cases l <;> decide

theorem mask_pgA {l : Nat} (h : l ≤ 2) :
    (Fl4SpecA64.mask (12 + 9 * l) : BitVec 64) = BitVec.ofNat 64 (2 ^ (12 + 9 * l) - 1) := by
  interval_cases l <;> decide

end desc

/-! ## The restart -/

section rs
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}
variable {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

/-- `CarryA` across a spec step keeping the kinds (FL4's memory unchanged). -/
theorem CarryA.of_tyA {mem : U64 → U64} {σ' : Fl4SpecA64.State Unit} (C : CarryA Z mem σ) (h : TyKeepA σ σ') :
    CarryA Z mem σ' :=
  ⟨C.1, C.2.of_keepA h.1 h.2 fun _ _ => CapFinEqA.refl _⟩

/-- **The caller's restart alone, with `JAtZAX`, the tree and `CarryA` after it** (module docstring). -/
theorem restart_onlyJA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hTr : TreeA st OS Z.G.chains Z.G.par s) :
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      JAtZAX (L := L) AR Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) m ∧
      TreeA st OS Z.G.chains Z.G.par (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      (CarryA Z (L.mem s) σ →
        CarryA Z (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (stUpdA σ σ.curThread x .restart)) := by
  obtain ⟨Rp, Nt, extra, sp, P⟩ := RS.pl
  obtain ⟨x, hkx, hst, hset, E1, -, hOK, -, -⟩ := E.restartA P RS.sym RS.run RS.cur RS.vs RS.vc
  refine ⟨x, hkx, hst, hset, E1.j, treeA_of_mem hTr hOK, fun C => ⟨?_, ?_⟩⟩
  · exact C.1.of_capsA rfl (fun _ h => h) (fun _ h => h) fun y hy =>
      Or.inl (by rw [capAtA_eq, capAtA_eq]; exact hOK.capA (RS.sub y hy))
  · have hty := TyKeepA.stUpdA hkx Fl4SpecA64.ThreadState.restart
    exact C.2.of_keepA hty.1 hty.2 fun y hy => by
      rw [capAtA_eq, capAtA_eq, hOK.capA ((hTr.lk.members y).1 hy).1]; exact CapFinEqA.refl _

/-! ## FL4's `decode_vspace_flush` -/

set_option maxHeartbeats 4000000 in
/-- **`decode_vspace_flush` at the VSpace cache labels against the spec's EL1 decoder** (module docstring). -/
theorem vs_flushJA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (ptr asid : U64) (mp : Bool) (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Pml4 ptr mp asid)
    (lbl : U64) (hl : 42 ≤ lbl.val ∧ lbl.val ≤ 45) (length buf : U64) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    vspace.decode_vspace_flush st ar s a lbl length (.Pml4 ptr mp asid) buf ⦃ res => VsTopPostA (L := L) AR Z OS m σ
      ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.spec (Fl4SpecA64.decodeFl4VsInvFlush (Z := Unit)
        (Fl4SpecA64.specLabelWord (labNA lbl.val)) (args.map UScalar.bv) cte
        (.pageTableCap (specPtr ptr) .vsRootPtT (mapDataA mp asid 0#u64)) exs)).run σ) s a res ⦄ := by
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  unfold vspace.decode_vspace_flush
  simp only [hct, bind_ok]
  by_cases h2 : length < 2#u64
  · rw [if_pos h2]
    simp only [error.truncated, bind_ok, WP.spec_ok]
    have : length.val < 2 := by scalar_tac
    exact ⟨rfl, rfl, .truncatedMessage, run_liftME_errA (vsFl_truncA cte exs _ _ _ _ (by simp only [List.length_map]; omega)),
      Or.inl trivial⟩
  rw [if_neg h2]
  have h2' : 2 ≤ args.length := by
    have : ¬ length.val < 2 := fun h => h2 (by scalar_tac)
    omega
  obtain ⟨a0, a1, r', rfl⟩ : ∃ a0 a1 r', args = a0 :: a1 :: r' := by
    match args, h2' with
    | a0 :: a1 :: r', _ => exact ⟨_, _, _, rfl⟩
  simp only [List.map_cons]
  rw [hargs 0#u64 a0 (by simp), bind_ok, hargs 1#u64 a1 (by simp), bind_ok]
  have hle : a1 ≤ a0 ↔ a1.bv ≤ a0.bv := by rw [BitVec.le_def]; exact Iff.rfl
  by_cases h3 : a1 ≤ a0
  · rw [if_pos h3]
    simp only [error.invalid_arg, bind_ok, WP.spec_ok]
    exact ⟨rfl, rfl, .invalidArgument 1, run_liftME_errA (vsFl_leA cte exs _ _ _ _ _ _ (hle.1 h3)), Or.inl rfl⟩
  rw [if_neg h3]
  have h3' : ¬ a1.bv ≤ a0.bv := fun h => h3 (hle.2 h)
  by_cases h4 : a1 > fl4_abi.consts.USER_TOP
  · rw [if_pos h4]
    simp only [error.illegal, bind_ok, WP.spec_ok]
    exact ⟨rfl, rfl, .illegalOperation, run_liftME_errA (vsFl_topA cte exs _ _ _ _ _ _ h3' ((top_iffA a1).2 h4)),
      Or.inl trivial⟩
  rw [if_neg h4]
  have h4' : ¬ Fl4SpecA64.userVtop < a1.bv := fun h => h4 ((top_iffA a1).1 h)
  cases mp
  · simp only [Bool.false_eq_true, ↓reduceIte, error.invalid_cap, bind_ok, WP.spec_ok]
    exact ⟨rfl, rfl, .invalidCapability 0, run_liftME_errA (vsFl_unmA cte exs _ _ _ _ _ h3' h4'),
      Or.inr ⟨0#u64, rfl, rfl⟩⟩
  -- a mapped root cap: the ASID's root
  have hwf : asid.val < 65536 := by
    obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
    rw [hcap] at hrel0
    exact lt_of_lt_of_eq hrel0.1 (by norm_num)
  rw [show mapDataA true asid 0#u64 = some (asidOfA asid, (0#u64 : U64).bv) from rfl]
  have hD0 := vsFl_bodyA (σ := σ) cte exs (Fl4SpecA64.specLabelWord (labNA lbl.val)) a0.bv a1.bv (r'.map UScalar.bv)
    (specPtr ptr) (asidOfA asid) (0#u64 : U64).bv h3' h4'
  simp only [↓reduceIte, vspace.find_vspace_for_asid]
  refine WP.spec_bind (WP.spec_and (find_asid_findA E.j.1.vs E.j.2.2.1.obj hwf) (find_asid_tbA E.j.1.vs hwf))
    fun res ⟨hf, ht⟩ => ?_
  rcases res with w | e
  swap
  · have he : e = .InvalidRoot := ht
    subst he
    simp only [WP.spec_ok]
    exact ⟨rfl, rfl, .failedLookup false .invalidRoot, run_liftME_errA (hD0.trans (vsFlTail_errA (findVs_errA hf))),
      Or.inl ⟨rfl, trivial⟩⟩
  obtain ⟨hv, hk⟩ := hf
  have hrun := lefo_okA (findVs_runA hv hk)
  by_cases hw : w = ptr
  swap
  · simp only [show (w != ptr) = true by simpa using hw, ↓reduceIte, error.invalid_cap, bind_ok, WP.spec_ok]
    exact ⟨rfl, rfl, .invalidCapability 0,
      run_liftME_errA (hD0.trans (vsFlTail_neA hrun (fun e => hw (specPtr_inj e)))), Or.inr ⟨0#u64, rfl, rfl⟩⟩
  subst hw
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hT2 := hD0.trans (vsFlTail_okA (lab := Fl4SpecA64.specLabelWord (labNA lbl.val)) (a0 := a0.bv) (a1 := a1.bv) hrun)
  obtain ⟨hrT, hrL⟩ := ht
  have R := E.j.1.vs
  refine WP.spec_bind (lookup_pt_slotA R hrT hrL (vsReachA_of_vspaceForAsid R E.j.2.2.1.obj hrT hv) a0)
    fun lu ⟨p, hp, l, hl3, hsh, hlv, hsl, _, hLs, hreachP⟩ => ?_
  rw [L.read_eq, bind_ok]
  have hk3 : Z.Lv p ≤ 3 := by omega
  rw [is_page_shA (k := Z.Lv p) (by rw [hsh]; omega) hk3, bind_ok]
  obtain ⟨tq, hkq, htq, hrq⟩ := R.pt p hp
  have hidx := idxA_lt a0 lu.shift
  have hpte := ptesOf_atA hkq (ptT := Fl4SpecA64.levelType (lvA l))
    (by rw [htq, levelType_lvA hl3]; congr 1; omega) (R.al_mod hp) hidx
  rw [← hsl] at hpte
  have hpre : PteRelA Z.S1 Z.Lv (Z.Lv p) (L.mem s lu.slot) (Fl4SpecA64.ptApply tq (idxA a0 lu.shift).bv) := by
    rw [hsl]; exact hrq hreachP _ hidx
  generalize Fl4SpecA64.ptApply tq (idxA a0 lu.shift).bv = pte at hpte hpre
  rw [lookupFramePte_atA hLs hpte] at hT2
  obtain ⟨x, hkx, hst, hset, J1, T1, C1⟩ := restart_onlyJA E RS hTr
  -- the descriptor is a page exactly when l4v's `lookup_frame` finds one
  have hpg : isPageA (L.mem s lu.slot) (Z.Lv p) = true ↔ (pte.isPagePTE = true ∧ lvA l ≤ 2) := by
    rw [isPageA_iff, lvA_le2 hl3]
    cases pte with
    | invalidPTE =>
      have h0 : dBitA (L.mem s lu.slot) 0 = false := hpre
      simp [h0, Fl4SpecA64.PTE.isPagePTE]
    | pageTablePTE _ =>
      obtain ⟨hk, -, hb1, -⟩ := hpre
      simp only [Fl4SpecA64.PTE.isPagePTE, Bool.false_eq_true, false_and, iff_false, not_and]
      intro _ h; exact absurd (h.1 hb1) (by omega)
    | pagePTE _ _ _ _ =>
      obtain ⟨hk0, -, hb0, hb1, -⟩ := hpre
      exact iff_of_true ⟨hb0, hb1⟩ ⟨rfl, by omega⟩
  by_cases hpg' : isPageA (L.mem s lu.slot) (Z.Lv p) = true
  swap
  · -- nothing is mapped at `start`: the restart, `vspaceNothing`
    rw [if_neg hpg', hst, bind_ok]
    rw [if_neg (fun h => hpg' (hpg.2 h))] at hT2
    obtain ⟨σ', hp', hms⟩ := perfVs_memA .vspaceNothing (stUpdA σ σ.curThread x .restart)
    refine (WP.spec_ok _).2 ⟨_, okD_memA (run_liftME_okA (hT2.trans vsFF_noneA)), _, hset, σ', [], hp', Z, rfl, rfl,
      J1.of_msA hms, T1, fun C => (C1 C).of_tyA (TyKeepA.of_kheap (by obtain ⟨ms, rfl⟩ := hms; rfl))⟩
  rw [if_pos hpg']
  obtain ⟨hpP, hl2⟩ := hpg.1 hpg'
  rw [if_pos ⟨hpP, hl2⟩] at hT2
  have hl2' : l ≤ 2 := (lvA_le2 hl3).1 hl2
  cases pte with
  | invalidPTE => simp [Fl4SpecA64.PTE.isPagePTE] at hpP
  | pageTablePTE _ => simp [Fl4SpecA64.PTE.isPagePTE] at hpP
  | pagePTE pa sm at' rt =>
  obtain ⟨-, -, -, -, -, -, -, hrt, -⟩ := hpre
  -- the page-crossing check
  have hs64 : lu.shift.val < 64 := by omega
  have e63 : (lu.shift &&& 63#u64) = lu.shift :=
    UScalar.eq_of_val_eq (by
      rw [and_maskA lu.shift 6 _ rfl]; exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega))
  simp only [lift, bind_ok]
  rw [e63, CapRt.shl_u64_eq 1#u64 lu.shift hs64, bind_ok]
  try simp only [lift, bind_ok]
  rw [ws1A lu.shift hs64]
  have ha1 : 1 ≤ a1.val := by
    have : ¬ a1.val ≤ a0.val := h3
    omega
  obtain ⟨z, hz, hzv⟩ := spec_ex_fd (U64.sub_spec (x := a1) (y := 1#u64) (by scalar_tac))
  rw [hz, bind_ok]
  try simp only [lift, bind_ok]
  have hzv' : z.val = a1.val - 1 := by scalar_tac
  have hz1 : a1.bv - 1 = z.bv := by
    apply BitVec.eq_of_toNat_eq
    have e1 : z.bv.toNat = a1.bv.toNat - 1 := hzv'
    have e2 : 1 ≤ a1.bv.toNat := ha1
    rw [e1]
    bv_omega
  generalize hM : (⟨BitVec.ofNat 64 (2 ^ lu.shift.val - 1)⟩ : U64) = M
  have hmaskM : Fl4SpecA64.mask (12 + 9 * l) = M.bv := by rw [mask_pgA hl2', ← hsh, ← hM]
  have hpb : ∀ v : U64, Fl4SpecA64.pageBase v.bv (Fl4SpecA64.vmsizeOfLevel (lvA l)) = (v &&& ~~~M).bv := fun v => by
    unfold Fl4SpecA64.pageBase
    rw [pbfs_lvA hl2', hmaskM]
    rfl
  have hbl : Fl4SpecA64.mask (Fl4SpecA64.ptBitsLeft (Fl4SpecA64.levelOfVmsize (Fl4SpecA64.vmsizeOfLevel (lvA l)))) =
      M.bv := by
    rw [lvOf_lvA hl2', ptBitsLeft_lvA hl3, hmaskM]
  by_cases hr : (a0 &&& ~~~M) = (z &&& ~~~M)
  swap
  · rw [if_pos (bne_iff_ne.2 hr)]
    simp only [error.range, bind_ok, WP.spec_ok]
    have hne : Fl4SpecA64.pageBase a0.bv (Fl4SpecA64.vmsizeOfLevel (lvA l)) ≠
        Fl4SpecA64.pageBase (a1.bv - 1) (Fl4SpecA64.vmsizeOfLevel (lvA l)) := by
      rw [hz1, hpb a0, hpb z]; exact fun e => hr ((UScalar.eq_equiv_bv_eq _ _).2 e)
    refine ⟨rfl, rfl, _, run_liftME_errA (hT2.trans (vsFF_rangeA hne)), Or.inl ⟨rfl, ?_⟩⟩
    rw [hpb a0, hbl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    exact (wa_valm _ _).symm
  rw [if_neg (show ¬ ((a0 &&& ~~~M) != (z &&& ~~~M)) = true by rw [hr, bne_self_eq_false]; exact Bool.false_ne_true)]
  have heq : Fl4SpecA64.pageBase a0.bv (Fl4SpecA64.vmsizeOfLevel (lvA l)) =
      Fl4SpecA64.pageBase (a1.bv - 1) (Fl4SpecA64.vmsizeOfLevel (lvA l)) := by
    rw [hz1, hpb a0, hpb z, hr]
  -- the EL1 rights check
  have hinvI := (labNA_vsFlA lbl.val hl.1 hl.2).2
  have hrw : (Fl4SpecA64.PTE.pagePTE pa sm at' rt).pteRights = Fl4SpecA64.vmReadWrite ↔
      apA (L.mem s lu.slot) = 1 := by
    show rt = _ ↔ _; rw [hrt]; exact pteRights_rwA _
  rw [is_inv_vsA hl, bind_ok]
  obtain ⟨c, hc⟩ := page_cache_op_okA lbl
  have hn1 : lbl.val = 43 → apA (L.mem s lu.slot) = 1 →
      ¬ (Fl4SpecA64.labelToFlushType (Fl4SpecA64.specLabelWord (labNA lbl.val)) = .invalidate ∧
        (Fl4SpecA64.PTE.pagePTE pa sm at' rt).pteRights ≠ Fl4SpecA64.vmReadWrite) :=
    fun _ h1 h => h.2 (hrw.2 h1)
  have hn2 : ¬ lbl.val = 43 →
      ¬ (Fl4SpecA64.labelToFlushType (Fl4SpecA64.specLabelWord (labNA lbl.val)) = .invalidate ∧
        (Fl4SpecA64.PTE.pagePTE pa sm at' rt).pteRights ≠ Fl4SpecA64.vmReadWrite) :=
    fun hi h => hi (hinvI.1 h.1)
  obtain ⟨d, hd, -⟩ := spec_ex_fd (U64.sub_spec (x := a1) (y := a0) (by scalar_tac))
  have hpbs : vspace.page_base (L.mem s lu.slot) lu.shift = ok ⟨pageBaseA (L.mem s lu.slot) (Z.Lv p)⟩ :=
    page_base_shA (by rw [hsh]; unfold shiftA; omega)
  obtain ⟨σ', hp', hms⟩ := perfVs_memA (.vspaceFlush (Fl4SpecA64.labelToFlushType
    (Fl4SpecA64.specLabelWord (labNA lbl.val))) a0.bv (a1.bv - 1)
    (Fl4SpecA64.pteBaseAddr (.pagePTE pa sm at' rt) + (a0.bv &&& Fl4SpecA64.mask (Fl4SpecA64.ptBitsLeft
      (Fl4SpecA64.levelOfVmsize (Fl4SpecA64.vmsizeOfLevel (lvA l)))))) (specPtr w) (asidOfA asid))
    (stUpdA σ σ.curThread x .restart)
  have hTC : CarryA Z (L.mem s) σ → CarryA Z (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) σ' :=
    fun C => (C1 C).of_tyA (TyKeepA.of_kheap (by obtain ⟨ms, rfl⟩ := hms; rfl))
  by_cases hinv : lbl.val = 43
  · rw [if_pos (decide_eq_true hinv)]
    obtain ⟨r, hr', hriff⟩ := rights_ofA (L.mem s lu.slot)
    rw [hr', bind_ok]
    by_cases hrr : r = capability.VM_READ_WRITE
    · rw [if_neg (show ¬ ((r != capability.VM_READ_WRITE) = true) by rw [hrr, bne_self_eq_false]; exact Bool.false_ne_true), hst, bind_ok, hpbs, bind_ok, hc, bind_ok, hd, bind_ok]
      exact WP.spec_bind (K.cacheOp a Z.hw _ _ _ _ _ _ J1.1.ar) fun a' ha' => (WP.spec_ok _).2
        ⟨_, okD_memA (run_liftME_okA (hT2.trans (vsFF_okA heq (hn1 hinv (hriff.1 hrr))))), _, hset, σ', [], hp', Z, rfl, rfl,
          (J1.of_arA ha').of_msA hms, T1, hTC⟩
    · rw [if_pos (bne_iff_ne.2 hrr)]
      simp only [error.illegal, bind_ok, WP.spec_ok]
      exact ⟨rfl, rfl, .illegalOperation,
        run_liftME_errA (hT2.trans (vsFF_rightsA heq ⟨hinvI.2 hinv, fun h => hrr (hriff.2 (hrw.1 h))⟩)),
        Or.inl trivial⟩
  · rw [if_neg (by simpa using hinv), hst, bind_ok, hpbs, bind_ok, hc, bind_ok, hd, bind_ok]
    exact WP.spec_bind (K.cacheOp a Z.hw _ _ _ _ _ _ J1.1.ar) fun a' ha' => (WP.spec_ok _).2
      ⟨_, okD_memA (run_liftME_okA (hT2.trans (vsFF_okA heq (hn2 hinv)))), _, hset, σ', [], hp', Z, rfl, rfl,
        (J1.of_arA ha').of_msA hms, T1, hTC⟩

/-! ## The top -/

set_option maxHeartbeats 1000000 in
/-- **The VSpace-root cap-kind top, total** (module docstring; ruling 02:15Z item 1): `decode_invocation` on a
`Cap::Pml4` against `fl4ArchDecodeInvocation` at FL4's label, with `VsTopPostA`, every label. -/
theorem decInv_vspace_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (ptr asid : U64) (mp : Bool) (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Pml4 ptr mp asid)
    (lbl length buf : U64) (block call cd fp calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.Pml4 ptr mp asid) block call cd fp buf ex
      ⦃ res => VsTopPostA (L := L) AR Z OS m σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling
        (Fl4SpecA64.fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte
        (.pageTableCap (specPtr ptr) .vsRootPtT (mapDataA mp asid 0#u64)) exs).run σ) s a res ⦄ := by
  by_cases hfl : 42 ≤ lbl.val ∧ lbl.val ≤ 45
  · rw [decode_vs_flushA ar lbl length _ ptr asid mp block call cd fp buf ex hfl, fl4LabelOf_bvA,
      dec_vsFlushA calling xSlot cte exs _ _ (vsFlush_inNA hfl)]
    exact vs_flushJA K E RS hTr cte hab ptr asid mp hcap lbl hfl length buf args hlen hargs exs
  have hLbl : lbl.val < 42 ∨ 45 < lbl.val := by omega
  rw [decode_vs_otherA ar lbl length _ ptr asid mp block call cd fp buf ex hLbl,
    dec_vsOtherA calling _ xSlot cte exs _ (by rw [fl4LabelOf_bvA]; exact vsFlush_ofNA hLbl)]
  exact (WP.spec_ok _).2 ⟨rfl, rfl, .illegalOperation, rfl, Or.inl trivial⟩

end rs

end

end Fl4ProofsA64.P3
