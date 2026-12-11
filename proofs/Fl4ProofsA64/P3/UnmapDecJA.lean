/-
P3 (aarch64, A64-P3 S3 gen 26, ruling 22:56Z items 1–3): **the `ARMPageUnmap` / `ARMPageTableUnmap` tops at the
decoder** — `P3/UnmapTopJA`'s `page_unmap_jA` / `pt_unmap_jA` with their cap facts discharged from the entry relation,
the spec's decoder (`Ext/Invocation`'s `fl4ArchDecodeInvocation`) matched, and the decode-site facts at `w0` / `w1`.
The x86 counterparts are `EptCore.frameUnmapF` / `P3/EptTableUnmapDec` (`VmEptState.tableUnmapDec`,
`zv_eD_unmapF`).

* **Item 1 (cap facts).** The unmapped caps FL4 writes (`Frame fp sz rt dev false false 0 0`, `PageTable ptr false 0
  0`) get `EncWf` from the invoked cap's (`CapRt.decodeF_encWf`), `CapRelA` from its `CapWfA` (`StateRelA.getAbsA`;
  `extUnmappedFrame` / `updateMapData … none` of the invoked cap's abstract cap is `absCapA` of the unmapped one),
  `UA` from the shape (`UA.of_shapeA`), `CapObjOkA` by construction; `asid < 2^16` from `CapWfA`, the plain frame's
  `VaOkE` from `JAtZA.vaOkE`. **`VsPgOffOSA.of_apA`**: `VsPgOffOSA` (gen 25's lemma hypothesis of the tops) follows
  from `JEntA.ap` (`SlotApA.vs` / `.ext`: the Stage-1 tables' and windows' level-1 words are `VsFootA`, the Stage-2
  roots' and tables' are `ExtFootE`), so it is no longer a hypothesis of the decoder-level tops.
  **Not discharged: `hp`** (the table's ghost membership, `Z.S1` at depth ≥ 1 or `Z.T2`): no field of `JAtZAX` /
  `CapValidA` / `CapObjOkA` ties a mapped `Cap::PageTable` to the relation's tables (x86 carries it in
  `EptCore.capTbl`), so it stays a hypothesis (open question for the Architect).
* **Item 2 (the decoder).** **`dec_pgUnmapA`**: l4v+FL4's `fl4ArchDecodeInvocation` at `ARMPageUnmap` of a mapped
  frame cap (`absFrameE`: `frameCap` whose ASID names an FL4 root of kind `k`, `extKindOfAsid`; or `stage2FrameCap`,
  `k = stage2`) has the single outcome `.extVSpace (.pageUnmap k cap cte)`; **`dec_ptUnmapA`**: at
  `ARMPageTableUnmap` of a mapped page-table cap whose ASID names an FL4 root of kind `k`, final (`isFinalCap'`), the
  single outcome `.extVSpace (.tableUnmap k cap cte)`. **`asidRootKind_stUpdA`**: the restart's TCB update keeps
  `asidRootKind`, so the decoder's `k` (at the decode state) is the tops' (at the restart state).
  **`page_unmap_decJA`** / **`pt_unmap_decJA`**: the decoder's outcome and, for that `k`, FL4's `decode_frame` /
  `decode_page_table` against the restart and `performExtVSpace`, with `JAtZAX` at FL4's returned arch state (ruling
  Q4) and the tree. Finality: FL4's `is_final_capability = ok true` and the spec's `isFinalCap'` are both hypotheses
  of `pt_unmap_decJA` (the A64 twin of x86's `fin_iff_of` — `FinInv`, `finF_iff`, `final_iff` — is not ported yet).
* **Item 3 (`w0` / `w1`).** `ExtTabOffA` is vacuous at both boot witnesses (no Stage-2 root, window or Stage-2 table:
  `ExtTabOffA.of_emptyA`, **`extTabOff_w0A`**, **`extTabOff_w1A`**); `VsPgOffOSA` at `w0` is vacuous
  (**`vsPgOffOS_w0A`**) and at `w1` follows from `w1_jEntA_ex`'s `SlotApA` (**`vsPgOffOS_w1A`**).

**S3 gen 27 (ruling 23:23Z items 1–3).** `hp` stays a hypothesis of `pt_unmap_decJA` (no `CapObjOkA` change).
**Changed statement**: `pt_unmap_decJA`'s two finality hypotheses (FL4's `hf` and the spec's `hfS`) are joined into
the carried invariant `hFI : FinInvA Z.th (L.mem s) σ Z.G` (`P3/FinDefsA`) and FL4's `hf`; the spec's finality is
derived (`fin_iff_ofA`). Item 3, a **non-final** page-table cap: **`dec_ptUnmap_nfA`** (the spec's decoder is
`RevokeFirst` at the unchanged state, any mapping, any root kind; `dec_ptUnmapSpec_nfA` for l4v's arm),
**`decode_pt_nfA`** (FL4's `decode_page_table` returns `RevokeFirst`, nothing written) and **`pt_unmap_nfJA`** (both
with `FinInvA`, the error relation and `JAtZAX` as at the entry).

**S3 gen 29 (ruling 00:45Z items 3–4). Changed statements**: `pt_unmap_decJA` takes `hPC : PtCapInA Z (L.mem s)`
(`P3/FinKeepA`) in place of `hp` (derived, `PtCapInA.hpA`; `hp` retired); `page_unmap_decJA` / `pt_unmap_decJA` (as
`P3/UnmapTopJA`'s tops) also conclude `CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3` (`P3/CarryA`).

Named premises: `ArchKeepsA` [P] and `S2IpaE` [P] (as `P3/UnmapTopJA`). Decode-site hypotheses `TabOffA`,
`ExtTabOffA`, `RsSiteA` (standing). No new named premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.UnmapTopJA
import Fl4ProofsA64.P3.CnodeFrontA
import Fl4ProofsA64.P3.JEntW1A
import Fl4ProofsA64.P3.FinDefsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The restart keeps the ASID's root kind -/

section kind
open Fl4SpecA64

theorem vspaceForAsid_congrA {σ σ' : State Unit} (ha : σ'.archState = σ.archState)
    (hp : asidPoolsOf σ' = asidPoolsOf σ) (a : Asid) : vspaceForAsid a σ' = vspaceForAsid a σ := by
  by_cases h : 0 < a
  · rw [vspaceForAsid_posA h, vspaceForAsid_posA h]
    unfold specVsA
    rw [ha, hp]
  · unfold vspaceForAsid Fl4Spec.Lookup.oassert
    simp only [if_neg h]
    rfl

variable {σ : State Unit} {t : ObjRef} {x : Tcb} {ts : ThreadState}

theorem aobjsOf_stUpdA (hk : σ.kheap t = some (.tcb x)) : aobjsOf (stUpdA σ t x ts) = aobjsOf σ := by
  funext p
  by_cases e : p = t
  · subst e
    simp only [aobjsOf, stUpdA, setObjA, Fl4Spec.optMap, Function.update_self, hk, aobjOf]
  · simp only [aobjsOf, stUpdA, setObjA, Fl4Spec.optMap, Function.update_of_ne e]

theorem extObjAt_stUpdA (hk : σ.kheap t = some (.tcb x)) (r : ObjRef) :
    extObjAt (stUpdA σ t x ts) r = extObjAt σ r := by
  by_cases e : r = t
  · subst e
    simp only [extObjAt, stUpdA, setObjA, Function.update_self, hk]
  · simp only [extObjAt, stUpdA, setObjA, Function.update_of_ne e]

/-- **The restart keeps the ASID's root kind** (module docstring, item 2). -/
theorem asidRootKind_stUpdA (hk : σ.kheap t = some (.tcb x)) (a : Asid) :
    asidRootKind (stUpdA σ t x ts) a = asidRootKind σ a := by
  have hv : vspaceForAsid a (stUpdA σ t x ts) = vspaceForAsid a σ :=
    vspaceForAsid_congrA (σ := σ) (σ' := stUpdA σ t x ts) rfl
      (by show Fl4Spec.optMap (aobjsOf (stUpdA σ t x ts)) asidPoolOf = Fl4Spec.optMap (aobjsOf σ) asidPoolOf
          rw [aobjsOf_stUpdA hk]) a
  have hr : rootKindAt (stUpdA σ t x ts) = rootKindAt σ := by
    funext r; unfold rootKindAt; rw [extObjAt_stUpdA hk]
  unfold asidRootKind
  rw [hv, hr]

end kind

/-! ## The spec's decoder (item 2) -/

section dec
open Fl4SpecA64

theorem flushLbl_unmapA :
    isPageFlushLabel (invocationType (specLabelWord (archL .armPageUnmap))) = false := by
  show isPageFlushLabel (invocationType (BitVec.ofNat 64
    (InvocationLabel.archInvocationLabel .armPageUnmap).fromEnum)) = false
  rw [invocationType_fromEnumA]; rfl

variable (calling : Bool) (args : List Data) (xSlot : CapRef) (cte : CslotPtr) (exs : List (Cap × CslotPtr))
  {σ : State Unit}

/-- The spec's `ARMPageUnmap` of a mapped plain frame cap whose ASID names an FL4 root of kind `k`. -/
theorem dec_pgUnmapFrA (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool) (asid : Asid) (va : VSpaceRef)
    {k : ExtRootKind} (hk : asidRootKind σ asid = some k) (hk1 : k ≠ .stage1) :
    (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageUnmap) args xSlot cte
        (.frameCap p R sz dev (some (asid, va))) exs).run σ =
      ({(.ok (.extVSpace (.pageUnmap k (.frameCap p R sz dev (some (asid, va))) cte)), σ)}, False) := by
  have h1 : ¬ (archL .armPageUnmap = Fl4Label.ext .armPageDeriveSubframe) := fun h => by cases h
  have h2 : ¬ (archL .armPageUnmap = Fl4Label.ext .armPageTestAndClearAccessed) := fun h => by cases h
  have h4 : ¬ (archL .armPageUnmap = archL .armPageMap ∧ args.length > 2 ∧ exs.length > 0) :=
    fun h => by cases h.1
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg h1, if_neg h2, flushLbl_unmapA, if_neg Bool.false_ne_true, if_neg h4, if_pos rfl]
  refine (run_bind_okD (run_liftE_stD (extKindOfAsid_someA hk hk1)) _).trans ?_
  rfl

/-- The spec's `ARMPageUnmap` of a Stage-2 frame cap: always `.pageUnmap .stage2`. -/
theorem dec_pgUnmapS2A (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool)
    (mp : Option (Asid × VSpaceRef)) :
    (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageUnmap) args xSlot cte
        (.ext (.stage2FrameCap p R sz dev mp)) exs).run σ =
      ({(.ok (.extVSpace (.pageUnmap .stage2 (.ext (.stage2FrameCap p R sz dev mp)) cte)), σ)}, False) := by
  have h1 : ¬ (archL .armPageUnmap = Fl4Label.ext .armPageDeriveSubframe) := fun h => by cases h
  have h2 : ¬ (archL .armPageUnmap = Fl4Label.ext .armPageTestAndClearAccessed) := fun h => by cases h
  have h4 : ¬ (archL .armPageUnmap = archL .armPageMap ∧ args.length > 2 ∧ exs.length > 0) :=
    fun h => by cases h.1
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg h1, if_neg h2, flushLbl_unmapA, if_neg Bool.false_ne_true, if_neg h4, if_pos rfl]
  rfl

/-- **The spec's `ARMPageUnmap` of a mapped FL4-root frame cap** (module docstring, item 2). -/
theorem dec_pgUnmapA (isEpt : Bool) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool) (asid : Asid)
    (va : VSpaceRef) {k : ExtRootKind} (hk : isEpt = false → asidRootKind σ asid = some k ∧ k ≠ .stage1)
    (he : isEpt = true → k = .stage2) :
    (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageUnmap) args xSlot cte
        (absFrameE isEpt p R sz dev (some (asid, va))) exs).run σ =
      ({(.ok (.extVSpace (.pageUnmap k (absFrameE isEpt p R sz dev (some (asid, va))) cte)), σ)}, False) := by
  cases isEpt with
  | true =>
    obtain rfl := he rfl
    exact dec_pgUnmapS2A calling args xSlot cte exs p R sz dev _
  | false =>
    obtain ⟨h1, h2⟩ := hk rfl
    exact dec_pgUnmapFrA calling args xSlot cte exs p R sz dev asid va h1 h2

/-- **The spec's `ARMPageTableUnmap` of a final mapped page-table cap on an FL4 root** (module docstring, item 2;
x86 `zv_eD_unmapF`). -/
theorem dec_ptUnmapA (p : ObjRef) (asid : Asid) (va : VSpaceRef) {k : ExtRootKind}
    (hk : asidRootKind σ asid = some k) (hk1 : k ≠ .stage1)
    (hf : isFinalCap' (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT (some (asid, va)))) σ) :
    (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageTableUnmap) args xSlot cte
        (.pageTableCap p .normalPtT (some (asid, va))) exs).run σ =
      ({(.ok (.extVSpace (.tableUnmap k (.pageTableCap p .normalPtT (some (asid, va))) cte)), σ)}, False) := by
  have hF : isFinalCap (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT (some (asid, va)))) σ =
      ({(true, σ)}, False) := by
    show ({(decide (isFinalCap' (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT (some (asid, va)))) σ), σ)},
      False) = _
    rw [decide_eq_true hf]
  have h4 : ¬ (archL .armPageTableUnmap = archL .armPageTableMap ∧ args.length > 1 ∧ exs.length > 0) :=
    fun h => by cases h.1
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg h4, if_pos rfl]
  refine (run_bind_okD (run_liftE_stD (extKindOfAsid_someA hk hk1)) _).trans ?_
  dsimp only
  refine (run_bind_okD (run_liftE_stD hF) _).trans ?_
  simp only [Fl4Spec.NonDetE.unlessE, eq_self_iff_true, if_true, ndE_pure_bindD]
  rfl

/-! ### Item 3 (gen 27): a non-final page-table cap, on any root and any mapping -/

theorem invType_ptUnmapA :
    invocationType (specLabelWord (archL .armPageTableUnmap)) = .archInvocationLabel .armPageTableUnmap := by
  show invocationType (BitVec.ofNat 64 (InvocationLabel.archInvocationLabel .armPageTableUnmap).fromEnum) = _
  exact invocationType_fromEnumA _

theorem isFinalCap_falseA {c : Cap} (h : ¬ isFinalCap' (Z := Unit) c σ) :
    isFinalCap (Z := Unit) c σ = ({(false, σ)}, False) := by
  show ({(decide (isFinalCap' (Z := Unit) c σ), σ)}, False) = _
  rw [decide_eq_false h]

/-- l4v's `decode_page_table_invocation` at `ARMPageTableUnmap` of a non-final cap: `RevokeFirst`. -/
theorem dec_ptUnmapSpec_nfA (p : ObjRef) (mp : Option (Asid × VSpaceRef))
    (hnf : ¬ isFinalCap' (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT mp)) σ) :
    (Fl4Spec.NonDetE.liftME Fl4ArchInvocation.spec (archDecodeInvocation (Z := Unit) (specLabelWord (archL .armPageTableUnmap))
      args xSlot cte (.pageTableCap p .normalPtT mp) exs)).run σ = ({(.error .revokeFirst, σ)}, False) := by
  unfold Fl4Spec.NonDetE.liftME
  refine run_bind_errorD ?_ _
  unfold archDecodeInvocation
  dsimp only
  unfold decodePageTableInvocation
  try dsimp only
  rw [invType_ptUnmapA, if_neg (fun h => by cases h), if_pos rfl]
  refine (run_bind_okD (run_liftE_stD (isFinalCap_falseA hnf)) _).trans ?_
  exact unlessE_neg_runX (by simp) _ _ _

/-- **The spec's `ARMPageTableUnmap` of a non-final page-table cap** (item 3): `RevokeFirst`, the state unchanged,
whatever the cap's mapping and root kind. -/
theorem dec_ptUnmap_nfA (p : ObjRef) (mp : Option (Asid × VSpaceRef))
    (hnf : ¬ isFinalCap' (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT mp)) σ) :
    (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageTableUnmap) args xSlot cte
        (.pageTableCap p .normalPtT mp) exs).run σ = ({(.error .revokeFirst, σ)}, False) := by
  have hsp := dec_ptUnmapSpec_nfA args xSlot cte exs p mp hnf
  have h4 : ¬ (archL .armPageTableUnmap = archL .armPageTableMap ∧ args.length > 1 ∧ exs.length > 0) :=
    fun h => by cases h.1
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg h4, if_pos rfl]
  rcases mp with _ | ⟨asid, va⟩
  · exact hsp
  dsimp only
  rcases hk : asidRootKind σ asid with _ | k
  · exact (run_bind_okD (run_liftE_stD (extKindOfAsid_noneA (Or.inl hk))) _).trans hsp
  by_cases hk1 : k = .stage1
  · subst hk1
    exact (run_bind_okD (run_liftE_stD (extKindOfAsid_noneA (Or.inr hk))) _).trans hsp
  refine (run_bind_okD (run_liftE_stD (extKindOfAsid_someA hk hk1)) _).trans ?_
  dsimp only
  refine (run_bind_okD (run_liftE_stD (isFinalCap_falseA hnf)) _).trans ?_
  exact unlessE_neg_runX (by simp) _ _ _

/-! ### Item 3 (gen 27): the l4v arms (unmapped caps, caps on a Stage-1 root or on no root) -/

/-- The cap's mapping names no FL4 root: unmapped, or mapped on a Stage-1 root or on none. -/
def NoExtMapA (σ : State Unit) : Option (Asid × VSpaceRef) → Prop
  | none => True
  | some (asid, _) => asidRootKind σ asid = none ∨ asidRootKind σ asid = some .stage1

theorem invType_pgUnmapA :
    invocationType (specLabelWord (archL .armPageUnmap)) = .archInvocationLabel .armPageUnmap := by
  show invocationType (BitVec.ofNat 64 (InvocationLabel.archInvocationLabel .armPageUnmap).fromEnum) = _
  exact invocationType_fromEnumA _

/-- **The spec's `ARMPageUnmap` of a plain frame cap on no FL4 root** (item 3): l4v's `PageUnmap` invocation. -/
theorem dec_pgUnmap_specA (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool)
    (mp : Option (Asid × VSpaceRef)) (hk : NoExtMapA σ mp) :
    (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageUnmap) args xSlot cte
        (.frameCap p R sz dev mp) exs).run σ =
      ({(.ok (.spec (.invokePage (.pageUnmap (.frameCap p R sz dev mp) cte))), σ)}, False) := by
  have hsp : (Fl4Spec.NonDetE.liftME Fl4ArchInvocation.spec (archDecodeInvocation (Z := Unit)
      (specLabelWord (archL .armPageUnmap)) args xSlot cte (.frameCap p R sz dev mp) exs)).run σ =
      ({(.ok (.spec (.invokePage (.pageUnmap (.frameCap p R sz dev mp) cte))), σ)}, False) := by
    unfold Fl4Spec.NonDetE.liftME
    refine (run_bind_okD ?_ _).trans rfl
    unfold archDecodeInvocation
    dsimp only
    unfold decodeFrameInvocation
    try dsimp only
    rw [invType_pgUnmapA, if_neg (fun h => by cases h), if_pos rfl]
    rfl
  have h1 : ¬ (archL .armPageUnmap = Fl4Label.ext .armPageDeriveSubframe) := fun h => by cases h
  have h2 : ¬ (archL .armPageUnmap = Fl4Label.ext .armPageTestAndClearAccessed) := fun h => by cases h
  have h4 : ¬ (archL .armPageUnmap = archL .armPageMap ∧ args.length > 2 ∧ exs.length > 0) :=
    fun h => by cases h.1
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg h1, if_neg h2, flushLbl_unmapA, if_neg Bool.false_ne_true, if_neg h4, if_pos rfl]
  rcases mp with _ | ⟨asid, va⟩
  · exact hsp
  · exact (run_bind_okD (run_liftE_stD (extKindOfAsid_noneA hk)) _).trans hsp

theorem isFinalCap_trueA {c : Cap} (h : isFinalCap' (Z := Unit) c σ) :
    isFinalCap (Z := Unit) c σ = ({(true, σ)}, False) := by
  show ({(decide (isFinalCap' (Z := Unit) c σ), σ)}, False) = _
  rw [decide_eq_true h]

/-- **The spec's `ARMPageTableUnmap` of a final page-table cap on no FL4 root** (item 3): l4v's
`PageTableUnmap` invocation. -/
theorem dec_ptUnmap_specA (p : ObjRef) (mp : Option (Asid × VSpaceRef)) (hk : NoExtMapA σ mp)
    (hf : isFinalCap' (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT mp)) σ) :
    (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageTableUnmap) args xSlot cte
        (.pageTableCap p .normalPtT mp) exs).run σ =
      ({(.ok (.spec (.invokePageTable (.pageTableUnmap (.pageTableCap p .normalPtT mp) cte))), σ)}, False) := by
  have hsp : (Fl4Spec.NonDetE.liftME Fl4ArchInvocation.spec (archDecodeInvocation (Z := Unit)
      (specLabelWord (archL .armPageTableUnmap)) args xSlot cte (.pageTableCap p .normalPtT mp) exs)).run σ =
      ({(.ok (.spec (.invokePageTable (.pageTableUnmap (.pageTableCap p .normalPtT mp) cte))), σ)}, False) := by
    unfold Fl4Spec.NonDetE.liftME
    refine (run_bind_okD ?_ _).trans rfl
    unfold archDecodeInvocation
    dsimp only
    unfold decodePageTableInvocation
    try dsimp only
    rw [invType_ptUnmapA, if_neg (fun h => by cases h), if_pos rfl]
    refine (run_bind_okD (run_liftE_stD (isFinalCap_trueA hf)) _).trans ?_
    simp only [Fl4Spec.NonDetE.unlessE, eq_self_iff_true, if_true, ndE_pure_bindD]
    rfl
  have h4 : ¬ (archL .armPageTableUnmap = archL .armPageTableMap ∧ args.length > 1 ∧ exs.length > 0) :=
    fun h => by cases h.1
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg h4, if_pos rfl]
  rcases mp with _ | ⟨asid, va⟩
  · exact hsp
  · exact (run_bind_okD (run_liftE_stD (extKindOfAsid_noneA hk)) _).trans hsp

end dec

/-! ## The decode-site facts (items 1 and 3) -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **`VsPgOffOSA` from the entry's slot apartness** (module docstring, item 1). -/
theorem VsPgOffOSA.of_apA {Z : XSetsA} {H : Heap} {OS : Set U64} {kb : U64} (h : SlotApA Z H OS kb) :
    VsPgOffOSA Z OS := by
  intro q j hj hq
  rcases hq with (hT | ⟨r, hr, rfl | rfl⟩) | ⟨y, hy, rfl⟩ | hS
  · exact (h.ext _ (.s2pt q j hT hj)).1
  · exact (h.ext _ (.s2lo q j hr hj)).1
  · exact (h.ext _ (.s2hi r j hr hj)).1
  · exact (h.vs _ (.high y j hy hj)).1
  · exact (h.vs _ (.pt q j hS hj)).1

/-- No Stage-2 root, window or Stage-2 table: `ExtTabOffA` is vacuous (module docstring, item 3). -/
theorem ExtTabOffA.of_emptyA {Z : XSetsA} (hX : Z.X = ∅) (hY : Z.Y = ∅) (hT : Z.T2 = ∅)
    (m : Fl4SpecA64.McState) (s : S) : ExtTabOffA (L := L) Z m s := by
  refine ⟨fun q hq => ?_, fun p hp => ?_⟩
  · exfalso
    rcases hq with (h | ⟨r, hr, -⟩) | ⟨y, hy, -⟩
    · rw [hT] at h; exact Set.notMem_empty _ h
    · rw [hX] at hr; exact Set.notMem_empty _ hr
    · rw [hY] at hy; exact Set.notMem_empty _ hy
  · exfalso
    rcases hp with h | h | h
    · rw [hX] at h; exact Set.notMem_empty _ h
    · rw [hY] at h; exact Set.notMem_empty _ h
    · rw [hT] at h; exact Set.notMem_empty _ h

/-- No VSpace page at all: `VsPgOffOSA` is vacuous. -/
theorem VsPgOffOSA.of_emptyA {Z : XSetsA} (hX : Z.X = ∅) (hY : Z.Y = ∅) (hT : Z.T2 = ∅) (hS : Z.S1 = ∅)
    (OS : Set U64) : VsPgOffOSA Z OS := by
  intro q j _ hq
  exfalso
  rcases hq with (h | ⟨r, hr, -⟩) | ⟨y, hy, -⟩ | h
  · rw [hT] at h; exact Set.notMem_empty _ h
  · rw [hX] at hr; exact Set.notMem_empty _ hr
  · rw [hY] at hy; exact Set.notMem_empty _ hy
  · rw [hS] at h; exact Set.notMem_empty _ h

theorem extTabOff_w0A (kb ib : U64) (nc : Nat) (m : Fl4SpecA64.McState) (s : S) :
    ExtTabOffA (L := L) (bootZA kb ib nc) m s := ExtTabOffA.of_emptyA rfl rfl rfl m s

theorem vsPgOffOS_w0A (kb ib : U64) (nc : Nat) (OS : Set U64) : VsPgOffOSA (bootZA kb ib nc) OS :=
  VsPgOffOSA.of_emptyA rfl rfl rfl rfl OS

theorem extTabOff_w1A (kb ib : U64) (nc : Nat) (m : Fl4SpecA64.McState) (s : S) :
    ExtTabOffA (L := L) (w1ZA kb ib nc) m s := ExtTabOffA.of_emptyA rfl rfl rfl m s

end

open Fl4ProofsA64.P1.W7.R.ST.BootWit in
/-- `VsPgOffOSA` at A64-Boot's concrete `w1` (its `SlotApA`, `w1_jEntA_ex`). -/
theorem vsPgOffOS_w1A :
    VsPgOffOSA (w1ZA 18446603337294938112#u64 18446603338368679936#u64 128) (w1OS 18446603337294938112#u64 18446603338368679936#u64 128) :=
  VsPgOffOSA.of_apA (w1_jEntA_ex (A := Unit) (a := ()) (fun _ _ => True) 0#u64 0#u64 0#u64 0#u64 (fun _ => 0#u64)
    none trivial).1.ap

/-! ## The tops at the decoder (items 1 and 2) -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

set_option maxHeartbeats 2000000 in
/-- **`ARMPageUnmap` on an FL4 root, from the decoder** (module docstring): the spec decoder's single outcome
`.pageUnmap k`, and for it the restart, FL4's `decode_frame` against `performExtVSpace` with `JAtZAX` at FL4's returned
arch state and the tree — `page_unmap_jA` with its cap facts, `h16`, `hVa` and `VsPgOffOSA` discharged. -/
theorem page_unmap_decJA {ar : machine.Arch A} (K : ArchKeepsA ar AR) {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (length buf : U64) (call calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize) (args : List Fl4SpecA64.Data)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev isEpt : Bool) (h0 : asid ≠ 0#u64)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true isEpt asid va) (k : Fl4SpecA64.ExtRootKind)
    (hk : isEpt = false → Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k ∧ k ≠ .stage1)
    (he : isEpt = true → k = .stage2) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (Fl4SpecA64.archL .armPageUnmap) args xSlot cte
        (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)))
        exs).run σ =
      ({(.ok (.extVSpace (.pageUnmap k (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv))) cte)), σ)}, False) ∧
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        ∃ (s3 : S) (σ3 : Fl4SpecA64.State Unit) (fa : Result A),
          vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
              (.Frame fp sz rt dev true isEpt asid va) call buf ex =
            (do let a1 ← fa; ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a1)) ∧
          (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.pageUnmap k
            (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
              (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
          fa ⦃ a' => JAtZAX (L := L) AR Z s3 a' σ3 m ⦄ ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
          (CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3)) := by
  have hsl : IsSlotA Z.th (cslotAddrA cte) := hab.isSlot E.j.1.place
  have hcap' : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev true isEpt asid va := hcap
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap'] at hrel0
  obtain ⟨⟨hr1, hr3, ⟨h16a, -⟩, hov⟩, -⟩ := hrel0
  have hEnc0 : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
  rw [hcap'] at hEnc0
  have hcan : CapRt.Canonical fp ∧ rt.val < 4 := by
    cases isEpt <;> (simp only [CapRt.EncWf] at hEnc0; exact ⟨hEnc0.1, hEnc0.2.1⟩)
  have hVa : isEpt = false → VaOkE va := fun he' => by subst he'; exact E.j.1.vaOkE hsl hcap'
  have hEnc : CapRt.EncWf (.Frame fp sz rt dev false false 0#u64 0#u64) := by
    simp only [CapRt.EncWf]; exact ⟨hcan.1, hcan.2, by simp, Or.inl fun j hj _ => by simp⟩
  have hca : CapRelA (.Frame fp sz rt dev false false 0#u64 0#u64) (.archObjectCap (Fl4SpecA64.extUnmappedFrame
      (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv))))) :=
    ⟨⟨hr1, hr3, by simp, hov⟩, by cases isEpt <;> rfl⟩
  have hok : CapObjOkA Z (.Frame fp sz rt dev false false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), (by intro h; cases h)⟩
  obtain ⟨x, hkx, hset, hrest⟩ := page_unmap_jA K E RS hTO hEO (VsPgOffOSA.of_apA E.ap) hK hT hIpa length buf call
    ex cte hab fp rt asid va sz dev isEpt h0 (lt_of_lt_of_eq h16a (by norm_num)) hVa (vmRightsOfA rt) hcap hEnc hca
    (UA.of_shapeA rfl fun h => by cases h) hok
  exact ⟨dec_pgUnmapA calling args xSlot cte exs isEpt _ _ _ dev _ _ hk he, x, hkx, hset, fun hTr hnul =>
    hrest k (fun he' => by rw [asidRootKind_stUpdA hkx]; exact hk he') hTr hnul⟩

set_option maxHeartbeats 2000000 in
/-- **`ARMPageTableUnmap` on an FL4 root, from the decoder** (module docstring): the spec decoder's single outcome
`.tableUnmap k` (finality given on both sides), and for it the restart, FL4's `decode_page_table` against
`performExtVSpace` with `JAtZAX` at FL4's returned arch state and the tree — `pt_unmap_jA` with its cap facts, `h16`
and `VsPgOffOSA` discharged; the table's membership `hp` from `PtCapInA` (S3 gen 29). -/
theorem pt_unmap_decJA {ar : machine.Arch A} (K : ArchKeepsA ar AR) {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (length buf : U64) (calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize) (args : List Fl4SpecA64.Data)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (ptr asid va : U64) (hPC : PtCapInA Z (L.mem s))
    (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
    (hFI : FinInvA Z.th (L.mem s) σ Z.G) (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
    (hno : FinPtNoOtherA st Z OS s)
    (k : Fl4SpecA64.ExtRootKind) (hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k)
    (hk1 : k ≠ .stage1) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (Fl4SpecA64.archL .armPageTableUnmap) args xSlot cte
        (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) exs).run σ =
      ({(.ok (.extVSpace (.tableUnmap k (.pageTableCap (specPtr ptr) .normalPtT
        (some (BitVec.ofNat 16 asid.val, va.bv))) cte)), σ)}, False) ∧
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        ∃ (s3 : S) (σ3 : Fl4SpecA64.State Unit) (fa : Result A),
          vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
              (.PageTable ptr true asid va) buf ex =
            (do let a1 ← fa; ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a1)) ∧
          (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k
            (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte)
            (stUpdA σ σ.curThread x .restart)).1 ∧
          fa ⦃ a' => (ptr ∉ Z.S1 ∧ ptr ∉ Z.T2) → JAtZAX (L := L) AR Z s3 a' σ3 m ⦄ ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
          (CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3)) := by
  have hcap' : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr true asid va := hcap
  have hp := hPC.hpA E.j.1.place hab hcap'
  have hfS : Fl4SpecA64.isFinalCap' (Z := Unit) (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT
      (some (BitVec.ofNat 16 asid.val, va.bv)))) σ := by
    have := (fin_iff_ofA E.j.1.place E.j.1.st E.j.1.cdt.tree.lk hFI hab
      (by rw [hcap']; exact pt_needsFinA _ _ _ _) (by rw [hcap']; rfl)).1 hf
    rw [hcap'] at this; exact this
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap'] at hrel0
  obtain ⟨h16a, -⟩ := hrel0
  have hEnc0 : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
  rw [hcap'] at hEnc0
  simp only [CapRt.EncWf] at hEnc0
  have hEnc : CapRt.EncWf (.PageTable ptr false 0#u64 0#u64) := by
    simp only [CapRt.EncWf]; exact ⟨hEnc0.1, by simp, Or.inl fun j hj _ => by simp⟩
  have hca : CapRelA (.PageTable ptr false 0#u64 0#u64) (.archObjectCap (Fl4SpecA64.updateMapData
      (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) none)) :=
    ⟨show (0#u64 : U64).val < 2 ^ 16 by simp, rfl⟩
  have hok : CapObjOkA Z (.PageTable ptr false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), trivial⟩
  obtain ⟨x, hkx, hset, hrest⟩ := pt_unmap_jA K E RS hTO hEO (VsPgOffOSA.of_apA E.ap) hK hT hIpa length buf ex cte
    hab ptr asid va (lt_of_lt_of_eq h16a (by norm_num)) hp hf hno hcap hEnc hca ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩ hok
  exact ⟨dec_ptUnmapA calling args xSlot cte exs _ _ _ hk hk1 hfS, x, hkx, hset, fun hTr hnul =>
    hrest k (by rw [asidRootKind_stUpdA hkx]; exact hk) hk1 hTr hnul⟩


/-- FL4's `decode_page_table` at `ARMPageTableUnmap` of a non-final cap: `RevokeFirst`, nothing written. -/
theorem decode_pt_nfA {ar : machine.Arch A} (lbl0 length buf : U64) (slot : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (ptr asid va : U64) (mp : Bool) (hl : lbl0 = fl4_abi.label.ARMPageTableUnmap)
    (hf : cdt.is_final_capability st s slot = ok false) :
    vspace.decode_page_table st ar s a lbl0 length slot (.PageTable ptr mp asid va) buf ex =
      ok (.Err (.Sys .RevokeFirst), s, a) := by
  subst hl
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  unfold vspace.decode_page_table
  simp only [hct, hf, bind_ok, ↓reduceIte, Bool.false_eq_true]

/-- **`ARMPageTableUnmap` of a non-final page-table cap** (item 3): with `FinInvA`, FL4's `is_final_capability =
false` makes the spec's decoder `RevokeFirst` at the unchanged state (any mapping, any root kind), FL4 returns
`RevokeFirst` with its state and arch state unchanged, the two errors are related and `JAtZAX` holds as at the entry. -/
theorem pt_unmap_nfJA {ar : machine.Arch A} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (hFI : FinInvA Z.th (L.mem s) σ Z.G)
    (length buf : U64) (calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize) (args : List Fl4SpecA64.Data)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (ptr asid va : U64) (mp : Bool)
    (hcap : capA st s (cslotAddrA cte) = .PageTable ptr mp asid va)
    (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok false) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (Fl4SpecA64.archL .armPageTableUnmap) args xSlot cte
        (.pageTableCap (specPtr ptr) .normalPtT (mapDataA mp asid va)) exs).run σ =
      ({(.error .revokeFirst, σ)}, False) ∧
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr mp asid va) buf ex = ok (.Err (.Sys .RevokeFirst), s, a) ∧
    SysErrRelA (.Sys .RevokeFirst) .revokeFirst ∧ JAtZAX (L := L) AR Z s a σ m := by
  have hcap' : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr mp asid va := hcap
  have hnf : ¬ Fl4SpecA64.isFinalCap' (Z := Unit) (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT
      (mapDataA mp asid va))) σ := fun h => by
    have := (fin_iff_ofA E.j.1.place E.j.1.st E.j.1.cdt.tree.lk hFI hab
      (by rw [hcap']; exact pt_needsFinA _ _ _ _) (by rw [hcap']; rfl)).2 (by rw [hcap']; exact h)
    exact Bool.false_ne_true (okinj (hf.symm.trans this))
  exact ⟨dec_ptUnmap_nfA calling args xSlot cte exs _ _ hnf, decode_pt_nfA _ length buf _ ex ptr asid va mp rfl hf,
    trivial, E.j⟩

end

end

end Fl4ProofsA64.P3
