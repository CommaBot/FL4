/-
P3 (aarch64, A64-P3 S3 gen 31, ruling 01:37Z item 2): **the frame cap-kind top** — FL4's `syscall::decode_invocation`
on a `Cap::Frame` (plain or Stage-2, `is_ept`) against the spec's `fl4ArchDecodeInvocation` at FL4's label and
`fl4ArchPerformInvocation`, with `P3/VsTopPtA`'s uniform outcome `VsTopPostA`. The x86 counterpart is
`XTopJointVsMap`'s `decode_invocation_frameJV`.

* **The labels** (`specInvA`, **`invType_specA`**: l4v's `invocation_type` of `specLabelWord l`; **`labNA_flushA`**:
  FL4's cache labels are 51..54; **`flush_ofNA`**).
* **The spec's decoder on a frame cap**: **`dec_pgMap_specA`** (a plain frame at `ARMPageMap` with no FL4-Ext first
  extra cap is l4v's `decodeFrameInvocation`), **`dec_frOtherA`** (a plain or Stage-2 frame at a label outside FL4's
  frame labels: `IllegalOperation`).
* **FL4's decoder**: **`decode_frame_otherA`** (a label outside 49..57: `IllegalOperation`, nothing written).
* **`vsTop_ofPgMapA`**: `page_map_jA`'s `PgMapJA` through `liftME .spec`.
* **`decInv_frame_jA`**: the top. `ARMPageMap` (a plain frame: `page_map_jA`); `ARMPageUnmap` by mapping, `is_ept`, ASID
  and the ASID's root kind (`page_unmapU_decJA`, `page_unmapS2U_decJA`, `page_unmapZ_decJA`, `page_unmapS2Z_decJA`,
  `page_unmapS1_decJA`, `page_unmap_decJA`); every label outside 49..57 `IllegalOperation` on both sides.

**Case selectors (ruling: non-Ext selectors on the pure l4v top; not named premises).** `hLbl` — the label is not one
of FL4's 51..57: the four cache flushes (`decode_page_flush`), `ARMPageDeriveSubframe`, `ARMPageTestAndClearAccessed`,
`ARMPageGetAddress` (gen-32 arms, see the handoff: `GetAddress` / `TestAndClearAccessed` reply inside FL4's decode, so
their outcome is not `VsTopPostA`'s); `hMap` — at `ARMPageMap` the frame is plain (`is_ept = false`, the Stage-2 map is
the Ext `decodeS2PageMap`) with `FrPlA` (gen 20's decode-site placement); `hNX` (`NoExtXA`) — the first extra cap is no
FL4-Ext cap. `ARMPageUnmap` is total: the one arm without a top before this gen, a Stage-2 frame mapped with ASID 0, is
**`page_unmapS2Z_decJA`** (`extUnmapPage_zeroA`, `perfS2Unmap0_memA`, `page_unmapS20_eqA`; the `is_ept` twin of
`page_unmapZ_decJA`).

Named premises: `ArchKeepsA` [P], `S2IpaE` [P] (as the unmap tops). Decode-site hypotheses (standing): `TabOffA`,
`ExtTabOffA`, `RsSiteA`, `FrPlA`. No new named premise; new module, no existing statement changed.
-/
import Fl4ProofsA64.P3.VsTopPtA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

/-! ## The labels -/

section lbl
open Fl4SpecA64

/-- The l4v label `invocation_type` reads off `specLabelWord l`. -/
def specInvA : Fl4Label → InvocationLabel
  | .spec y => y
  | .ext _ => .genInvocationLabel .invalidInvocation

theorem invType_specA (l : Fl4Label) : invocationType (specLabelWord l) = specInvA l := by
  cases l with
  | spec y => exact invocationType_fromEnumA y
  | ext e =>
    have h0 : specLabelWord (.ext e) =
        BitVec.ofNat 64 (InvocationLabel.genInvocationLabel .invalidInvocation).fromEnum := by
      show (0 : Data) = _; decide
    rw [h0, invocationType_fromEnumA]; rfl

set_option maxRecDepth 8000 in
/-- FL4's cache-maintenance label numbers are 51..54. -/
theorem labNA_flushA : ∀ n, n < 74 → isPageFlushLabel (specInvA (labNA n)) = true → 51 ≤ n ∧ n ≤ 54 := by
  decide

theorem flush_ofNA {n : Nat} (h : n < 51 ∨ 54 < n) :
    isPageFlushLabel (invocationType (specLabelWord (labNA n))) = false := by
  rw [invType_specA]
  cases hb : isPageFlushLabel (specInvA (labNA n))
  · rfl
  exfalso
  by_cases hn : n < 74
  · have := labNA_flushA n hn hb; omega
  · rw [labNA_geA (by omega)] at hb; exact absurd hb (by decide)

theorem invType_pgMapA : invocationType (specLabelWord (archL .armPageMap)) = .archInvocationLabel .armPageMap :=
  invocationType_fromEnumA _

theorem flushLbl_pgMapA : isPageFlushLabel (invocationType (specLabelWord (archL .armPageMap))) = false := by
  rw [invType_pgMapA]; rfl

end lbl

/-! ## The spec's decoder on a frame cap -/

section dec
open Fl4SpecA64

variable (calling : Bool) (args : List Data) (xSlot : CapRef) (cte : CslotPtr) (exs : List (Cap × CslotPtr))
  {σ : State Unit}

/-- **`ARMPageMap` of a plain frame with no FL4-Ext first extra cap is l4v's decoder** (module docstring). -/
theorem dec_pgMap_specA (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool) (mp : Option (Asid × VSpaceRef))
    (hN : ∀ c sl rest, exs = (c, sl) :: rest → ∀ e, c ≠ .archObjectCap (.ext e)) :
    fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageMap) args xSlot cte (.frameCap p R sz dev mp) exs =
      Fl4Spec.NonDetE.liftME Fl4ArchInvocation.spec (decodeFrameInvocation (Z := Unit)
        (specLabelWord (archL .armPageMap)) args cte (.frameCap p R sz dev mp) exs) := by
  have h1 : ¬ (archL .armPageMap = Fl4Label.ext .armPageDeriveSubframe) := fun h => by cases h
  have h2 : ¬ (archL .armPageMap = Fl4Label.ext .armPageTestAndClearAccessed) := fun h => by cases h
  have h3 : ¬ (archL .armPageMap = archL .armPageUnmap) := fun h => by cases h
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg h1, if_neg h2, flushLbl_pgMapA, if_neg Bool.false_ne_true]
  by_cases h : archL .armPageMap = archL .armPageMap ∧ args.length > 2 ∧ exs.length > 0
  · rw [if_pos h]
    obtain ⟨⟨c, sl⟩, rest, rfl⟩ : ∃ e rest, exs = e :: rest := by
      cases exs with
      | nil => simp at h
      | cons e rest => exact ⟨e, rest, rfl⟩
    dsimp only [List.getElem?_cons_zero, Fl4SpecA64.the]
    split
    · exact absurd rfl (hN _ _ _ rfl _)
    · exact absurd rfl (hN _ _ _ rfl _)
    · rfl
  · rw [if_neg h, if_neg h3]
    rfl

/-- **A frame cap at a label outside FL4's frame labels: `IllegalOperation`** (module docstring). -/
theorem dec_frOtherA (l : Fl4Label) (hd : l ≠ .ext .armPageDeriveSubframe)
    (ht : l ≠ .ext .armPageTestAndClearAccessed) (hf : isPageFlushLabel (invocationType (specLabelWord l)) = false)
    (hm : l ≠ archL .armPageMap) (hu : l ≠ archL .armPageUnmap) (hg : l ≠ archL .armPageGetAddress)
    (isEpt : Bool) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool) (mp : Option (Asid × VSpaceRef)) :
    (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (absFrameE isEpt p R sz dev mp) exs).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  have hsp : (Fl4Spec.NonDetE.liftME Fl4ArchInvocation.spec (archDecodeInvocation (Z := Unit) (specLabelWord l)
      args xSlot cte (.frameCap p R sz dev mp) exs)).run σ = ({(.error .illegalOperation, σ)}, False) := by
    unfold Fl4Spec.NonDetE.liftME
    refine run_bind_errorD ?_ _
    unfold archDecodeInvocation
    dsimp only
    unfold decodeFrameInvocation
    try dsimp only
    rw [if_neg (fun h => hm (invType_archA h)), if_neg (fun h => hu (invType_archA h)),
      if_neg (fun h => hg (invType_archA h)), hf]
    rfl
  cases isEpt with
  | false =>
    show (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (.frameCap p R sz dev mp) exs).run σ = _
    unfold fl4ArchDecodeInvocation
    dsimp only
    rw [if_neg hd, if_neg ht, hf, if_neg Bool.false_ne_true, if_neg (fun h => hm h.1), if_neg hu]
    exact hsp
  | true =>
    show (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (.ext (.stage2FrameCap p R sz dev mp))
      exs).run σ = _
    unfold fl4ArchDecodeInvocation
    dsimp only
    rw [if_neg hd, if_neg ht, hf, if_neg Bool.false_ne_true, if_neg (fun h => hm h.1), if_neg hu]
    exact hsp

end dec

/-! ## The mapped Stage-2 frame with ASID 0 (`ARMPageUnmap`) -/

section s2z
open Fl4SpecA64

/-- The Ext `ept::unmap` of ASID 0: no root names it, the lookup fails and is caught; nothing changes. -/
theorem extUnmapPage_zeroA (sz : VMPageSize) (va : VSpaceRef) (p : ObjRef) (σ : State Unit) :
    ((), σ) ∈ (extUnmapPage (Z := Unit) .stage2 sz (BitVec.ofNat 16 0) va p σ).1 := by
  rw [extUnmapPage_runX]
  have hr : extRootResX σ .stage2 (BitVec.ofNat 16 0) = .error .invalidRoot := by
    simp only [extRootResX, vspaceForAsid_zeroA]
  have hst : extUnmapPageStX σ .stage2 sz (BitVec.ofNat 16 0) va p = σ := by
    apply extUnmapPageStX_noneX
    by_cases hg : extVaOk .stage2 va
    · simp only [extPageSlotX, if_pos hg, hr]
    · simp only [extPageSlotX, if_neg hg]
  rw [hst]; exact Set.mem_singleton _

/-- The Ext `.pageUnmap .stage2` of a mapped Stage-2 frame cap whose unmap changes nothing: the cap write. -/
theorem perfS2Unmap0_memA {σ1 σ3 : State Unit} {p : ObjRef} {R : CapRights} {sz : VMPageSize} {dev : Bool}
    {asid : Asid} {v : VSpaceRef} {cte : CslotPtr}
    (hu : ((), σ1) ∈ (extUnmapPage (Z := Unit) .stage2 sz asid v p σ1).1)
    (hs : ((), σ3) ∈ (setCap (Z := Unit) (.archObjectCap (.frameCap p R sz dev none)) cte σ1).1) :
    (([] : List Data), σ3) ∈ (performExtVSpace (Z := Unit)
      (.pageUnmap .stage2 (.ext (.stage2FrameCap p R sz dev (some (asid, v)))) cte) σ1).1 := by
  unfold performExtVSpace
  dsimp only
  exact bind_memA hu (bind_memA hs (Set.mem_singleton _))

end s2z

/-! ## The top -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}
variable {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

/-- **`PgMapJA` through `liftME .spec`** (module docstring). -/
theorem vsTop_ofPgMapA {ar : machine.Arch A} {m0 : Fl4SpecA64.SEMonad Unit Fl4SpecA64.ArchInvocation}
    {r : Result (core.result.Result Unit error.Exc × S × A)}
    (h : PgMapJA (L := L) ar AR Z OS m σ (m0.run σ) s a r) :
    r ⦃ res => VsTopPostA (L := L) AR Z OS m σ
      ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.spec m0).run σ) s a res ⦄ := by
  rcases h with ⟨e, e', hr, hD, he⟩ | ⟨s', iv, hD, σ1, h3, σ', h4, hr⟩
  · rw [hr]; exact (WP.spec_ok _).2 ⟨rfl, rfl, e', run_liftME_errA hD, he⟩
  · exact WP.spec_mono hr fun _ ⟨a', hx, J, T, C⟩ => by
      subst hx
      exact ⟨.spec (.invokePage iv), okD_memA (run_liftME_okA hD), σ1, h3, σ', [], mem_archPgA h4, Z, rfl, rfl, J, T, C⟩

/-- FL4's `decode_frame` at a label outside 49..57: `IllegalOperation`, nothing written. -/
theorem decode_frame_otherA {ar : machine.Arch A} (lbl length slot buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (fp rt asid va : U64) (sz : capability.FrameSize) (d mp e call : Bool) (h : lbl.val < 49 ∨ 57 < lbl.val) :
    vspace.decode_frame st ar s a lbl length slot (.Frame fp sz rt d mp e asid va) call buf ex =
      ok (.Err (.Sys .IllegalOperation), s, a) := by
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  have h49 : lbl ≠ fl4_abi.label.ARMPageMap := fun e => by subst e; simp [fl4_abi.label.ARMPageMap] at h
  have h50 : lbl ≠ fl4_abi.label.ARMPageUnmap := fun e => by subst e; simp [fl4_abi.label.ARMPageUnmap] at h
  have h51 : lbl ≠ fl4_abi.label.ARMPageClean_Data := fun e => by
    subst e; simp [fl4_abi.label.ARMPageClean_Data] at h
  have h52 : lbl ≠ fl4_abi.label.ARMPageInvalidate_Data := fun e => by
    subst e; simp [fl4_abi.label.ARMPageInvalidate_Data] at h
  have h53 : lbl ≠ fl4_abi.label.ARMPageCleanInvalidate_Data := fun e => by
    subst e; simp [fl4_abi.label.ARMPageCleanInvalidate_Data] at h
  have h54 : lbl ≠ fl4_abi.label.ARMPageUnify_Instruction := fun e => by
    subst e; simp [fl4_abi.label.ARMPageUnify_Instruction] at h
  have h55 : lbl ≠ fl4_abi.label.ARMPageDeriveSubframe := fun e => by
    subst e; simp [fl4_abi.label.ARMPageDeriveSubframe] at h
  have h56 : lbl ≠ fl4_abi.label.ARMPageTestAndClearAccessed := fun e => by
    subst e; simp [fl4_abi.label.ARMPageTestAndClearAccessed] at h
  have h57 : lbl ≠ fl4_abi.label.ARMPageGetAddress := fun e => by
    subst e; simp [fl4_abi.label.ARMPageGetAddress] at h
  unfold vspace.decode_frame vspace.as_frame vspace.is_cache_label
  simp [hct, h49, h50, h51, h52, h53, h54, h55, h56, h57, error.illegal]

/-- **FL4's `ARMPageUnmap` of a Stage-2 frame mapped with ASID 0**: the restart and the cap write (the unmap is
skipped, `f.asid != 0`). -/
theorem page_unmapS20_eqA (ar : machine.Arch A) (s : S) (a : A) (length : U64) (slot : obj.Slot)
    (fp rt va : U64) (sz : capability.FrameSize) (dev call : Bool) (buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length slot (.Frame fp sz rt dev true true 0#u64 va)
        call buf ex =
      (do let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
          let s3 ← obj.Slot.set_cap st slot s1 (.Frame fp sz rt dev false false 0#u64 0#u64)
          ok (core.result.Result.Ok (), s3, a)) := by
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  have hne : ¬ fl4_abi.label.ARMPageUnmap = fl4_abi.label.ARMPageMap := by
    unfold fl4_abi.label.ARMPageUnmap fl4_abi.label.ARMPageMap; decide
  have hb : ((0#u64 : U64) != 0#u64) = false := by decide
  unfold vspace.decode_frame
  simp only [vspace.as_frame, hct, bind_ok, hne, hb, eq_self_iff_true, if_true, ↓reduceIte, vspace.unmapped_frame,
    Bool.false_eq_true]
  rfl

set_option maxHeartbeats 2000000 in
/-- **`ARMPageUnmap` of a Stage-2 frame cap mapped with ASID 0** (the arm gen 29's `page_unmapZ_decJA` leaves for
`is_ept`): the spec's Ext `.pageUnmap .stage2` at the decoder; FL4 skips the unmap and writes the unmapped cap, the
spec's `ept::unmap` of ASID 0 is a no-op (`extUnmapPage_zeroA`) and it writes the plain unmapped frame
(`extUnmappedFrame`); `JAtZAX`, the tree and `CarryA` after. -/
theorem page_unmapS2Z_decJA {ar : machine.Arch A}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb s)
    (length buf : U64) (call calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize) (args : List Fl4SpecA64.Data)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt va : U64) (sz : capability.FrameSize) (dev : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true true 0#u64 va) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (Fl4SpecA64.archL .armPageUnmap) args xSlot cte
        (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv)))) exs).run σ =
      ({(.ok (.extVSpace (.pageUnmap .stage2 (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz)
        dev (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv)))) cte)), σ)}, False) ∧
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        ∃ (s3 : S) (σ3 : Fl4SpecA64.State Unit),
          vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
              (.Frame fp sz rt dev true true 0#u64 va) call buf ex =
            ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a) ∧
          (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit)
            (.pageUnmap .stage2 (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
              (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv)))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
          JAtZAX (L := L) AR Z s3 a σ3 m ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
          (CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3)) := by
  have hcap' : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev true true 0#u64 va := hcap
  have e0 : (0#u64 : U64).val = 0 := rfl
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap'] at hrel0
  obtain ⟨⟨hr1, hr3, -, hov⟩, -⟩ := hrel0
  have hEnc0 : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
  rw [hcap'] at hEnc0
  have hcan : CapRt.Canonical fp ∧ rt.val < 4 := by simp only [CapRt.EncWf] at hEnc0; exact ⟨hEnc0.1, hEnc0.2.1⟩
  have hEnc : CapRt.EncWf (.Frame fp sz rt dev false false 0#u64 0#u64) := by
    simp only [CapRt.EncWf]; exact ⟨hcan.1, hcan.2, by simp, Or.inl fun j hj _ => by simp⟩
  have hca : CapRelA (.Frame fp sz rt dev false false 0#u64 0#u64)
      (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) :=
    ⟨⟨hr1, hr3, by simp, hov⟩, rfl⟩
  have hok : CapObjOkA Z (.Frame fp sz rt dev false false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), (by intro h; cases h)⟩
  obtain ⟨Rp, Nt, extra, sp, P⟩ := RS.pl
  obtain ⟨x, hkx, hst, hset, E1, -, hOK, -, -⟩ := E.restartA P RS.sym RS.run RS.cur RS.vs RS.vc
  refine ⟨dec_pgUnmapS2A calling args xSlot cte exs _ _ _ dev _, x, hkx, hset, fun hTr hnul => ?_⟩
  have hks : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hst E1 hOK hks hcpu
  obtain ⟨s3, σ3, hsc, -, hσ3, J3, T3⟩ := setcap_coreA E RS E1.j hOK hks hcpu cte hab hcap hEnc hca
    (UA.of_shapeA rfl fun h => by cases h) hok (fun h => by cases h) (fun h => by cases h) hTr hnul
  have hu0 : ((), stUpdA σ σ.curThread x .restart) ∈ (Fl4SpecA64.extUnmapPage (Z := Unit) .stage2 (frameSizeOfA sz)
      (BitVec.ofNat 16 (0#u64 : U64).val) va.bv (specPtr fp) (stUpdA σ σ.curThread x .restart)).1 := by
    rw [e0]; exact extUnmapPage_zeroA _ _ _ _
  have hP := perfS2Unmap0_memA (R := vmRightsOfA rt) (dev := dev) (cte := cte) hu0 hσ3
  refine ⟨s3, σ3, ?_, hP, J3, T3, fun C => C.of_setcapA E1.sys.ent.os RS.sub hTr hOK
    (RS.sub _ (hab.isSlot E.j.1.place)) hEnc hsc (fun _ _ _ h => by cases h)
    (by show CapFinEqA _ (capA st s _); rw [hcap]; exact CapFinEqA.frameA _ _ _ _ _ _ _ _)
    ((TyKeepA.stUpdA hkx _).trans (perfExtPgUnmap_tyA _ _ _ _ _ hP))⟩
  rw [page_unmapS20_eqA ar s a length (cslotAddrA cte) fp rt va sz dev call buf ex, hst, bind_ok, hsc, bind_ok]

set_option maxHeartbeats 4000000 in
/-- **The frame cap-kind top** (module docstring; ruling 01:37Z item 2): `decode_invocation` on a `Cap::Frame` at
`ARMPageMap`, `ARMPageUnmap` and every label outside 49..57, against `fl4ArchDecodeInvocation` at FL4's label, with
`VsTopPostA`; the case selectors `hLbl`, `hMap`, `hNX`. -/
theorem decInv_frame_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (lbl length buf : U64) (block call cd fpb calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst)) (hNX : NoExtXA (capAtA (L.mem s) x0))
    (hLbl : lbl.val ≤ 50 ∨ 57 < lbl.val)
    (hMap : lbl = fl4_abi.label.ARMPageMap → e = false ∧ FrPlA sz fp mp asid) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.Frame fp sz rt dev mp e asid va) block call cd
        fpb buf ex ⦃ res => VsTopPostA (L := L) AR Z OS m σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling
          (Fl4SpecA64.fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte
          (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ) s a res ⦄ := by
  rw [decInv_frameA]
  by_cases h49 : lbl = fl4_abi.label.ARMPageMap
  · subst h49
    obtain ⟨rfl, FP⟩ := hMap rfl
    have hlab : Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMPageMap.bv = Fl4SpecA64.archL .armPageMap := by
      rw [fl4LabelOf_bvA, show fl4_abi.label.ARMPageMap.val = 49 by simp [fl4_abi.label.ARMPageMap]]; rfl
    rw [hlab, show absFrameE false (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va) =
      .frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va) from rfl,
      dec_pgMap_specA calling _ xSlot cte exs _ _ _ _ _ (hNX.spec hex)]
    exact vsTop_ofPgMapA (page_map_jA ar K E RS cte hab hos hcap FP _ invType_pgMapA length buf args hlen hargs call
      x0 hx0 exs hex hNX.s1 hNX.hi hTr hnul hTO)
  by_cases h50 : lbl = fl4_abi.label.ARMPageUnmap
  · subst h50
    have hlab : Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMPageUnmap.bv = Fl4SpecA64.archL .armPageUnmap := by
      rw [fl4LabelOf_bvA, show fl4_abi.label.ARMPageUnmap.val = 50 by simp [fl4_abi.label.ARMPageUnmap]]; rfl
    rw [hlab]
    cases mp
    · cases e
      · obtain ⟨hD, x, -, hset, hrest⟩ := page_unmapU_decJA (ar := ar) E RS length buf call calling ex
          (args.map UScalar.bv) xSlot exs cte hab fp rt asid va sz dev hcap
        obtain ⟨s3, σ3, hdec, hp, J3, T3, C3⟩ := hrest hTr hnul
        rw [hdec]
        exact (WP.spec_ok _).2 ⟨_, okD_memA hD, _, hset, σ3, [], mem_archPgA hp, Z, rfl, rfl, J3, T3, C3⟩
      · obtain ⟨hD, x, -, hset, hrest⟩ := page_unmapS2U_decJA (ar := ar) E RS length buf call calling ex
          (args.map UScalar.bv) xSlot exs cte hab fp rt asid va sz dev hcap
        obtain ⟨s3, σ3, hdec, hp, J3, T3, C3⟩ := hrest hTr hnul
        rw [hdec]
        exact (WP.spec_ok _).2 ⟨_, okD_memA hD, _, hset, σ3, [], mem_archExtA hp, Z, rfl, rfl, J3, T3, C3⟩
    rw [show mapDataA true asid va = some (BitVec.ofNat 16 asid.val, va.bv) from rfl]
    by_cases h0 : asid = 0#u64
    · subst h0
      cases e
      · obtain ⟨hD, x, -, hset, hrest⟩ := page_unmapZ_decJA (ar := ar) E RS length buf call calling ex
          (args.map UScalar.bv) xSlot exs cte hab fp rt va sz dev hcap
        obtain ⟨s3, σ3, hdec, hp, J3, T3, C3⟩ := hrest hTr hnul
        rw [hdec]
        exact (WP.spec_ok _).2 ⟨_, okD_memA hD, _, hset, σ3, [], mem_archPgA hp, Z, rfl, rfl, J3, T3, C3⟩
      · obtain ⟨hD, x, -, hset, hrest⟩ := page_unmapS2Z_decJA (ar := ar) E RS length buf call calling ex
          (args.map UScalar.bv) xSlot exs cte hab fp rt va sz dev hcap
        obtain ⟨s3, σ3, hdec, hp, J3, T3, C3⟩ := hrest hTr hnul
        rw [hdec]
        exact (WP.spec_ok _).2 ⟨_, okD_memA hD, _, hset, σ3, [], mem_archExtA hp, Z, rfl, rfl, J3, T3, C3⟩
    cases e
    · rcases hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) with _ | k
      · obtain ⟨hD, x, -, hset, hrest⟩ := page_unmapS1_decJA K E RS hTO hK hT length buf call calling ex
          (args.map UScalar.bv) xSlot exs cte hab fp rt asid va sz dev h0 hcap (Or.inl hk)
        obtain ⟨s3, σ3, fa, hdec, hp, hJ, T3, C3⟩ := hrest hTr hnul
        rw [hdec]
        exact vsTop_ofFaA hD hset (mem_archPgA hp) hJ T3 C3
      by_cases hk1 : k = .stage1
      · subst hk1
        obtain ⟨hD, x, -, hset, hrest⟩ := page_unmapS1_decJA K E RS hTO hK hT length buf call calling ex
          (args.map UScalar.bv) xSlot exs cte hab fp rt asid va sz dev h0 hcap (Or.inr hk)
        obtain ⟨s3, σ3, fa, hdec, hp, hJ, T3, C3⟩ := hrest hTr hnul
        rw [hdec]
        exact vsTop_ofFaA hD hset (mem_archPgA hp) hJ T3 C3
      obtain ⟨hD, x, -, hset, hrest⟩ := page_unmap_decJA K E RS hTO hEO hK hT hIpa length buf call calling ex
        (args.map UScalar.bv) xSlot exs cte hab fp rt asid va sz dev false h0 hcap k (fun _ => ⟨hk, hk1⟩)
        (fun h => by cases h)
      obtain ⟨s3, σ3, fa, hdec, hp, hJ, T3, C3⟩ := hrest hTr hnul
      rw [hdec]
      exact vsTop_ofFaA hD hset (mem_archExtA hp) hJ T3 C3
    · obtain ⟨hD, x, -, hset, hrest⟩ := page_unmap_decJA K E RS hTO hEO hK hT hIpa length buf call calling ex
        (args.map UScalar.bv) xSlot exs cte hab fp rt asid va sz dev true h0 hcap .stage2 (fun h => by cases h)
        (fun _ => rfl)
      obtain ⟨s3, σ3, fa, hdec, hp, hJ, T3, C3⟩ := hrest hTr hnul
      rw [hdec]
      exact vsTop_ofFaA hD hset (mem_archExtA hp) hJ T3 C3
  have hv49 : lbl.val ≠ 49 := fun e => h49 (UScalar.eq_of_val_eq (by rw [e]; simp [fl4_abi.label.ARMPageMap]))
  have hv50 : lbl.val ≠ 50 := fun e => h50 (UScalar.eq_of_val_eq (by rw [e]; simp [fl4_abi.label.ARMPageUnmap]))
  have hv : lbl.val < 49 ∨ 57 < lbl.val := by omega
  rw [decode_frame_otherA lbl length _ buf ex fp rt asid va sz dev mp e call hv]
  rw [dec_frOtherA calling _ xSlot cte exs _
    (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_tabA n hn).2.2.2.2.1) (by decide) (by omega))
    (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_tabA n hn).2.2.2.2.2.1) (by decide) (by omega))
    (by rw [fl4LabelOf_bvA]; exact flush_ofNA (by omega))
    (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_tabA n hn).2.2.1) (by decide) hv49)
    (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_tabA n hn).2.2.2.1) (by decide) hv50)
    (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_tabA n hn).2.2.2.2.2.2) (by decide) (by omega))]
  exact (WP.spec_ok _).2 ⟨rfl, rfl, .illegalOperation, rfl, Or.inl trivial⟩

end

end

end Fl4ProofsA64.P3
