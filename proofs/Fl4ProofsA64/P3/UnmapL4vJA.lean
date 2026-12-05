/-
P3 (aarch64, A64-P3 S3 gen 28, ruling 23:55Z items 1–3): **the tops of the l4v arms of `ARMPageUnmap` /
`ARMPageTableUnmap`** (the caps whose mapping names no FL4 root) **and of the unmapped Stage-2 frame**, on
`P3/UnmapS1JA`'s spec runs and helpers. Each top: the spec decoder's single outcome, the caller's restart, FL4's decode
against the spec's perform at the restart state, `JAtZAX` after (at FL4's returned arch state) and the MDB tree. With
gen 26–27's FL4-root and non-final arms (`P3/UnmapDecJA`), the `ARMPageUnmap` / `ARMPageTableUnmap` decode and
perform are total except the mapped Stage-1 table (below). The x86 counterparts are `P3/VsUnmapDec`'s native unmap arms.

* **`page_unmapU_jA`** (an unmapped frame, any `is_ept`: the restart, FL4's decode, the spec's write of the unmapped
  plain frame cap, `JAtZAX`; for a plain frame that write is the slot's own cap, `setCap_selfA`), with
  **`page_unmapU_decJA`** (item 1: l4v `PageUnmap`; the port's `perform_pg_inv_unmap` of an unmapped cap is the
  assertion only, so the spec state is the restart state) and **`page_unmapS2U_decJA`** (item 3: the Ext
  `.pageUnmap .stage2`, the cap left a plain unmapped frame).
* **`pt_unmapU_decJA`** (item 1: a final unmapped table, l4v `PageTableUnmap`, finality from `FinInvA`).
* **`page_unmapS1_decJA`** (item 2: a frame mapped with ASID ≠ 0 on a Stage-1 root or on none — FL4 `unmap_page`
  against l4v `unmap_page`, `unmap_postS1JA`, then the cap write; `ArchKeepsA.invPage`).
* **Not here: the mapped Stage-1 table** (`pt_unmapS1_decJA`): its proof elaborates up to the cap write, but the final
  application of `P3/UnmapS1JA`'s `perfPtUnmapM_memA` runs away in elaboration (> 18 GiB, bisected to that one
  application); it is gen-29 work (the pieces — `zero_postA`, `JAtZAX.of_msA`, `setcap_coreA`,
  `perfPtUnmapM_memA` — are in place).

Named premises: `ArchKeepsA` [P]. Decode-site hypotheses: `TabOffA`, `ExtTabOffA`, `RsSiteA`. Lemma hypotheses:
`FinInvA`, the root-kind branch `hS1`. No new named premise.

**S3 gen 29 (ruling 00:45Z items 3–4). Changed statements**: every top here also concludes
`CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3` (`P3/CarryA.of_setcapA`; the spec side by `setCap_tyA` /
`perfPgUnmap_tyA`). The mapped Stage-1 table arm is `P3/UnmapPtS1JA`'s `pt_unmapS1_decJA` (gen 29).
-/
import Fl4ProofsA64.P3.UnmapS1JA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

/-! ## The tops -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}
variable {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

set_option maxHeartbeats 2000000 in
/-- **An unmapped frame cap's `ARMPageUnmap`, FL4 side** (items 1 and 3): the restart, FL4's decode (restart, cap
write), the slot's abstract cap at the restart state, the spec's write of the unmapped plain frame cap, `JAtZAX` and
the tree after. -/
theorem page_unmapU_jA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {ar : machine.Arch A} (length buf : U64) (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev isEpt : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev false isEpt asid va) :
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        ∃ (s3 : S) (σ3 : Fl4SpecA64.State Unit),
          vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
              (.Frame fp sz rt dev false isEpt asid va) call buf ex =
            ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a) ∧
          ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit) (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt)
            (frameSizeOfA sz) dev none)) cte (stUpdA σ σ.curThread x .restart)).1 ∧
          (isEpt = false → σ3 = stUpdA σ σ.curThread x .restart) ∧
          (isEpt = false → (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none),
            stUpdA σ σ.curThread x .restart) ∈ (Fl4SpecA64.getCap (Z := Unit) cte (stUpdA σ σ.curThread x .restart)).1) ∧
          JAtZAX (L := L) AR Z s3 a σ3 m ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
          (CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3)) := by
  have hcap' : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev false isEpt asid va := hcap
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap'] at hrel0
  obtain ⟨⟨hr1, hr3, -, hov⟩, -⟩ := hrel0
  have hEnc0 : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
  rw [hcap'] at hEnc0
  have hcan : CapRt.Canonical fp ∧ rt.val < 4 := by
    cases isEpt <;> (simp only [CapRt.EncWf] at hEnc0; exact ⟨hEnc0.1, hEnc0.2.1⟩)
  have hEnc : CapRt.EncWf (.Frame fp sz rt dev false false 0#u64 0#u64) := by
    simp only [CapRt.EncWf]; exact ⟨hcan.1, hcan.2, by simp, Or.inl fun j hj _ => by simp⟩
  have hca : CapRelA (.Frame fp sz rt dev false false 0#u64 0#u64)
      (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) :=
    ⟨⟨hr1, hr3, by simp, hov⟩, rfl⟩
  have hok : CapObjOkA Z (.Frame fp sz rt dev false false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), (by intro h; cases h)⟩
  obtain ⟨Rp, Nt, extra, sp, P⟩ := RS.pl
  obtain ⟨x, hkx, hst, hset, E1, -, hOK, -, -⟩ := E.restartA P RS.sym RS.run RS.cur RS.vs RS.vc
  refine ⟨x, hkx, hset, fun hTr hnul => ?_⟩
  obtain ⟨s3, σ3, hsc, ⟨c', heq, hgc⟩, hσ3, J3, T3⟩ := setcap_coreA E RS E1.j hOK (L.ksb_wr _ _ _) (L.cpu_wr _ _ _) cte hab
    hcap hEnc hca (UA.of_shapeA rfl fun h => by cases h) hok (fun h => by cases h) (fun h => by cases h) hTr hnul (PtSrcA.nopt fun _ _ _ _ h => by cases h)
  obtain ⟨cCur, hcCur, hcur1, hcur2⟩ := StateRelA.curA E1.j.1.st hab
  have e0 : capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA cte) =
      .Frame fp sz rt dev false isEpt asid va := (hOK.capA (RS.sub _ (hab.isSlot E.j.1.place))).trans hcap
  rw [e0] at hcCur
  have hcur : (∀ sz' cn, (stUpdA σ σ.curThread x .restart).kheap cte.1 = some (.cnode sz' cn) →
      cn cte.2 = some (absCapA (.Frame fp sz rt dev false isEpt asid va))) ∧
      (∀ t, (stUpdA σ σ.curThread x .restart).kheap cte.1 = some (.tcb t) →
        Fl4SpecA64.tcbCnodeMap t cte.2 = some (absCapA (.Frame fp sz rt dev false isEpt asid va))) := by
    rw [hcCur]; exact ⟨hcur1, hcur2⟩
  refine ⟨s3, σ3, ?_, hσ3, fun he => ?_, fun he => ?_, J3, T3, fun C => C.of_setcapA E1.sys.ent.os RS.sub hTr hOK
    (RS.sub _ (hab.isSlot E.j.1.place)) hEnc hsc (fun _ _ _ h => by cases h)
    (by show CapFinEqA _ (capA st s _); rw [hcap]; exact CapFinEqA.frameA _ _ _ _ _ _ _ _)
    ((TyKeepA.stUpdA hkx _).trans (setCap_tyA _ _ _ _ hσ3))⟩
  · rw [page_unmapU_eqA ar s a length (cslotAddrA cte) fp rt asid va sz dev isEpt call buf ex, hst, bind_ok, hsc,
      bind_ok]
  · subst he
    exact setCap_selfA hcur.1 hcur.2 hσ3
  · subst he
    have h' : c' = .archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none) := heq.symm
    rw [← h']; exact hgc

/-- **`ARMPageUnmap` of an unmapped plain frame cap** (item 1): l4v's `PageUnmap` at the decoder, FL4's decode
against l4v's `perform_pg_inv_unmap`, `JAtZAX` and the tree after. -/
theorem page_unmapU_decJA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {ar : machine.Arch A} (length buf : U64) (call calling : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev false false asid va) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (Fl4SpecA64.archL .armPageUnmap) args xSlot cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none) exs).run σ =
      ({(.ok (.spec (.invokePage (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)
        cte))), σ)}, False) ∧
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        ∃ (s3 : S) (σ3 : Fl4SpecA64.State Unit),
          vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
              (.Frame fp sz rt dev false false asid va) call buf ex =
            ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a) ∧
          (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performPageInvocation (Z := Unit)
            (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none) cte)
            (stUpdA σ σ.curThread x .restart)).1 ∧
          JAtZAX (L := L) AR Z s3 a σ3 m ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
          (CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3)) := by
  obtain ⟨x, hkx, hset, hrest⟩ := page_unmapU_jA (ar := ar) E RS length buf call ex cte hab fp rt asid va sz dev
    false hcap
  refine ⟨dec_pgUnmap_specA calling args xSlot cte exs _ _ _ dev none trivial, x, hkx, hset, fun hTr hnul => ?_⟩
  obtain ⟨s3, σ3, hd, hσ3, e3, hg3, J3, T3, C3⟩ := hrest hTr hnul
  obtain rfl := e3 rfl
  exact ⟨s3, _, hd, perfPgUnmapU_memA (hg3 rfl) hσ3, J3, T3, C3⟩

/-- **`ARMPageUnmap` of an unmapped Stage-2 frame cap** (item 3): the Ext `.pageUnmap .stage2` at the decoder, FL4's
decode against `performExtVSpace` (the cap left a plain unmapped frame), `JAtZAX` and the tree after. -/
theorem page_unmapS2U_decJA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {ar : machine.Arch A} (length buf : U64) (call calling : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev false true asid va) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (Fl4SpecA64.archL .armPageUnmap) args xSlot cte
        (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) exs).run σ =
      ({(.ok (.extVSpace (.pageUnmap .stage2 (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz)
        dev none)) cte)), σ)}, False) ∧
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        ∃ (s3 : S) (σ3 : Fl4SpecA64.State Unit),
          vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
              (.Frame fp sz rt dev false true asid va) call buf ex =
            ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a) ∧
          (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit)
            (.pageUnmap .stage2 (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none))
              cte) (stUpdA σ σ.curThread x .restart)).1 ∧
          JAtZAX (L := L) AR Z s3 a σ3 m ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
          (CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3)) := by
  obtain ⟨x, hkx, hset, hrest⟩ := page_unmapU_jA (ar := ar) E RS length buf call ex cte hab fp rt asid va sz dev
    true hcap
  refine ⟨dec_pgUnmapS2A calling args xSlot cte exs _ _ _ dev none, x, hkx, hset, fun hTr hnul => ?_⟩
  obtain ⟨s3, σ3, hd, hσ3, -, -, J3, T3, C3⟩ := hrest hTr hnul
  exact ⟨s3, σ3, hd, perfS2UnmapU_memA hσ3, J3, T3, C3⟩

set_option maxHeartbeats 2000000 in
/-- **`ARMPageTableUnmap` of a final unmapped page-table cap** (item 1): l4v's `PageTableUnmap` at the decoder (the
spec's finality from `FinInvA`), FL4's decode against l4v's `perform_pt_inv_unmap`, `JAtZAX` and the tree after. -/
theorem pt_unmapU_decJA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {ar : machine.Arch A} (length buf : U64) (calling : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (ptr asid va : U64) (hcap : capA st s (cslotAddrA cte) = .PageTable ptr false asid va)
    (hFI : FinInvA Z.th (L.mem s) σ Z.G) (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (Fl4SpecA64.archL .armPageTableUnmap) args xSlot cte
        (.pageTableCap (specPtr ptr) .normalPtT none) exs).run σ =
      ({(.ok (.spec (.invokePageTable (.pageTableUnmap (.pageTableCap (specPtr ptr) .normalPtT none) cte))), σ)},
        False) ∧
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        ∃ (s3 : S) (σ3 : Fl4SpecA64.State Unit),
          vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
              (.PageTable ptr false asid va) buf ex =
            ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a) ∧
          ((), σ3) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit)
            (.pageTableUnmap (.pageTableCap (specPtr ptr) .normalPtT none) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
          JAtZAX (L := L) AR Z s3 a σ3 m ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
          (CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3)) := by
  have hcap' : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr false asid va := hcap
  have hfS : Fl4SpecA64.isFinalCap' (Z := Unit) (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none)) σ := by
    have := (fin_iff_ofA E.j.1.place E.j.1.st E.j.1.cdt.tree.lk hFI hab
      (by rw [hcap']; exact pt_needsFinA _ _ _ _) (by rw [hcap']; rfl)).1 hf
    rw [hcap'] at this; exact this
  have hEnc0 : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
  rw [hcap'] at hEnc0
  simp only [CapRt.EncWf] at hEnc0
  have hEnc : CapRt.EncWf (.PageTable ptr false 0#u64 0#u64) := by
    simp only [CapRt.EncWf]; exact ⟨hEnc0.1, by simp, Or.inl fun j hj _ => by simp⟩
  have hca : CapRelA (.PageTable ptr false 0#u64 0#u64)
      (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none)) :=
    ⟨show (0#u64 : U64).val < 2 ^ 16 by simp, rfl⟩
  have hok : CapObjOkA Z (.PageTable ptr false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), trivial⟩
  obtain ⟨Rp, Nt, extra, sp, P⟩ := RS.pl
  obtain ⟨x, hkx, hst, hset, E1, -, hOK, -, -⟩ := E.restartA P RS.sym RS.run RS.cur RS.vs RS.vc
  refine ⟨dec_ptUnmap_specA calling args xSlot cte exs _ none trivial hfS, x, hkx, hset, fun hTr hnul => ?_⟩
  obtain ⟨s3, σ3, hsc, ⟨c', heq, hgc⟩, hσ3, J3, T3⟩ := setcap_coreA E RS E1.j hOK (L.ksb_wr _ _ _) (L.cpu_wr _ _ _) cte hab
    hcap hEnc hca ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩ hok (fun h => by cases h) (fun h => by cases h) hTr hnul
    (PtSrcA.unmPtA (E.j.1.vsu.out _ (hab.isSlot E.j.1.place) ptr asid va hcap'))
    (hpt := Or.inl (PtSetA.unm (by rw [capAtA_eq, hOK.capA (RS.sub _ (hab.isSlot E.j.1.place))]; exact hcap)))
  obtain ⟨cCur, hcCur, hcur1, hcur2⟩ := StateRelA.curA E1.j.1.st hab
  have e0 : capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA cte) =
      .PageTable ptr false asid va := (hOK.capA (RS.sub _ (hab.isSlot E.j.1.place))).trans hcap
  rw [e0] at hcCur
  have hcur : (∀ sz cn, (stUpdA σ σ.curThread x .restart).kheap cte.1 = some (.cnode sz cn) →
      cn cte.2 = some (absCapA (.PageTable ptr false asid va))) ∧
      (∀ t, (stUpdA σ σ.curThread x .restart).kheap cte.1 = some (.tcb t) →
        Fl4SpecA64.tcbCnodeMap t cte.2 = some (absCapA (.PageTable ptr false asid va))) := by
    rw [hcCur]; exact ⟨hcur1, hcur2⟩
  have hC : CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3 := fun C => C.of_setcapA E1.sys.ent.os RS.sub hTr hOK
    (RS.sub _ (hab.isSlot E.j.1.place)) hEnc hsc (fun _ _ _ h => by cases h)
    (by show CapFinEqA _ (capA st s _); rw [hcap]; exact CapFinEqA.ptA _ _ _ _)
    ((TyKeepA.stUpdA hkx _).trans (setCap_tyA _ _ _ _ hσ3))
  obtain rfl : σ3 = stUpdA σ σ.curThread x .restart := setCap_selfA hcur.1 hcur.2 hσ3
  have h' : c' = .archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none) := heq.symm
  rw [h'] at hgc
  refine ⟨s3, _, ?_, perfPtUnmapU_memA hgc hσ3, J3, T3, hC⟩
  rw [pt_unmapU_eqA ar s a length (cslotAddrA cte) ptr asid va buf ex hf, hst, bind_ok, hsc, bind_ok]

set_option maxHeartbeats 4000000 in
/-- **`ARMPageUnmap` of a plain frame cap mapped on a Stage-1 root or on none** (item 2): l4v's `PageUnmap` at the
decoder; FL4's `unmap_page` (`unmap_pageA`, `unmap_postS1JA`) and the cap write against l4v's `perform_pg_inv_unmap`
(`unmap_page`, the cap read, the write); `JAtZAX` at FL4's returned arch state (`ArchKeepsA.invPage`) and the tree. -/
theorem page_unmapS1_decJA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (length buf : U64) (call calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize) (args : List Fl4SpecA64.Data)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev : Bool) (h0 : asid ≠ 0#u64)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true false asid va)
    (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (Fl4SpecA64.archL .armPageUnmap) args xSlot cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)))
        exs).run σ =
      ({(.ok (.spec (.invokePage (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv))) cte))), σ)}, False) ∧
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        ∃ (s3 : S) (σ3 : Fl4SpecA64.State Unit) (fa : Result A),
          vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
              (.Frame fp sz rt dev true false asid va) call buf ex =
            (do let a1 ← fa; ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a1)) ∧
          (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performPageInvocation (Z := Unit)
            (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
              (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
          fa ⦃ a' => JAtZAX (L := L) AR Z s3 a' σ3 m ⦄ ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
          (CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3)) := by
  have hcap' : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev true false asid va := hcap
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap'] at hrel0
  obtain ⟨⟨hr1, hr3, ⟨h16a, -⟩, hov⟩, -⟩ := hrel0
  have h16 : asid.val < 65536 := lt_of_lt_of_eq h16a (by norm_num)
  have hEnc0 : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
  rw [hcap'] at hEnc0
  simp only [CapRt.EncWf] at hEnc0
  have hEnc : CapRt.EncWf (.Frame fp sz rt dev false false 0#u64 0#u64) := by
    simp only [CapRt.EncWf]; exact ⟨hEnc0.1, hEnc0.2.1, by simp, Or.inl fun j hj _ => by simp⟩
  have hca : CapRelA (.Frame fp sz rt dev false false 0#u64 0#u64)
      (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) :=
    ⟨⟨hr1, hr3, by simp, hov⟩, rfl⟩
  have hok : CapObjOkA Z (.Frame fp sz rt dev false false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), (by intro h; cases h)⟩
  have hpOS := VsPgOffOSA.of_apA E.ap
  obtain ⟨Rp, Nt, extra, sp, P⟩ := RS.pl
  obtain ⟨x, hkx, hst, hset, E1, -, hOK, -, -⟩ := E.restartA P RS.sym RS.run RS.cur RS.vs RS.vc
  refine ⟨dec_pgUnmap_specA calling args xSlot cte exs _ _ _ dev _ hS1, x, hkx, hset, fun hTr hnul => ?_⟩
  have hS1' : Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = some .stage1 := by
    rw [asidRootKind_stUpdA hkx]; exact hS1
  have hks : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hst E1 hOK hks hcpu
  have hN := bxi_nodes E1.sys.ent.bxi
  have hU := unmap_pageA (ar := ar) (a := a) E1.j.1.vs (by rw [hks]; exact hK)
    (fun p hp i hi => by rw [hks]; exact hT p i hi (Or.inr (Or.inr (Or.inl hp)))) E1.j.2.2.1.obj sz h16
    (hs1_ofE hS1') va fp
  obtain ⟨s2, fa, σu, hfa, hu, hσu, J2, hk2, hks2, hcpu2⟩ := unmap_postS1JA (unmapPage_kmA _ _ _ _) E1.j
    (FootA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl) (fun q hq => (hTO q hq).of_ksA hks hcpu) E1.sys.ent.os hpOS hU
  obtain ⟨s3, σ3, hsc, ⟨_, heq, hg⟩, hσ3, J3, T3⟩ := setcap_coreA E RS J2 (hOK.trans' hk2) (hks2.trans hks)
    (hcpu2.trans hcpu) cte hab hcap hEnc hca (UA.of_shapeA rfl fun h => by cases h) hok (fun h => by cases h)
    (fun h => by cases h) hTr hnul (PtSrcA.nopt fun _ _ _ _ h => by cases h)
  rw [← heq] at hg
  have hP := perfPgUnmapM_memA (R := vmRightsOfA rt) (dev := dev) hσu hg hσ3
  refine ⟨s3, σ3, fa, ?_, hP, ?_, T3, fun C => C.of_setcapA E1.sys.ent.os RS.sub hTr (hOK.trans' hk2)
    (RS.sub _ (hab.isSlot E.j.1.place)) hEnc hsc (fun _ _ _ h => by cases h)
    (by show CapFinEqA _ (capA st s _); rw [hcap]; exact CapFinEqA.frameA _ _ _ _ _ _ _ _)
    ((TyKeepA.stUpdA hkx _).trans (perfPgUnmap_tyA _ _ _ _ hP))⟩
  · rw [page_unmap_eqA ar s a length (cslotAddrA cte) fp rt asid va sz dev false call buf ex h0, hst, bind_ok,
      if_neg Bool.false_ne_true]
    exact then_setcapA hu hsc
  · rcases hfa with rfl | rfl
    · exact (WP.spec_ok _).2 J3
    · exact WP.spec_mono (K.invPage a _ asid va J3.1.ar) fun _ h => J3.of_arA h

end

end

end Fl4ProofsA64.P3
