/-
P3 (aarch64, A64-P3 S3 gen 29, ruling 00:45Z items 1–2): **the mapped Stage-1 page-table arm of
`ARMPageTableUnmap`** (`pt_unmapS1_decJA`), the one arm `P3/UnmapL4vJA` left open, and **the mapped ASID-0 frame arm
of `ARMPageUnmap`** (`page_unmapZ_decJA`). The x86 counterparts are `P3/VsUnmapDec`'s native unmap arms.

* **`perfPtUnmapN_memA`**: l4v's `perform_pt_inv_unmap` of a mapped `normalPtT` cap as a concrete chain —
  `unmap_page_table`, the 512 `store_pte`s given as **an equation** (the form `P3/TabZeroA`'s `zero_relA` /
  `P3/UnmapTopJA`'s `zero_postA` produce), the cache clean, the cap read, the write of the unmapped cap. Gen 28's
  generic `perfPtUnmapM_memA` (any `PtType`, the `store_pte` loop as a membership) ran away at every full application
  (> 12–18 GiB); this concrete statement is applied with its hypotheses in the exact syntactic form of the top's facts.
* **`pt_unmapS1_decJA`**: a final page-table cap mapped on a Stage-1 root or on none — l4v's `PageTableUnmap` at the
  decoder (finality from `FinInvA`), FL4's `unmap_page_table` (`unmap_page_tableA`, `unmap_postS1JA`), `zero`
  (`zero_postA`) and the cap write against the spec chain above (`JAtZAX.of_msA` for the cache clean,
  `setcap_coreA`); `JAtZAX` at FL4's returned arch state (`ArchKeepsA.invAsid`) and the tree.
* **`unmapPage_zeroA`** (l4v's `unmap_page` of ASID 0: `find_vspace_for_asid` throws, the handler returns),
  **`page_unmap0_eqA`** (FL4's arm: `f.asid != 0` fails, the unmap is skipped, the cap write) and
  **`page_unmapZ_decJA`**: a plain frame cap mapped with ASID 0 — the decoder (no root names ASID 0), the restart, both
  sides' cap writes, `JAtZAX` and the tree; strictly stronger than excluding ASID 0 through `FrPlA.mz`.

Named premises: `ArchKeepsA` [P]. Decode-site hypotheses: `TabOffA`, `ExtTabOffA`, `RsSiteA`. Lemma hypotheses:
`FinInvA`, the root-kind branch `hS1`, `PtCapInA` (as `pt_unmap_decJA`). Both tops also conclude
`CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3` (`P3/CarryA`). No new named premise. New
module; no existing statement changed.
-/
import Fl4ProofsA64.P3.UnmapL4vJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

section spec
open Fl4Spec

set_option maxHeartbeats 400000 in
/-- **l4v's `perform_pt_inv_unmap` of a mapped `normalPtT` cap** as a concrete chain (module docstring). -/
theorem perfPtUnmapN_memA {σ1 σu σz σ5 σ3 : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef}
    {asid : Fl4SpecA64.Asid} {v : Fl4SpecA64.VSpaceRef} {cte : Fl4SpecA64.CslotPtr} {ac : Fl4SpecA64.ArchCap}
    (hu : ((), σu) ∈ (Fl4SpecA64.unmapPageTable (Z := Unit) asid v p σ1).1)
    (hz : NonDet.mapMx (fun sl => Fl4SpecA64.storePte (Z := Unit) .normalPtT sl .invalidPTE)
      (Fl4SpecA64.uptoEnumStep p (p + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
        (p + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT))) σu = ({((), σz)}, False))
    (hm : ((), σ5) ∈ (Fl4SpecA64.doMachineOp (Z := Unit) (Fl4SpecA64.cleanCacheRange_PoU p
      (p + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT)) (Fl4SpecA64.addrFromPPtr p)) σz).1)
    (hg : (.archObjectCap ac, σ5) ∈ (Fl4SpecA64.getCap (Z := Unit) cte σ5).1)
    (hac : Fl4SpecA64.updateMapData ac none = .pageTableCap p .normalPtT none)
    (hs : ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT none)) cte σ5).1) :
    ((), σ3) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit)
      (.pageTableUnmap (.pageTableCap p .normalPtT (some (asid, v))) cte) σ1).1 := by
  unfold Fl4SpecA64.performPageTableInvocation Fl4SpecA64.performPtInvUnmap
  dsimp only [Fl4SpecA64.ArchCap.acapMapData, Fl4SpecA64.ArchCap.acapObj, Fl4SpecA64.ArchCap.acapPtType]
  refine bind_memA (x := ((), σ1)) (assert_memA rfl σ1) ?_
  refine bind_memA (x := (p, σ1)) (Set.mem_singleton _) ?_
  refine bind_memA hu ?_
  refine bind_memA (x := (Fl4SpecA64.uptoEnumStep p (p + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
    (p + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT)), σu)) (Set.mem_singleton _) ?_
  refine bind_memA (x := ((), σz)) ?_ ?_
  · dsimp only
    rw [hz]; exact Set.mem_singleton _
  refine bind_memA hm ?_
  refine bind_memA (liftArch_memA hg) ?_
  dsimp only
  rw [hac]; exact hs

/-- **l4v's `unmap_page` of ASID 0 is a no-op**: `find_vspace_for_asid` throws and the handler returns. -/
theorem unmapPage_zeroA (sz : Fl4SpecA64.VMPageSize) (v : Fl4SpecA64.VSpaceRef) (p : Fl4SpecA64.ObjRef)
    (σ : Fl4SpecA64.State Unit) : ((), σ) ∈ (Fl4SpecA64.unmapPage (Z := Unit) sz (BitVec.ofNat 16 0) v p σ).1 := by
  unfold Fl4SpecA64.unmapPage
  rw [catch_bind_errA (findVs_noneA (vspaceForAsid_zeroA σ))]
  exact Set.mem_singleton _

end spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}
variable {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

set_option maxHeartbeats 4000000 in
/-- **`ARMPageTableUnmap` of a final page-table cap mapped on a Stage-1 root or on none** (item 2): l4v's
`PageTableUnmap` at the decoder (finality from `FinInvA`); FL4's `unmap_page_table` (`unmap_page_tableA`,
`unmap_postS1JA`), `zero` (`zero_relA`, `JAtZAX.of_zeroA`) and the cap write against l4v's `perform_pt_inv_unmap`
(`unmap_page_table`, the 512 `store_pte`s, the cache clean, `JAtZAX.of_msA`, the cap read, the write); `JAtZAX` at
FL4's returned arch state (`ArchKeepsA.invAsid`) and the tree; the table's membership from `PtCapInA` (as
`pt_unmap_decJA`); `CarryA` kept. `JAtZAX` only for `ptr ∉ Z.T2` (a Stage-2 table whose ASID has no root or a
Stage-1 root would stay in `T2` behind an unmapped cap, against `VsUniqA.out`). -/
theorem pt_unmapS1_decJA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (length buf : U64) (calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize) (args : List Fl4SpecA64.Data)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (ptr asid va : U64) (hPC : PtCapInA Z (L.mem s))
    (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
    (hFI : FinInvA Z.th (L.mem s) σ Z.G) (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
    (hno : FinPtNoOtherA st Z OS s)
    (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (Fl4SpecA64.archL .armPageTableUnmap) args xSlot cte
        (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) exs).run σ =
      ({(.ok (.spec (.invokePageTable (.pageTableUnmap (.pageTableCap (specPtr ptr) .normalPtT
        (some (BitVec.ofNat 16 asid.val, va.bv))) cte))), σ)}, False) ∧
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        ∃ (s3 : S) (σ3 : Fl4SpecA64.State Unit) (fa : Result A),
          vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
              (.PageTable ptr true asid va) buf ex =
            (do let a1 ← fa; ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a1)) ∧
          ((), σ3) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap (.pageTableCap (specPtr ptr)
            .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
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
  have h16 : asid.val < 65536 := lt_of_lt_of_eq h16a (by norm_num)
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
  have hpOS := VsPgOffOSA.of_apA E.ap
  obtain ⟨Rp, Nt, extra, sp, P⟩ := RS.pl
  obtain ⟨x, hkx, hst, hset, E1, -, hOK, -, -⟩ := E.restartA P RS.sym RS.run RS.cur RS.vs RS.vc
  refine ⟨dec_ptUnmap_specA calling args xSlot cte exs _ _ hS1 hfS, x, hkx, hset, fun hTr hnul => ?_⟩
  have hS1' : Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = some .stage1 := by
    rw [asidRootKind_stUpdA hkx]; exact hS1
  have hks : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hst E1 hOK hks hcpu
  have hN := bxi_nodes E1.sys.ent.bxi
  have hO := E1.sys.ent.os
  have hU := unmap_page_tableA (ar := ar) (a := a) E1.j.1.vs (by rw [hks]; exact hK)
    (fun p hp i hi => by rw [hks]; exact hT p i hi (Or.inr (Or.inr (Or.inl hp)))) E1.j.2.2.1.obj h16
    (hs1_ofE hS1') va ptr
  obtain ⟨s2, fa, σu, hfa, hu, hσu, J2, hk2, hks2, hcpu2⟩ := unmap_postS1JA (unmapPageTable_kmA _ _ _) E1.j
    (FootA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl) (fun q hq => (hTO q hq).of_ksA hks hcpu) hO hpOS hU
  have hks2' : L.ksb s2 = L.ksb s := hks2.trans hks
  have hcpu2' : L.cpu s2 = L.cpu s := hcpu2.trans hcpu
  have hN2 : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s2 c o) :=
    fun c hc o h1 h2 => by rw [nodeAt_ksb hks2]; exact hN c hc o h1 h2
  obtain ⟨t', hrun0, J4, hk3, hks3, hcpu3⟩ := zero_postA J2 (FootA.aligned J2.1 hN2 E1.scAl E1.ap.vcAl)
    (fun q hq => (hTO q hq).of_ksA hks2' hcpu2') (hEO.of_ksA hks2' hcpu2') (by rw [hks2']; exact hK)
    (by rw [hks2']; exact hT) hO hpOS hp
  obtain ⟨-, ⟨⟨⟨⟩, σ5⟩, h5⟩, h5m⟩ := doMachineOp_okA (mop := Fl4SpecA64.cleanCacheRange_PoU (specPtr ptr)
    (specPtr ptr + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT)) (Fl4SpecA64.addrFromPPtr (specPtr ptr)))
    (machineOpLift_okA _) (ptSetA σu (specPtr ptr) t')
  have J5 := J4.of_msA (σ' := σ5) (h5m _ h5)
  obtain ⟨s5, σ6, hsc, ⟨c', hc', hg⟩, hσ6, J6, T6⟩ := setcap_coreCondA E RS J5 ((hOK.trans' hk2).trans' hk3) (hks3.trans hks2')
    (hcpu3.trans hcpu2') cte hab
    hcap hEnc hca ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩ hok (fun h => by cases h) (fun h => by cases h) hTr hnul
    (P := ptr ∉ Z.S1 ∧ ptr ∉ Z.T2) (fun h => PtSrcA.unmPtA h)
    (hpt := Or.inr ⟨fun r ⟨mp, a0, v0, e⟩ => by
        cases e; rw [capAtA_eq, ((hOK.trans' hk2).trans' hk3).capA (RS.sub _ (hab.isSlot E.j.1.place)), hcap]
        exact ⟨true, asid, va, rfl⟩,
      fun r ⟨a0, v0, e⟩ y hy hne ⟨mp, a1, v1, e'⟩ => by
        cases e; rw [capAtA_eq, ((hOK.trans' hk2).trans' hk3).capA (RS.sub y hy)] at e'
        exact hno cte hab ptr asid va hcap hf y (RS.sub y hy) hne mp a1 v1 e'⟩)
  obtain ⟨asid', va', rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp hc'
  have hP := perfPtUnmapN_memA (p := specPtr ptr) (asid := BitVec.ofNat 16 asid.val) (v := va.bv) (cte := cte)
    (σz := ptSetA σu (specPtr ptr) t')
    (ac := .pageTableCap (specPtr ptr) .normalPtT (some (asid', va'))) hσu hrun0 h5 hg rfl hσ6
  refine ⟨s5, σ6, fa, ?_, hP, ?_, T6, fun C => C.of_setcapA hO RS.sub hTr ((hOK.trans' hk2).trans' hk3)
    (RS.sub _ (hab.isSlot E.j.1.place)) hEnc hsc (fun _ _ _ h => by cases h)
    (by show CapFinEqA _ (capA st s _); rw [hcap]; exact CapFinEqA.ptA _ _ _ _)
    ((TyKeepA.stUpdA hkx _).trans (perfPtUnmap_tyA _ _ _ _ hP))⟩
  · rw [pt_unmap_eqA ar s a length (cslotAddrA cte) ptr asid va buf ex hf, hst, bind_ok]
    exact then_setcapA (then_zeroA hu ptr) hsc
  · rcases hfa with rfl | rfl
    · exact (WP.spec_ok _).2 J6
    · exact WP.spec_mono (K.invAsid a _ asid J4.1.ar) fun _ h hn => (J6 hn).of_arA h


/-- **FL4's `ARMPageUnmap` of a plain frame mapped with ASID 0**: the restart and the cap write (the unmap is
skipped). -/
theorem page_unmap0_eqA (ar : machine.Arch A) (s : S) (a : A) (length : U64) (slot : obj.Slot)
    (fp rt va : U64) (sz : capability.FrameSize) (dev call : Bool) (buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length slot (.Frame fp sz rt dev true false 0#u64 va)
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
/-- **`ARMPageUnmap` of a plain frame cap mapped with ASID 0** (ruling 00:45Z item 2): l4v's `PageUnmap` at the
decoder (no root names ASID 0); FL4 skips the unmap (`f.asid != 0`) and writes the unmapped cap, l4v's `unmap_page`
fails `find_vspace_for_asid` and catches (`unmapPage_zeroA`), then reads and rewrites the cap; `JAtZAX` and the tree
after. Strictly stronger than excluding ASID 0 (`FrPlA.mz`): no hypothesis on callers. -/
theorem page_unmapZ_decJA {ar : machine.Arch A}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (length buf : U64) (call calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize) (args : List Fl4SpecA64.Data)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt va : U64) (sz : capability.FrameSize) (dev : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true false 0#u64 va) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (Fl4SpecA64.archL .armPageUnmap) args xSlot cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv)))
        exs).run σ =
      ({(.ok (.spec (.invokePage (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv))) cte))), σ)}, False) ∧
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (TreeA st OS Z.G.chains Z.G.par s → (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) →
        ∃ (s3 : S) (σ3 : Fl4SpecA64.State Unit),
          vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
              (.Frame fp sz rt dev true false 0#u64 va) call buf ex =
            ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a) ∧
          (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performPageInvocation (Z := Unit)
            (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
              (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
          JAtZAX (L := L) AR Z s3 a σ3 m ∧ TreeA st OS Z.G.chains Z.G.par s3 ∧
          (CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3)) := by
  have hcap' : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev true false 0#u64 va := hcap
  have e0 : (0#u64 : U64).val = 0 := rfl
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap'] at hrel0
  obtain ⟨⟨hr1, hr3, -, hov⟩, -⟩ := hrel0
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
  have hk0 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 (0#u64 : U64).val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 (0#u64 : U64).val) = some .stage1 := by
    left; unfold Fl4SpecA64.asidRootKind; rw [e0, vspaceForAsid_zeroA]; rfl
  obtain ⟨Rp, Nt, extra, sp, P⟩ := RS.pl
  obtain ⟨x, hkx, hst, hset, E1, -, hOK, -, -⟩ := E.restartA P RS.sym RS.run RS.cur RS.vs RS.vc
  refine ⟨dec_pgUnmap_specA calling args xSlot cte exs _ _ _ dev _ hk0, x, hkx, hset, fun hTr hnul => ?_⟩
  have hks : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hst E1 hOK hks hcpu
  obtain ⟨s3, σ3, hsc, ⟨_, heq, hg⟩, hσ3, J3, T3⟩ := setcap_coreA E RS E1.j hOK hks hcpu cte hab hcap hEnc hca
    (UA.of_shapeA rfl fun h => by cases h) hok (fun h => by cases h) (fun h => by cases h) hTr hnul (PtSrcA.nopt fun _ _ _ _ h => by cases h)
  rw [← heq] at hg
  have hu0 : ((), stUpdA σ σ.curThread x .restart) ∈ (Fl4SpecA64.unmapPage (Z := Unit) (frameSizeOfA sz)
      (BitVec.ofNat 16 (0#u64 : U64).val) va.bv (specPtr fp) (stUpdA σ σ.curThread x .restart)).1 := by
    rw [e0]; exact unmapPage_zeroA _ _ _ _
  have hP := perfPgUnmapM_memA (R := vmRightsOfA rt) (dev := dev) hu0 hg hσ3
  refine ⟨s3, σ3, ?_, hP, J3, T3, fun C => C.of_setcapA E1.sys.ent.os RS.sub hTr hOK
    (RS.sub _ (hab.isSlot E.j.1.place)) hEnc hsc (fun _ _ _ h => by cases h)
    (by show CapFinEqA _ (capA st s _); rw [hcap]; exact CapFinEqA.frameA _ _ _ _ _ _ _ _)
    ((TyKeepA.stUpdA hkx _).trans (perfPgUnmap_tyA _ _ _ _ hP))⟩
  rw [page_unmap0_eqA ar s a length (cslotAddrA cte) fp rt va sz dev call buf ex, hst, bind_ok, hsc, bind_ok]

end

end

end Fl4ProofsA64.P3
