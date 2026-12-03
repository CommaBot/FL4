import Fl4Proofs.P3.VmEntryS3Decode
import Fl4Proofs.P3.VsThX
import Fl4Proofs.P3.FrontEndLabel
import Fl4Proofs.P3.XTopJointFpu
import Fl4Proofs.P3.XTopJointVsCap
import Fl4Proofs.P3.SpecNoPre
import Fl4Proofs.P3.VsFbDec
import Fl4Proofs.P3.EptFinAll
import Fl4Proofs.P3.SpecFbDelRun
import Fl4Proofs.P3.VirtFrameBatchConservative
import Fl4Proofs.P3.XTopJointVsFb

/-!
Selected PML4 flush and decoder failures in the VM refinement. [P] Flush
uses the native VSpace architecture refinement and total ASID invalidation.
[J] The current thread is entered, and the cap comes from the selected slot.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Fl4Proofs.P1 Vs Notif Endp Ipc Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st] {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}
variable {V X : Set U64} {Z : XSets} {H : P1.Heap} {Cs Ac D : Set U64}
variable {Lst : U64 → List U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- The reached unmapped or EPT-mapped frame DELETE of a FrameBatch, after target lookup.
The concrete delete supplies the same state used by the VM batch outcome.
[P] Uses the existing architecture refinement, totality and device
finalisation contracts. -/
theorem VmEptState.fbDeleteOffOrEpt [Fl4Proofs.P1.PlainStore st] {XL : U64 → Nat}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hRef : ArchRefines arI AR) (hAT : P0.ArchTotal arI) (hKD : MRKeepD arI AR)
    {b : Fl4Spec.Fl4FrameBatchInvocation} {w : Fl4Spec.Data × Fl4Spec.Data × Fl4Spec.Data}
    (hop : b.op = .delete) {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl)
    (hlook : (.ok sl, σ) ∈ ((Fl4Spec.lookupTargetSlot (Z := Unit) b.cnode
      (Fl4Spec.dataToCptr w.1) b.depth).run σ).1)
    {p rt asid va : U64} {sz : capability.FrameSize} {dev mapped ept : Bool}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Frame p sz rt dev mapped ept asid va))
    (hept : mapped = true → ept = true) :
    cdt.delete st arI s a (cslotAddr sl) true ⦃ r => r.1 = .Ok () ∧
      ∃ σ' G' Ac' Lst' D',
        (.ok false, σ') ∈ ((Fl4Spec.fbEntryWith (Z := Unit) Fl4Spec.capDeleteVF b w).run σ).1 ∧
        VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' r.2.1 r.2.2 σ' ∧
        capV (L.mem r.2.1) (cslotAddr sl) = .Null ∧
        (∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem r.2.1) y = capV (L.mem s) y) ∧
        L.ksb r.2.1 = L.ksb s ∧ FbKeep σ σ' ∧
        FbFootK (L := L) Z s r.2.1 ∧ CnSlotsKept (L := L) Z.th s r.2.1 ⦄ := by
  obtain ⟨c, ac, hc', hca, hget⟩ := J.1.1.xtop.rel.2.1.1.abs_cap hAs
  rw [hc] at hc'
  cases eq_of_ok_eq hc'
  rw [hca.abs] at hget
  have hg : (absCap (.Frame p sz rt dev mapped ept asid va), σ) ∈ (Fl4Spec.getCap (Z := Unit) sl σ).1 :=
    by rw [hget]; exact Set.mem_singleton _
  refine WP.spec_mono (VmEptState.delFrame hRef J hAs hc hept (fun _ => ⟨L.total, hAT, hKD⟩)) ?_
  rintro r ⟨hr, σ', G', Ac', Lst', D', hd, J', hnull, hslot, hks⟩
  have keep : FbKeep σ σ' ∧ σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory := by
    cases mapped
    · exact fbKeep_capDeleteVF_frame (SInvU.getCap_capAt hg).2 (by intro h; cases h) hd
    · have he := hept rfl
      subst ept
      exact fbKeep_capDeleteVF_eptFrame hget hd
  obtain ⟨hK, hum⟩ := keep
  refine ⟨hr, σ', G', Ac', Lst', D', ?_, J', hnull, hslot, hks, hK,
    FbFootK.of_relB arI J.1.1 J'.1.1 rfl rfl hK hum, ?_⟩
  · refine fbEntryWith_del_frame hop hlook hg (fun _ _ hm h => ?_) hd
    cases mapped
    · cases hm
    · have he := hept rfl
      subst ept
      exact (by decide : Fl4Spec.VMMapType.vmEptMap ≠ .vmVSpaceMap) h.2.1
  · intro y hy pp rad gs guard hcap
    by_cases hne : y = cslotAddr sl
    · subst y
      rw [capV_of_capAt hc] at hcap
      cases hcap
    · exact (hslot y hy hne).trans hcap

set_option maxHeartbeats 1000000 in
/-- A DELETE whose matched lookup resolves an unmapped or EPT-mapped frame reaches
the VM-aware batch outcome and preserves the deferred native flush flag.
[P] Uses the existing architecture refinement, totality and device
finalisation contracts. -/
theorem VmEptState.fbDeleteOffOrEptEntry [Fl4Proofs.P1.PlainStore st] {XL : U64 → Nat}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hRef : ArchRefines arI AR) (hAT : P0.ArchTotal arI) (hKD : MRKeepD arI AR)
    {b : Fl4Spec.Fl4FrameBatchInvocation} {w : Fl4Spec.Data × Fl4Spec.Data × Fl4Spec.Data}
    (hop : b.op = .delete) {bt : vspace.Batch} {w0 w1 w2 : U64} {deferred : Bool}
    (hopC : bt.op ≠ vspace.frame_batch.COPY_MAP) (hopR : bt.op ≠ vspace.frame_batch.REMAP)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl)
    (hlookup : cspace.lookup_target_slot st s bt.cnode w0 bt.depth = ok (.Ok (cslotAddr sl)))
    (hlook : (.ok sl, σ) ∈ ((Fl4Spec.lookupTargetSlot (Z := Unit) b.cnode
      (Fl4Spec.dataToCptr w.1) b.depth).run σ).1)
    {p rt asid va : U64} {sz : capability.FrameSize} {dev mapped ept : Bool}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Frame p sz rt dev mapped ept asid va))
    (hept : mapped = true → ept = true) :
    vspace.frame_batch_entry st arI s a bt w0 w1 w2 deferred ⦃ r =>
      r.1 = .Ok () ∧ r.2.2.2 = deferred ∧ ∃ σ' G' Ac' Lst' D',
        (.ok false, σ') ∈ ((Fl4Spec.fbEntryWith (Z := Unit) Fl4Spec.capDeleteVF b w).run σ).1 ∧
        VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' r.2.1 r.2.2.1 σ' ∧
        capV (L.mem r.2.1) (cslotAddr sl) = .Null ∧
        (∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem r.2.1) y = capV (L.mem s) y) ∧
        L.ksb r.2.1 = L.ksb s ∧ FbKeep σ σ' ∧
        FbFootK (L := L) Z s r.2.1 ∧ CnSlotsKept (L := L) Z.th s r.2.1 ⦄ := by
  unfold vspace.frame_batch_entry
  rw [ite_eq_right hopC, ite_eq_right hopR, hlookup]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rw [slot_cap_eq, hc]
  simp only [bind_ok, capability.Cap.is_null, Bool.false_eq_true, ↓reduceIte, vspace.as_frame]
  cases mapped <;> (try (have he := hept rfl; subst ept)) <;> by_cases hd : bt.defer_delete <;>
    simp only [hd, Bool.false_eq_true, ↓reduceIte, bind_ok] <;> fbj_red <;>
    refine WP.spec_bind (J.fbDeleteOffOrEpt hRef hAT hKD hop hAs hlook hc hept) ?_ <;>
    rintro ⟨r, s', a'⟩ ⟨hr, h⟩ <;>
    exact (WP.spec_ok _).2 ⟨hr, rfl, h⟩

/-- `ZNoBlk` after a step that rewrites one slot with a cap that is no zombie and keeps the other
slots and the kernel-state base. -/
theorem ZNoBlk.ofSlot {th : TypedHeap} {m m' : U64 → U64} {kb kb' : U64} (h : ZNoBlk th m kb) (hk : kb' = kb)
    {x : U64} (hx : ∀ p zt n, capV m' x ≠ .Zombie p zt n)
    (hcap : ∀ y, IsSlot th y → y ≠ x → capV m' y = capV m y) : ZNoBlk th m' kb' := by
  subst hk
  intro y hy p zt n hz
  by_cases e : y = x
  · subst e; exact absurd hz (hx p zt n)
  · exact h y hy p zt n (by rw [← hcap y hy e]; exact hz)

/-- The VM relation and the matched reads that the batch carries between entries. -/
structure FbMidVE (arI : machine.Arch A) (V X : Set U64) (XL : U64 → Nat) (AR : A → Fl4Spec.Cr3 → Prop)
    (Z : XSets) (H : P1.Heap) (Cs : Set U64) (σ : Fl4Spec.State Unit) (ct buf : U64)
    (args : List U64) (bt : vspace.Batch) (s : S) (a : A) (τ : Fl4Spec.State Unit) : Prop where
  rel : ∃ G E Ac Lst D, VmEptState (L := L) arI V X XL AR (Z.mv G E) H Cs Ac Lst D s a τ
  words : ∀ (i : U64) v, args[i.val]? = some v → msg.syscall_arg st s ct buf i = ok v
  keep : FbKeep σ τ
  roots : (∃ y, IsSlot Z.th y ∧ capV (L.mem s) y = bt.cnode) ∧
    (∃ y, IsSlot Z.th y ∧ capV (L.mem s) y = bt.dest_cnode)
  /-- No zombie names an object in the kernel-state block (for the COPY_MAP insert). -/
  znb : ZNoBlk Z.th (L.mem s) (L.ksb s)

/-- Transfer the matched message and held CNodes to the state produced by one entry. -/
theorem FbMidVE.step {XL : U64 → Nat} {ct buf : U64} {args : List U64} {bt : vspace.Batch}
    {b : Fl4Spec.Fl4FrameBatchInvocation} {τ τ' : Fl4Spec.State Unit} {s' : S} {a' : A}
    (C : FbCtx σ Z.th args bt b) (hct : ct ∈ Z.T) (hbm : buf ≠ 0#u64 → ∃ sp, BufMap Z.B buf sp)
    (mid : FbMidVE (L := L) arI V X XL AR Z H Cs σ ct buf args bt s a τ)
    (hrel : ∃ G E Ac Lst D, VmEptState (L := L) arI V X XL AR (Z.mv G E) H Cs Ac Lst D s' a' τ')
    (hK : FbKeep τ τ') (hF : FbFootK (L := L) Z s s') (hCN : CnSlotsKept (L := L) Z.th s s')
    (hZ : ZNoBlk Z.th (L.mem s') (L.ksb s')) :
    FbMidVE (L := L) arI V X XL AR Z H Cs σ ct buf args bt s' a' τ' := by
  refine ⟨hrel, ?_, mid.keep.trans hK, ⟨hCN.held C.hcnC mid.roots.1, hCN.held C.hdcC mid.roots.2⟩, hZ⟩
  intro i v hv
  rw [← mid.words i v hv]
  refine syscall_arg_keep (hF.1 ct hct) ?_
  intro hb0
  obtain ⟨sp, hsp⟩ := hbm hb0
  have hi := (List.getElem?_eq_some_iff.1 hv).1
  have hal := C.hal
  have hi1 : (core.num.U64.wrapping_add i 1#u64).val = i.val + 1 := by
    have := i.hBounds
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits] at this ⊢
    omega
  exact hF.2 _ (hsp _ (by rw [hi1]; omega))

/-- A reached frame DELETE without a native mapping supplies an entry outcome for the shared batch loop. -/
theorem FbMidVE.offOrEptDelete [P1.PlainStore st] {XL : U64 → Nat} {ct buf : U64} {args : List U64}
    {τ : Fl4Spec.State Unit} {bt : vspace.Batch} {b : Fl4Spec.Fl4FrameBatchInvocation}
    (C : FbCtx σ Z.th args bt b) (hct : ct ∈ Z.T) (hbm : buf ≠ 0#u64 → ∃ sp, BufMap Z.B buf sp)
    (mid : FbMidVE (L := L) arI V X XL AR Z H Cs σ ct buf args bt s a τ)
    (hRef : ArchRefines arI AR) (hAT : P0.ArchTotal arI) (hKD : MRKeepD arI AR)
    (hop : b.op = .delete) {w : Fl4Spec.Data × Fl4Spec.Data × Fl4Spec.Data} {w0 w1 w2 : U64} {df : Bool}
    (hopC : bt.op ≠ vspace.frame_batch.COPY_MAP) (hopR : bt.op ≠ vspace.frame_batch.REMAP)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl)
    (hlookup : cspace.lookup_target_slot st s bt.cnode w0 bt.depth = ok (.Ok (cslotAddr sl)))
    (hlook : (.ok sl, τ) ∈ ((Fl4Spec.lookupTargetSlot (Z := Unit) b.cnode
      (Fl4Spec.dataToCptr w.1) b.depth).run τ).1)
    {p rt asid va : U64} {sz : capability.FrameSize} {dev mapped ept : Bool}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Frame p sz rt dev mapped ept asid va))
    (hept : mapped = true → ept = true) :
    vspace.frame_batch_entry st arI s a bt w0 w1 w2 df ⦃ r => FbEntryWithPost Fl4Spec.capDeleteVF
      (FbMidVE (L := L) arI V X XL AR Z H Cs σ ct buf args bt) b w τ df r ⦄ := by
  obtain ⟨G, E, Ac, Lst, D, J⟩ := mid.rel
  refine WP.spec_mono (J.fbDeleteOffOrEptEntry hRef hAT hKD hop hopC hopR hAs hlookup hlook hc hept) ?_
  rintro r ⟨hr, hdf, τ', G', Ac', Lst', D', hmem, J', hnull, hslot, hks, hK, hF, hCN⟩
  have hrel : ∃ G E Ac Lst D, VmEptState (L := L) arI V X XL AR (Z.mv G E) H Cs Ac Lst D
      r.2.1 r.2.2.1 τ' := ⟨G', E, Ac', Lst', D', J'⟩
  have hZ := mid.znb.ofSlot hks (fun _ _ _ h => by rw [hnull] at h; cases h) hslot
  exact ⟨τ', FbMidVE.step C hct hbm mid hrel hK hF hCN hZ, Or.inl ⟨hr, false, hmem, by simpa using hdf⟩⟩

private theorem VmEptState.nativeFlushPost {XL : U64 → Nat}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (hF : FinXR (L := L) AR Z s' a' σ') (hV : VsJFlush (L := L) Z.th Z.G s a σ s' a' σ') :
    VEAnyX (L := L) arI AR s' a' σ' := by
  rcases hV with ⟨rfl, rfl, rfl⟩ | ⟨ct, σ1, ms, hct, hs, hst, rfl, hCR, hFI, hMO⟩
  · exact J.anyX arI
  have hCur := P1.cur_thread_ok (L := L) s
  have hctEq : ct = L.curW s := eq_of_ok_eq (hct.symm.trans hCur)
  subst ct
  obtain ⟨s1, σ1', Lst1, hs1, hst1, J1⟩ := J.restart hni
  have es : s' = s1 := eq_of_ok_eq (hs.symm.trans hs1)
  subst s1
  have eσ : σ1' = σ1 := by
    rw [hst] at hst1
    have e := congrArg (fun q => ((), σ1') ∈ q.1) hst1
    simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and] at e
    exact of_eq_true e
  subst σ1'
  have hks : L.ksb s' = L.ksb s := by
    have h := set_thread_state_cases (L := L) s (L.curW s) sched.TS_RESTART
    rw [hs, WP.spec_ok] at h
    rcases h with rfl | rfl <;> simp
  have hX : XTopAt (L := L) AR Z s' a' {σ1 with machineState := ms} := by
    obtain ⟨hFin, ⟨_, hPl, -, -, hD, -, hIA, hSA⟩, hE⟩ := hF
    obtain ⟨⟨⟨hSch, hEp, hNt, -⟩, -⟩, -⟩ := id hFin
    exact ⟨hFin, ⟨hPl, hCR, hFI, hD, by rw [hks]; exact hMO, hIA, hSA⟩,
      IpcRel.of hNt hEp (sched_sc hSch), hE⟩
  have hAr : ArFr σ1 {σ1 with machineState := ms} :=
    ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have B' := J1.1.1.arFrS hAr hX
  have hW : P1.WritesIn st s' s' (fun _ => False) := P1.WritesIn.refl _ _
  exact (J1.ofB B' hW (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ => rfl) rfl rfl).anyX arI

set_option maxHeartbeats 8000000 in
/-- Flush and every non-FrameBatch error on the concrete selected PML4.
A successful flush changes only the architecture after the matched Restart. -/
theorem VmEptState.selectedNativePml4NonBatch {XL : U64 → Nat}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR) (hAT : P0.ArchTotal arI)
    {lbl : U64} (hBatch : lbl ≠ fl4_abi.label.X86PML4FrameBatch)
    {ct ptr asid len buf : U64} {mapped : Bool} {sl : Fl4Spec.CslotPtr}
    (hct : sched.cur_thread st s = ok ct) (hslot : AbsSlot Z.th sl)
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Pml4 ptr mapped asid))
    (extra : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef)
    (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Pml4 ptr mapped asid)
      blk call don fp buf extra ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args ci sl (.Pml4 ptr mapped asid) excaps buffer) s res ⦄ := by
  have B := J.1.1
  obtain ⟨hS, hR, hPt, hPI, hCur⟩ := B.xtop.fin
  obtain ⟨hPl, hCR, hFI, hDR, hMO, hIA, -⟩ := B.xtop.rel
  obtain ⟨hcur, xct, hkt, -⟩ := B.curRunnable hni hct
  have htcb := (B.xtop.curTcb hcur).1
  have hrun := B.curRun.run hni
  have hact := B.kern.act
  have hV := B.vsc _ hslot.isSlot
  rw [capV_of_capAt hc] at hV
  have h0 : mapped = true → asid ≠ 0#u64 := fun h => (hV.2.2 h).1
  have hfb : Fl4Spec.dataToNat lbl.bv ≠ Fl4Spec.fl4FrameBatchLabel ∧ lbl ≠ fl4_abi.label.X86PML4FrameBatch :=
    ⟨fun h => hBatch ((pml4fb_label lbl).1 h), hBatch⟩
  have hinv : ∀ (a : A) (asid : U64), ∃ a', arI.invalidate_asid a asid = ok a' := fun a asid => by
    obtain ⟨r, hr, -⟩ := spec_exists (hAT.invalidate_asid a asid)
    exact ⟨r, hr⟩
  have hD := DecOKMX.toXD arI
    (decode_invocation_pml4_capX arI Z.th s a σ Z.G hCR hFI hMO hRef hS hPI hCur hR hPt lbl lbl.bv
      (pml4_label lbl) hfb ct hct hcur htcb hact hrun ptr asid mapped h0 len (cslotAddr sl) buf
      blk call don fp extra args ci sl excaps buffer)
    (domFrame_pml4 arI Z.th hPl s a σ Z.G hCR hFI hMO hS lbl lbl.bv (pml4_label lbl) hfb ct hct hcur htcb hact
      hinv ptr asid mapped len (cslotAddr sl) buf blk call don fp extra args ci sl excaps buffer)
    (okAll_specDec_pml4 fp lbl.bv args ci sl ptr mapped asid excaps buffer hfb.1) hDR
    (fun _ _ _ hx hd => ⟨FinXT.toXR Z.G B.xtop.esa hIA.dom hx.1 hd, hx.2⟩ :
      ∀ s' a' σ',
        (FinXT (L := L) Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR
          (L.ksb s) σ s' a' σ' ∧ VsJFlush (L := L) Z.th Z.G s a σ s' a' σ') →
        DomRel (L.mem s') (L.ksb s') σ' →
        FinXR (L := L) AR Z s' a' σ' ∧ VsJFlush (L := L) Z.th Z.G s a σ s' a' σ')
  refine WP.spec_mono hD ?_
  intro res h
  let m := specDec fp lbl.bv args ci sl (.Pml4 ptr mapped asid) excaps buffer
  change VDispPostVEX (L := L) arI AR MR on rc σ blk call don (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base m) s res
  change TopPostDMX (L := L) _ σ blk call don m s res at h
  rcases h with ⟨e, he, hs, ⟨e', hm, hRel⟩, hF, hV⟩ | ⟨i, hi, σ1, hst, y, hy, ⟨_, _, hr, -⟩, hF, hV⟩
  · exact Or.inl ⟨e, he, hs, ⟨e', run_liftME_err hm, hRel⟩, J.nativeFlushPost hni hF hV⟩
  · change DecOut (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
      (Fl4Spec.fl4ArchDecodeInvocation (Z := Unit) lbl.bv args ci sl
        (.pml4Cap ptr.bv (if mapped then some asid.bv else none)) excaps)) σ i at hi
    obtain ⟨iv, rfl⟩ := decOut_liftME_inv hi
    -- a non-FrameBatch PML4 label decodes to a flush or a ported invocation, not substituted by the VM perform
    have hns : ¬ Fl4Spec.PerformSubst (.invokeArchObject iv) := by
      have hi' := hi
      simp only [Fl4Spec.fl4ArchDecodeInvocation] at hi'
      by_cases hA : Fl4Spec.dataToNat lbl.bv = Fl4Spec.fl4Pml4FlushLabel
      · rw [if_pos hA] at hi'
        obtain ⟨j, hj⟩ := DecOut.liftME2_inv hi'
        cases hj
        exact id
      · rw [if_neg hA, if_neg hfb.1] at hi'
        obtain ⟨j, hj⟩ := DecOut.liftME2_inv hi'
        cases hj
        exact id
    have hy' : y ∈ ((Fl4Spec.fl4PerformInvocationVF (Z := Unit) on rc blk call don
        (.base (.invokeArchObject iv))).run σ1).1 := by
      rw [VirtF13.fl4PerformInvocationVF_base on rc blk call don _ hns]; exact hy
    refine Or.inr ⟨.base (.invokeArchObject iv), hi.liftME, σ1, hst, y, hy', Or.inl ?_⟩
    rcases hr with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact ⟨h1, h2, J.nativeFlushPost hni hF hV⟩
    · exact (NoPre.perform_noErr blk call don (.invokeArchObject iv) (fun h => h) σ1 y hy () h2).elim

/-- The selected ASID-control cap rejects non-MakePool labels and
MakePool with fewer than two matched extra capabilities. -/
theorem VmEptState.selectedAsidControlReject {XL : U64 → Nat}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {lbl ct len buf : U64} {sl : Fl4Spec.CslotPtr}
    (hct : sched.cur_thread st s = ok ct)
    (extra : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (hE : ExtraOK Z.th (L.mem s) extra excaps)
    (hReject : lbl ≠ fl4_abi.label.X86ASIDControlMakePool ∨ excaps.length ≤ 1)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) .AsidControl blk call don fp buf extra ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args ci sl .AsidControl excaps buffer) s res ⦄ := by
  let dec := Fl4Spec.archDecodeInvocation (Z := Unit) lbl.bv args ci sl .asidControlCap excaps
  have hSpec : specDecV fp lbl.bv args ci sl .AsidControl excaps buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec dec)) := rfl
  have fail (err : error.Exc) (e : Fl4Spec.SyscallError) (hRel : ErrRel err e)
      (hd : dec.run σ = ({(.error e, σ)}, False)) :
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args ci sl .AsidControl excaps buffer) s (.Err err, s, a) := by
    rw [hSpec]
    exact Or.inl ⟨err, rfl, rfl, ⟨e, run_liftME_err (run_liftME_err (run_liftME_err hd)), hRel⟩, J.anyX arI⟩
  unfold syscall.decode_invocation
  rw [hct]
  simp only [bind_ok]
  unfold vspace.decode
  rw [hct]
  simp only [bind_ok]
  by_cases hl : lbl = fl4_abi.label.X86ASIDControlMakePool
  · have hSmall := hReject.resolve_left (fun hn => hn hl)
    subst lbl
    have hTrunc := decodeMP_trunc ((makePool_label _).1 rfl) args ci sl excaps hSmall σ
    have h := (ExtraOK.mpExtra J.1.1.xtop.rel.1 hE).2
    rcases h with ⟨o0, o1, h0, h1, hn, -⟩ | ⟨pp, rs, idx, y, uc, uc', rc', sc', ysl, rest, _, _, _, _, _, _, _, _, _, hl⟩
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h0, h1, bind_ok]
      rcases hn with rfl | rfl
      · simp only [error.truncated, bind_ok, WP.spec_ok]
        exact fail _ .truncatedMessage (Or.inl trivial) hTrunc
      · cases o0 <;> simp only [error.truncated, bind_ok, WP.spec_ok] <;>
          exact fail _ .truncatedMessage (Or.inl trivial) hTrunc
    · rw [hl] at hSmall
      simp at hSmall
  · have hb : (lbl != fl4_abi.label.X86ASIDControlMakePool) = true := by simpa using hl
    simp only [hb, ↓reduceIte, error.illegal, bind_ok, WP.spec_ok]
    exact fail _ .illegalOperation (Or.inl trivial) (decodeMP_illegal (fun h => hl ((makePool_label lbl).2 h)) args ci sl excaps σ)

/-- FrameBatch on an unmapped selected PML4 fails before the header or
any table or slot operation. -/
theorem VmEptState.selectedFrameBatchUnmapped {XL : U64 → Nat}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct ptr asid len buf : U64} {sl : Fl4Spec.CslotPtr}
    (hct : sched.cur_thread st s = ok ct)
    (extra : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef)
    (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86PML4FrameBatch len (cslotAddr sl)
      (.Pml4 ptr false asid) blk call don fp buf extra ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp fl4_abi.label.X86PML4FrameBatch.bv args ci sl
          (.Pml4 ptr false asid) excaps buffer) s res ⦄ := by
  let lbl := fl4_abi.label.X86PML4FrameBatch
  have hFlush : lbl ≠ fl4_abi.label.X86PML4Flush := by
    dsimp only [lbl]
    unfold fl4_abi.label.X86PML4FrameBatch fl4_abi.label.X86PML4Flush
    decide
  have hsFlush : Fl4Spec.dataToNat lbl.bv ≠ Fl4Spec.fl4Pml4FlushLabel :=
    fun h => hFlush ((pml4_label lbl).1 h)
  have hsBatch : Fl4Spec.dataToNat lbl.bv = Fl4Spec.fl4FrameBatchLabel := (pml4fb_label lbl).2 rfl
  have hAbs : specDecV fp lbl.bv args ci sl (.Pml4 ptr false asid) excaps buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.frameBatch
            (Fl4Spec.decodeFrameBatch (Z := Unit) args (.pml4Cap ptr.bv none) excaps))) := by
    show Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.fl4ArchDecodeInvocation (Z := Unit) lbl.bv args ci sl (.pml4Cap ptr.bv none) excaps)) = _
    simp only [Fl4Spec.fl4ArchDecodeInvocation, if_neg hsFlush, if_pos hsBatch]
  change syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Pml4 ptr false asid)
    blk call don fp buf extra ⦃ res => VDispPostVEX (L := L) arI AR MR on rc σ blk call don
      (specDecV fp lbl.bv args ci sl (.Pml4 ptr false asid) excaps buffer) s res ⦄
  unfold syscall.decode_invocation
  rw [hct]
  simp only [bind_ok]
  unfold vspace.decode
  rw [hct]
  simp only [bind_ok, if_neg hFlush, if_pos (show lbl = fl4_abi.label.X86PML4FrameBatch from rfl)]
  unfold vspace.decode_frame_batch
  rw [hct]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, error.invalid_cap, WP.spec_ok, hAbs]
  refine Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.anyX arI⟩
  exact run_liftME_err (run_liftME_err (run_liftME_err (by rfl)))

/-- A mapped selected PML4 rejects FrameBatch before reading the header
if the ASID lookup fails or the matched message has no header word. -/
theorem VmEptState.selectedFrameBatchBeforeHeader {XL : U64 → Nat}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct ptr asid len buf : U64} {sl : Fl4Spec.CslotPtr}
    (hct : sched.cur_thread st s = ok ct)
    (hslot : AbsSlot Z.th sl) (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Pml4 ptr true asid))
    (extra : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef)
    (hlen : len.val = args.length)
    (hReject : ExceptT.run (Fl4Spec.findVspaceForAsid (Z := Unit) asid.bv) σ ≠ ({(.ok ptr.bv, σ)}, False) ∨
      args.length < 1)
    (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86PML4FrameBatch len (cslotAddr sl)
      (.Pml4 ptr true asid) blk call don fp buf extra ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp fl4_abi.label.X86PML4FrameBatch.bv args ci sl
          (.Pml4 ptr true asid) excaps buffer) s res ⦄ := by
  let lbl := fl4_abi.label.X86PML4FrameBatch
  let dec := Fl4Spec.decodeFrameBatch (Z := Unit) args (.pml4Cap ptr.bv (some asid.bv)) excaps
  have hFlush : lbl ≠ fl4_abi.label.X86PML4Flush := by
    dsimp only [lbl]
    unfold fl4_abi.label.X86PML4FrameBatch fl4_abi.label.X86PML4Flush
    decide
  have hsFlush : Fl4Spec.dataToNat lbl.bv ≠ Fl4Spec.fl4Pml4FlushLabel :=
    fun h => hFlush ((pml4_label lbl).1 h)
  have hsBatch : Fl4Spec.dataToNat lbl.bv = Fl4Spec.fl4FrameBatchLabel := (pml4fb_label lbl).2 rfl
  have hAbs : specDecV fp lbl.bv args ci sl (.Pml4 ptr true asid) excaps buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.frameBatch dec)) := by
    show Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.fl4ArchDecodeInvocation (Z := Unit) lbl.bv args ci sl
            (.pml4Cap ptr.bv (some asid.bv)) excaps)) = _
    simp only [Fl4Spec.fl4ArchDecodeInvocation, if_neg hsFlush, if_pos hsBatch, dec]
  have fail (err : error.Exc) (e : Fl4Spec.SyscallError) (hRel : ErrRel err e)
      (hd : dec.run σ = ({(.error e, σ)}, False)) :
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args ci sl (.Pml4 ptr true asid) excaps buffer) s (.Err err, s, a) := by
    rw [hAbs]
    exact Or.inl ⟨err, rfl, rfl, ⟨e, run_liftME_err (run_liftME_err (run_liftME_err hd)), hRel⟩, J.anyX arI⟩
  have hV := J.1.1.vsc _ hslot.isSlot
  rw [capV_of_capAt hc] at hV
  have h0 : asid ≠ 0#u64 := (hV.2.2 rfl).1
  change syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Pml4 ptr true asid)
    blk call don fp buf extra ⦃ res => VDispPostVEX (L := L) arI AR MR on rc σ blk call don
      (specDecV fp lbl.bv args ci sl (.Pml4 ptr true asid) excaps buffer) s res ⦄
  unfold syscall.decode_invocation
  rw [hct]
  simp only [bind_ok]
  unfold vspace.decode
  rw [hct]
  simp only [bind_ok, if_neg hFlush, if_pos (show lbl = fl4_abi.label.X86PML4FrameBatch from rfl)]
  unfold vspace.decode_frame_batch
  rw [hct]
  simp only [bind_ok, ↓reduceIte]
  refine WP.spec_bind (check_vspace_fb s σ J.1.1.xtop.fin.2.1 ptr asid h0) ?_
  rintro r (⟨rfl, hf⟩ | ⟨e, rfl, hdec⟩)
  · rw [fb_mapErr_ok]
    simp only [bind_tc_ok, bind_ok, fb_branch_ok]
    try simp only [WP.uncurry'_pair, uncurry_apply_pair, Aeneas.Std.uncurry]
    try dsimp only
    have hSmall := hReject.resolve_left (fun h => h hf)
    have hShort : len < 1#u64 := by
      show len.val < (1#u64 : U64).val
      rw [hlen]
      exact hSmall
    simp only [hShort, ↓reduceIte, error.truncated, bind_ok, WP.spec_ok]
    exact fail _ .truncatedMessage (Or.inl trivial) (by
      dsimp only [dec]
      rw [decodeFrameBatch_run hf, fbDecP_short hSmall])
  · rw [fb_mapErr_err]
    simp only [bind_tc_ok, bind_ok, fb_branch_err, fb_fromResidual, WP.spec_ok]
    exact fail _ _ (Or.inr ⟨0#u64, rfl, rfl⟩) (hdec args excaps)

/-- The ordinary or first-phase call reaches its selected PML4, outside
the FrameBatch label. -/
theorem VmEptState.selectedNativePml4NonBatchS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR) (hAT : P0.ArchTotal arI)
    {lbl : U64} (hBatch : lbl ≠ fl4_abi.label.X86PML4FrameBatch)
    {ct cptr len buf ptr asid : U64} {mapped : Bool} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Pml4 ptr mapped asid) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Pml4 ptr mapped asid) blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Pml4 ptr mapped asid) exs buffer) s res ⦄ :=
  J.selectedNativePml4NonBatch hni hRef hAT hBatch q.current q.absSlot q.capAt ex args
    (Fl4Spec.toBl cptr.bv) exs buffer on rc blk call don fp

/-- Rejected control invocation using the extras actually read in the
matched syscall prefix. -/
theorem VmEptState.selectedAsidControlRejectS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {lbl ct cptr len buf : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl .AsidControl ex args exs)
    (hReject : lbl ≠ fl4_abi.label.X86ASIDControlMakePool ∨ exs.length ≤ 1)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) .AsidControl blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl .AsidControl exs buffer) s res ⦄ :=
  J.selectedAsidControlReject q.current ex args (Fl4Spec.toBl cptr.bv) exs q.extra hReject buffer on rc blk call don fp

/-- The selected unmapped PML4 fails before any batch read. -/
theorem VmEptState.selectedFrameBatchUnmappedS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct cptr len buf ptr asid : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Pml4 ptr false asid) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86PML4FrameBatch len (cslotAddr sl)
      (.Pml4 ptr false asid) blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp fl4_abi.label.X86PML4FrameBatch.bv args (Fl4Spec.toBl cptr.bv) sl
          (.Pml4 ptr false asid) exs buffer) s res ⦄ :=
  J.selectedFrameBatchUnmapped q.current ex args (Fl4Spec.toBl cptr.bv) exs buffer on rc blk call don fp

/-- The selected mapped PML4 fails before the header if its ASID lookup
fails or its actual message has no header word. -/
theorem VmEptState.selectedFrameBatchBeforeHeaderS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct cptr len buf ptr asid : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Pml4 ptr true asid) ex args exs)
    (hReject : ExceptT.run (Fl4Spec.findVspaceForAsid (Z := Unit) asid.bv) σ ≠ ({(.ok ptr.bv, σ)}, False) ∨
      args.length < 1)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86PML4FrameBatch len (cslotAddr sl)
      (.Pml4 ptr true asid) blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp fl4_abi.label.X86PML4FrameBatch.bv args (Fl4Spec.toBl cptr.bv) sl
          (.Pml4 ptr true asid) exs buffer) s res ⦄ := by
  have hlen : len.val = args.length :=
    q.length.trans (List.length_map (fun x : Fl4Spec.Data => (⟨x⟩ : U64)))
  exact J.selectedFrameBatchBeforeHeader q.current q.absSlot q.capAt ex args (Fl4Spec.toBl cptr.bv) exs buffer
    hlen hReject on rc blk call don fp

end

end Fl4Proofs.P3
