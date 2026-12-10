/-
P4 (DESIGN.md §9), confidentiality **C8-A3, stage S2b: the frame, page-table and VSpace decoders** (l4v `arch_decode_invocation_reads_respects`).

`NdSimE` between two `ReadsEquiv` states. Premises: for the ASID a decoder looks up, `UnmapOk` on the first state (the ASID is the subject's,
`PasRefined`, `RootAlignedA`); for the page-table unmap, [S] the two states agree on `isFinalCap'` of the capability (a scan of every slot,
as in `ConfDecodeTcb`). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchUnmap
import Fl4ProofsA64.P4.ConfDecodeBase
import Fl4ProofsA64.P4.ConfLookup

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {s t : State DetExt}

theorem kheap_eq_owned (hI : ReadsEquiv aag s t) {o : ObjRef} (ho : aag.objAbs o = aag.subject) : s.kheap o = t.kheap o :=
  (hI.states _ (canRead_of_owned ho)).kheap o rfl

theorem findVspace_sim (hI : ReadsEquiv aag s t) {asid : Asid} (h : UnmapOk aag asid s) :
    NdSimE (findVspaceForAsid asid : LFMonad DetExt ObjRef) s t := by
  obtain ⟨hasid, hp, -⟩ := h
  have hv : vspaceForAsid asid s = vspaceForAsid asid t :=
    vspaceForAsid_congr (fun ha => (hI.states aag.subject SubjectReads.lrefl).asids asid ha hasid)
  unfold findVspaceForAsid
  refine NdSimE.bind (NdSimE.liftE (NdSim.gets hv)) (fun a ha => ?_)
  have ea : a = vspaceForAsid asid s := by
    obtain ⟨b, s', hb, e⟩ := liftE_mem ha
    have : (b, s') = (vspaceForAsid asid s, s) := hb
    exact (Except.ok.inj (Prod.mk.inj e).1).trans (Prod.mk.inj this).1
  refine NdSimE.bind (NdSimE.liftE (NdSim.gets ?_)) (fun b _ => ?_)
  · cases hr : a with
    | none => rfl
    | some r => simp only [Option.filter, kheap_eq_owned hI (vspaceForAsid_owned hp (ea.symm.trans hr) hasid)]
  · cases b
    · exact NdSimE.throwError _ s t
    · exact NdSimE.returnOk _ s t

/-- The walk from the subject's root gives the same slot in both runs, in a table of the subject. -/
theorem lookupSlot_sim (hI : ReadsEquiv aag s t) {asid : Asid} (h : UnmapOk aag asid s) {top : ObjRef}
    (hvs : vspaceForAsid asid s = some top) (hnx : ∀ e, s.kheap top ≠ some (.archObj (.ext e))) (vptr : VSpaceRef) :
    ptLookupSlot top vptr (ptesOf s) = ptLookupSlot top vptr (ptesOf t) ∧
    ∀ lev slot, ptLookupSlot top vptr (ptesOf s) = some (lev, slot) → aag.objAbs (tableBase (levelType lev) slot) = aag.subject := by
  obtain ⟨hasid, hp, hroot⟩ := h
  refine ⟨?_, fun lev slot hl => (lookupSlot_owned hp hroot hvs hnx hasid hl).1⟩
  obtain ⟨hreach, pl, f, hkp, hpe, ht⟩ := vspaceForAsid_reach hvs
  have hal := hroot _ pl _ top ht hkp hpe hnx
  rw [rootShift_noext hnx] at hreach
  rw [← levelType_max] at hal
  unfold ptLookupSlot ptLookupSlotFromLevel ptWalk
  rw [lookup_bind_eq, lookup_bind_eq, ptWalkN_congr (fun q => aag.objAbs q = aag.subject)
    (fun q sh ko e hk' hpe' ht' hr' hsh hq' => owned_child hp hr' hk' hpe' ht' hsh hq') (fun o ho => kheap_eq_owned hI ho) 0 vptr _ _ top
    maxPtLevel_val hal hreach (vspaceForAsid_owned hp hvs hasid)]
  cases ptWalkN maxPtLevel.val maxPtLevel 0 top vptr (ptesOf t) <;> rfl

theorem handleE_ok_throw {ε ε' α : Type} {m : NonDetE (State DetExt) ε α} {f : ε → ε'} {σ s' : State DetExt} {a : α}
    (h : (Except.ok a, s') ∈ (ExceptT.run (NonDetE.handleE m (NonDetE.throwError ∘ f)) σ).1) : (Except.ok a, s') ∈ (ExceptT.run m σ).1 := by
  obtain ⟨⟨r, s1⟩, hr, h2⟩ := h
  cases r with
  | ok b =>
    have e : (Except.ok a, s') = ((Except.ok b : Except ε' α), s1) := h2
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    cases e1; exact hr
  | error e =>
    have e' : (Except.ok a, s') = ((Except.error (f e) : Except ε' α), s1) := h2
    cases (Prod.mk.inj e').1

theorem whenE_ok_not {ε : Type} {c : Prop} [Decidable c] {e : ε} {σ s' : State DetExt} {u : Unit}
    (h : (Except.ok u, s') ∈ (ExceptT.run (NonDetE.whenE c (NonDetE.throwError e) : NonDetE (State DetExt) ε Unit) σ).1) : ¬ c := by
  intro hc
  unfold NonDetE.whenE at h
  rw [if_pos hc] at h
  have e' : (Except.ok u, s') = ((Except.error e : Except ε Unit), σ) := h
  cases (Prod.mk.inj e').1

/-- The ASID root a decoder finds: both runs find it, and on success it is the subject's root. -/
theorem lookupRoot_sim (hI : ReadsEquiv aag s t) {asid : Asid} (h : UnmapOk aag asid s) {β : Type} {k : ObjRef → SEMonad DetExt β}
    (hk : ∀ pt, vspaceForAsid asid s = some pt → (∀ e, s.kheap pt ≠ some (.archObj (.ext e))) → NdSimE (k pt) s t) :
    NdSimE (lookupErrorOnFailure false (findVspaceForAsid asid) >>= k) s t := by
  refine NdSimE.bind (NdSimE.handleE (findVspace_sim hI h) (fun _ _ => NdSimE.throwError _ s t)) (fun pt hpt => ?_)
  obtain ⟨hvs, hnx⟩ := (findVspaceForAsid_mem (handleE_ok_throw hpt)).2 pt rfl
  exact hk pt hvs hnx

theorem checkVspaceRoot_sim {β : Type} (c : Cap) (n : Nat) {k : ObjRef × Asid → SEMonad DetExt β}
    (hk : ∀ pt asid md, c = .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, md))) → NdSimE (k (pt, asid)) s t) :
    NdSimE (checkVspaceRoot c n >>= k) s t := by
  unfold checkVspaceRoot
  split
  · exact NdSimE.bind_ret (hk _ _ _ rfl)
  · exact NdSimE.bind (NdSimE.throwError _ s t) (fun a ha => by
      have e : (Except.ok a, s) = ((Except.error (SyscallError.invalidCapability n) : Except SyscallError (ObjRef × Asid)), s) := ha
      cases (Prod.mk.inj e).1)

theorem decodeFrInvMap_sim (hI : ReadsEquiv aag s t) (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap)
    (extraCaps : List (Cap × CslotPtr))
    (h : ∀ pt asid md, (the extraCaps[0]?).1 = .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, md))) → UnmapOk aag asid s) :
    NdSimE (decodeFrInvMap label args cte cap extraCaps : SEMonad DetExt ArchInvocation) s t := by
  unfold decodeFrInvMap
  cases cap <;> try exact NdSimE.liftE (NdSim.fail s t)
  rename_i p R sz dev md0
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s t)
  refine checkVspaceRoot_sim _ _ (fun pt asid md e => ?_)
  have ok := h pt asid md e
  refine lookupRoot_sim hI ok (fun pt' hvs hnx => ?_)
  refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s t)) (fun _ hw => ?_)
  have ep : pt' = pt := not_not.1 (whenE_ok_not hw)
  subst ep
  have hl := fun v => (lookupSlot_sim hI ok hvs hnx v).1
  unfold checkVpAlignment
  rcases md0 with _ | ⟨a', v'⟩ <;> dsimp only <;> repeat' first
    | exact NdSimE.returnOk _ _ _
    | exact NdSimE.throwError _ _ _
    | exact NdSimE.liftE (NdSim.getsThe (hl _))
    | refine NdSimE.whenE (fun _ => ?_)
    | refine NdSimE.unlessE (fun _ => ?_)
    | refine NdSimE.bind ?_ (fun _ _ => ?_)
    | split

theorem decodeFrInvFlush_sim (hI : ReadsEquiv aag s t) (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap)
    (extraCaps : List (Cap × CslotPtr))
    (h : ∀ p R sz dev asid v, cap = .frameCap p R sz dev (some (asid, v)) → UnmapOk aag asid s) :
    NdSimE (decodeFrInvFlush label args cte cap extraCaps : SEMonad DetExt ArchInvocation) s t := by
  unfold decodeFrInvFlush
  cases cap <;> try exact NdSimE.liftE (NdSim.fail s t)
  rename_i p R sz dev md
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s t)
  rcases md with _ | ⟨asid, v⟩
  · exact NdSimE.bind (NdSimE.throwError _ s t) (fun a ha => by
      have e : (Except.ok a, s) = ((Except.error SyscallError.illegalOperation : Except SyscallError (Asid × VSpaceRef)), s) := ha
      cases (Prod.mk.inj e).1)
  refine NdSimE.bind_ret ?_
  refine lookupRoot_sim hI (h p R sz dev asid v rfl) (fun vspace _ _ => ?_)
  repeat' first
    | exact NdSimE.returnOk _ _ _
    | exact NdSimE.throwError _ _ _
    | refine NdSimE.whenE (fun _ => ?_)
    | refine NdSimE.bind ?_ (fun _ _ => ?_)

/-- **The frame decoder.** -/
theorem decodeFrameInvocation_sim (hI : ReadsEquiv aag s t) (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap)
    (extraCaps : List (Cap × CslotPtr))
    (hm : ∀ pt asid md, (the extraCaps[0]?).1 = .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, md))) → UnmapOk aag asid s)
    (hf : ∀ p R sz dev asid v, cap = .frameCap p R sz dev (some (asid, v)) → UnmapOk aag asid s) :
    NdSimE (decodeFrameInvocation label args cte cap extraCaps : SEMonad DetExt ArchInvocation) s t := by
  unfold decodeFrameInvocation
  refine NdSimE.ite (fun _ => decodeFrInvMap_sim hI label args cte cap extraCaps hm) (fun _ => ?_)
  refine NdSimE.ite (fun _ => NdSimE.returnOk _ s t) (fun _ => ?_)
  refine NdSimE.ite (fun _ => NdSimE.returnOk _ s t) (fun _ => ?_)
  exact NdSimE.ite (fun _ => decodeFrInvFlush_sim hI label args cte cap extraCaps hf) (fun _ => NdSimE.throwError _ s t)

theorem getPte_ndSim {ptT : PtType} {p : ObjRef} (h : ptesOf s ptT p = ptesOf t ptT p) : NdSim (getPte ptT p : SMonad DetExt PTE) s t := by
  have e : ∀ σ : State DetExt, (getPte ptT p : SMonad DetExt PTE) σ = NonDet.getsThe (fun σ => ptesOf σ ptT p) σ := fun σ => by
    unfold getPte NonDet.getsMap NonDet.getsThe NonDet.bind NonDet.gets
    refine Prod.ext (Set.ext fun x => by simp) (by simp)
  have h' := NdSim.getsThe (f := fun σ : State DetExt => ptesOf σ ptT p) h
  unfold NdSim NdDet at h' ⊢
  rw [e s, e t]; exact h'

/-- **The page-table decoder**: the map, and the unmap under [S] equal finality. -/
theorem decodePageTableInvocation_sim (hI : ReadsEquiv aag s t) (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap)
    (extraCaps : List (Cap × CslotPtr))
    (hm : ∀ pt asid md, (the extraCaps[0]?).1 = .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, md))) → UnmapOk aag asid s)
    (hfin : isFinalCap' (.archObjectCap cap) s ↔ isFinalCap' (.archObjectCap cap) t) :
    NdSimE (decodePageTableInvocation label args cte cap extraCaps : SEMonad DetExt ArchInvocation) s t := by
  unfold decodePageTableInvocation
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s t))
  swap
  · refine NdSimE.bind (NdSimE.liftE (NdSim.gets (f := fun σ : State DetExt => decide (isFinalCap' (.archObjectCap cap) σ))
      (by simp only [hfin]))) (fun _ _ => ?_)
    exact NdSimE.bind (NdSimE.unlessE (fun _ => NdSimE.throwError _ s t)) (fun _ _ => NdSimE.returnOk _ s t)
  unfold decodePtInvMap
  cases cap <;> try exact NdSimE.liftE (NdSim.fail s t)
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s t)
  refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s t)) (fun _ _ => ?_)
  refine checkVspaceRoot_sim _ _ (fun pt asid md e => ?_)
  have ok := hm pt asid md e
  refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s t)) (fun _ _ => ?_)
  refine lookupRoot_sim hI ok (fun pt' hvs hnx => ?_)
  refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s t)) (fun _ hw => ?_)
  have ep : pt' = pt := not_not.1 (whenE_ok_not hw)
  subst ep
  refine NdSimE.bind (NdSimE.liftE (NdSim.getsThe (lookupSlot_sim hI ok hvs hnx _).1)) (fun r hr => ?_)
  obtain ⟨level, slot⟩ := r
  have hl : ptLookupSlot pt' (the args[0]?) (ptesOf s) = some (level, slot) := by
    obtain ⟨a, s', ha, e'⟩ := liftE_mem hr
    obtain ⟨g, -⟩ := getsThe_memV ha
    exact g.trans (congrArg some (Except.ok.inj (Prod.mk.inj e').1).symm)
  have hown := (lookupSlot_sim hI ok hvs hnx _).2 level slot hl
  refine NdSimE.bind (NdSimE.liftE (getPte_ndSim (ptesOf_congr (kheap_eq_owned hI hown)))) (fun _ _ => ?_)
  repeat' first
    | exact NdSimE.returnOk _ _ _
    | exact NdSimE.throwError _ _ _
    | refine NdSimE.whenE (fun _ => ?_)
    | refine NdSimE.bind ?_ (fun _ _ => ?_)

theorem lookupFrame_sim (hI : ReadsEquiv aag s t) {asid : Asid} (h : UnmapOk aag asid s) {top : ObjRef}
    (hvs : vspaceForAsid asid s = some top) (hnx : ∀ e, s.kheap top ≠ some (.archObj (.ext e))) (v : VSpaceRef) :
    lookupFrame top v (ptesOf s) = lookupFrame top v (ptesOf t) := by
  obtain ⟨e, own⟩ := lookupSlot_sim hI h hvs hnx v
  unfold lookupFrame
  rw [lookup_bind_eq, lookup_bind_eq, ← e]
  cases hl : ptLookupSlot top v (ptesOf s) with
  | none => rfl
  | some r =>
    obtain ⟨lev, slot⟩ := r
    have ep : oapply2 (levelType lev) slot (ptesOf t) = oapply2 (levelType lev) slot (ptesOf s) :=
      (ptesOf_congr (kheap_eq_owned hI (own _ _ hl))).symm
    simp only [Option.bind_some, lookup_bind_eq, ep]
    cases oapply2 (levelType lev) slot (ptesOf s) with
    | none => rfl
    | some pte =>
      simp only [Option.bind_some, lookup_bind_eq, Lookup.oassert]
      split_ifs <;> rfl

/-- **The VSpace decoder** (the flushes). -/
theorem decodeVspaceInvocation_sim (hI : ReadsEquiv aag s t) (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap)
    (extraCaps : List (Cap × CslotPtr))
    (h : ∀ p asid v, cap = .pageTableCap p .vsRootPtT (some (asid, v)) → UnmapOk aag asid s) :
    NdSimE (decodeVspaceInvocation label args cte cap extraCaps : SEMonad DetExt ArchInvocation) s t := by
  unfold decodeVspaceInvocation
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s t)
  unfold decodeVsInvFlush
  split <;> try exact NdSimE.liftE (NdSim.fail s t)
  rename_i p md
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s t)
  refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s t)) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s t)) (fun _ _ => ?_)
  refine checkVspaceRoot_sim _ _ (fun pt asid md' e => ?_)
  obtain ⟨rfl, rfl⟩ : p = pt ∧ md = some (asid, md') := by
    injection e with e1
    injection e1 with a _ b
    exact ⟨a, b⟩
  have ok := h _ asid md' rfl
  refine lookupRoot_sim hI ok (fun pt' hvs hnx => ?_)
  refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s t)) (fun _ hw => ?_)
  have ep : pt' = p := not_not.1 (whenE_ok_not hw)
  subst ep
  refine NdSimE.bind (NdSimE.liftE (NdSim.gets (lookupFrame_sim hI ok hvs hnx _))) (fun r _ => ?_)
  rcases r with _ | ⟨pgsz, paddr⟩
  · exact NdSimE.returnOk _ s t
  dsimp only
  repeat' first
    | exact NdSimE.returnOk _ _ _
    | exact NdSimE.throwError _ _ _
    | refine NdSimE.whenE (fun _ => ?_)
    | refine NdSimE.bind ?_ (fun _ _ => ?_)

end

end Fl4ProofsA64.P4
