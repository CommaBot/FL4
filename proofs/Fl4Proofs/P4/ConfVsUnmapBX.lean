/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, the table unmaps** (l4v `unmap_page_table_reads_respects` and the
`perform_page_table/directory/pdpt_invocation_reads_respects` unmap arms).

`unmapPdpt`, `unmapPd`, `unmapPageTable`: `findVspaceForAsid` of an ASID of the subject, the (walked) slot, a read of the entry and the
address test (the same entry in both runs), then a flush (`flushAll`: hardware op `X86HwP.laws.asid`; `flushTable`: a read of the table
`pt`, which the cap names and the subject can read, and a loop of single-ASID flushes keyed by the same entries), one table write and the
paging-structure-cache flush. The invocation arms then clear every slot of the table (`mapMx_rr` of `store*_rr`) and rewrite the cap slot
(`capTail_rr`). Hypotheses as in `ConfVsUnmapAX`, plus `aag.canRead pt` for a page table. No new [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfVsUnmapAX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem nd_rr {α : Type} {aag : PASX L} {l : L} {m : SMonad DetExt α} {s t : State DetExt} (h : NdSim m s t)
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) : ERun aag l m s t := fun x hx y hy => by
  obtain ⟨e, e1, e2⟩ := ndsim_unique h hx hy
  rw [e1, e2]
  exact ⟨e, hI, hA⟩

theorem thr_rr {β : Type} {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (e : LookupFailure) (f : Unit → NonDetE (State DetExt) LookupFailure β) :
    ERun aag l (NonDetE.throwError e >>= f : NonDetE (State DetExt) LookupFailure β) s t :=
  err_bind_nd (NdSimE.throwError e s t) hI hA fun _ ha _ => absurd (Prod.mk.inj (throwE_mem ha)).1 (by intro h; cases h)

theorem ret_rr {β : Type} {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (f : Unit → NonDetE (State DetExt) LookupFailure β)
    (h : ERun aag l (f ()) s t) : ERun aag l (NonDetE.returnOk () >>= f : NonDetE (State DetExt) LookupFailure β) s t :=
  err_bind_nd (NdSimE.returnOk () s t) hI hA fun a ha _ => by
    obtain rfl : a = () := Except.ok.inj (Prod.mk.inj (returnOkE_mem ha)).1
    exact h

theorem mapMx_rr {α : Type} {aag : PASX L} {l : L} {f : α → SMonad DetExt Unit}
    (hf : ∀ (a : α) (s t : State DetExt), ReadsEquivX aag s t → AffectsEquivX aag l s t → ERun aag l (f a) s t) :
    ∀ (xs : List α) (s t : State DetExt), ReadsEquivX aag s t → AffectsEquivX aag l s t →
      ERun aag l (NonDet.mapMx f xs) s t
  | [], s, t, hI, hA => pureRR hI hA ()
  | a :: xs, s, t, hI, hA =>
    rr_bind (hf a s t hI hA) fun _ s1 t1 _ _ hI1 hA1 => mapMx_rr hf xs s1 t1 hI1 hA1

theorem flushAll_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (v : ObjRef) (a : Asid) : ERun aag l (flushAll v a : SMonad DetExt Unit) s t :=
  fun x hx y hy => xcb_rr_machineOpLift (X86HwP.laws.asid _ _) s t hI hA trivial trivial x hx y hy

theorem flushTable_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (pml4 : ObjRef) (vptr : VSpaceRef) {pt : ObjRef} (hpt : aag.canRead pt) (a : Asid) :
    ERun aag l (flushTable pml4 vptr pt a : SMonad DetExt Unit) s t := by
  unfold flushTable
  refine rr_bind (fun x hx y hy => ?_) (fun _ s1 t1 _ _ hI1 hA1 => ?_)
  · obtain ⟨-, rfl⟩ := hx
    obtain ⟨-, rfl⟩ := hy
    exact ⟨rfl, hI, hA⟩
  · have hk : s1.kheap pt = t1.kheap pt := xcl_kheap hI1 hA1 (Or.inl hpt)
    refine rr_bind (nd_rr (NdSim.getPt pt hk) hI1 hA1) (fun tbl s2 t2 _ _ hI2 hA2 => ?_)
    refine mapMx_rr (fun idx s3 t3 hI3 hA3 => ?_) _ s2 t2 hI2 hA2
    refine rr_bind (pureRR hI3 hA3 _) (fun pte s4 t4 _ _ hI4 hA4 => ?_)
    cases pte <;> first
      | exact pureRR hI4 hA4 _
      | exact fun x hx y hy => xcb_rr_machineOpLift (X86HwP.laws.asidSingle _ _) s4 t4 hI4 hA4 trivial trivial x hx y hy

theorem unmapPdpt_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {asid : Asid} (ha : aag.asidAbs asid = aag.subject)
    (vaddr pdpt : ObjRef) : ERun aag l (unmapPdpt asid vaddr pdpt : SMonad DetExt Unit) s t := by
  unfold unmapPdpt
  refine catch_unit_rr ?_
  refine err_bind (findVspaceForAsid_rr aag l hI hA ha) (fun v s1 t1 h1 g1 hI1 hA1 => ?_)
  obtain rfl : s1 = s := fva_state h1
  obtain rfl : t1 = t := fva_state g1
  have hv : WalkAt aag s1 v := (findVspaceForAsid_walk hp hra ha h1).2 v rfl
  have hk : s1.kheap v = t1.kheap v := xcl_kheap hI hA (Or.inl (canRead_of_owned hv.own))
  refine err_bind_nd (NdSimE.returnOk _ s1 t1) hI hA (fun pmSlot hs _ => ?_)
  obtain rfl : pmSlot = lookupPml4Slot v vaddr := Except.ok.inj (Prod.mk.inj (returnOkE_mem hs)).1
  unfold lookupPml4Slot
  refine err_bind_nd (NdSimE.liftE (NdSim.getPml4e_at hv.al (idx_lt vaddr _) hk)) hI hA (fun e _ _ => ?_)
  cases e <;> dsimp only <;> (try split) <;> first
    | exact thr_rr hI hA _ _
    | exact ret_rr hI hA _ (liftE_rr (rr_bind (flushAll_rr hI hA _ _) fun _ _ _ _ _ hI2 hA2 => storePml4e_rr hI2 hA2 _ _))

theorem unmapPd_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {asid : Asid}
    (ha : aag.asidAbs asid = aag.subject) (vaddr pd : ObjRef) (hu : UserPml4 (ucast 9 (getPml4Index vaddr))) :
    ERun aag l (unmapPd asid vaddr pd : SMonad DetExt Unit) s t := by
  unfold unmapPd
  refine catch_unit_rr ?_
  refine err_bind (findVspaceForAsid_rr aag l hI hA ha) (fun v s1 t1 h1 g1 hI1 hA1 => ?_)
  obtain rfl : s1 = s := fva_state h1
  obtain rfl : t1 = t := fva_state g1
  have hv : WalkAt aag s1 v := (findVspaceForAsid_walk hp hra ha h1).2 v rfl
  refine err_bind_nd (lookupPdptSlot_sim aag l hI hA hv vaddr) hI hA (fun slot hslot _ => ?_)
  obtain ⟨-, hw⟩ := lookupPdptSlot_walk hp hal hv hu
    (show (Except.ok slot, s1) ∈ ((lookupPdptSlot v vaddr : LFMonad DetExt ObjRef) s1).1 from hslot)
  obtain ⟨tt, hse, hwt⟩ := hw slot rfl
  subst hse
  have hk : s1.kheap tt = t1.kheap tt := xcl_kheap hI hA (Or.inl (canRead_of_owned hwt.own))
  refine err_bind_nd (NdSimE.liftE (NdSim.getPdpte_at hwt.al (idx_lt vaddr _) hk)) hI hA (fun e _ _ => ?_)
  cases e <;> dsimp only <;> (try split) <;> first
    | exact thr_rr hI hA _ _
    | exact ret_rr hI hA _ (liftE_rr (rr_bind (flushAll_rr hI hA _ _) fun _ _ _ _ _ hI2 hA2 =>
        rr_bind (storePdpte_rr hI2 hA2 _ _) fun _ _ _ _ _ hI3 hA3 => inval_rr hI3 hA3 _ _))

theorem unmapPageTable_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {asid : Asid}
    (ha : aag.asidAbs asid = aag.subject) (vaddr pt : ObjRef) (hu : UserPml4 (ucast 9 (getPml4Index vaddr)))
    (hpt : aag.canRead pt) : ERun aag l (unmapPageTable asid vaddr pt : SMonad DetExt Unit) s t := by
  unfold unmapPageTable
  refine catch_unit_rr ?_
  refine err_bind (findVspaceForAsid_rr aag l hI hA ha) (fun v s1 t1 h1 g1 hI1 hA1 => ?_)
  obtain rfl : s1 = s := fva_state h1
  obtain rfl : t1 = t := fva_state g1
  have hv : WalkAt aag s1 v := (findVspaceForAsid_walk hp hra ha h1).2 v rfl
  refine err_bind_nd (lookupPdSlot_sim aag l hp hI hA hal hv vaddr hu) hI hA (fun slot hslot _ => ?_)
  obtain ⟨-, hw⟩ := lookupPdSlot_walk hp hal hv hu
    (show (Except.ok slot, s1) ∈ ((lookupPdSlot v vaddr : LFMonad DetExt ObjRef) s1).1 from hslot)
  obtain ⟨tt, hse, hwt⟩ := hw slot rfl
  subst hse
  have hk : s1.kheap tt = t1.kheap tt := xcl_kheap hI hA (Or.inl (canRead_of_owned hwt.own))
  refine err_bind_nd (NdSimE.liftE (NdSim.getPde_at hwt.al (idx_lt vaddr _) hk)) hI hA (fun e _ _ => ?_)
  cases e <;> dsimp only <;> (try split) <;> first
    | exact thr_rr hI hA _ _
    | exact ret_rr hI hA _ (liftE_rr (rr_bind (flushTable_rr hI hA _ _ hpt _) fun _ _ _ _ _ hI2 hA2 =>
        rr_bind (storePde_rr hI2 hA2 _ _) fun _ _ _ _ _ hI3 hA3 => inval_rr hI3 hA3 _ _))

/-- The mapping, when there is one, is of an ASID of the subject at a user address. -/
def MapOkA (aag : PASX L) (mapped : Option (Asid × VSpaceRef)) : Prop :=
  ∀ a v, mapped = some (a, v) → aag.asidAbs a = aag.subject ∧ UserPml4 (ucast 9 (getPml4Index v))

theorem ptUnmap_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (p : ObjRef)
    (mapped : Option (Asid × VSpaceRef)) {ct : CslotPtr} (hs : aag.canRead ct.1) (hm : MapOkA aag mapped)
    (hpt : aag.canRead p) :
    ERun aag l (performPageTableInvocation (.pageTableUnmap (.archObjectCap (.pageTableCap p mapped)) ct) :
      SMonad DetExt Unit) s t := by
  unfold performPageTableInvocation
  cases mapped with
  | none =>
    first
      | exact capTail_rr hI hA hs (fun cap => .archObjectCap (updateMapData cap none none))
      | (dsimp only; exact capTail_rr hI hA hs (fun cap => .archObjectCap (updateMapData cap none none)))
  | some q =>
    obtain ⟨a, v⟩ := q
    obtain ⟨h1, h2⟩ := hm a v rfl
    refine rr_bind (unmapPageTable_rr hp hra hal hI hA h1 _ _ h2 hpt) (fun _ s1 t1 _ _ hI1 hA1 => ?_)
    refine rr_bind (pureRR hI1 hA1 _) (fun _ s2 t2 _ _ hI2 hA2 => ?_)
    refine rr_bind (pureRR hI2 hA2 _) (fun _ s3 t3 _ _ hI3 hA3 => ?_)
    exact rr_bind (mapMx_rr (fun _ _ _ hI hA => storePte_rr hI hA _ _) _ _ _ hI3 hA3) fun _ _ _ _ _ hI4 hA4 =>
      capTail_rr hI4 hA4 hs (fun cap => .archObjectCap (updateMapData cap none none))

theorem pdUnmap_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (p : ObjRef)
    (mapped : Option (Asid × VSpaceRef)) {ct : CslotPtr} (hs : aag.canRead ct.1) (hm : MapOkA aag mapped) :
    ERun aag l (performPageDirectoryInvocation (.pageDirectoryUnmap (.archObjectCap (.pageDirectoryCap p mapped)) ct) :
      SMonad DetExt Unit) s t := by
  unfold performPageDirectoryInvocation
  cases mapped with
  | none =>
    first
      | exact capTail_rr hI hA hs (fun cap => .archObjectCap (updateMapData cap none none))
      | (dsimp only; exact capTail_rr hI hA hs (fun cap => .archObjectCap (updateMapData cap none none)))
  | some q =>
    obtain ⟨a, v⟩ := q
    obtain ⟨h1, h2⟩ := hm a v rfl
    refine rr_bind (unmapPd_rr hp hra hal hI hA h1 _ _ h2) (fun _ s1 t1 _ _ hI1 hA1 => ?_)
    refine rr_bind (pureRR hI1 hA1 _) (fun _ s2 t2 _ _ hI2 hA2 => ?_)
    refine rr_bind (pureRR hI2 hA2 _) (fun _ s3 t3 _ _ hI3 hA3 => ?_)
    exact rr_bind (mapMx_rr (fun _ _ _ hI hA => storePde_rr hI hA _ _) _ _ _ hI3 hA3) fun _ _ _ _ _ hI4 hA4 =>
      capTail_rr hI4 hA4 hs (fun cap => .archObjectCap (updateMapData cap none none))

theorem pdptUnmap_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (p : ObjRef)
    (mapped : Option (Asid × VSpaceRef)) {ct : CslotPtr} (hs : aag.canRead ct.1) (hm : MapOkA aag mapped) :
    ERun aag l (performPdptInvocation (.pdptUnmap (.archObjectCap (.pdPointerTableCap p mapped)) ct) :
      SMonad DetExt Unit) s t := by
  unfold performPdptInvocation
  cases mapped with
  | none =>
    first
      | exact capTail_rr hI hA hs (fun cap => .archObjectCap (updateMapData cap none none))
      | (dsimp only; exact capTail_rr hI hA hs (fun cap => .archObjectCap (updateMapData cap none none)))
  | some q =>
    obtain ⟨a, v⟩ := q
    obtain ⟨h1, -⟩ := hm a v rfl
    refine rr_bind (unmapPdpt_rr hp hra hI hA h1 _ _) (fun _ s1 t1 _ _ hI1 hA1 => ?_)
    refine rr_bind (pureRR hI1 hA1 _) (fun _ s2 t2 _ _ hI2 hA2 => ?_)
    refine rr_bind (pureRR hI2 hA2 _) (fun _ s3 t3 _ _ hI3 hA3 => ?_)
    exact rr_bind (mapMx_rr (fun _ _ _ hI hA => storePdpte_rr hI hA _ _) _ _ _ hI3 hA3) fun _ _ _ _ _ hI4 hA4 =>
      capTail_rr hI4 hA4 hs (fun cap => .archObjectCap (updateMapData cap none none))

end

end Fl4Proofs.P4
