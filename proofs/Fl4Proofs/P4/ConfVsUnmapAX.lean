/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, the page unmap** (l4v `unmap_page_reads_respects`,
`perform_page_invocation_reads_respects`, unmap arm).

`unmapPage`: `findVspaceForAsid` of an ASID of the subject (`findVspaceForAsid_rr`), the walk to the entry slot (`lookup*Slot_sim`, all
tables the subject's, hence equal), a read of the entry and the `checkMappingPptr` test (the same entry in both runs), then one table
write (`store*_rr`) and a single-ASID TLB flush (hardware op, [P] `X86HwP`). The `catch` handler is `return ()`. `pageUnmap` then reads
and rewrites the cap slot (`getCapRR`, `setCapRR`). Hypotheses: `PasRefined`, `RootAlignedA`, `VsAligned`, and for a mapped cap the ASID
is the subject's with a user PML4 index. No new [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfVsMapX
import Fl4Proofs.P4.ConfVsLkX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `catch` with the handler `return ()`. -/
theorem catch_unit_rr {ε : Type} {aag : PASX L} {l : L} {m : NonDetE (State DetExt) ε Unit} {s t : State DetExt}
    (hm : ERun aag l m s t) : ERun aag l (NonDetE.catch m (fun _ => pure ()) : SMonad DetExt Unit) s t := by
  intro x hx y hy
  unfold NonDetE.catch at hx hy
  obtain ⟨c, hc, hx2⟩ := bind_mem hx
  obtain ⟨d, hd, hy2⟩ := bind_mem hy
  obtain ⟨-, hI, hA⟩ := hm c hc d hd
  have ex : x.2 = c.2 := by
    rcases c with ⟨r, s1⟩
    cases r <;> exact congrArg Prod.snd (pure_mem hx2)
  have ey : y.2 = d.2 := by
    rcases d with ⟨r, s1⟩
    cases r <;> exact congrArg Prod.snd (pure_mem hy2)
  exact ⟨Subsingleton.elim _ _, by rw [ex, ey]; exact hI, by rw [ex, ey]; exact hA⟩

/-- Read an entry, test it, one write, then a tail: the same in both runs when the read agrees. -/
theorem chk_store_rr {E : Type} {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {getE : SMonad DetExt E} (hg : NdSim getE s t) (c : E → Bool)
    {st : SMonad DetExt Unit} (hst : ERun aag l st s t) {tl : NonDetE (State DetExt) LookupFailure Unit}
    (htl : ∀ s' t', ReadsEquivX aag s' t' → AffectsEquivX aag l s' t' → ERun aag l tl s' t') :
    ERun aag l (NonDetE.liftE getE >>= fun e => (NonDetE.unlessE (c e = true) (NonDetE.throwError LookupFailure.invalidRoot) >>=
      fun _ => (NonDetE.liftE st >>= fun _ => tl)) : NonDetE (State DetExt) LookupFailure Unit) s t := by
  refine err_bind_nd (NdSimE.liftE hg) hI hA (fun e _ _ => ?_)
  refine err_bind_nd (m := NonDetE.unlessE (c e = true) (NonDetE.throwError LookupFailure.invalidRoot)) ?_ hI hA
    (fun _ _ _ => err_bind (liftE_rr hst) (fun _ s2 t2 _ _ hI2 hA2 => htl s2 t2 hI2 hA2))
  unfold NonDetE.unlessE
  split
  · exact NdSimE.returnOk _ s t
  · exact NdSimE.throwError _ s t

theorem flushOne_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (vptr : ObjRef) (asid : Asid) :
    ERun aag l (NonDetE.liftE (doMachineOp (invalidateTranslationSingleASID vptr (ucast 64 asid))) :
      NonDetE (State DetExt) LookupFailure Unit) s t :=
  liftE_rr fun x hx y hy => xcb_rr_machineOpLift (X86HwP.laws.asidSingle _ _) s t hI hA trivial trivial x hx y hy

theorem unmapPage_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (pgsz : VMPageSize) {asid : Asid}
    (ha : aag.asidAbs asid = aag.subject) (vptr pptr : ObjRef) (hu : UserPml4 (ucast 9 (getPml4Index vptr))) :
    ERun aag l (unmapPage pgsz asid vptr pptr : SMonad DetExt Unit) s t := by
  unfold unmapPage
  refine catch_unit_rr ?_
  refine err_bind (findVspaceForAsid_rr aag l hI hA ha) (fun v s1 t1 h1 g1 hI1 hA1 => ?_)
  obtain rfl : s1 = s := fva_state h1
  obtain rfl : t1 = t := fva_state g1
  have hv : WalkAt aag s1 v := (findVspaceForAsid_walk hp hra ha h1).2 v rfl
  cases pgsz <;> dsimp only
  · refine err_bind_nd (lookupPtSlot_sim aag l hp hI hA hal hv vptr hu) hI hA (fun slot hslot _ => ?_)
    obtain ⟨-, hw⟩ := lookupPtSlot_walk hp hal hv hu
      (show (Except.ok slot, s1) ∈ ((lookupPtSlot v vptr : LFMonad DetExt ObjRef) s1).1 from hslot)
    obtain ⟨tt, hse, hwt⟩ := hw slot rfl
    subst hse
    have hk : s1.kheap tt = t1.kheap tt := xcl_kheap hI hA (Or.inl (canRead_of_owned hwt.own))
    exact chk_store_rr hI hA (NdSim.getPte_at hwt.al (idx_lt vptr _) hk) (fun e => checkMappingPptr pptr (.vmPTE e))
      (storePte_rr hI hA _ _) (fun _ _ hI2 hA2 => flushOne_rr hI2 hA2 _ _)
  · refine err_bind_nd (lookupPdSlot_sim aag l hp hI hA hal hv vptr hu) hI hA (fun slot hslot _ => ?_)
    obtain ⟨-, hw⟩ := lookupPdSlot_walk hp hal hv hu
      (show (Except.ok slot, s1) ∈ ((lookupPdSlot v vptr : LFMonad DetExt ObjRef) s1).1 from hslot)
    obtain ⟨tt, hse, hwt⟩ := hw slot rfl
    subst hse
    have hk : s1.kheap tt = t1.kheap tt := xcl_kheap hI hA (Or.inl (canRead_of_owned hwt.own))
    exact chk_store_rr hI hA (NdSim.getPde_at hwt.al (idx_lt vptr _) hk) (fun e => checkMappingPptr pptr (.vmPDE e))
      (storePde_rr hI hA _ _) (fun _ _ hI2 hA2 => flushOne_rr hI2 hA2 _ _)
  · refine err_bind_nd (lookupPdptSlot_sim aag l hI hA hv vptr) hI hA (fun slot hslot _ => ?_)
    obtain ⟨-, hw⟩ := lookupPdptSlot_walk hp hal hv hu
      (show (Except.ok slot, s1) ∈ ((lookupPdptSlot v vptr : LFMonad DetExt ObjRef) s1).1 from hslot)
    obtain ⟨tt, hse, hwt⟩ := hw slot rfl
    subst hse
    have hk : s1.kheap tt = t1.kheap tt := xcl_kheap hI hA (Or.inl (canRead_of_owned hwt.own))
    exact chk_store_rr hI hA (NdSim.getPdpte_at hwt.al (idx_lt vptr _) hk) (fun e => checkMappingPptr pptr (.vmPDPTE e))
      (storePdpte_rr hI hA _ _) (fun _ _ hI2 hA2 => flushOne_rr hI2 hA2 _ _)

/-- A page cap's mapping, when there is one, is of an ASID of the subject at a user address. -/
def MapOk (aag : PASX L) (cap : ArchCap) : Prop :=
  ∀ d b R mt sz a v, cap = ArchCap.pageCap d b R mt sz (some (a, v)) →
    aag.asidAbs a = aag.subject ∧ UserPml4 (ucast 9 (getPml4Index v))

theorem capTail_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {ct : CslotPtr} (hs : aag.canRead ct.1) (f : ArchCap → Cap) :
    ERun aag l (NonDet.liftM Cap.theArchCap (getCap ct) >>= fun cap => setCap (f cap) ct : SMonad DetExt Unit) s t :=
  rr_bind (rr_bind (getCapRR hI hA hs) (fun _ _ _ _ _ hI2 hA2 => pureRR hI2 hA2 _))
    (fun _ _ _ _ _ hI2 hA2 => setCapRR hI2 hA2 _ hs)

theorem pageInvUnmap_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (cap : ArchCap) {ct : CslotPtr}
    (hs : aag.canRead ct.1) (hm : MapOk aag cap) :
    ERun aag l (performPageInvocationUnmap cap ct : SMonad DetExt Unit) s t := by
  cases cap with
  | pageCap d b R mt sz mapped =>
    unfold performPageInvocationUnmap
    cases mapped with
    | none => dsimp only; exact capTail_rr hI hA hs (fun cap => .archObjectCap (updateMapData cap none (some .vmNoMap)))
    | some p =>
      obtain ⟨a, v⟩ := p
      obtain ⟨h1, h2⟩ := hm d b R mt sz a v rfl
      dsimp only
      exact rr_bind (unmapPage_rr hp hra hal hI hA _ h1 _ _ h2) (fun _ _ _ _ _ hI1 hA1 => capTail_rr hI1 hA1 hs (fun cap => .archObjectCap (updateMapData cap none (some .vmNoMap))))
  | _ =>
    intro x hx
    simp [performPageInvocationUnmap, NonDet.fail] at hx

theorem pageUnmap_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (cap : ArchCap) {ct : CslotPtr}
    (hs : aag.canRead ct.1) (hm : MapOk aag cap) :
    ERun aag l (performPageInvocation (.pageUnmap cap ct) : SMonad DetExt (List Data)) s t := by
  cases cap with
  | pageCap d b R mt sz mapped =>
    unfold performPageInvocation
    dsimp only
    cases mapped with
    | none => exact pureRR hI hA _
    | some p =>
      cases mt <;> dsimp only <;>
      first
        | exact rr_bind (pageInvUnmap_rr hp hra hal hI hA _ hs hm) (fun _ _ _ _ _ hI1 hA1 => pureRR hI1 hA1 _)
        | (intro x hx; obtain ⟨c, hc, -⟩ := bind_mem hx; simp [NonDet.fail] at hc)
  | _ =>
    intro x hx
    simp [performPageInvocation, NonDet.fail] at hx

end

end Fl4Proofs.P4
