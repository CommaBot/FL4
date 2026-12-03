/-
P1 (aarch64): full R2 through TestAndClearAccessed.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AccessPaths
import Fl4ProofsA64.P1.S1aR2UnmapRoute

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {s q : S} {n : U64}

private theorem S1aAccessWrite.rootSlots (edit : S1aAccessWrite st OS Pt Hr s q)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) : S1aRootSlots st OS Kt n q := by
  constructor
  · intro x hx p m a c o bound al
    have cap := (edit.caps x hx).symm.trans c
    exact edit.zero ⟨p, (h.nativeRoots x hx p m a cap).2, o, bound.2, al, rfl⟩
      (h.rootSlots.native x hx p m a cap o bound al)
  · intro x hx p m a va c o bound al
    have cap := (edit.caps x hx).symm.trans c
    have owned := (h.eptRoots x hx p 0#u64 m a va cap).2
    have loc := ptw_mono owned (ptwb_gran (fun _ _ => Or.inr rfl)
      (show PtWb {p} (fun _ => 13) (wa p o) from ⟨p, Set.mem_singleton p, o, bound.2, al, rfl⟩))
    exact edit.zero loc (h.rootSlots.stage2 x hx p m a va cap o bound al)
  · intro x hx p m a c o bound al tag
    have cap := (edit.caps x hx).symm.trans c
    have live : p ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, m, a, cap⟩
    have loc : PtW Pt (wa p o) := ⟨p, h.place.tables (h.place.high.sub live), o, by omega, al, rfl⟩
    rw [edit.mask loc 3#u64 (by decide)] at tag
    rw [edit.mask loc vspace.ADDR_MASK s1aAccessMaskStage1]
    exact h.rootSlots.highCopies x hx p m a cap o bound al tag
  · intro x hx p m a c o bound al
    have cap := (edit.caps x hx).symm.trans c
    have live : p ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, m, a, cap⟩
    have placed := h.highFootprint ⟨p, live, Or.inr ⟨rfl, rfl⟩⟩
    exact edit.zero ⟨_, placed, o, bound.1, al, rfl⟩ (h.rootSlots.highPrivate x hx p m a cap o bound al)

private theorem S1aAccessWrite.capRefs (edit : S1aAccessWrite st OS Pt Hr s q)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) : S1aTableCaps st OS q := by
  constructor
  · intro x hx y hy k cx cy
    rw [edit.caps x hx] at cx
    rw [edit.caps y hy] at cy
    rw [edit.caps x hx, edit.caps y hy]
    exact h.capRefs.references x hx y hy k cx cy
  · intro x hx y hy k cx cy empty
    rw [edit.caps x hx] at cx empty
    rw [edit.caps y hy] at cy
    exact h.capRefs.unique x hx y hy k cx cy empty
  · intro x hx p a c o bound al
    have cap := (edit.caps x hx).symm.trans c
    exact edit.zero ⟨p, (h.nativeRoots x hx p false a cap).2, o, bound, al, rfl⟩
      (h.capRefs.nativeEmpty x hx p a cap o bound al)
  · intro x hx p a c o bound al
    have cap := (edit.caps x hx).symm.trans c
    have live : p ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, false, a, cap⟩
    have placed := h.highFootprint ⟨p, live, Or.inr ⟨rfl, rfl⟩⟩
    exact edit.zero ⟨_, placed, o, bound, al, rfl⟩ (h.capRefs.highEmpty x hx p a cap o bound al)

set_option maxHeartbeats 3000000 in
/-- An AF-only edit preserves the exact R2 record with all witnesses fixed. -/
theorem S1aR2.ofAccessWrite
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s) (edit : S1aAccessWrite st OS Pt Hr s q) :
    S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q := by
  obtain ⟨lookup, ty1, ty2⟩ := edit.raw h heap
  have root := h.core.root.keepImage edit.table.toDel (R2CapImage.keep edit.caps)
    (fun p hp o width al => Or.inl (edit.pool h p hp o width al))
  have highSet : Hr = HvRt st OS q := by
    rw [h.highRoots]
    ext p
    constructor <;> rintro ⟨x, hx, m, a, cap⟩
    · exact ⟨x, hx, m, a, (edit.caps x hx).trans cap⟩
    · exact ⟨x, hx, m, a, (edit.caps x hx).symm.trans cap⟩
  have closed t (ht : t ∈ Kt) (depth : Lv t < 3) (o : U64) (bound : o.val < 4096) (al : o.val % 8 = 0)
      (tag : L.mem q (wa t o) &&& 3#u64 = 3#u64) :
      wa (L.mem q (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt := by
    have loc : PtW Pt (wa t o) := ⟨t, h.place.tables (h.kernelTables.1 ht), o, bound, al, rfl⟩
    rw [edit.mask loc 3#u64 (by decide)] at tag
    rw [edit.mask loc vspace.ADDR_MASK s1aAccessMaskStage1]
    exact h.kernelClosed t ht depth o bound al tag
  have routes : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    ⟨lookup, root, h.core.heap, edit.backing h, edit.capRefs h, edit.rootSlots h, highSet,
      (fun p hp => by rw [edit.headers p hp]; exact h.highLink p hp),
      (fun x hx p m a c => h.highObjects x hx p m a ((edit.caps x hx).symm.trans c)),
      (fun x hx p l m a v c => h.eptRoots x hx p l m a v ((edit.caps x hx).symm.trans c)),
      (fun x hx p m a v c => h.pageObjects x hx p m a v ((edit.caps x hx).symm.trans c)), closed⟩
  have postKinds := kinds.keep fun x hx => by rw [edit.caps x hx]; exact ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
  exact {
    core := ⟨lookup, routes.recoverWalk heap postKinds, root, ty1, ty2, h.core.heap⟩
    place := by rw [edit.table.1, edit.table.poolSet_eq]; exact h.place
    poolCaps := h.poolCaps.keep edit.table (edit.pool h) (fun x hx _ _ => by rw [edit.caps x hx])
    capRefs := routes.capRefs
    paths := routes.paths
    pageTables := fun x hx p m a v c => h.pageTables x hx p m a v ((edit.caps x hx).symm.trans c)
    footprint := h.footprint
    pageObjects := routes.pageObjects
    nativeRoots := fun x hx p m a c => h.nativeRoots x hx p m a ((edit.caps x hx).symm.trans c)
    eptRoots := routes.eptRoots
    highObjects := routes.highObjects
    highHeaders := fun x hx p m a c => by
      have live : p ∈ Hr := by rw [highSet]; exact ⟨x, hx, m, a, c⟩
      rw [edit.headers p live]
      exact h.highHeaders x hx p m a ((edit.caps x hx).symm.trans c)
    highLink := routes.highLink
    highRoots := highSet
    highFootprint := h.highFootprint
    kernelTables := h.kernelTables
    kernelClosed := closed
    rootSlots := routes.rootSlots }

/-- The syscall dispatch of TestAndClearAccessed is its decoder. -/
theorem syscall.decode_invocation.accessRoute {A : Type _} {ar : machine.Arch A} {Q : S → Prop}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (f : vspace.FrameCap) {a : A} {len : U64}
    {blk call don fp : Bool} {buf : U64}
    (top : vspace.decode_test_and_clear_accessed st ar s a f call ⦃ r => Q r.2.1 ⦄) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTestAndClearAccessed len slot
      (.Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) blk call don fp buf extra
      ⦃ _ q _ => Q q ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode_frame
  simp only [vspace.as_frame, bind_ok, cur_thread_ok]
  have neMap : fl4_abi.label.ARMPageTestAndClearAccessed ≠ fl4_abi.label.ARMPageMap :=
    lbl_ne_of_val (by simp [fl4_abi.label.ARMPageTestAndClearAccessed, fl4_abi.label.ARMPageMap])
  have neUnmap : fl4_abi.label.ARMPageTestAndClearAccessed ≠ fl4_abi.label.ARMPageUnmap :=
    lbl_ne_of_val (by simp [fl4_abi.label.ARMPageTestAndClearAccessed, fl4_abi.label.ARMPageUnmap])
  have neAddr : fl4_abi.label.ARMPageTestAndClearAccessed ≠ fl4_abi.label.ARMPageGetAddress :=
    lbl_ne_of_val (by simp [fl4_abi.label.ARMPageTestAndClearAccessed, fl4_abi.label.ARMPageGetAddress])
  try dsimp only
  simp only [if_neg neMap, if_neg neUnmap, if_neg neAddr, ite_true, Bool.false_eq_true, ite_false, bind_ok,
    vspace.is_cache_label.tca]
  exact WP.spec_mono top fun _ h => h

/-- The accessed-bit syscall preserves R2 in its successful and rejected paths. -/
theorem syscall.decode_invocation.accessExactR2
    {A : Type _} {ar : machine.Arch A} {Cs Vc Ub U Ac Rp Nt : Set U64} {slot : U64}
    {K : capability.Cap → Prop} {Ty : S → Prop} {ia ie : Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hA : P0.ArchTotal ar) (f : vspace.FrameCap)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) extra)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTestAndClearAccessed len slot
      (.Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) blk call don fp buf extra ⦃ _ q _ =>
      S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q ⦄ := by
  obtain ⟨_, _, _, kinds, _, _⟩ := B.sys.stz.1.1.mdbS
  refine syscall.decode_invocation.accessRoute (Q := S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n) f ?_
  exact WP.spec_mono (vspace.decode_test_and_clear_accessed.exactWrite hA h I d P B Y ptKs a f call)
    fun _ effect => h.ofAccessWrite P.heap kinds effect

end Fl4ProofsA64.P1.W7.R.ST
