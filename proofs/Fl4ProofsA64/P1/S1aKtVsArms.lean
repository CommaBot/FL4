/-
P1 (aarch64, A64-S1A gen 41): the kernel-table column's words through the VSpace arms (Gate-2 table, D3 C).

Each arm keeps every descriptor of the `Kt` and header words by its write record: a map's one descriptor write is
off every kernel-table word (`S1aR2.pathOffKernel`) and every header word (`S1aMapWrite.highHeader`); FrameUnmap,
PageTableUnmap and the unmapped PageTable reset are `VsZ` / `VsKeep` steps; TestAndClearAccessed changes only the
access flag (`S1aAccessWrite.mask`). `vspace.decode_frame.unmapExactEffectK` is `unmapExactEffect` with the
restart's `VsKeep` exported (same proof).

Named premises: none. New theorems only.
-/
import Fl4ProofsA64.P1.S1aKtDelArms

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {s q : S} {n : U64}
  {A : Type _} {ar : machine.Arch A}

/-- **A map's descriptor write keeps the column's words.** -/
theorem EdgeKeepOn.ofMapWrite (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (kinds : KindA st OS s) {tag asid : U64} {va level : Nat} {addr slot word : U64} {c : capability.Cap}
    (path : S1aSlotAt st Pp n s tag asid va level addr) (write : S1aMapWrite st OS Pt s q slot addr word c) :
    EdgeKeepOn st (KtHdrW st OS Kt s) s q := by
  refine EdgeKeepOn.ofKept fun b hb _ => ?_
  rcases hb with ⟨t, ht, o, ho, al, rfl⟩ | ⟨r, hr, o, ho, al, rfl⟩
  · exact write.memory _ (Or.inl ⟨t, h.place.tables (h.kernelTables.1 ht), o, ho, al, rfl⟩)
      (h.pathOffKernel heap path ht o ho)
  · have live : r ∈ Hr := by rw [h.highRoots]; exact hr
    exact write.highHeader h heap kinds path live o (by omega) al

/-- Same capabilities give the same column words. -/
theorem KtHdrW.ofCaps {s' : S} (caps : ∀ x ∈ OS, capA st s' x = capA st s x) {b : U64}
    (hb : KtHdrW st OS Kt s b) : KtHdrW st OS Kt s' b := by
  rcases hb with k | ⟨r, ⟨y, hy, m, a, c⟩, rest⟩
  · exact Or.inl k
  · exact Or.inr ⟨r, ⟨y, hy, m, a, (caps y hy).trans c⟩, rest⟩

set_option maxHeartbeats 3400000 in
/-- `unmapExactEffect` with the restart's `VsKeep` (same proof). -/
theorem vspace.decode_frame.unmapExactEffectK
    {Cs Vc Ub U Ac : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (f : vspace.FrameCap)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) extra)
    (member : slot ∈ OS)
    (old : capA st s slot = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) (a : A) (len buf : U64) (call : Bool) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap len slot
      (.Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) call buf extra ⦃ r =>
      ∃ start, S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa start ∧
        S1aFrameUnmap st OS Pt Pp Hr hPl.ipa start r.2.1 slot f ∧
        capA st start slot = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr ∧
        (∀ x ∈ OS, capA st start x = capA st s x) ∧ L.ksb start = L.ksb s ∧
        VsKeep st (L.ksb s) Pt s start ⦄ := by
  unfold vspace.decode_frame
  simp only [vspace.as_frame, bind_ok, cur_thread_ok]
  have ne : fl4_abi.label.ARMPageUnmap ≠ fl4_abi.label.ARMPageMap :=
    lbl_ne_of_val (by simp [fl4_abi.label.ARMPageMap, fl4_abi.label.ARMPageUnmap])
  try dsimp only
  rw [if_neg ne]
  simp only [ite_true]
  have restart := WP.spec_and (sched.set_thread_state.restartR2 h.core place I D)
    (sched.set_thread_state.unmMid I D)
  refine WP.spec_bind restart fun start ⟨core, mid, keep⟩ => ?_
  have caps : ∀ x ∈ OS, capA st start x = capA st s x := fun _ hx => mid.k.capA hx
  have before := h.keep core mid.tz.1 keep caps
  have vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb start) Pt := by
    rw [mid.tz.1]; exact I.del.vr
  have old' := (caps slot member).trans old
  have unchanged b (hb : PtW Pt b) : ¬ AsW (L.ksb start) b := by rw [mid.tz.1]; exact ptKs b hb
  refine WP.spec_bind (s1aFrameRemove (f := f) hA hPl a before (fun b hb => vr.al b (Or.inl hb))) ?_
  rintro ⟨out, arch⟩ ⟨zero, clear⟩
  simp only [uncurry_apply_pair, vspace.unmapped_frame, bind_ok]
  refine WP.spec_bind (obj.Slot.set_cap.frameUnmapTail before vr I.del.os member old' unchanged zero clear)
    fun q effect => ?_
  exact (WP.spec_ok _).2 ⟨start, before, effect, old', caps, mid.tz.1, keep⟩

/-- **FrameUnmap keeps the column's words.** -/
theorem syscall.decode_invocation.frameUnmap_kt
    {Cs Vc Ub U Ac Rp Nt : Set U64}
    {K : capability.Cap → Prop} {Ty : S → Prop} {ia ie : Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    {ptr rights asid va : U64} {sz : capability.FrameSize} {device mapped stage : Bool}
    (cap : obj.Slot.cap st slot s = ok (.Frame ptr sz rights device mapped stage asid va))
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame ptr sz rights device mapped stage asid va) extra)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageUnmap len slot
      (.Frame ptr sz rights device mapped stage asid va) blk call don fp buf extra ⦃ _ q _ =>
      EdgeKeepOn st (KtHdrW st OS Kt s) s q ⦄ := by
  have old := okinj ((capA_eq s slot).symm.trans cap)
  let frame : vspace.FrameCap := ⟨ptr, sz, rights, device, mapped, stage, asid, va⟩
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_mono (vspace.decode_frame.unmapExactEffectK hA hPl frame h place I d P.src old ptKs a len buf call) ?_
  rintro ⟨_, q, _⟩ ⟨start, before, effect, _, caps, _, keep⟩
  exact (EdgeKeepOn.ofVsKeep h keep).trans
    ((EdgeKeepOn.ofVsZ before effect.memory).mono fun _ hb => KtHdrW.ofCaps caps hb)

/-- **TestAndClearAccessed keeps the column's words.** -/
theorem syscall.decode_invocation.access_kt
    {Cs Vc Ub U Ac Rp Nt : Set U64} {slot : U64}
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
      EdgeKeepOn st (KtHdrW st OS Kt s) s q ⦄ := by
  refine syscall.decode_invocation.accessRoute (Q := EdgeKeepOn st (KtHdrW st OS Kt s) s) f ?_
  refine WP.spec_mono (vspace.decode_test_and_clear_accessed.exactWrite hA h I d P B Y ptKs a f call)
    fun _ effect b hb e => ?_
  have loc := h.ktHdrW hb
  have m3 := effect.mask loc 3#u64 (by decide)
  have ma := effect.mask loc vspace.ADDR_MASK s1aAccessMaskStage1
  refine ⟨by rw [← m3]; exact e, ?_⟩
  unfold kChild
  rw [ma]

/-- **FrameMap keeps the column's words.** -/
theorem syscall.decode_invocation.frameMap_kt {Cs Vc Ub U Ac Rp Nt : Set U64} {ia ie : Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (B : SysL st H Cs OS ia ie s) (dev : DevFrAl st OS s)
    {ptr rights oldAsid oldVa : U64} {sz : capability.FrameSize} {device mapped oldStage : Bool}
    (cap : obj.Slot.cap st slot s = ok (.Frame ptr sz rights device mapped oldStage oldAsid oldVa))
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame ptr sz rights device mapped oldStage oldAsid oldVa) extra)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageMap len slot
      (.Frame ptr sz rights device mapped oldStage oldAsid oldVa) blk call don fp buf extra ⦃ _ q _ =>
      EdgeKeepOn st (KtHdrW st OS Kt s) s q ⦄ := by
  obtain ⟨_, _, _, kinds, _, _⟩ := B.sys.stz.1.1.mdbS
  refine WP.spec_mono (syscall.decode_invocation.frameMapExactEffect hA hPl h vr P B.sys.fr dev cap d
    a len blk call don fp buf) ?_
  rintro ⟨_, q, _⟩ (eq | ⟨tag, edit⟩)
  · change q = s at eq
    subst q
    exact EdgeKeepOn.refl _ _
  · obtain ⟨_, _, _, _, _, _, path, _, _, _, _, write⟩ := edit.edit
    exact EdgeKeepOn.ofMapWrite h P.heap kinds path write

/-- **PageTableMap keeps the column's words.** -/
theorem syscall.decode_invocation.pageTableMap_kt {Cs Vc Ub U Ac Rp Nt : Set U64} {ia ie : Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot ptr oldAsid oldVa : U64} (hPl : ArchPlat ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    {mapped : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr mapped oldAsid oldVa) extra)
    (cap : obj.Slot.cap st slot s = ok (.PageTable ptr mapped oldAsid oldVa))
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTableMap len slot
      (.PageTable ptr mapped oldAsid oldVa) blk call don fp buf extra ⦃ _ q _ =>
      EdgeKeepOn st (KtHdrW st OS Kt s) s q ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  cases mapped
  · have old := okinj ((capA_eq s slot).symm.trans cap)
    have al := (h.footprint ptr (h.pageTables slot P.src ptr false oldAsid oldVa old)).1
    obtain ⟨_, _, _, kinds, _, _⟩ := B.sys.stz.1.1.mdbS
    refine WP.spec_mono (vspace.decode_page_table.mapExactEffect hPl h vr P D (canon_pt cap) al a len buf) ?_
    rintro ⟨_, q, _⟩ (eq | ⟨tag, event⟩)
    · change q = s at eq
      subst q
      exact EdgeKeepOn.refl _ _
    · obtain ⟨_, _, _, _, _, _, path, _, _, _, _, _, write⟩ := event.edit
      exact EdgeKeepOn.ofMapWrite h P.heap kinds path write
  · refine WP.spec_mono (vspace.decode_page_table.mapMappedKeeps (st := st) (ar := ar)
      (s := s) (slot := slot) (ptr := ptr) (oldAsid := oldAsid) (oldVa := oldVa) (extra := extra) a len buf) ?_
    rintro ⟨_, q, _⟩ eq
    change q = s at eq
    subst q
    exact EdgeKeepOn.refl _ _

/-- **PageTableUnmap of a mapped table keeps the column's words.** -/
theorem syscall.decode_invocation.unmapMapped_kt
    {Cs Vc Ub U Ac Rp Nt : Set U64}
    {K : capability.Cap → Prop} {Ty : S → Prop} {ia ie : Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot ptr a va : U64}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr true a va) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.PageTable ptr true a va))
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (arch : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s arch fl4_abi.label.ARMPageTableUnmap len slot (.PageTable ptr true a va)
      blk call don fp buf extra ⦃ _ q _ => EdgeKeepOn st (KtHdrW st OS Kt s) s q ⦄ := by
  have hiObj r (hr : r ∈ Hr) : H r = some (.other 13) := by
    rw [h.highRoots] at hr
    obtain ⟨x, hx, m, q, hc⟩ := hr
    exact h.highObjects x hx r m q hc
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_mono
    (vspace.decode_page_table.unmapMappedEffect hA hPl h.core place I D P B cap h.pageTables h.eptRoots
      h.pageObjects h.highObjects hiObj ptKs arch len buf) ?_
  rintro ⟨_, q, _⟩ (eq | cleared)
  · subst q; exact EdgeKeepOn.refl _ _
  · exact EdgeKeepOn.ofVsZ h cleared.memory

/-- **PageTableUnmap of an unmapped table keeps the column's words.** -/
theorem syscall.decode_invocation.unmapUnmapped_kt
    {Cs Vc Ub U Ac Rp Nt : Set U64}
    {K : capability.Cap → Prop} {Ty : S → Prop} {ia ie : Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot ptr a va : U64}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr false a va) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (cap : obj.Slot.cap st slot s = ok (.PageTable ptr false a va))
    (arch : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s arch fl4_abi.label.ARMPageTableUnmap len slot (.PageTable ptr false a va)
      blk call don fp buf extra ⦃ _ q _ => EdgeKeepOn st (KtHdrW st OS Kt s) s q ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  exact vspace.decode_page_table.unmapUnmappedInvariant I D P cap (EdgeKeepOn.refl _ s)
    (fun _ _ mem _ _ => EdgeKeepOn.ofVsKeep h mem) arch len buf

end Fl4ProofsA64.P1.W7.R.ST
