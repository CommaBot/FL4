/-
P1 (aarch64): R2 after the exact mapped PageTable Unmap effects.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2PtUnmap
import Fl4ProofsA64.P1.S1aR2Transport
import Fl4ProofsA64.P1.S1aR2UnmapRoute

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {s out : S}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {n slot ptr a va : U64}

private theorem pageTable_of_key {c : capability.Cap} (key : s1aTableKey c = some (0, ptr)) :
    ∃ m a va, c = .PageTable ptr m a va := by
  cases c <;> simp_all [s1aTableKey]

set_option maxHeartbeats 3000000 in
/-- Clearing an unreachable child and resetting its last live cap preserves the
full R2 record. The changed paths are reconstructed from the post-state words. -/
theorem S1aR2.ofClearedPageTable
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (heap : HeapOK H) (kinds : KindA st OS s)
    {mapped : Bool} (old : capA st s slot = .PageTable ptr mapped a va)
    (post : S1aPageTableClear st H OS Pt Pp Tb Hr Te Kt Lv Re bits s out slot ptr) :
    S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n out := by
  have reflect (P : capability.Cap → Prop)
      (caseSlot : P (.PageTable ptr false 0#u64 0#u64) ↔ P (.PageTable ptr mapped a va))
      (x : U64) (hx : x ∈ OS) : P (capA st out x) ↔ P (capA st s x) := by
    by_cases eq : x = slot
    · subst x; rwa [old, post.cap]
    · rw [post.other x hx eq]
  have same x (hx : x ∈ OS) (c : capability.Cap)
      (before : c ≠ .PageTable ptr mapped a va) (after : c ≠ .PageTable ptr false 0#u64 0#u64) :
      capA st out x = c ↔ capA st s x = c :=
    reflect (· = c) ⟨fun e => (after e.symm).elim, fun e => (before e.symm).elim⟩ x hx
  have poolWord p (hp : p ∈ PoolSet st Pp s) (o : U64) (ho : o.val < 4096) (al : o.val % 8 = 0) :=
    post.memory _ (Or.inl ⟨p, h.place.pools hp, o, ho, al, rfl⟩)
  have newRoot := fun x hx p asid tag => reflect (fun c => MappedAsidRoot c p asid tag)
    (by simp [MappedAsidRoot]) x hx
  have root : RootAgreement st OS Pp out := by
    constructor
    · intro asid raw e
      obtain ⟨x, hx, c⟩ := h.core.root.backed asid raw (e.back post.table.toDel poolWord)
      exact ⟨x, hx, (newRoot x hx _ _ _).2 c⟩
    · intro x hx y hy p ax ay tx ty cx cy
      exact h.core.root.agree x hx y hy p ax ay tx ty ((newRoot x hx p ax tx).1 cx) ((newRoot y hy p ay ty).1 cy)
  have stage1 := h.core.stage1.activeZero place.pools h.place.tables post.table.toDel post.memory
  have stage2 := h.core.stage2.activeZero place.pools h.place.granules h.place.stage2
    post.table.toDel post.memory post.headers
  have back {tag asid t : U64} {sh b : Nat} (p : S1aPath st Pp n out tag asid sh b t) :
      S1aPath st Pp n s tag asid sh b t := by
    refine p.back (fun _ _ e => e.back post.table.toDel poolWord) ?_ ?_
    · intro asid raw entry kind
      obtain ⟨x, hx, c⟩ := h.core.root.backed asid raw entry
      rw [kind] at c
      rcases c with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, high⟩
      · cases bad
      · cases bad
      · exact post.headers _ (by rw [h.highRoots]; exact ⟨x, hx, true, asid, high⟩)
    · exact fun _ _ _ _ _ oldPath _ width al => post.memory _ (Or.inl (h.pathWord oldPath width al))
  have typed1 {tag asid t : U64} {sh b : Nat} (ne : tag ≠ 1#u64) (p : S1aPath st Pp n out tag asid sh b t) :
      sh + 9 * Lv t = 39 := by
    have shape := h.paths.tables _ _ _ _ _ (back p)
    rw [ite_eq_right ne] at shape
    exact shape.2
  have typed2 {asid t : U64} {sh b : Nat} (p : S1aPath st Pp n out 1#u64 asid sh b t) :
      sh = 12 + 9 * Re t ∧ s1aTableWidth 1#u64 n sh ≤ 2 ^ bits t :=
    (show _ ∧ _ ∧ _ from h.paths.tables _ _ _ _ _ (back p)).2
  have highLv asid raw (e : ActiveAsidRoot st Pp out asid raw) (tag : raw &&& 3#u64 = 2#u64) :
      Lv (raw &&& ~~~3#u64) = 0 := by
    obtain ⟨_, o, _, ho, al, _, p, hp, _, word, nz⟩ := e
    subst raw
    exact ((stage1.pool p hp o ho al nz).2 tag).2
  have paths : S1aPathBacking st H OS Pp Tb Te Lv Re bits n out := by
    refine h.paths.shrink (fun _ _ _ _ _ p => back p)
      (fun _ _ _ _ _ p _ width al => post.memory _ (Or.inl (h.pathWord (back p) width al))) ?_ ?_
    · intro tag asid sh b t p _ x hx saved c
      have different : x ≠ slot := by
        rintro rfl
        rw [old] at c
        cases c
        by_cases stage : tag = 1#u64
        · subst tag
          exact post.absent2 (p.toStage2 (fun _ _ _ q => typed2 q))
        · exact post.absent1 (p.toStage1 stage (fun _ _ _ q => typed1 stage q) highLv)
      exact ⟨x, hx, (post.other x hx different).trans c⟩
    · intro _ _ _ _ _ _ _ _ x hx _ _ _ _ c
      have different : x ≠ slot := by rintro rfl; rw [old] at c; cases c
      exact ⟨x, hx, post.other x hx different⟩
  have refKey : s1aTableKey (capA st out slot) = some (0, ptr) := by rw [post.cap]; rfl
  have noPeer x (hx : x ∈ OS) (ne : x ≠ slot) :
      s1aTableKey (capA st out x) ≠ s1aTableKey (capA st out slot) := by
    intro eq
    rw [refKey, post.other x hx ne] at eq
    obtain ⟨m, a, v, cap⟩ := pageTable_of_key eq
    exact post.finality x hx ne (NmC_iff.mpr (Or.inl ⟨m, a, v, cap⟩))
  have nativeCaps x (hx : x ∈ OS) p m asid :
      capA st out x = .Pml4 p m asid ↔ capA st s x = .Pml4 p m asid :=
    same x hx _ (by intro e; cases e) (by intro e; cases e)
  have highCaps x (hx : x ∈ OS) p m asid :
      capA st out x = .HighVSpace p m asid ↔ capA st s x = .HighVSpace p m asid :=
    same x hx _ (by intro e; cases e) (by intro e; cases e)
  have highSet : Hr = HvRt st OS out := by
    rw [h.highRoots]
    ext p
    constructor <;> rintro ⟨x, hx, m, a, e⟩
    · exact ⟨x, hx, m, a, (highCaps x hx p m a).2 e⟩
    · exact ⟨x, hx, m, a, (highCaps x hx p m a).1 e⟩
  have refs : S1aTableCaps st OS out := by
    constructor
    · intro x hx y hy k kx ky
      by_cases ex : x = slot
      · subst x
        by_cases ey : y = slot
        · subst y; rfl
        · exact (noPeer y hy ey (ky.trans kx.symm)).elim
      · by_cases ey : y = slot
        · subst y; exact (noPeer x hx ex (kx.trans ky.symm)).elim
        · simp only [post.other x hx ex, post.other y hy ey] at kx ky ⊢
          exact h.capRefs.references x hx y hy k kx ky
    · intro x hx y hy k kx ky unassigned
      by_cases ex : x = slot
      · subst x
        by_contra ey
        exact noPeer y hy ey (ky.trans kx.symm)
      · by_cases ey : y = slot
        · subst y; exact (noPeer x hx ex (kx.trans ky.symm)).elim
        · simp only [post.other x hx ex, post.other y hy ey] at kx ky unassigned
          exact h.capRefs.unique x hx y hy k kx ky unassigned
    · intro x hx p a c o ho al
      have oldCap := (nativeCaps x hx p false a).1 c
      have word : PtW Pt (wa p o) := ⟨p, (h.nativeRoots x hx p false a oldCap).2, o, ho, al, rfl⟩
      exact (post.memory _ (Or.inl word)).elim (·.trans (h.capRefs.nativeEmpty x hx p a oldCap o ho al)) id
    · intro x hx p a c o ho al
      have oldCap := (highCaps x hx p false a).1 c
      have hp : p ∈ Hr := by rw [highSet]; exact ⟨x, hx, false, a, c⟩
      have word : PtW Pt (wa (wa p 4096#u64) o) :=
        ⟨_, h.highFootprint ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩, o, ho, al, rfl⟩
      exact (post.memory _ (Or.inl word)).elim (·.trans (h.capRefs.highEmpty x hx p a oldCap o ho al)) id
  have pageBase x (hx : x ∈ OS) p m a v (cap : capA st out x = .PageTable p m a v) :
      p ∈ Pt ∧ H p = some (.other 12) := by
    by_cases ex : x = slot
    · subst x; rw [post.cap] at cap; cases cap
      exact ⟨h.pageTables slot hx ptr mapped _ _ old, h.pageObjects slot hx ptr mapped _ _ old⟩
    · have prior := (post.other x hx ex).symm.trans cap
      exact ⟨h.pageTables x hx p m a v prior, h.pageObjects x hx p m a v prior⟩
  have highObj : HvObjects st H OS out :=
    fun x hx p m a c => h.highObjects x hx p m a ((highCaps x hx p m a).1 c)
  have ept : EptPlaced st H OS Pt out := by
    intro x hx p level m a v c
    have oldCap := (same x hx (.Ept p level m a v) (by intro e; cases e) (by intro e; cases e)).1 c
    exact h.eptRoots x hx p level m a v oldCap
  have closed t (ht : t ∈ Kt) (level : Lv t < 3) (o : U64) (ho : o.val < 4096) (al : o.val % 8 = 0)
      (tag : L.mem out (wa t o) &&& 3#u64 = 3#u64) :
      wa (L.mem out (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt := by
    have word : PtW Pt (wa t o) := ⟨t, h.place.tables (h.kernelTables.1 ht), o, ho, al, rfl⟩
    rcases post.memory _ (Or.inl word) with eq | empty
    · rw [eq] at tag ⊢
      exact h.kernelClosed t ht level o ho al tag
    · rw [empty] at tag; cases tag
  have unchanged : S1aRootSlots st (OS \ {slot}) Kt n out :=
    h.rootSlotsOfZero (fun x hx _ => ⟨x, hx.1, (post.other x hx.1 hx.2).symm⟩)
      (fun b hb => post.memory b (Or.inl hb))
  have rootSlots : S1aRootSlots st OS Kt n out := by
    constructor
    · intro x hx p m a c
      exact unchanged.native x ⟨hx, by rintro rfl; rw [post.cap] at c; cases c⟩ p m a c
    · intro x hx p m a v c
      exact unchanged.stage2 x ⟨hx, by rintro rfl; rw [post.cap] at c; cases c⟩ p m a v c
    · intro x hx p m a c
      exact unchanged.highCopies x ⟨hx, by rintro rfl; rw [post.cap] at c; cases c⟩ p m a c
    · intro x hx p m a c
      exact unchanged.highPrivate x ⟨hx, by rintro rfl; rw [post.cap] at c; cases c⟩ p m a c
  have link : ∀ p ∈ Hr,
      wa (L.mem out (wa p 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE = wa p 4096#u64 := by
    intro p hp; rw [post.headers p hp]; exact h.highLink p hp
  have domain : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n out :=
    ⟨post.lookup, root, h.core.heap, paths, refs, rootSlots, highSet, link, highObj, ept,
      (fun x hx p m a v e => (pageBase x hx p m a v e).2), closed⟩
  have samePtr x (hx : x ∈ OS) : ptrA (capA st out x) = ptrA (capA st s x) := by
    by_cases ex : x = slot
    · subst x; rw [old, post.cap, ptrA_pt, ptrA_pt]
    · rw [post.other x hx ex]
  have sameKind x (hx : x ∈ OS) : kindA (capA st out x) = kindA (capA st s x) := by
    by_cases ex : x = slot
    · subst x; rw [old, post.cap]; rfl
    · rw [post.other x hx ex]
  have kinds' : KindA st OS out := by
    constructor
    intro x hx y hy rx ry eq
    rw [samePtr x hx, samePtr y hy] at eq
    rw [sameKind x hx, sameKind y hy]
    have key := reflect RngKeyA ⟨fun _ => RngKeyA.pt _ _ _ _, fun _ => RngKeyA.pt _ _ _ _⟩
    exact kinds.kind x hx y hy ((key x hx).1 rx) ((key y hy).1 ry) eq
  exact {
    core := ⟨post.lookup, domain.recoverWalk heap kinds', root, stage1, stage2, h.core.heap⟩
    place := by rw [post.table.1, post.table.poolSet_eq]; exact h.place
    poolCaps := h.poolCaps.zero post.table poolWord
      (fun x hx p a => same x hx (.AsidPool p a) (by intro e; cases e) (by intro e; cases e))
    capRefs := refs
    paths := paths
    pageTables := fun x hx p m a v c => (pageBase x hx p m a v c).1
    footprint := h.footprint
    pageObjects := domain.pageObjects
    nativeRoots := fun x hx p m a c => h.nativeRoots x hx p m a ((nativeCaps x hx p m a).1 c)
    eptRoots := ept
    highObjects := highObj
    highHeaders := fun x hx p m a c => by
      have hp : p ∈ Hr := by rw [highSet]; exact ⟨x, hx, m, a, c⟩
      rw [post.headers p hp]
      exact h.highHeaders x hx p m a ((highCaps x hx p m a).1 c)
    highLink := link
    highRoots := highSet
    highFootprint := h.highFootprint
    kernelTables := h.kernelTables
    kernelClosed := closed
    rootSlots := rootSlots }

/-- The mapped PageTable Unmap dispatcher returns full R2 on the same heap,
slots and footprint, including when finality rejects the request. -/
theorem syscall.decode_invocation.unmapMappedExactR2
    {A : Type _} {ar : machine.Arch A} {Cs Vc Ub U Ac Rp Nt : Set U64}
    {K : capability.Cap → Prop} {Ty : S → Prop} {ia ie : Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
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
      blk call don fp buf extra ⦃ _ q _ => S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q ⦄ := by
  have hiObj r (hr : r ∈ Hr) : H r = some (.other 13) := by
    rw [h.highRoots] at hr
    obtain ⟨x, hx, m, q, hc⟩ := hr
    exact h.highObjects x hx r m q hc
  have old := okinj ((capA_eq s slot).symm.trans cap)
  obtain ⟨_, _, _, kinds, _, _⟩ := B.sys.stz.1.1.mdbS
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_mono
    (vspace.decode_page_table.unmapMappedEffect hA hPl h.core place I D P B cap h.pageTables h.eptRoots
      h.pageObjects h.highObjects hiObj ptKs arch len buf) ?_
  rintro ⟨_, q, _⟩ (eq | cleared)
  · subst q; exact h
  · exact h.ofClearedPageTable place P.heap kinds old cleared

/-- The already-unmapped PageTable case returns full R2 without changing
the object or any ASID or VSpace word. -/
theorem syscall.decode_invocation.unmapUnmappedExactR2
    {A : Type _} {ar : machine.Arch A} {Cs Vc Ub U Ac Rp Nt : Set U64}
    {K : capability.Cap → Prop} {Ty : S → Prop} {ia ie : Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr false a va) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.PageTable ptr false a va))
    (arch : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s arch fl4_abi.label.ARMPageTableUnmap len slot (.PageTable ptr false a va)
      blk call don fp buf extra ⦃ _ q _ => S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q ⦄ := by
  have old := okinj ((capA_eq s slot).symm.trans cap)
  obtain ⟨_, _, _, kinds, _, _⟩ := B.sys.stz.1.1.mdbS
  have key : s1aTableKey (capA st s slot) = some (0, ptr) := by rw [old]; rfl
  have last y (hy : y ∈ OS) (ne : y ≠ slot) : ¬ NmC st y ptr s := by
    intro names
    obtain ⟨m, b, v, c⟩ : ∃ m b v, capA st s y = .PageTable ptr m b v := by
      rcases NmC_iff.mp names with plain | ⟨l, m, b, v, ept⟩
      · exact plain
      · obtain ⟨_, _, _, bad⟩ := kinds.pt_of P.src hy old (by rw [ept]; exact RngKeyA.ept _ _ _ _ _)
          (by rw [ept, ptrA_ept])
        rw [ept] at bad
        cases bad
    exact ne (h.capRefs.unique slot P.src y hy (0, ptr) key (by rw [c]; rfl) (by rw [old]; rfl))
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  refine vspace.decode_page_table.unmapUnmappedInvariant I D P cap h ?_ arch len buf
  intro q base mem written others
  have core := h.core.resetUnmappedPageTable place base mem (h.eptRoots.unmZ h.core P.heap h.pageTables)
    old written others
  have unmapped : UnmCap (capA st q slot) ptr 4096 := Or.inl ⟨rfl, 0#u64, 0#u64, written⟩
  have table : TabKeep st s q := ⟨base, fun i => by rw [base]; exact mem _ (Or.inr (asW_at (L.ksb s) i))⟩
  have hdr : HrW st Hr s q := fun r hr => mem _
    (Or.inl ⟨r, place.tables (place.high.sub hr), 4088#u64, by decide, by decide, rfl⟩)
  have absent1 : ¬ VsReach st (PoolSet st Pp q) ∅ Lv q ptr := fun reach =>
    core.lookup.unmR1 P.src unmapped (core.stage1.sub.reach (by simp) reach)
  have absent2 : ¬ S2Reach st (PoolSet st Pp q) Re bits q ptr := fun reach =>
    core.lookup.unmR2 P.src unmapped (core.stage2.sub.reach reach)
  exact h.ofClearedPageTable place P.heap kinds old
    ⟨core.lookup, table, hdr, last, mem.vsz, written, others, absent1, absent2,
      fun _ ho al => core.lookup.unmZ P.src unmapped ho al⟩

end Fl4ProofsA64.P1.W7.R.ST
