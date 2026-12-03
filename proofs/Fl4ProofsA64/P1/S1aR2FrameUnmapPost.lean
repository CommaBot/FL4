/-
P1 (aarch64): full R2 through the exact Frame Unmap syscall.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FrameRemove

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {s q : S} {n slot : U64} {f : vspace.FrameCap}

private theorem S1aFrameUnmap.tableCap
    (effect : S1aFrameUnmap st OS Pt Pp Hr n s q slot f)
    (old : capA st s slot = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr)
    {x : U64} (hx : x ∈ OS) {c : capability.Cap} (type : R2TableCap c) :
    capA st q x = c ↔ capA st s x = c := by
  by_cases same : x = slot
  · subst x
    rw [effect.cap, old]
    constructor <;> intro eq <;> rw [← eq] at type <;> exact type.elim
  · rw [effect.other x hx same]

private theorem S1aFrameUnmap.nonFrame
    (effect : S1aFrameUnmap st OS Pt Pp Hr n s q slot f)
    (old : capA st s slot = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr)
    {x : U64} (hx : x ∈ OS) {c : capability.Cap}
    (kind : ∀ m e a v, c ≠ .Frame f.ptr f.size f.rights f.is_device m e a v) :
    capA st q x = c ↔ capA st s x = c := by
  by_cases same : x = slot
  · subst x
    rw [effect.cap, old]
    exact ⟨fun eq => (kind _ _ _ _ eq.symm).elim, fun eq => (kind _ _ _ _ eq.symm).elim⟩
  · rw [effect.other x hx same]

private theorem S1aFrameUnmap.poolWord
    (effect : S1aFrameUnmap st OS Pt Pp Hr n s q slot f)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (p : U64) (live : p ∈ PoolSet st Pp s) (o : U64) (bound : o.val < 4096) (al : o.val % 8 = 0) :
    L.mem q (wa p o) = L.mem s (wa p o) ∨ L.mem q (wa p o) = 0#u64 :=
  effect.memory _ (Or.inl ⟨p, h.place.pools live, o, bound, al, rfl⟩)

private theorem S1aFrameUnmap.pathBack
    (effect : S1aFrameUnmap st OS Pt Pp Hr n s q slot f)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {tag a p : U64} {sh base : Nat} (path : S1aPath st Pp n q tag a sh base p) :
    S1aPath st Pp n s tag a sh base p := by
  refine path.back (fun _ _ e => e.back effect.table.toDel (effect.poolWord h)) ?_
    (fun _ _ _ _ _ before _ width al => effect.memory _ (Or.inl (h.pathWord before width al)))
  intro a raw entry kind
  obtain ⟨x, hx, cap⟩ := h.core.root.backed a raw entry
  rw [kind] at cap
  rcases cap with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
  · cases bad
  · cases bad
  exact effect.headers _ (by rw [h.highRoots]; exact ⟨x, hx, true, a, cap⟩)

private theorem S1aFrameUnmap.backing
    (effect : S1aFrameUnmap st OS Pt Pp Hr n s q slot f)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (old : capA st s slot = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) :
    S1aPathBacking st H OS Pp Tb Te Lv Re bits n q := by
  refine ⟨fun k a sh b p path => h.paths.tables k a sh b p (effect.pathBack h path), ?_, ?_⟩
  · intro k a sh b p path child
    obtain ⟨x, hx, saved, cap, ref⟩ := h.paths.children k a sh b p (effect.pathBack h path) child
    exact ⟨x, hx, saved, (effect.tableCap old hx (c := .PageTable p true a saved) trivial).2 cap, ref⟩
  · intro k a sh b p path o bound al window valid
    have prior := effect.pathBack h path
    have nz : L.mem q (wa p o) ≠ 0#u64 := by
      intro z
      rw [z] at valid
      rcases valid with ⟨_, bad⟩ | ⟨_, bad⟩ <;> cases bad
    have word := (effect.memory _ (Or.inl (h.pathWord prior bound al))).resolve_right nz
    rw [word] at valid ⊢
    obtain ⟨x, hx, sz, rights, dev, va, size, cap, ref, object⟩ := h.paths.leaves k a sh b p prior o bound al window valid
    have survives : x ≠ slot := by
      rintro rfl
      rw [old] at cap
      injection cap with target sameSize _ _ mapped stage asid saved
      let shift : U64 := ⟨BitVec.ofNat 64 sh⟩
      have shiftVal : shift.val = sh := by
        have levels := prior.geometry.1
        change sh % 2 ^ 64 = sh
        exact Nat.mod_eq_of_lt (by rcases levels with h | h | h | h <;> omega)
      have selected : S1aSlotAt st Pp n s k f.asid (s1aCapAddress k n f.vaddr) shift.val (wa p o) := by
        rw [shiftVal, asid, saved]
        refine ⟨p, b, o, prior, bound, al, rfl, Nat.mod_eq_zero_of_dvd prior.baseAligned, ?_, ?_, window⟩
        · rw [ref]
        · rw [ref]
          exact Nat.lt_add_of_pos_right (by positivity)
      apply nz (effect.clear k shift _ mapped stage (sameSize.symm ▸ size) selected
        (shiftVal.symm ▸ valid) (shiftVal.symm ▸ target.symm))
    exact ⟨x, hx, sz, rights, dev, va, size, (effect.other x hx survives).trans cap, ref, object⟩

set_option maxHeartbeats 3800000 in
/-- Frame Unmap preserves full R2 on the same heap, slots, footprint and table witnesses. -/
theorem S1aR2.ofFrameUnmap
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (heap : HeapOK H) (kinds : KindA st OS s)
    (old : capA st s slot = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr)
    (effect : S1aFrameUnmap st OS Pt Pp Hr n s q slot f) :
    S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q := by
  have same x (hx : x ∈ OS) c (hc : R2TableCap c) := effect.tableCap old hx hc
  have image : R2CapImage st OS s q := by
    intro c hc
    constructor <;> rintro ⟨x, hx, cap⟩
    · exact ⟨x, hx, (same x hx c hc).1 cap⟩
    · exact ⟨x, hx, (same x hx c hc).2 cap⟩
  have ty1 := h.core.stage1.activeZero place.pools h.place.tables effect.table.toDel effect.memory
  have ty2 := h.core.stage2.activeZero place.pools h.place.granules h.place.stage2
    effect.table.toDel effect.memory effect.headers
  have root := h.core.root.keepImage effect.table.toDel image (effect.poolWord h)
  have reach1 p (r : VsReach st (PoolSet st Pp q) ∅ Lv q p) :=
    r.activeZero h.core.stage1 place.pools h.place.tables effect.table.toDel effect.memory
  have reach2 p (r : S2Reach st (PoolSet st Pp q) Re bits q p) :=
    r.activeZero h.core.stage2 place.pools h.place.granules h.place.stage2 effect.table.toDel effect.memory
  have unmapped := h.eptRoots.unmZ h.core heap h.pageTables
  have lookup := h.core.lookup.keepImageOfReach image reach1 reach2 (fun x hx _ _ c _ bound al => by
    obtain ⟨word, _, zero⟩ := unmapped.words (kb := L.ksb s) hx c.toSlot bound al
    exact (effect.memory _ word).elim id (·.trans zero.symm))
  have highSet : Hr = HvRt st OS q := by
    rw [h.highRoots]
    ext p
    constructor <;> rintro ⟨x, hx, m, a, cap⟩
    · exact ⟨x, hx, m, a, (same x hx (.HighVSpace p m a) trivial).2 cap⟩
    · exact ⟨x, hx, m, a, (same x hx (.HighVSpace p m a) trivial).1 cap⟩
  have memory b (hb : PtW Pt b) := effect.memory b (Or.inl hb)
  have tableSame x (hx : x ∈ OS) k (key : s1aTableKey (capA st q x) = some k) :
      capA st q x = capA st s x := by
    apply effect.other x hx
    rintro rfl
    rw [effect.cap] at key
    cases key
  have refs : S1aTableCaps st OS q := by
    constructor
    · intro x hx y hy k xKey yKey
      have xEq := tableSame x hx k xKey
      have yEq := tableSame y hy k yKey
      rw [xEq, yEq]
      exact h.capRefs.references x hx y hy k (xEq ▸ xKey) (yEq ▸ yKey)
    · intro x hx y hy k xKey yKey none
      have xEq := tableSame x hx k xKey
      have yEq := tableSame y hy k yKey
      exact h.capRefs.unique x hx y hy k (xEq ▸ xKey) (yEq ▸ yKey) (xEq ▸ none)
    · intro x hx p a eq o ho al
      have before := (same x hx (.Pml4 p false a) trivial).1 eq
      exact (memory _ ⟨p, (h.nativeRoots x hx p false a before).2, o, ho, al, rfl⟩).elim
        (·.trans (h.capRefs.nativeEmpty x hx p a before o ho al)) id
    · intro x hx p a eq o ho al
      have before := (same x hx (.HighVSpace p false a) trivial).1 eq
      have live : p ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, false, a, before⟩
      exact (memory _ ⟨_, h.highFootprint ⟨p, live, Or.inr ⟨rfl, rfl⟩⟩, o, ho, al, rfl⟩).elim
        (·.trans (h.capRefs.highEmpty x hx p a before o ho al)) id
  have closed t (ht : t ∈ Kt) (depth : Lv t < 3) (o : U64) (bound : o.val < 4096) (al : o.val % 8 = 0)
      (valid : L.mem q (wa t o) &&& 3#u64 = 3#u64) :
      wa (L.mem q (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt := by
    rcases memory _ ⟨t, h.place.tables (h.kernelTables.1 ht), o, bound, al, rfl⟩ with eq | empty
    · rw [eq] at valid ⊢
      exact h.kernelClosed t ht depth o bound al valid
    · rw [empty] at valid
      cases valid
  have kindPost : KindA st OS q := by
    apply kinds.keep
    intro x hx
    by_cases eq : x = slot
    · rw [eq, old, effect.cap]
      simp only [RngKeyA, isFrA, Bool.true_eq_false, and_false, iff_self, false_implies, and_self]
    · rw [effect.other x hx eq]
      exact ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
  have routes : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    ⟨lookup, root, h.core.heap, effect.backing h old, refs, h.rootSlotsOfZero (fun x hx => image.back hx) memory,
      highSet, (fun p hp => by rw [effect.headers p hp]; exact h.highLink p hp),
      (fun x hx p m a c => h.highObjects x hx p m a ((same x hx (.HighVSpace p m a) trivial).1 c)),
      (fun x hx p l m a v c => h.eptRoots x hx p l m a v ((same x hx (.Ept p l m a v) trivial).1 c)),
      (fun x hx p m a v c => h.pageObjects x hx p m a v ((same x hx (.PageTable p m a v) trivial).1 c)), closed⟩
  exact {
    core := ⟨lookup, routes.recoverWalk heap kindPost, root, ty1, ty2, h.core.heap⟩
    place := by rw [effect.table.1, effect.table.poolSet_eq]; exact h.place
    poolCaps := h.poolCaps.zero effect.table (effect.poolWord h)
      (fun x hx _ _ => effect.nonFrame old hx (fun _ _ _ _ eq => by cases eq))
    capRefs := refs
    paths := routes.paths
    pageTables := fun x hx p m a v c => h.pageTables x hx p m a v ((same x hx (.PageTable p m a v) trivial).1 c)
    footprint := h.footprint
    pageObjects := routes.pageObjects
    nativeRoots := fun x hx p m a c => h.nativeRoots x hx p m a ((same x hx (.Pml4 p m a) trivial).1 c)
    eptRoots := routes.eptRoots
    highObjects := routes.highObjects
    highHeaders := fun x hx p m a c => by
      have live : p ∈ Hr := by rw [highSet]; exact ⟨x, hx, m, a, c⟩
      rw [effect.headers p live]
      exact h.highHeaders x hx p m a ((same x hx (.HighVSpace p m a) trivial).1 c)
    highLink := routes.highLink
    highRoots := highSet
    highFootprint := h.highFootprint
    kernelTables := h.kernelTables
    kernelClosed := closed
    rootSlots := routes.rootSlots }

/-- ARMPageUnmap preserves the concrete R2 record at the common syscall boundary. -/
theorem syscall.decode_invocation.frameUnmapExactR2
    {A : Type _} {ar : machine.Arch A} {Cs Vc Ub U Ac Rp Nt : Set U64}
    {K : capability.Cap → Prop} {Ty : S → Prop} {ia ie : Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (B : SysL st H Cs OS ia ie s)
    {ptr rights asid va : U64} {sz : capability.FrameSize} {device mapped stage : Bool}
    (cap : obj.Slot.cap st slot s = ok (.Frame ptr sz rights device mapped stage asid va))
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame ptr sz rights device mapped stage asid va) extra)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageUnmap len slot
      (.Frame ptr sz rights device mapped stage asid va) blk call don fp buf extra ⦃ _ q _ =>
      S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q ⦄ := by
  obtain ⟨_, _, _, kinds, _, _⟩ := B.sys.stz.1.1.mdbS
  have old := okinj ((capA_eq s slot).symm.trans cap)
  let frame : vspace.FrameCap := ⟨ptr, sz, rights, device, mapped, stage, asid, va⟩
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_mono (vspace.decode_frame.unmapExactEffect hA hPl frame h place I d P.src old ptKs a len buf call) ?_
  rintro ⟨_, q, _⟩ ⟨start, before, effect, old', caps, base⟩
  exact before.ofFrameUnmap (by rw [base]; exact place) P.heap (kinds.keep fun x hx => by rw [caps x hx]; exact ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩)
    old' effect

end Fl4ProofsA64.P1.W7.R.ST
