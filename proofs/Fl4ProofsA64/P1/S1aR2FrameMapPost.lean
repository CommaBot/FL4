/-
P1 (aarch64): full R2 through the exact Frame Map syscall.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FrameMapDecode
import Fl4ProofsA64.P1.S1aR2FrameBacking
import Fl4ProofsA64.P1.S1aR2FrameRaw
import Fl4ProofsA64.P1.S1aR2MapCaps
import Fl4ProofsA64.P1.S1aR2Image
import Fl4ProofsA64.P1.S1aR2UnmapRoute

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {s q : S} {n tag slot : U64}

set_option maxHeartbeats 3900000 in
/-- A Frame Map preserves full R2 on the same heap, slots, footprint, and
table witnesses. Only the selected leaf and the invoked frame metadata can change. -/
theorem S1aR2.ofFrameMap {f : vspace.FrameCap}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (ram : FrameOK st H OS s) (member : slot ∈ OS)
    (old : capA st s slot = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr)
    (event : S1aFrameMap st OS Pt Pp n tag s q slot f) :
    S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q := by
  obtain ⟨asid, va, addr, word, sh, _, selected, _, _, _, leaf, write⟩ := event.edit
  obtain ⟨mapped, stage, ref, saved, output⟩ : ∃ mapped stage ref saved,
      capA st q slot = .Frame f.ptr f.size f.rights f.is_device mapped stage ref saved := by
    by_cases empty : word = 0#u64
    · exact ⟨false, false, 0#u64, 0#u64, by simpa only [if_pos empty] using write.cap⟩
    · exact ⟨true, tag == 1#u64, asid, va, by simpa only [if_neg empty] using write.cap⟩
  have same x (hx : x ∈ OS) (c : capability.Cap)
      (notFrame : ∀ m e a v, c ≠ .Frame f.ptr f.size f.rights f.is_device m e a v) :
      capA st q x = c ↔ capA st s x = c := by
    by_cases eq : x = slot
    · rw [eq, old, output]
      exact ⟨fun eq => (notFrame _ _ _ _ eq.symm).elim, fun eq => (notFrame _ _ _ _ eq.symm).elim⟩
    · rw [write.other x hx eq]
  have tableEq x (hx : x ∈ OS) c (hc : R2TableCap c) :
      capA st q x = c ↔ capA st s x = c :=
    same x hx c fun _ _ _ _ eq => by rw [eq] at hc; exact hc
  have rootBack x (hx : x ∈ OS) c (kind : kindA c = 17 ∨ kindA c = 19 ∨ kindA c = 25)
      (cap : capA st q x = c) : capA st s x = c :=
    (same x hx c (by intro _ _ _ _ eq; rw [eq] at kind; simp [kindA] at kind)).1 cap
  have image : R2CapImage st OS s q := by
    intro c hc
    constructor <;> rintro ⟨x, hx, eq⟩
    · exact ⟨x, hx, (tableEq x hx c hc).1 eq⟩
    · exact ⟨x, hx, (tableEq x hx c hc).2 eq⟩
  obtain ⟨keep, pools⟩ := write.keepAsid h heap kinds ptKs selected
  have wordShape : word = 0#u64 ∨ s1aLeafValid word sh.val := leaf.imp And.left And.left
  obtain ⟨ty1, reach1⟩ := write.frameRawStage1 h heap kinds ptKs selected wordShape
  obtain ⟨ty2, reach2⟩ := write.frameRawStage2 h heap kinds ptKs selected wordShape
  have lookup := h.core.lookup.keepImageOfReach image reach1 reach2
    (fun _ hx _ _ cap _ bound al => write.keepUnmappedWordOfWrite h heap selected hx cap bound al)
  have root := h.core.root.keepImage keep.toDel image (fun p hp o bound al => Or.inl (pools p hp o bound al))
  have slotRules := write.rootSlotsOfCaps h heap kinds selected rootBack
  obtain ⟨emptyNative, emptyHigh⟩ := write.emptyRootsOfCaps h heap kinds selected rootBack
  have tableSame x (hx : x ∈ OS) k (key : s1aTableKey (capA st q x) = some k) :
      capA st q x = capA st s x := by
    apply write.other x hx
    rintro rfl
    rw [output] at key
    cases key
  have refs : S1aTableCaps st OS q := by
    refine ⟨?_, ?_, emptyNative, emptyHigh⟩
    · intro x hx y hy k xKey yKey
      have xEq := tableSame x hx k xKey
      have yEq := tableSame y hy k yKey
      rw [xEq, yEq]
      exact h.capRefs.references x hx y hy k (xEq ▸ xKey) (yEq ▸ yKey)
    · intro x hx y hy k xKey yKey none
      have xEq := tableSame x hx k xKey
      have yEq := tableSame y hy k yKey
      exact h.capRefs.unique x hx y hy k (xEq ▸ xKey) (yEq ▸ yKey) (xEq ▸ none)
  have header p (hp : p ∈ Hr) : L.mem q (wa p 4088#u64) = L.mem s (wa p 4088#u64) :=
    write.highHeader h heap kinds selected hp 4088#u64 (by decide) (by decide)
  have highSet : Hr = HvRt st OS q := by
    rw [h.highRoots]
    ext p
    constructor <;> rintro ⟨x, hx, m, a, cap⟩
    · exact ⟨x, hx, m, a, (tableEq x hx (.HighVSpace p m a) trivial).2 cap⟩
    · exact ⟨x, hx, m, a, (tableEq x hx (.HighVSpace p m a) trivial).1 cap⟩
  have closed t (ht : t ∈ Kt) (depth : Lv t < 3) (o : U64) (bound : o.val < 4096) (al : o.val % 8 = 0)
      (valid : L.mem q (wa t o) &&& 3#u64 = 3#u64) :
      wa (L.mem q (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt := by
    have loc : PtW Pt (wa t o) := ⟨t, h.place.tables (h.kernelTables.1 ht), o, bound, al, rfl⟩
    rw [write.memory _ (Or.inl loc) (h.pathOffKernel heap selected ht o bound)] at valid ⊢
    exact h.kernelClosed t ht depth o bound al valid
  have kindPost : KindA st OS q := by
    apply kinds.keep
    intro x hx
    by_cases eq : x = slot
    · rw [eq, old, output]
      simp only [RngKeyA, isFrA, Bool.true_eq_false, and_false, iff_self, false_implies, and_self]
    · rw [write.other x hx eq]
      exact ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
  have routes : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    ⟨lookup, root, h.core.heap, event.backing h heap kinds ptKs ram member old, refs, slotRules, highSet,
      (fun p hp => by rw [header p hp]; exact h.highLink p hp),
      (fun x hx p m a c => h.highObjects x hx p m a ((tableEq x hx (.HighVSpace p m a) trivial).1 c)),
      (fun x hx p l m a v c => h.eptRoots x hx p l m a v ((tableEq x hx (.Ept p l m a v) trivial).1 c)),
      (fun x hx p m a v c => h.pageObjects x hx p m a v ((tableEq x hx (.PageTable p m a v) trivial).1 c)), closed⟩
  exact {
    core := ⟨lookup, routes.recoverWalk heap kindPost, root, ty1, ty2, h.core.heap⟩
    place := by rw [keep.1, keep.poolSet_eq]; exact h.place
    poolCaps := h.poolCaps.keep keep pools (fun x hx p a => same x hx _ (by intro _ _ _ _ eq; cases eq))
    capRefs := refs
    paths := routes.paths
    pageTables := fun x hx p m a v c => h.pageTables x hx p m a v ((tableEq x hx (.PageTable p m a v) trivial).1 c)
    footprint := h.footprint
    pageObjects := routes.pageObjects
    nativeRoots := fun x hx p m a c => h.nativeRoots x hx p m a ((tableEq x hx (.Pml4 p m a) trivial).1 c)
    eptRoots := routes.eptRoots
    highObjects := routes.highObjects
    highHeaders := fun x hx p m a c => by
      have live : p ∈ Hr := by rw [highSet]; exact ⟨x, hx, m, a, c⟩
      rw [header p live]
      exact h.highHeaders x hx p m a ((tableEq x hx (.HighVSpace p m a) trivial).1 c)
    highLink := routes.highLink
    highRoots := highSet
    highFootprint := h.highFootprint
    kernelTables := h.kernelTables
    kernelClosed := closed
    rootSlots := slotRules }

section dispatch

variable {A : Type _} {ar : machine.Arch A} {Cs Vc Ub U Ac Rp Nt : Set U64} {ia ie : Nat}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- The concrete ARMPageMap dispatch carries full R2 through fresh mappings,
remaps, Stage-2 rights-denied clears, and every rejected request. -/
theorem syscall.decode_invocation.frameMapExactR2 (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (B : SysL st H Cs OS ia ie s) (dev : DevFrAl st OS s)
    {ptr rights oldAsid oldVa : U64} {sz : capability.FrameSize} {device mapped oldStage : Bool}
    (cap : obj.Slot.cap st slot s = ok (.Frame ptr sz rights device mapped oldStage oldAsid oldVa))
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame ptr sz rights device mapped oldStage oldAsid oldVa) extra)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageMap len slot
      (.Frame ptr sz rights device mapped oldStage oldAsid oldVa) blk call don fp buf extra ⦃ _ q _ =>
      S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q ⦄ := by
  obtain ⟨_, _, _, kinds, _, _⟩ := B.sys.stz.1.1.mdbS
  have old := okinj ((capA_eq s slot).symm.trans cap)
  refine WP.spec_mono (syscall.decode_invocation.frameMapExactEffect hA hPl h vr P B.sys.fr dev cap d
    a len blk call don fp buf) ?_
  rintro ⟨_, q, _⟩ (eq | ⟨tag, edit⟩)
  · change q = s at eq
    subst q
    exact h
  · exact h.ofFrameMap P.heap kinds ptKs B.sys.fr P.src old edit

end dispatch

end Fl4ProofsA64.P1.W7.R.ST
