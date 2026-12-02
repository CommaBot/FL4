/-
P1 (aarch64): Retype preserves the words of live VSpace objects and static kernel tables.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aHiRetype
import Fl4ProofsA64.P1.S1aKtUt
import Fl4ProofsA64.P1.S1aR2Transport
import Fl4ProofsA64.P1.S1aR2Domains

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {A : Type _} {ar : machine.Arch A} {H : Heap} {Cs OS Pp Pt Tb Hr Te Kt : Set U64}
  {Lv Re bits : U64 → Nat} {n : U64} {s : S} {ia ie : Nat}
  {slot p sb fi : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  {U Ac Sg Scs Vc Ub : Set U64} {Z : U64 → Nat}

/-- A RAM reset cannot write a word in any object still named by a range-keyed cap. -/
theorem untypedWordOffNamed
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (B : SysL st H Cs OS ia ie s) (source : capA st s slot = .Untyped p sb fi false)
    (childless : cdt.ensure_no_children st s slot = ok (.Ok ()))
    {t b : U64} {k : HKind} (obj : H t = some k) (inside : InObj t k b)
    (held : ∃ y ∈ OS, RngKeyA (capA st s y) ∧ ptrA (capA st s y) = t) :
    ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) := by
  obtain ⟨y, hy, key, ptr⟩ := held
  obtain ⟨_, _, tree, _, _⟩ := B.sys.stz.1.1.tree
  have outside := cdt.ensure_no_children.noKey P.os tree.utRangeOrd B.sys.stz.1.2.1
    P.src source childless y hy key
  rw [ptr] at outside
  intro touch
  have meets : RegionD H p.val (p.val + 2 ^ sb.val) t := by
    unfold RegionD MeetsR
    rw [obj]
    change ¬ (t.val + 2 ^ k.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val)
    obtain ⟨left, right⟩ := inside
    omega
  obtain ⟨lo, hi⟩ := RegionD.inside (B.sys.ur.rin P.src source) obj meets
  exact outside ⟨lo, by have := Nat.two_pow_pos k.bits; omega⟩

/-- The heap object containing a VSpace word, with a live cap or a static kernel allocation. -/
def S1aRetypeWordOwner (st : machine.Store S) [LawfulStore st] (H : Heap)
    (OS Kt : Set U64) (s : S) (b : U64) : Prop :=
  ∃ t k, H t = some k ∧ InObj t k b ∧
    ((t ∈ Kt ∧ k = .other 12) ∨ ∃ y ∈ OS, RngKeyA (capA st s y) ∧ ptrA (capA st s y) = t)

private theorem inObjWord (heap : HeapOK H) {t o : U64} {k : HKind}
    (obj : H t = some k) (off : o.val < 2 ^ k.bits) : InObj t k (wa t o) := by
  have fit := heap.fits t k obj
  have address : (wa t o).val = t.val + o.val := wadd_val (by omega)
  exact ⟨by omega, by omega⟩

/-- Any placed word owned by an old live cap or a static kernel page survives Retype. -/
theorem untyped.decode.keepOwnedVsWords (total : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (vr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s) Pt) (sep : S1aKtUt st OS Kt s)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∀ b, VsR (L.ksb s) Pt b → S1aRetypeWordOwner st H OS Kt s b → L.mem s' b = L.mem s b ⦄ := by
  have source : capA st s slot = .Untyped p sb fi dev := okinj ((capA_eq s slot).symm.trans cap)
  let X : Set U64 := {b | VsR (L.ksb s) Pt b ∧ S1aRetypeWordOwner st H OS Kt s b}
  refine WP.spec_mono (untyped.decode.keepVsWords total D P B cap masks vr
    (X := X) (fun _ h => h.1) ?_ ?_ a lbl len buf)
    (fun _ keep b placed owner => keep b ⟨placed, owner⟩)
  · intro ram b hb touch
    obtain ⟨t, k, obj, ⟨lo, hi⟩, _⟩ := hb.2
    have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
    obtain ⟨⟨_, _, valid, _, _⟩, _, _⟩ := R.stz
    have off := valid slot P.src p sb fi (ram ▸ source) t k obj
    rcases off with left | right <;> omega
  · intro ram childless b hb
    obtain ⟨t, k, obj, inside, kernel | held⟩ := hb.2
    · obtain ⟨ht, rfl⟩ := kernel
      have off := sep t ht slot P.src p sb fi dev source
      obtain ⟨lo, hi⟩ := inside
      change b.val < t.val + 4096 at hi
      rcases off with left | right <;> omega
    · exact untypedWordOffNamed P B (ram ▸ source) childless obj inside held

/-- Retype preserves every descriptor word of the fixed kernel table set. -/
theorem untyped.decode.keepKernelTables (total : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (vr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s) Pt)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∀ b, PtW Kt b → L.mem s' b = L.mem s b ⦄ := by
  refine WP.spec_mono (untyped.decode.keepOwnedVsWords total D P B cap masks vr sep a lbl len buf) ?_
  rintro _ keep _ ⟨t, ht, o, low, aligned, rfl⟩
  have obj := h.kernelTables.2 t ht
  exact keep _ (Or.inl ⟨t, h.place.tables (h.kernelTables.1 ht), o, low, aligned, rfl⟩)
    ⟨t, .other 12, obj, inObjWord P.heap obj low, Or.inl ⟨ht, rfl⟩⟩

section paths

variable {q : S}

/-- The live ASID table and active pool words determine the same entries. -/
theorem TabKeep.activeRootIff (tab : TabKeep st s q)
    (poolWords : ∀ t ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem q (wa t o) = L.mem s (wa t o)) {asid raw : U64} :
    ActiveAsidRoot st Pp q asid raw ↔ ActiveAsidRoot st Pp s asid raw := by
  refine ⟨fun h => h.back tab.toDel (fun t ht o ho al => Or.inl (poolWords t ht o ho al)), ?_⟩
  rintro ⟨i, o, hi, ho, al, asidVal, t, ht, entry, word, nz⟩
  exact ⟨i, o, hi, ho, al, asidVal, t, tab.poolSet_eq.symm ▸ ht, (tab.2 i).trans entry,
    (poolWords t ht o ho al).trans word, nz⟩

/-- Exact memory agreement on the live walk gives path preservation in both directions. -/
theorem S1aPath.iffOfWords
    (roots : ∀ a raw, ActiveAsidRoot st Pp q a raw ↔ ActiveAsidRoot st Pp s a raw)
    (header : ∀ a raw, ActiveAsidRoot st Pp s a raw → raw &&& 3#u64 = 2#u64 →
      L.mem q (wa (raw &&& ~~~3#u64) 4088#u64) = L.mem s (wa (raw &&& ~~~3#u64) 4088#u64))
    (words : ∀ tag a sh base t, S1aPath st Pp n s tag a sh base t →
      ∀ o : U64, o.val < s1aTableWidth tag n sh → o.val % 8 = 0 →
      L.mem q (wa t o) = L.mem s (wa t o))
    {tag asid t : U64} {sh base : Nat} :
    S1aPath st Pp n q tag asid sh base t ↔ S1aPath st Pp n s tag asid sh base t := by
  refine ⟨S1aPath.backIf (fun a raw => (roots a raw).mp) header
    (fun k a level va p path o bound al _ => words k a level va p path o bound al), ?_⟩
  intro path
  induction path with
  | native entry kind => exact .native ((roots _ _).mpr entry) kind
  | high entry kind valid =>
    have keep := header _ _ entry kind
    rw [← keep] at valid ⊢
    exact .high ((roots _ _).mpr entry) kind valid
  | stage2 entry kind => exact .stage2 ((roots _ _).mpr entry) kind
  | child old depth bound al range valid ih =>
    have keep := words _ _ _ _ _ old _ bound al
    rw [← keep] at valid ⊢
    exact .child ih depth bound al range valid

private theorem S1aR2.poolWordOwner (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) {t o : U64} (active : t ∈ PoolSet st Pp s) (bound : o.val < 4096)
    (al : o.val % 8 = 0) :
    PtW Pt (wa t o) ∧ S1aRetypeWordOwner st H OS Kt s (wa t o) := by
  obtain ⟨_, off, lo, hi, aligned, entry, nz⟩ := active
  obtain ⟨j, eq⟩ := atOff_of_off lo hi aligned
  let idx := j &&& 127#u64
  have idxBound : idx.val < 128 := by
    change (j &&& 127#u64).val < 128
    rw [UScalar.val_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [← eq, ← AtOff.mask] at entry
  obtain ⟨_, placed, obj, x, hx, base, cap, _⟩ := h.poolCaps.present idx idxBound t entry nz
  refine ⟨⟨t, placed, o, bound, al, rfl⟩, t, .other 12, obj, inObjWord heap obj bound, Or.inr ⟨x, hx, ?_⟩⟩
  rw [cap]
  exact ⟨RngKeyA.ap t base, ptrA_ap t base⟩

private theorem S1aR2.highWordOwner (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) {asid raw : U64} (active : ActiveAsidRoot st Pp s asid raw) (tag : raw &&& 3#u64 = 2#u64) :
    PtW Pt (wa (raw &&& ~~~3#u64) 4088#u64) ∧
      S1aRetypeWordOwner st H OS Kt s (wa (raw &&& ~~~3#u64) 4088#u64) := by
  obtain ⟨x, hx, backed⟩ := h.core.root.backed asid raw active
  rw [tag] at backed
  rcases backed with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
  · cases bad
  · cases bad
  let root := raw &&& ~~~3#u64
  have held : root ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, true, asid, cap⟩
  have obj := h.highObjects x hx root true asid cap
  refine ⟨⟨root, h.highFootprint ⟨root, held, Or.inl rfl⟩, 4088#u64, by decide, by decide, rfl⟩,
    root, .other 13, obj, inObjWord heap obj (by decide), Or.inr ⟨x, hx, ?_⟩⟩
  rw [cap]
  exact ⟨RngKeyA.hv root true asid, ptrA_hv root true asid⟩

private theorem S1aR2.pathWordOwner (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) {tag asid t o : U64} {sh base : Nat} (path : S1aPath st Pp n s tag asid sh base t)
    (width : o.val < s1aTableWidth tag n sh) :
    S1aRetypeWordOwner st H OS Kt s (wa t o) := by
  obtain ⟨x, hx, root, off, z, obj, _, bound, address, _, key, ptr, _⟩ := h.pathWordObject path width
  rw [address]
  exact ⟨root, .other z, obj, inObjWord heap obj bound, Or.inr ⟨x, hx, key, ptr⟩⟩

/-- Retype preserves the live ASID entries and every executable user path. -/
theorem untyped.decode.keepActivePaths (total : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (vr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s) Pt)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      (∀ asid raw, ActiveAsidRoot st Pp s' asid raw ↔ ActiveAsidRoot st Pp s asid raw) ∧
      (∀ tag asid sh base t, S1aPath st Pp n s' tag asid sh base t ↔ S1aPath st Pp n s tag asid sh base t) ⦄ := by
  refine WP.spec_mono (WP.spec_and (untyped.decode.tabK total D P B cap masks vr a lbl len buf)
    (untyped.decode.keepOwnedVsWords total D P B cap masks vr sep a lbl len buf)) ?_
  rintro ⟨_, s', _⟩ ⟨writes, keep⟩
  have tab : TabKeep st s s' := TabKeep.ofW vr writes fun _ h => h
  have roots asid raw : ActiveAsidRoot st Pp s' asid raw ↔ ActiveAsidRoot st Pp s asid raw :=
    tab.activeRootIff fun t ht o width al =>
      let ⟨placed, owner⟩ := h.poolWordOwner P.heap ht width al
      keep _ (Or.inl placed) owner
  refine ⟨roots, fun tag asid sh base t => S1aPath.iffOfWords roots ?_ ?_⟩
  · intro asid raw entry tag
    obtain ⟨placed, owner⟩ := h.highWordOwner P.heap entry tag
    exact keep _ (Or.inl placed) owner
  · intro tag asid sh base t path o width al
    exact keep _ (Or.inl (h.pathWord path width al)) (h.pathWordOwner P.heap path width)

end paths

end Fl4ProofsA64.P1.W7.R.ST
