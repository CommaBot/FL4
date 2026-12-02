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

/-- Every allocated descriptor word of a table on an exact user walk is owned and placed. -/
private theorem S1aR2.storageWord (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) {tag asid t o : U64} {sh base : Nat} (path : S1aPath st Pp n s tag asid sh base t)
    (bound : o.val < s1aTableStorage tag n sh) (al : o.val % 8 = 0) :
    PtW Pt (wa t o) ∧ S1aRetypeWordOwner st H OS Kt s (wa t o) := by
  obtain ⟨x, hx, root, delta, z, obj, _, deltaBound, address, _, key, ptr, _, which, offset, _, _, _, _, upper⟩ :=
    h.pathStorageOwner path bound
  refine ⟨?_, root, .other z, obj, address.symm ▸ inObjWord heap obj deltaBound, Or.inr ⟨x, hx, key, ptr⟩⟩
  have typed := h.paths.tables tag asid sh base t path
  by_cases stage : tag = 1#u64
  · rw [ite_eq_left stage] at typed
    have plain : kindA (capA st s x) ≠ 25 := fun eq => by
      have bad := (upper eq).1
      rw [stage] at bad
      exact (by decide : (1#u64 : U64) ≠ 2#u64) bad
    rw [ite_eq_right plain] at which offset
    have object : H t = some (.other z) := which ▸ obj
    have same : z = bits t := by
      have other := (h.core.heap t typed.1).1
      rw [object] at other
      exact HKind.other.inj (Option.some.inj other)
    have inside : o.val < 2 ^ bits t := by
      rw [← same]
      omega
    exact ptw_mono h.place.granules (ptwb_gran h.place.stage2.sz ⟨t, typed.1, o, inside, al, rfl⟩)
  · rw [ite_eq_right stage] at typed
    have small : s1aTableStorage tag n sh = 4096 := by simp [s1aTableStorage, stage]
    exact ⟨t, h.place.tables typed.1, o, small ▸ bound, al, rfl⟩

/-- Every word of a raw Stage-1 reachable table is owned and placed. -/
theorem S1aR2.reachWord1 (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) {t o : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s t) (bound : o.val < 4096)
    (al : o.val % 8 = 0) : PtW Pt (wa t o) ∧ S1aRetypeWordOwner st H OS Kt s (wa t o) := by
  rcases h.classifyStage1 reach with kernel | ⟨raw, asid, active, tag, rfl⟩ | ⟨tag, asid, sh, va, stage, path⟩
  · have obj := h.kernelTables.2 t kernel
    exact ⟨⟨t, h.place.tables (h.kernelTables.1 kernel), o, bound, al, rfl⟩,
      t, .other 12, obj, inObjWord heap obj bound, Or.inl ⟨kernel, rfl⟩⟩
  · obtain ⟨x, hx, backed⟩ := h.core.root.backed asid raw active
    rw [tag] at backed
    rcases backed with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
    · cases bad
    · cases bad
    have held : (raw &&& ~~~3#u64) ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, true, asid, cap⟩
    have obj := h.highObjects x hx _ true asid cap
    refine ⟨⟨_, h.highFootprint ⟨_, held, Or.inl rfl⟩, o, bound, al, rfl⟩, _, .other 13, obj,
      inObjWord heap obj (lt_trans bound (by decide)), Or.inr ⟨x, hx, ?_⟩⟩
    rw [cap]
    exact ⟨RngKeyA.hv _ true asid, ptrA_hv _ true asid⟩
  · have plain : tag ≠ 1#u64 := by rcases stage with rfl | rfl <;> decide
    have small : s1aTableStorage tag n sh = 4096 := by simp [s1aTableStorage, plain]
    exact h.storageWord heap path (small.symm ▸ bound) al

/-- Every word a raw Stage-2 walk can read is owned and placed. -/
theorem S1aR2.reachWord2 (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) {t o : U64} (reach : S2Reach st (PoolSet st Pp s) Re bits s t) (bound : o.val < 2 ^ bits t)
    (al : o.val % 8 = 0) : PtW Pt (wa t o) ∧ S1aRetypeWordOwner st H OS Kt s (wa t o) := by
  obtain ⟨asid, sh, va, path⟩ := h.classifyStage2 reach
  have typed := h.paths.tables _ asid sh va t path
  rw [ite_eq_left rfl] at typed
  have size : 2 ^ bits t ≤ s1aTableStorage 1#u64 n sh := by
    rcases path.geometry.2 with ⟨top, _⟩ | ⟨below, _⟩
    · rw [s1aTableStorage, ite_eq_left ⟨rfl, top⟩]
      rcases h.place.stage2.sz t typed.1 with e | e <;> rw [e] <;> decide
    · obtain ⟨x, hx, address, cap, _⟩ := h.paths.children _ asid sh va t path below
      have table := h.pageObjects x hx t true asid address cap
      have other := (h.core.heap t typed.1).1
      change H t = some (.other 12) at table
      rw [table] at other
      rw [← HKind.other.inj (Option.some.inj other), s1aTableStorage,
        ite_eq_right (fun e => (Nat.ne_of_lt below) e.2)]
      decide
  exact h.storageWord heap path (lt_of_lt_of_le bound size) al

/-- Raw Stage-1 reachability depends only on the live pool words and the reached tables. -/
theorem VsReach.congrWords {q : S} {P : Set U64} {Lv Lv' : U64 → Nat} {t : U64}
    (pools : ∀ p ∈ P, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa p o) = L.mem s (wa p o))
    (keep : ∀ p, VsReach st P ∅ Lv s p → Lv' p = Lv p ∧
      ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa p o) = L.mem s (wa p o)) :
    VsReach st P ∅ Lv' q t ↔ VsReach st P ∅ Lv s t := by
  constructor
  · intro reach
    induction reach with
    | hr bad => exact (Set.notMem_empty _ bad).elim
    | root0 hp bound al nz tag =>
      rw [pools _ hp _ bound al] at nz tag ⊢
      exact .root0 hp bound al nz tag
    | root2 hp bound al tag =>
      rw [pools _ hp _ bound al] at tag ⊢
      exact .root2 hp bound al tag
    | step _ level bound al tag ih =>
      obtain ⟨lv, words⟩ := keep _ ih
      rw [words _ bound al] at tag ⊢
      exact .step ih (lv ▸ level) bound al tag
  · intro reach
    induction reach with
    | hr bad => exact (Set.notMem_empty _ bad).elim
    | root0 hp bound al nz tag =>
      rw [← pools _ hp _ bound al] at nz tag ⊢
      exact .root0 hp bound al nz tag
    | root2 hp bound al tag =>
      rw [← pools _ hp _ bound al] at tag ⊢
      exact .root2 hp bound al tag
    | step old level bound al tag ih =>
      obtain ⟨lv, words⟩ := keep _ old
      rw [← words _ bound al] at tag ⊢
      exact .step ih (lv.symm ▸ level) bound al tag

/-- Raw Stage-2 reachability depends only on the live pool words and the reached tables. -/
theorem S2Reach.congrWords {q : S} {P : Set U64} {Re bits : U64 → Nat} {t : U64}
    (pools : ∀ p ∈ P, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa p o) = L.mem s (wa p o))
    (keep : ∀ p, S2Reach st P Re bits s p →
      ∀ o : U64, o.val < 2 ^ bits p → o.val % 8 = 0 → L.mem q (wa p o) = L.mem s (wa p o)) :
    S2Reach st P Re bits q t ↔ S2Reach st P Re bits s t := by
  constructor
  · intro reach
    induction reach with
    | root hp bound al tag =>
      rw [pools _ hp _ bound al] at tag ⊢
      exact .root hp bound al tag
    | step _ level bound al tag ih =>
      rw [keep _ ih _ bound al] at tag ⊢
      exact .step ih level bound al tag
  · intro reach
    induction reach with
    | root hp bound al tag =>
      rw [← pools _ hp _ bound al] at tag ⊢
      exact .root hp bound al tag
    | step old level bound al tag ih =>
      rw [← keep _ old _ bound al] at tag ⊢
      exact .step ih level bound al tag

end paths

end Fl4ProofsA64.P1.W7.R.ST
