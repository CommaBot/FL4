/-
P1 (aarch64, A64-S1A gen 41): R2's levels on the kernel tables and the unreached unmapped HighVSpace roots.

* `S1aR2.ktLevel`: a reachable kernel table has R2's level `Lv` equal to the column's `KLv` (`S1aHiK`): a reachable
  parent of a kernel table is a kernel table, an active HighVSpace header (`o < 4088`), never a user path table
  (its children are PageTable-capped, `VsLk.kt`).
* `S1aR2.unmappedRootUnreached`, `S1aR2.unmappedPrivateUnreached`: the root of an unmapped HighVSpace cap and its
  private level-1 table are not reachable.

Named premises: none. New theorems only.
-/
import Fl4ProofsA64.P1.S1aKtLvCol

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s : S}

private theorem nz_of_tag2 {w : U64} (h : w &&& 3#u64 = 2#u64) : w ≠ 0#u64 := by
  rintro rfl; cases h

/-- The cap of an active native entry. -/
theorem S1aR2.nativeOf (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) {asid raw : U64}
    (entry : ActiveAsidRoot st Pp s asid raw) (tag : raw &&& 3#u64 = 0#u64) :
    ∃ x ∈ OS, capA st s x = .Pml4 raw true asid := by
  obtain ⟨x, hx, cap⟩ := R.core.root.backed asid raw entry
  rw [tag, and_not_of raw 3#u64 tag] at cap
  rcases cap with ⟨_, h⟩ | ⟨bad, _⟩ | ⟨bad, _⟩
  · exact ⟨x, hx, h⟩
  · cases bad
  · cases bad

/-- The cap of an active HighVSpace entry. -/
theorem S1aR2.highOf (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) {asid raw : U64}
    (entry : ActiveAsidRoot st Pp s asid raw) (tag : raw &&& 3#u64 = 2#u64) :
    ∃ x ∈ OS, capA st s x = .HighVSpace (raw &&& ~~~3#u64) true asid := by
  obtain ⟨x, hx, cap⟩ := R.core.root.backed asid raw entry
  rw [tag] at cap
  rcases cap with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, h⟩
  · cases bad
  · cases bad
  · exact ⟨x, hx, h⟩

/-- A user path's child below a level-`< 3` table is PageTable-capped, hence not a kernel table. -/
theorem S1aR2.pathChildNotKt (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {tag asid p o : U64} {sh va : Nat} (stage : tag = 0#u64 ∨ tag = 2#u64)
    (walk : S1aPath st Pp n s tag asid sh va p) (lv : Lv p < 3) (ho : o.val < 4096) (al : o.val % 8 = 0)
    (edge : (L.mem s (wa p o) &&& 3#u64) = 3#u64) :
    wa (L.mem s (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∉ Kt := by
  intro hk
  have geom := R.paths.tables _ _ _ _ _ walk
  have depth : sh + 9 * Lv p = 39 := by
    rcases stage with rfl | rfl <;> exact (show _ ∧ _ from geom).2
  have deep : 12 < sh := by omega
  obtain ⟨width, range⟩ := R.routeFacts.stage1Slot stage walk ho al edge
  have child := S1aPath.child walk deep width al range edge
  have top : sh ≤ s1aTopShift tag n := walk.geometry.2.elim (fun h => h.1.le) (fun h => h.1.le)
  obtain ⟨x, hx, va', cap, -⟩ := R.paths.children _ _ _ _ _ child (by omega)
  exact R.core.lookup.kt _ hk x hx (Or.inl ⟨true, asid, va', cap⟩)

/-- **A reachable kernel table has R2's level equal to the column's.** -/
theorem S1aR2.ktLevel (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (K : S1aHiK st OS Kt KLv s)
    {t : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s t) : t ∈ Kt → Lv t = KLv t := by
  induction reach with
  | hr bad => exact (Set.notMem_empty _ bad).elim
  | root0 hp ho al nz tag =>
    intro hk
    obtain ⟨asid, entry⟩ := ActiveAsidRoot.forWord hp ho al nz
    obtain ⟨x, hx, cap⟩ := R.nativeOf entry tag
    exact (R.core.lookup.kt _ hk x hx (Or.inr (Or.inl ⟨true, asid, cap⟩))).elim
  | root2 hp ho al tag =>
    intro hk
    obtain ⟨asid, entry⟩ := ActiveAsidRoot.forWord hp ho al (nz_of_tag2 tag)
    obtain ⟨x, hx, cap⟩ := R.highOf entry tag
    exact (R.core.lookup.kt _ hk x hx (Or.inr (Or.inr (Or.inl ⟨true, asid, cap⟩)))).elim
  | @step p o hpr lv ho al edge ih =>
    intro hk
    have desc := R.core.stage1.desc p (R.core.stage1.reachableMember hpr) hpr lv o ho al edge
    rcases R.classifyStage1 hpr with kt | ⟨raw, asid, entry, kind, rfl⟩ | ⟨tag, asid, sh, va, stage, walk⟩
    · have e := ih kt
      have k := (K.kt p kt (by omega) o ho al edge).2
      unfold kChild at k
      omega
    · obtain ⟨x, hx, cap⟩ := R.highOf entry kind
      have member : (raw &&& ~~~3#u64) ∈ Hr := by rw [R.highRoots]; exact ⟨x, hx, true, asid, cap⟩
      have zero := R.place.high.lv _ member
      by_cases off : o.val < 4088
      · have k := (K.hdr x hx _ true asid cap o off al edge).2
        unfold kChild at k
        omega
      · have last : o = 4088#u64 := UScalar.eq_of_val_eq (by change o.val = 4088; omega)
        subst last
        rw [R.highLink _ member] at hk
        exact (R.core.lookup.kt _ hk x hx (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, true, asid, cap, rfl⟩))))).elim
    · exact (R.pathChildNotKt stage walk lv ho al edge hk).elim

/-- An unmapped and a mapped HighVSpace cap never share a root. -/
theorem S1aR2.unmappedNotMapped (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {x y r a a' : U64} (hx : x ∈ OS) (hy : y ∈ OS) (cx : capA st s x = .HighVSpace r true a')
    (cy : capA st s y = .HighVSpace r false a) : False := by
  have e := R.capRefs.references x hx y hy (3, r) (by rw [cx]; rfl) (by rw [cy]; rfl)
  rw [cx, cy] at e
  cases e

private theorem hv_al (heap : HeapOK H) {r : U64} (h : H r = some (.other 13)) :
    r.val % 8192 = 0 ∧ r.val + 8192 ≤ 2 ^ 64 := by
  have a := heap.align r _ h
  have f := heap.fits r _ h
  simp only [HKind.bits] at a f
  norm_num at a f
  exact ⟨a, by omega⟩

private theorem wa4096 {r : U64} (f : r.val + 8192 ≤ 2 ^ 64) : (wa r 4096#u64).val = r.val + 4096 := by
  have h4 : (4096#u64 : U64).val = 4096 := by simp
  rw [wadd_val (by rw [h4]; omega), h4]

/-- An 8 KiB object's second granule is no 8 KiB object. -/
theorem second_not_hv (heap : HeapOK H) {r q : U64} (hr : H r = some (.other 13)) (hq : H q = some (.other 13))
    (e : wa r 4096#u64 = q) : False := by
  obtain ⟨ar, fr⟩ := hv_al heap hr
  obtain ⟨aq, _⟩ := hv_al heap hq
  have v := congrArg UScalar.val e
  rw [wa4096 fr] at v
  omega

/-- **The root of an unmapped HighVSpace cap is not reachable.** -/
theorem S1aR2.unmappedRootUnreached (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    {y r a : U64} (hy : y ∈ OS) (cap : capA st s y = .HighVSpace r false a) :
    ¬ VsReach st (PoolSet st Pp s) ∅ Lv s r := by
  intro reach
  have obj := R.highObjects y hy r false a cap
  rcases R.classifyStage1 reach with kt | ⟨raw, asid, entry, kind, e⟩ | ⟨tag, asid, sh, va, stage, walk⟩
  · exact R.core.lookup.kt _ kt y hy (Or.inr (Or.inr (Or.inl ⟨false, a, cap⟩)))
  · obtain ⟨x, hx, c⟩ := R.highOf entry kind
    rw [← e] at c
    exact R.unmappedNotMapped hx hy c cap
  · rcases Nat.lt_or_ge sh (s1aTopShift tag n) with below | atTop
    · obtain ⟨x, hx, va', c, -⟩ := R.paths.children _ _ _ _ _ walk below
      have pt : H r = some (.other 12) := R.pageObjects x hx r true asid va' c
      rw [obj] at pt; cases pt
    · cases walk with
      | @native _ raw entry kind =>
        obtain ⟨x, hx, c⟩ := R.nativeOf entry kind
        have pt := (R.nativeRoots x hx _ true _ c).1
        rw [obj] at pt; cases pt
      | @high _ raw entry kind edge =>
        obtain ⟨x, hx, c⟩ := R.highOf entry kind
        have member : (raw &&& ~~~3#u64) ∈ Hr := by rw [R.highRoots]; exact ⟨x, hx, true, _, c⟩
        exact second_not_hv heap (R.highObjects x hx _ true _ c) obj (R.highLink _ member).symm
      | stage2 => rcases stage with z | z <;> exact absurd z (by decide)
      | @child _ _ _ _ psh _ parent deep _ _ _ _ =>
        have := parent.geometry.2.elim (fun h => h.1.le) (fun h => h.1.le)
        omega

/-- **The private level-1 table of an unmapped HighVSpace cap is not reachable.** -/
theorem S1aR2.unmappedPrivateUnreached (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    {y r a : U64} (hy : y ∈ OS) (cap : capA st s y = .HighVSpace r false a) :
    ¬ VsReach st (PoolSet st Pp s) ∅ Lv s (wa r 4096#u64) := by
  intro reach
  have obj := R.highObjects y hy r false a cap
  rcases R.classifyStage1 reach with kt | ⟨raw, asid, entry, kind, e⟩ | ⟨tag, asid, sh, va, stage, walk⟩
  · exact R.core.lookup.kt _ kt y hy (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, false, a, cap, rfl⟩))))
  · obtain ⟨x, hx, c⟩ := R.highOf entry kind
    exact second_not_hv heap obj (R.highObjects x hx _ true asid c) e
  · rcases Nat.lt_or_ge sh (s1aTopShift tag n) with below | atTop
    · obtain ⟨x, hx, va', c, -⟩ := R.paths.children _ _ _ _ _ walk below
      exact R.highObjects.second_ne heap hy cap (R.pageObjects x hx _ true asid va' c) rfl
    · obtain ⟨t, ht⟩ : ∃ t, t = wa r 4096#u64 := ⟨_, rfl⟩
      rw [← ht] at walk
      cases walk with
      | @native _ raw entry kind =>
        obtain ⟨x, hx, c⟩ := R.nativeOf entry kind
        exact R.highObjects.second_ne heap hy cap (R.nativeRoots x hx _ true _ c).1 ht.symm
      | @high _ raw entry kind edge =>
        obtain ⟨x, hx, c⟩ := R.highOf entry kind
        have member : (raw &&& ~~~3#u64) ∈ Hr := by rw [R.highRoots]; exact ⟨x, hx, true, _, c⟩
        rw [R.highLink _ member] at ht
        have fr := (hv_al heap obj).2
        have fq := (hv_al heap (R.highObjects x hx _ true _ c)).2
        have same : (raw &&& ~~~3#u64) = r := by
          apply UScalar.eq_of_val_eq
          have v := congrArg UScalar.val ht
          rw [wa4096 fq, wa4096 fr] at v
          omega
        rw [same] at c
        exact R.unmappedNotMapped hx hy c cap
      | stage2 => rcases stage with z | z <;> exact absurd z (by decide)
      | @child _ _ _ _ psh _ parent deep _ _ _ _ =>
        have := parent.geometry.2.elim (fun h => h.1.le) (fun h => h.1.le)
        omega

end Fl4ProofsA64.P1.W7.R.ST
