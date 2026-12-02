/-
P1 (aarch64): exact Map preserves the active ASID entries.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapStage1Post

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {slot addr word tag asid : U64} {level va : Nat} {cap : capability.Cap}

/-- Two active table words for the same word agree on stage, ASID, level and address. -/
theorem S1aR2.sameStorageWord (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    {tag' a' t t' o o' : U64} {level' base base' : Nat}
    (path : S1aPath st Pp n s tag asid level base t)
    (path' : S1aPath st Pp n s tag' a' level' base' t')
    (below : o.val < s1aTableStorage tag n level) (below' : o'.val < s1aTableStorage tag' n level')
    (eq : wa t o = wa t' o') :
    tag = tag' ∧ asid = a' ∧ level = level' ∧ base = base' ∧ t = t' ∧ o = o' := by
  obtain ⟨x, hx, p, d, z, obj, _, off, address, _, key, ptr, _, tab, delta, child, root⟩ :=
    h.pathStorageWord path below
  obtain ⟨x', hx', p', d', z', obj', _, off', address', _, key', ptr', _, tab', delta', child', root'⟩ :=
    h.pathStorageWord path' below'
  have words := address.symm.trans (eq.trans address')
  have bases : p = p' := by
    by_contra ne
    exact tableWordsNe heap obj obj' ne off off' words
  cases bases
  have kind := kinds.kind x hx x' hx' key key' (ptr.trans ptr'.symm)
  have tables : t = t' := by rw [tab, tab', kind]
  cases tables
  have offs : o = o' := by
    apply UScalar.eq_of_val_eq
    have fits := heap.fits p _ obj
    have fits' := heap.fits p _ obj'
    simp only [HKind.bits] at fits fits'
    have w := congrArg UScalar.val words
    rw [wadd_val (by omega : p.val + d.val < 2 ^ 64),
        wadd_val (by omega : p.val + d'.val < 2 ^ 64)] at w
    rw [kind] at delta
    omega
  by_cases isChild : kindA (capA st s x) = 14
  · have c := h.paths.childAgreement h.capRefs path path' (child.1 isChild) (child'.1 (kind.symm.trans isChild))
    exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, rfl, offs⟩
  · have otherRoot : kindA (capA st s x') ≠ 14 := by rwa [← kind]
    obtain ⟨raw, r, addr⟩ := root isChild
    obtain ⟨raw', r', addr'⟩ := root' otherRoot
    have ids := h.core.root.asid_unique r r' (addr.trans addr'.symm)
    cases ids
    have tags := path.sameTag path'
    cases tags
    rcases path.geometry.2 with ⟨top, loc⟩ | ⟨low, _⟩
    · rcases path'.geometry.2 with ⟨top', loc'⟩ | ⟨low, _⟩
      · exact ⟨rfl, rfl, top.trans top'.symm, loc.trans loc'.symm, rfl, offs⟩
      · exact (otherRoot (child'.2 low)).elim
    · exact (isChild (child.2 low)).elim

/-- Two active walk slots for the same word agree on stage, ASID, level and address. -/
theorem S1aR2.samePathWord (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    {tag' a' t t' o o' : U64} {level' base base' : Nat}
    (path : S1aPath st Pp n s tag asid level base t)
    (path' : S1aPath st Pp n s tag' a' level' base' t')
    (below : o.val < s1aTableWidth tag n level) (below' : o'.val < s1aTableWidth tag' n level')
    (eq : wa t o = wa t' o') :
    tag = tag' ∧ asid = a' ∧ level = level' ∧ base = base' ∧ t = t' ∧ o = o' :=
  h.sameStorageWord heap kinds path path' (lt_of_lt_of_le below (s1aTableWidth.leStorage tag n level))
    (lt_of_lt_of_le below' (s1aTableWidth.leStorage tag' n level')) eq

/-- A valid raw Stage-2 table lies within the claimed physical allocation. -/
theorem S1aR2.stage2Storage (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {b : Nat} {p : U64} (walk : S1aPath st Pp n s 1#u64 asid level b p) :
    2 ^ bits p ≤ s1aTableStorage 1#u64 n level := by
  have placed : p ∈ Te := (show _ ∧ _ ∧ _ from h.paths.tables _ _ _ _ _ walk).1
  rcases walk.geometry.2 with ⟨top, _⟩ | ⟨child, _⟩
  · rw [s1aTableStorage, if_pos ⟨rfl, top⟩]
    rcases h.place.stage2.sz p placed with e | e <;> rw [e] <;> decide
  · obtain ⟨x, hx, saved, cap, _⟩ := h.paths.children _ _ _ _ _ walk child
    have object := h.pageObjects x hx p true asid saved cap
    have bitsEq : bits p = 12 := by
      have e := (h.core.heap p placed).1.symm.trans object
      exact HKind.other.inj (Option.some.inj e)
    rw [bitsEq, s1aTableStorage, if_neg (fun e => (Nat.ne_of_lt child) e.2)]
    decide

/-- A chosen descriptor is disjoint from the kernel's copied tables. -/
theorem S1aR2.pathOffKernel (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (path : S1aSlotAt st Pp n s tag asid va level addr)
    {p : U64} (member : p ∈ Kt) (o : U64) (bound : o.val < 4096) : wa p o ≠ addr := by
  obtain ⟨t, base, off, walk, width, al, position, _, _, _⟩ := path.entry
  obtain ⟨x, hx, owner, delta, z, obj, _, span, word, mapped, _⟩ := h.pathWordObject walk width
  have different : p ≠ owner := fun e => h.core.lookup.kt p member x hx (e.symm ▸ mapped.names)
  rw [position, word]
  exact tableWordsNe heap (h.kernelTables.2 p member) obj different bound span

/-- A Map write is disjoint from the ASID table and the active pools. -/
theorem S1aMapWrite.keepAsid (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    (write : S1aMapWrite st OS Pt s q slot addr word cap) :
    TabKeep st s q ∧
      ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa p o) = L.mem s (wa p o) := by
  obtain ⟨t, base, off, walk, width, al, position, _, _, _⟩ := path.entry
  have target : PtW Pt addr := position ▸ h.pathWord walk width al
  refine ⟨⟨write.base, fun i => ?_⟩, ?_⟩
  · have atWord := asW_at (L.ksb s) i
    rw [write.base]
    exact write.memory _ (Or.inr atWord) (fun eq => ptKs addr target (eq ▸ atWord))
  · intro p active o below aligned
    have different : addr ≠ wa p o := position ▸ h.pathWordOffPool heap kinds walk width active below
    exact write.memory _ (Or.inl ⟨p, h.place.pools active, o, below, aligned, rfl⟩) different.symm

/-- An active user slot cannot alias a word in a live HighVSpace header. -/
theorem S1aR2.pathOffHighHeader (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    {r : U64} (live : r ∈ Hr) (o : U64) (bound : o.val < 4096) :
    wa r o ≠ addr := by
  obtain ⟨t, base, off, walk, width, al, position, _, _, _⟩ := path.entry
  obtain ⟨x, hx, p, d, z, obj, _, offBound, address, _, key, ptr, _, _, delta, _, _⟩ :=
    h.pathWordObject walk width
  have rLive : r ∈ HvRt st OS s := h.highRoots ▸ live
  obtain ⟨y, hy, m, a, capEq⟩ := rLive
  have rootObj := h.highObjects y hy r m a capEq
  rw [position, address]
  intro eq
  have baseEq : p = r := by
    by_contra ne
    exact tableWordsNe heap obj rootObj ne offBound (by omega : o.val < 2 ^ 13) eq.symm
  cases baseEq
  have kind := kinds.kind x hx y hy key (by rw [capEq]; exact RngKeyA.hv _ _ _)
    (by rw [ptr, capEq, ptrA_hv])
  rw [capEq] at kind
  change kindA (capA st s x) = 25 at kind
  rw [kind, if_pos rfl] at delta
  have fits := heap.fits r _ obj
  have rootFits := heap.fits r _ rootObj
  simp only [HKind.bits] at fits rootFits
  have value := congrArg UScalar.val eq
  rw [wadd_val (by omega : r.val + o.val < 2 ^ 64), wadd_val (by omega : r.val + d.val < 2 ^ 64)] at value
  omega

/-- A Map in the user walk preserves the entire header of each live HighVSpace. -/
theorem S1aMapWrite.highHeader (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    (write : S1aMapWrite st OS Pt s q slot addr word cap)
    {r : U64} (live : r ∈ Hr) (o : U64) (bound : o.val < 4096) (aligned : o.val % 8 = 0) :
    L.mem q (wa r o) = L.mem s (wa r o) := by
  exact write.memory _ (Or.inl ⟨r, h.place.tables (h.place.high.sub live), o, bound, aligned, rfl⟩)
    (h.pathOffHighHeader heap kinds path live o bound)

/-- The exact ASID entries survive a Map even when its descriptor changes. -/
theorem S1aMapWrite.activeAsid (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    (write : S1aMapWrite st OS Pt s q slot addr word cap) {a raw : U64} :
    ActiveAsidRoot st Pp q a raw ↔ ActiveAsidRoot st Pp s a raw := by
  obtain ⟨tab, pools⟩ := write.keepAsid h heap kinds ptKs path
  constructor
  · exact ActiveAsidRoot.back tab.toDel (fun p hp o bound al => Or.inl (pools p hp o bound al))
  · have rev : TabKeep st q s := ⟨tab.1.symm, fun i => (tab.2 i).symm⟩
    exact ActiveAsidRoot.back rev.toDel (fun p hp o bound al =>
      Or.inl (pools p (tab.poolSet_eq ▸ hp) o bound al).symm)

/-- A selected Map slot that belongs to raw Stage 1 comes from the same
user table and level as the concrete selected slot. -/
theorem S1aR2.mapStage1Source (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    {p o : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s p)
    (width : o.val < 4096) (selected : wa p o = addr) :
    tag ≠ 1#u64 ∧ level + 9 * Lv p = 39 := by
  rcases h.classifyStage1 reach with kernel | ⟨raw, a, active, kind, rfl⟩ | ⟨k, a, sh, b, stage, walk⟩
  · exact (h.pathOffKernel heap path kernel o width selected).elim
  · obtain ⟨x, hx, cap⟩ := h.core.root.backed a raw active
    rw [kind] at cap
    rcases cap with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
    · cases bad
    · cases bad
    have live : raw &&& ~~~3#u64 ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, true, a, cap⟩
    exact (h.pathOffHighHeader heap kinds path live o width selected).elim
  · obtain ⟨t, first, off, chosen, bound, al, position, _, _, _⟩ := path.entry
    have ne : k ≠ 1#u64 := by rcases stage with rfl | rfl <;> decide
    have inStorage : o.val < s1aTableStorage k n sh := by
      rw [s1aTableStorage, if_neg (fun e => ne e.1)]
      exact width
    have equal := h.sameStorageWord heap kinds walk chosen inStorage
      (lt_of_lt_of_le bound (s1aTableWidth.leStorage tag n level)) (selected.trans position)
    have shape := h.paths.tables k a sh b p walk
    rw [if_neg ne] at shape
    exact ⟨equal.1 ▸ ne, equal.2.2.1 ▸ shape.2⟩

/-- A selected Map slot that belongs to raw Stage 2 comes from the same
IPA table and level as the concrete selected slot. -/
theorem S1aR2.mapStage2Source (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    {p o : U64} (reach : S2Reach st (PoolSet st Pp s) Re bits s p)
    (width : o.val < 2 ^ bits p) (selected : wa p o = addr) :
    tag = 1#u64 ∧ level = 12 + 9 * Re p := by
  obtain ⟨a, sh, b, walk⟩ := h.classifyStage2 reach
  obtain ⟨t, first, off, chosen, bound, al, position, _, _, _⟩ := path.entry
  have equal := h.sameStorageWord heap kinds walk chosen (lt_of_lt_of_le width (h.stage2Storage walk))
    (lt_of_lt_of_le bound (s1aTableWidth.leStorage tag n level)) (selected.trans position)
  have depth := (show _ ∧ _ ∧ _ from h.paths.tables _ _ _ _ _ walk).2.1
  exact ⟨equal.1.symm, equal.2.2.1.symm.trans depth⟩

end Fl4ProofsA64.P1.W7.R.ST
