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

/-- Two active walk slots for the same word agree on stage, ASID, level and address. -/
theorem S1aR2.samePathWord (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    {tag' a' t t' o o' : U64} {level' base base' : Nat}
    (path : S1aPath st Pp n s tag asid level base t)
    (path' : S1aPath st Pp n s tag' a' level' base' t')
    (below : o.val < s1aTableWidth tag n level) (below' : o'.val < s1aTableWidth tag' n level')
    (eq : wa t o = wa t' o') :
    tag = tag' ∧ asid = a' ∧ level = level' ∧ base = base' ∧ t = t' ∧ o = o' := by
  obtain ⟨x, hx, p, d, z, obj, _, off, address, _, key, ptr, _, tab, delta, child, root⟩ :=
    h.pathWordObject path below
  obtain ⟨x', hx', p', d', z', obj', _, off', address', _, key', ptr', _, tab', delta', child', root'⟩ :=
    h.pathWordObject path' below'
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

/-- A Map in the user walk preserves the entire header of each live HighVSpace. -/
theorem S1aMapWrite.highHeader (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    (write : S1aMapWrite st OS Pt s q slot addr word cap)
    {r : U64} (live : r ∈ Hr) (o : U64) (bound : o.val < 4096) (aligned : o.val % 8 = 0) :
    L.mem q (wa r o) = L.mem s (wa r o) := by
  obtain ⟨t, base, off, walk, width, al, position, _, _, _⟩ := path.entry
  obtain ⟨x, hx, p, d, z, obj, _, offBound, address, _, key, ptr, _, _, delta, _, _⟩ :=
    h.pathWordObject walk width
  have rLive : r ∈ HvRt st OS s := h.highRoots ▸ live
  obtain ⟨y, hy, m, a, capEq⟩ := rLive
  have rootObj := h.highObjects y hy r m a capEq
  have different : wa r o ≠ addr := by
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
  exact write.memory _ (Or.inl ⟨r, h.place.tables (h.place.high.sub live), o, bound, aligned, rfl⟩) different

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

end Fl4ProofsA64.P1.W7.R.ST
