/-
P1 (aarch64): R2 through a post that keeps the VSpace words and the image of the capabilities R2 reads
(A64-S1A gen 41).

Capabilities may be copied, moved or dropped between the slots, and unread capabilities may change freely,
as long as every read capability keeps a witness in both directions and an unmapped table capability stays in
one slot. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Del
import Fl4ProofsA64.P1.S1aR2Transport
import Fl4ProofsA64.P1.S1aR2Image

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s s' : S}

/-- The capabilities R2 reads, after a step, are images of the ones before it, and conversely; an unmapped
table capability stays in one slot. -/
structure S1aSlotImage (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s s' : S) : Prop where
  back : ∀ y ∈ OS, S1aR2Reads (capA st s' y) → ∃ x ∈ OS, capA st s x = capA st s' y
  forth : ∀ x ∈ OS, S1aR2Reads (capA st s x) → ∃ y ∈ OS, capA st s' y = capA st s x
  unique : ∀ y ∈ OS, ∀ z ∈ OS, ∀ k, s1aTableKey (capA st s' y) = some k →
    s1aTableKey (capA st s' z) = some k → s1aTableRef (capA st s' y) = none → z = y

/-- The two cap-only clauses of `S1aTableCaps`: what a slot image needs, and keeps. -/
structure S1aRefs (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Prop where
  references : ∀ x ∈ OS, ∀ y ∈ OS, ∀ k, s1aTableKey (capA st s x) = some k →
    s1aTableKey (capA st s y) = some k → s1aTableRef (capA st s x) = s1aTableRef (capA st s y)
  unique : ∀ x ∈ OS, ∀ y ∈ OS, ∀ k, s1aTableKey (capA st s x) = some k →
    s1aTableKey (capA st s y) = some k → s1aTableRef (capA st s x) = none → y = x

theorem S1aTableCaps.refs (h : S1aTableCaps st OS s) : S1aRefs st OS s := ⟨h.references, h.unique⟩

theorem R2TableCap.reads {c : capability.Cap} (h : R2TableCap c) : S1aR2Reads c := by
  cases c <;> first | trivial | exact h.elim

theorem s1aTableKey.reads {c : capability.Cap} {k : Nat × U64} (h : s1aTableKey c = some k) : S1aR2Reads c := by
  cases c <;> first | trivial | cases h

/-- A slot image keeps the cap-only clauses. -/
theorem S1aSlotImage.refs (I : S1aSlotImage st OS s s') (h : S1aRefs st OS s) : S1aRefs st OS s' := by
  refine ⟨fun y hy z hz k ky kz => ?_, I.unique⟩
  obtain ⟨u, hu, eu⟩ := I.back y hy (s1aTableKey.reads ky)
  obtain ⟨v, hv, ev⟩ := I.back z hz (s1aTableKey.reads kz)
  rw [← eu] at ky ⊢
  rw [← ev] at kz ⊢
  exact h.references u hu v hv k ky kz

/-- **R2 through a slot image over fixed VSpace words.** -/
theorem S1aR2.ofImage (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (base : L.ksb s' = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s s') (I : S1aSlotImage st OS s s') :
    S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' := by
  have back {y : U64} (hy : y ∈ OS) {c : capability.Cap} (eq : capA st s' y = c) (reads : S1aR2Reads c) :
      ∃ x ∈ OS, capA st s x = c := by
    obtain ⟨x, hx, same⟩ := I.back y hy (eq.symm ▸ reads)
    exact ⟨x, hx, same.trans eq⟩
  have forth {x : U64} (hx : x ∈ OS) {c : capability.Cap} (eq : capA st s x = c) (reads : S1aR2Reads c) :
      ∃ y ∈ OS, capA st s' y = c := by
    obtain ⟨y, hy, same⟩ := I.forth x hx (eq.symm ▸ reads)
    exact ⟨y, hy, same.trans eq⟩
  have image : R2CapImage st OS s s' :=
    .ofSlots (fun x hx kind => forth hx rfl kind.reads) (fun y hy kind => back hy rfl kind.reads)
  have table : TabKeep st s s' :=
    ⟨base, fun i => by rw [base]; exact mem _ (Or.inr (asW_at _ i))⟩
  have poolWord p (hp : p ∈ PoolSet st Pp s) o (ho : o.val < 4096) (al : o.val % 8 = 0) :
      L.mem s' (wa p o) = L.mem s (wa p o) :=
    mem _ (Or.inl ⟨p, h.place.pools hp, o, ho, al, rfl⟩)
  have unmapped : ∀ x ∈ OS, ∀ p size, UnmCap (capA st s x) p size → ∀ o : U64, o.val < size → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o) := by
    intro x hx p size cap o ho al
    rcases cap with ⟨rfl, a, v, cap⟩ | ⟨rfl, a, v, cap⟩
    · exact mem _ (Or.inl ⟨p, h.pageTables x hx p false a v cap, o, ho, al, rfl⟩)
    · have placed := (h.eptRoots x hx p 0#u64 false a v cap).2
      have word : PtWb {p} (fun _ => 13) (wa p o) := ⟨p, Set.mem_singleton p, o, ho, al, rfl⟩
      exact mem _ (Or.inl (ptw_mono placed (ptwb_gran (fun _ _ => Or.inr rfl) word)))
  have core : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s' :=
    h.core.keepImageActive h.place base mem image unmapped
  have rootBack : ∀ a raw, ActiveAsidRoot st Pp s' a raw → ActiveAsidRoot st Pp s a raw :=
    fun _ _ entry => entry.back table.toDel (fun p hp o ho al => Or.inl (poolWord p hp o ho al))
  have pathBack : ∀ tag a sh va t, S1aPath st Pp n s' tag a sh va t → S1aPath st Pp n s tag a sh va t :=
    fun _ _ _ _ _ path => path.back rootBack
      (fun _ _ root tag => mem _ (Or.inl (h.headerWord root tag)))
      (fun _ _ _ _ _ old _ bd al => Or.inl (mem _ (Or.inl (h.pathWord old bd al))))
  have keepHeader p (hp : p ∈ Hr) : L.mem s' (wa p 4088#u64) = L.mem s (wa p 4088#u64) :=
    mem _ (Or.inl ⟨p, h.place.tables (h.place.high.sub hp), 4088#u64, by decide, by decide, rfl⟩)
  have keepHigh : HvRt st OS s' = HvRt st OS s := by
    ext p
    constructor
    · rintro ⟨y, hy, m, a, eq⟩
      obtain ⟨x, hx, old⟩ := back hy eq trivial
      exact ⟨x, hx, m, a, old⟩
    · rintro ⟨x, hx, m, a, eq⟩
      obtain ⟨y, hy, new⟩ := forth hx eq trivial
      exact ⟨y, hy, m, a, new⟩
  refine {
    core := core
    place := by rw [base, table.poolSet_eq]; exact h.place
    poolCaps := ⟨fun i hi p word nz => by
        obtain ⟨active, member, obj, x, hx, a, cap, low⟩ :=
          h.poolCaps.present i hi p ((table.2 i).symm.trans word) nz
        obtain ⟨y, hy, new⟩ := forth hx cap trivial
        exact ⟨active, member, obj, y, hy, a, new, low⟩,
      fun y hy p a eq => by
        obtain ⟨x, hx, old⟩ := back hy eq trivial
        obtain ⟨i, hi, low, nz, word⟩ := h.poolCaps.cap x hx p a old
        exact ⟨i, hi, low, nz, (table.2 i).trans word⟩,
      fun i j p hi hj nz wi wj =>
        h.poolCaps.index i j p hi hj nz ((table.2 i).symm.trans wi) ((table.2 j).symm.trans wj),
      fun raw entry => h.poolCaps.noZero raw (rootBack _ _ entry)⟩
    capRefs := ?_
    paths := h.paths.shrink pathBack
      (fun tag a sh va t path _ bd al => Or.inl (mem _ (Or.inl (h.pathWord (pathBack tag a sh va t path) bd al))))
      (fun _ _ _ _ _ _ _ x hx _ eq => forth hx eq trivial)
      (fun _ _ _ _ _ _ _ _ x hx _ _ _ _ eq => forth hx rfl (by rw [eq]; rfl))
    pageTables := fun y hy p m a v eq => by
      obtain ⟨x, hx, old⟩ := back hy eq trivial
      exact h.pageTables x hx p m a v old
    footprint := h.footprint
    pageObjects := fun y hy p m a v eq => by
      obtain ⟨x, hx, old⟩ := back hy eq trivial
      exact h.pageObjects x hx p m a v old
    nativeRoots := fun y hy p m a eq => by
      obtain ⟨x, hx, old⟩ := back hy eq trivial
      exact h.nativeRoots x hx p m a old
    eptRoots := fun y hy p l m a v eq => by
      obtain ⟨x, hx, old⟩ := back hy eq trivial
      exact h.eptRoots x hx p l m a v old
    highObjects := fun y hy p m a eq => by
      obtain ⟨x, hx, old⟩ := back hy eq trivial
      exact h.highObjects x hx p m a old
    highHeaders := fun y hy p m a eq => by
      obtain ⟨x, hx, old⟩ := back hy eq trivial
      have hp : p ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, m, a, old⟩
      rw [keepHeader p hp]
      exact h.highHeaders x hx p m a old
    highLink := fun p hp => by rw [keepHeader p hp]; exact h.highLink p hp
    highRoots := h.highRoots.trans keepHigh.symm
    highFootprint := h.highFootprint
    kernelTables := h.kernelTables
    kernelClosed := ?_
    rootSlots := h.rootSlotsOfZero (fun y hy kind => back hy rfl kind.reads)
      (fun b hb => Or.inl (mem b (Or.inl hb)))
  }
  · refine ⟨(I.refs h.capRefs.refs).references, I.unique, ?_, ?_⟩
    · intro y hy p a eq o ho al
      obtain ⟨x, hx, old⟩ := back hy eq trivial
      rw [mem _ (Or.inl ⟨p, (h.nativeRoots x hx p false a old).2, o, ho, al, rfl⟩)]
      exact h.capRefs.nativeEmpty x hx p a old o ho al
    · intro y hy p a eq o ho al
      obtain ⟨x, hx, old⟩ := back hy eq trivial
      have hp : p ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, false, a, old⟩
      have granule := h.highFootprint ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩
      rw [mem _ (Or.inl ⟨_, granule, o, ho, al, rfl⟩)]
      exact h.capRefs.highEmpty x hx p a old o ho al
  · intro t ht level o ho al valid
    rw [mem _ (Or.inl ⟨t, h.place.tables (h.kernelTables.1 ht), o, ho, al, rfl⟩)] at valid ⊢
    exact h.kernelClosed t ht level o ho al valid

end Fl4ProofsA64.P1.W7.R.ST
