/-
P1 (aarch64): R2 through a relabelling of the capability slots (A64-S1A gen 41).

R2 reads the slots as a family of capabilities: a post that keeps the VSpace words and permutes the
capabilities among the slots of `OS` keeps it. This covers the unchanged-capability post and
`cap_swap_for_delete`. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Transport
import Fl4ProofsA64.P1.S1aR2Image

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s s' : S}

/-- R2 is invariant under a permutation `f` of the slot capabilities that keeps the VSpace words. -/
theorem S1aR2.permute (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (base : L.ksb s' = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s s') (f : U64 → U64)
    (into : ∀ y ∈ OS, f y ∈ OS) (caps : ∀ y ∈ OS, capA st s' y = capA st s (f y))
    (inj : ∀ y ∈ OS, ∀ z ∈ OS, f y = f z → y = z) (onto : ∀ x ∈ OS, ∃ y ∈ OS, f y = x) :
    S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' := by
  have forth x (hx : x ∈ OS) : ∃ y ∈ OS, capA st s' y = capA st s x := by
    obtain ⟨y, hy, e⟩ := onto x hx
    exact ⟨y, hy, by rw [caps y hy, e]⟩
  have image : R2CapImage st OS s s' :=
    .ofSlots (fun x hx _ => forth x hx) (fun y hy _ => ⟨f y, into y hy, (caps y hy).symm⟩)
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
      exact ⟨f y, into y hy, m, a, (caps y hy).symm.trans eq⟩
    · rintro ⟨x, hx, m, a, eq⟩
      obtain ⟨y, hy, e⟩ := forth x hx
      exact ⟨y, hy, m, a, e.trans eq⟩
  have old y (hy : y ∈ OS) {c : capability.Cap} (eq : capA st s' y = c) : capA st s (f y) = c :=
    (caps y hy).symm.trans eq
  refine {
    core := core
    place := by rw [base, table.poolSet_eq]; exact h.place
    poolCaps := ⟨fun i hi p word nz => by
        obtain ⟨active, member, obj, x, hx, a, cap, low⟩ :=
          h.poolCaps.present i hi p ((table.2 i).symm.trans word) nz
        obtain ⟨y, hy, e⟩ := forth x hx
        exact ⟨active, member, obj, y, hy, a, e.trans cap, low⟩,
      fun y hy p a eq => by
        obtain ⟨i, hi, low, nz, word⟩ := h.poolCaps.cap _ (into y hy) p a (old y hy eq)
        exact ⟨i, hi, low, nz, (table.2 i).trans word⟩,
      fun i j p hi hj nz wi wj =>
        h.poolCaps.index i j p hi hj nz ((table.2 i).symm.trans wi) ((table.2 j).symm.trans wj),
      fun raw entry => h.poolCaps.noZero raw (rootBack _ _ entry)⟩
    capRefs := ?_
    paths := h.paths.shrink pathBack
      (fun tag a sh va t path _ bd al => Or.inl (mem _ (Or.inl (h.pathWord (pathBack tag a sh va t path) bd al))))
      (fun _ _ _ _ _ _ _ x hx _ eq => by
        obtain ⟨y, hy, e⟩ := forth x hx
        exact ⟨y, hy, e.trans eq⟩)
      (fun _ _ _ _ _ _ _ _ x hx _ _ _ _ _ => forth x hx)
    pageTables := fun y hy p m a v eq => h.pageTables _ (into y hy) p m a v (old y hy eq)
    footprint := h.footprint
    pageObjects := fun y hy p m a v eq => h.pageObjects _ (into y hy) p m a v (old y hy eq)
    nativeRoots := fun y hy p m a eq => h.nativeRoots _ (into y hy) p m a (old y hy eq)
    eptRoots := fun y hy => by rw [caps y hy]; exact h.eptRoots _ (into y hy)
    highObjects := fun y hy p m a eq => h.highObjects _ (into y hy) p m a (old y hy eq)
    highHeaders := fun y hy p m a eq => by
      have prior := old y hy eq
      have hp : p ∈ Hr := by rw [h.highRoots]; exact ⟨f y, into y hy, m, a, prior⟩
      rw [keepHeader p hp]
      exact h.highHeaders _ (into y hy) p m a prior
    highLink := fun p hp => by rw [keepHeader p hp]; exact h.highLink p hp
    highRoots := h.highRoots.trans keepHigh.symm
    highFootprint := h.highFootprint
    kernelTables := h.kernelTables
    kernelClosed := ?_
    rootSlots := h.rootSlotsOfZero (fun y hy _ => ⟨f y, into y hy, (caps y hy).symm⟩)
      (fun b hb => Or.inl (mem b (Or.inl hb)))
  }
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx y hy k kx ky
      rw [caps x hx] at kx
      rw [caps y hy] at ky
      rw [caps x hx, caps y hy]
      exact h.capRefs.references _ (into x hx) _ (into y hy) k kx ky
    · intro x hx y hy k kx ky empty
      rw [caps x hx] at kx empty
      rw [caps y hy] at ky
      exact inj y hy x hx (h.capRefs.unique _ (into x hx) _ (into y hy) k kx ky empty)
    · intro x hx p a eq o ho al
      have prior := old x hx eq
      rw [mem _ (Or.inl ⟨p, (h.nativeRoots _ (into x hx) p false a prior).2, o, ho, al, rfl⟩)]
      exact h.capRefs.nativeEmpty _ (into x hx) p a prior o ho al
    · intro x hx p a eq o ho al
      have prior := old x hx eq
      have hp : p ∈ Hr := by rw [h.highRoots]; exact ⟨f x, into x hx, false, a, prior⟩
      have granule := h.highFootprint ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩
      rw [mem _ (Or.inl ⟨_, granule, o, ho, al, rfl⟩)]
      exact h.capRefs.highEmpty _ (into x hx) p a prior o ho al
  · intro t ht level o ho al valid
    rw [mem _ (Or.inl ⟨t, h.place.tables (h.kernelTables.1 ht), o, ho, al, rfl⟩)] at valid ⊢
    exact h.kernelClosed t ht level o ho al valid

end Fl4ProofsA64.P1.W7.R.ST
