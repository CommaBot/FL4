/-
P1 (aarch64): R2 after a write that only keeps or clears the VSpace words (A64-S1A gen 41).

A finalisation clears descriptors, ASID entries and nothing else, and drops its slot from the set R2
reads. `S1aR2.zeroedOn` rebuilds every R2 field that follows from that; the caller supplies the five that
name a witnessing capability. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Loop
import Fl4ProofsA64.P1.S1aR2Shrink
import Fl4ProofsA64.P1.S1aR2UnmapRoute

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS O' Pt Pp Tb Hr Hr' Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s q : S}

/-- The VSpace placement holds for any smaller HighVSpace set. -/
theorem S1aR2Place.monoHigh {kb : U64} (h : S1aR2Place Pt Pp Tb Hr Te Lv bits kb) (sub : Hr' ⊆ Hr) :
    S1aR2Place Pt Pp Tb Hr' Te Lv bits kb :=
  ⟨h.pools, h.tables, h.granules,
    ⟨sub.trans h.high.sub, fun R hR => h.high.lv R (sub hR), fun t ht o ho al R hR => h.high.tb t ht o ho al R (sub hR),
      fun p hp o ho al R hR => h.high.pp p hp o ho al R (sub hR), fun R hR => h.high.asw R (sub hR)⟩,
    ⟨h.stage2.sz, h.stage2.al, fun b hb R hR => h.stage2.hr b hb R (sub hR)⟩⟩

/-- R2 over the slots `O'` after a keep-or-clear step that leaves their capabilities alone. -/
theorem S1aR2.zeroedOn (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    (tab : TabKeepOrZero st s q) (mem : VsZ st (L.ksb s) Pt s q) (hdr : HrW st Hr s q)
    (sub : O' ⊆ OS) (caps : ∀ y ∈ O', capA st q y = capA st s y)
    (lookup : VsLk st H O' Pp Tb Te Kt Lv Re bits q) (root : RootAgreement st O' Pp q)
    (stage1 : VsTyR st (L.ksb q) (PoolSet st Pp q) ∅ Tb Lv q)
    (stage2 : S2TyR st n (PoolSet st Pp q) (HvRt st O' q) Te Re bits q)
    (pools : S1aPoolCaps st H O' Pt Pp q) (paths : S1aPathBacking st H O' Pp Tb Te Lv Re bits n q) :
    S1aR2 st H O' Pt Pp Tb (HvRt st O' q) Te Kt Lv Re bits n q := by
  have old y (hy : y ∈ O') {c : capability.Cap} (eq : capA st q y = c) : capA st s y = c := (caps y hy).symm.trans eq
  have highSub : HvRt st O' q ⊆ Hr := by
    rintro p ⟨y, hy, m, a, eq⟩
    rw [h.highRoots]
    exact ⟨y, sub hy, m, a, old y hy eq⟩
  have memory b (hb : PtW Pt b) := mem b (Or.inl hb)
  have refs : S1aTableCaps st O' q := by
    refine ⟨fun x hx y hy k kx ky => ?_, fun x hx y hy k kx ky none => ?_, fun x hx p a eq o ho al => ?_,
      fun x hx p a eq o ho al => ?_⟩
    · rw [caps x hx] at kx ⊢
      rw [caps y hy] at ky ⊢
      exact h.capRefs.references x (sub hx) y (sub hy) k kx ky
    · rw [caps x hx] at kx none
      rw [caps y hy] at ky
      exact h.capRefs.unique x (sub hx) y (sub hy) k kx ky none
    · have prior := old x hx eq
      exact (memory _ ⟨p, (h.nativeRoots x (sub hx) p false a prior).2, o, ho, al, rfl⟩).elim
        (·.trans (h.capRefs.nativeEmpty x (sub hx) p a prior o ho al)) id
    · have prior := old x hx eq
      have live : p ∈ Hr := by rw [h.highRoots]; exact ⟨x, sub hx, false, a, prior⟩
      exact (memory _ ⟨_, h.highFootprint ⟨p, live, Or.inr ⟨rfl, rfl⟩⟩, o, ho, al, rfl⟩).elim
        (·.trans (h.capRefs.highEmpty x (sub hx) p a prior o ho al)) id
  have closed t (ht : t ∈ Kt) (depth : Lv t < 3) (o : U64) (bound : o.val < 4096) (al : o.val % 8 = 0)
      (valid : L.mem q (wa t o) &&& 3#u64 = 3#u64) :
      wa (L.mem q (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt := by
    rcases memory _ ⟨t, h.place.tables (h.kernelTables.1 ht), o, bound, al, rfl⟩ with eq | empty
    · rw [eq] at valid ⊢
      exact h.kernelClosed t ht depth o bound al valid
    · rw [empty] at valid
      cases valid
  have kindsAfter : KindA st O' q := ⟨fun x hx y hy kx ky same => by
    rw [caps x hx] at kx same ⊢
    rw [caps y hy] at ky same ⊢
    exact kinds.kind x (sub hx) y (sub hy) kx ky same⟩
  have routes : S1aRouteFacts st H O' Pt Pp Tb (HvRt st O' q) Te Kt Lv Re bits n q :=
    ⟨lookup, root, h.core.heap, paths, refs,
      h.rootSlotsOfZero (fun x hx _ => ⟨x, sub hx, (caps x hx).symm⟩) memory, rfl,
      (fun p hp => by rw [hdr p (highSub hp)]; exact h.highLink p (highSub hp)),
      (fun x hx p m a eq => h.highObjects x (sub hx) p m a (old x hx eq)),
      (fun x hx => by rw [caps x hx]; exact h.eptRoots x (sub hx)),
      (fun x hx p m a v eq => h.pageObjects x (sub hx) p m a v (old x hx eq)), closed⟩
  have placed : S1aR2Place Pt (PoolSet st Pp q) Tb (HvRt st O' q) Te Lv bits (L.ksb q) := by
    rw [tab.1]
    have narrow := h.place.monoHigh highSub
    have poolSub := tab.poolSet (Pp := Pp)
    exact ⟨poolSub.trans narrow.pools, narrow.tables, narrow.granules,
      ⟨narrow.high.sub, narrow.high.lv, narrow.high.tb, fun p hp => narrow.high.pp p (poolSub hp), narrow.high.asw⟩,
      narrow.stage2⟩
  exact {
    core := ⟨lookup, routes.recoverWalk heap kindsAfter, root, stage1, stage2, h.core.heap⟩
    place := placed
    poolCaps := pools
    capRefs := refs
    paths := paths
    pageTables := fun x hx p m a v eq => h.pageTables x (sub hx) p m a v (old x hx eq)
    footprint := h.footprint
    pageObjects := routes.pageObjects
    nativeRoots := fun x hx p m a eq => h.nativeRoots x (sub hx) p m a (old x hx eq)
    eptRoots := routes.eptRoots
    highObjects := routes.highObjects
    highHeaders := fun x hx p m a eq => by
      have live : p ∈ Hr := highSub ⟨x, hx, m, a, eq⟩
      rw [hdr p live]
      exact h.highHeaders x (sub hx) p m a (old x hx eq)
    highLink := routes.highLink
    highRoots := rfl
    highFootprint := fun b ⟨p, hp, which⟩ => h.highFootprint ⟨p, highSub hp, which⟩
    kernelTables := h.kernelTables
    kernelClosed := closed
    rootSlots := routes.rootSlots }

end Fl4ProofsA64.P1.W7.R.ST
