/-
P1 (aarch64): R2 over a slot set with excepted slots (A64-S1A gen 41, ruling of 18:45Z).

Between the finalisation of a capability and the `empty_slot` of its slot, R2 holds over the other slots
only (for a final ASID pool cap `S1aPoolCaps.cap` is false over all of `OS`). `S1aR2Del` is that
pending predicate of the deletion loop (`LoopMP.Pn`); once the excepted slots are empty it is R2 again.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Contract
import Fl4ProofsA64.P1.S1aR2Keep

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS O' Pt Pp Tb Hr Te Kt E : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s : S}

/-- The capabilities R2 reads: table, mapped-frame and ASID-pool capabilities. -/
def S1aR2Reads : capability.Cap → Prop
  | .PageTable .. | .Pml4 .. | .HighVSpace .. | .Ept .. | .AsidPool .. => True
  | .Frame _ _ _ _ mapped _ _ _ => mapped = true
  | _ => False

/-- R2 reads a slot set only through the capabilities of `S1aR2Reads`. -/
theorem S1aR2.congrSlots (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (back : ∀ y ∈ O', S1aR2Reads (capA st s y) → y ∈ OS)
    (forth : ∀ y ∈ OS, S1aR2Reads (capA st s y) → ∃ z ∈ O', capA st s z = capA st s y) :
    S1aR2 st H O' Pt Pp Tb Hr Te Kt Lv Re bits n s := by
  have old {y : U64} (hy : y ∈ O') {c : capability.Cap} (cap : capA st s y = c) (reads : S1aR2Reads c) : y ∈ OS :=
    back y hy (cap ▸ reads)
  have new {y : U64} (hy : y ∈ OS) {c : capability.Cap} (cap : capA st s y = c) (reads : S1aR2Reads c) :
      ∃ z ∈ O', capA st s z = c := by
    obtain ⟨z, hz, same⟩ := forth y hy (cap ▸ reads)
    exact ⟨z, hz, same.trans cap⟩
  have nonnull {c : capability.Cap} {k : Nat × U64} (key : s1aTableKey c = some k) : S1aR2Reads c := by
    cases c <;> first | trivial | cases key
  have mapped {c : capability.Cap} {t : U64} (m : MapV c t) : S1aR2Reads c := by
    rcases m with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  have named {c : capability.Cap} {t : U64} (m : NamesV c t) : S1aR2Reads c := by
    rcases m with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl⟩ <;> trivial
  have rooted {c : capability.Cap} {r a g : U64} (m : MappedAsidRoot c r a g) : S1aR2Reads c := by
    rcases m with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> trivial
  have lookup : VsLk st H O' Pp Tb Te Kt Lv Re bits s := by
    refine ⟨fun t reach member outside => ?_, fun t reach member => ?_, fun t kernel y hy m => ?_,
      fun x hx y hy p w unm m => ?_, fun x hx p w unm => ?_, ⟨fun x hx p w unm => ?_,
      fun t reach member outside => ?_, h.core.lookup.vh.2.2⟩⟩
    · obtain ⟨y, hy, m⟩ := h.core.lookup.bk1 t reach member outside
      obtain ⟨z, hz, same⟩ := new hy rfl (mapped m)
      exact ⟨z, hz, same.symm ▸ m⟩
    · obtain ⟨y, hy, m⟩ := h.core.lookup.bk2 t reach member
      obtain ⟨z, hz, same⟩ := new hy rfl (mapped m)
      exact ⟨z, hz, same.symm ▸ m⟩
    · exact h.core.lookup.kt t kernel y (old hy rfl (named m)) m
    · exact h.core.lookup.ex x (old hx rfl (named unm.names)) y (old hy rfl (mapped m)) p w unm m
    · exact h.core.lookup.zr x (old hx rfl (named unm.names)) p w unm
    · exact h.core.lookup.vh.1 x (old hx rfl (named unm.names)) p w unm
    · rcases h.core.lookup.vh.2.1 t reach member outside with plain | ⟨R, obj, which, y, hy, a, cap⟩
      · exact Or.inl plain
      · obtain ⟨z, hz, same⟩ := new hy cap trivial
        exact Or.inr ⟨R, obj, which, z, hz, a, same⟩
  have walk : PtFndAll st O' Pp Lv Re bits n s := fun y hy p a v cap =>
    h.core.walk y (old hy cap trivial) p a v cap
  have agreement : RootAgreement st O' Pp s := by
    refine ⟨fun asid raw entry => ?_, fun x hx y hy root a b tag tag' cx cy =>
      h.core.root.agree x (old hx rfl (rooted cx)) y (old hy rfl (rooted cy)) root a b tag tag' cx cy⟩
    obtain ⟨y, hy, backed⟩ := h.core.root.backed asid raw entry
    obtain ⟨z, hz, same⟩ := new hy rfl (rooted backed)
    exact ⟨z, hz, same.symm ▸ backed⟩
  have stage2 : S2TyR st n (PoolSet st Pp s) Hr Te Re bits s := h.core.stage2
  have table {y : U64} (hy : y ∈ O') {c : capability.Cap} (cap : capA st s y = c) (reads : S1aR2Reads c) : y ∈ OS :=
    old hy cap reads
  exact {
    core := ⟨lookup, walk, agreement, h.core.stage1, stage2, h.core.heap⟩
    place := h.place
    poolCaps := ⟨fun i hi p word nz => by
        obtain ⟨active, member, obj, x, hx, base, cap, low⟩ := h.poolCaps.present i hi p word nz
        obtain ⟨z, hz, same⟩ := new hx cap trivial
        exact ⟨active, member, obj, z, hz, base, same, low⟩,
      fun x hx p base cap => h.poolCaps.cap x (table hx cap trivial) p base cap,
      h.poolCaps.index, h.poolCaps.noZero⟩
    capRefs := ⟨fun x hx y hy k kx ky => h.capRefs.references x (old hx rfl (nonnull kx)) y (old hy rfl (nonnull ky))
        k kx ky,
      fun x hx y hy k kx ky none => h.capRefs.unique x (old hx rfl (nonnull kx)) y (old hy rfl (nonnull ky))
        k kx ky none,
      fun x hx p a cap => h.capRefs.nativeEmpty x (table hx cap trivial) p a cap,
      fun x hx p a cap => h.capRefs.highEmpty x (table hx cap trivial) p a cap⟩
    paths := ⟨h.paths.tables, fun tag asid sh va t path child => by
        obtain ⟨x, hx, address, cap, ref⟩ := h.paths.children tag asid sh va t path child
        obtain ⟨z, hz, same⟩ := new hx cap trivial
        exact ⟨z, hz, address, same, ref⟩,
      fun tag asid sh va t path o bound al range valid => by
        obtain ⟨x, hx, sz, rights, dev, address, size, cap, ref, obj⟩ :=
          h.paths.leaves tag asid sh va t path o bound al range valid
        obtain ⟨z, hz, same⟩ := new hx cap rfl
        exact ⟨z, hz, sz, rights, dev, address, size, same, ref, obj⟩⟩
    pageTables := fun x hx p m a v cap => h.pageTables x (table hx cap trivial) p m a v cap
    footprint := h.footprint
    pageObjects := fun x hx p m a v cap => h.pageObjects x (table hx cap trivial) p m a v cap
    nativeRoots := fun x hx p m a cap => h.nativeRoots x (table hx cap trivial) p m a cap
    eptRoots := fun x hx p l m a v cap => h.eptRoots x (table hx cap trivial) p l m a v cap
    highObjects := fun x hx p m a cap => h.highObjects x (table hx cap trivial) p m a cap
    highHeaders := fun x hx p m a cap => h.highHeaders x (table hx cap trivial) p m a cap
    highLink := h.highLink
    highRoots := by
      rw [h.highRoots]
      ext R
      constructor <;> rintro ⟨x, hx, m, a, cap⟩
      · obtain ⟨z, hz, same⟩ := new hx cap trivial
        exact ⟨z, hz, m, a, same⟩
      · exact ⟨x, old hx cap trivial, m, a, cap⟩
    highFootprint := h.highFootprint
    kernelTables := h.kernelTables
    kernelClosed := h.kernelClosed
    rootSlots := ⟨fun x hx p m a cap => h.rootSlots.native x (table hx cap trivial) p m a cap,
      fun x hx p m a v cap => h.rootSlots.stage2 x (table hx cap trivial) p m a v cap,
      fun x hx p m a cap => h.rootSlots.highCopies x (table hx cap trivial) p m a cap,
      fun x hx p m a cap => h.rootSlots.highPrivate x (table hx cap trivial) p m a cap⟩ }

/-- The deletion loop's invariant: R2 outside the finalised, not yet emptied slots `E`. -/
def S1aR2Del (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS Pt Pp Tb Hr Te Kt : Set U64)
    (Lv Re bits : U64 → Nat) (n : U64) (E : Set U64) (s : S) : Prop :=
  E ⊆ OS ∧ S1aR2 st H (OS \ E) Pt Pp Tb Hr Te Kt Lv Re bits n s

/-- The loop is entered with no exception. -/
theorem S1aR2.toDel (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) :
    S1aR2Del st H OS Pt Pp Tb Hr Te Kt Lv Re bits n ∅ s :=
  ⟨Set.empty_subset _, by rwa [Set.sdiff_empty]⟩

/-- Once every excepted slot is empty the invariant is exactly R2. -/
theorem S1aR2Del.exit (h : S1aR2Del st H OS Pt Pp Tb Hr Te Kt Lv Re bits n E s)
    (emptied : ∀ x ∈ E, capA st s x = .Null) : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s :=
  h.2.congrSlots (fun y hy reads => ⟨hy, fun member => by rw [emptied y member] at reads; exact reads⟩)
    (fun y hy _ => ⟨y, hy.1, rfl⟩)

end Fl4ProofsA64.P1.W7.R.ST
