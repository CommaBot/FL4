/-
P1 (aarch64): R2 survives dropping unreferenced heap objects and null slots at one state.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2RetypeNew
import Fl4ProofsA64.P1.S1aR2UnmapRoute

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H' : Heap} {OS O' Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s : S}

private theorem baseWord (t : U64) : wa t 0#u64 = t := by
  apply UScalar.eq_of_val_eq
  rw [wa_val]
  have : t.val < 2 ^ 64 := by scalar_tac
  simp [Nat.mod_eq_of_lt this]

/-- The footprint pages that still lie inside an object of the smaller heap. -/
def s1aKeptPt (H' : Heap) (Pt : Set U64) : Set U64 := {t | t ∈ Pt ∧ PtHG H' {t}}

/-- The data of a heap and slot restriction that keeps every referenced object. -/
structure S1aRestrict (st : machine.Store S) [L : LawfulStore st] (H H' : Heap) (OS O' Kt : Set U64) (s : S) : Prop where
  heap : HeapOK H
  sub : ∀ t k, H' t = some k → H t = some k
  slots : O' ⊆ OS
  nonnull : ∀ y ∈ OS, capA st s y ≠ .Null → y ∈ O'
  survive : ∀ t k, H t = some k → (t ∈ Kt ∨ ∃ y ∈ OS, RngKeyA (capA st s y) ∧ ptrA (capA st s y) = t) →
    H' t = some k

namespace S1aRestrict

variable (E : S1aRestrict st H H' OS O' Kt s)
include E

theorem heapOK : HeapOK H' :=
  ⟨fun p k obj => E.heap.align p k (E.sub p k obj), fun p k obj => E.heap.fits p k (E.sub p k obj),
    fun p k obj => E.heap.lt64 p k (E.sub p k obj), fun p z obj => E.heap.scmin p z (E.sub p _ obj),
    fun p k q k' obj obj' ne => E.heap.disj p k q k' (E.sub p k obj) (E.sub q k' obj') ne⟩

theorem keep {y : U64} (hy : y ∈ OS) {c : capability.Cap} (cap : capA st s y = c) (nonnull : c ≠ .Null) : y ∈ O' :=
  E.nonnull y hy (cap ▸ nonnull)

/-- The object named by a live table or pool capability survives. -/
theorem named {y t : U64} {k : HKind} (hy : y ∈ OS) {c : capability.Cap} (cap : capA st s y = c)
    (key : RngKeyA c) (ptr : ptrA c = t) (obj : H t = some k) : H' t = some k :=
  E.survive t k obj (Or.inr ⟨y, hy, cap.symm ▸ key, cap.symm ▸ ptr⟩)

/-- A heap object whose first word is owned survives. -/
theorem objKeep {t : U64} {k : HKind} (obj : H t = some k) (own : S1aRetypeWordOwner st H OS Kt s t) :
    H' t = some k := by
  obtain ⟨r, kind, found, inside, kernel | held⟩ := own
  all_goals
    have same : r = t := by
      by_contra different
      have disjoint := E.heap.disj r kind t k found obj different
      have positive := Nat.two_pow_pos k.bits
      unfold InObj at inside
      generalize kind.bits = width at disjoint inside
      generalize k.bits = other at disjoint positive
      generalize (2 : Nat) ^ width = A at disjoint inside
      generalize (2 : Nat) ^ other = B at disjoint positive
      omega
    subst r
    rw [obj] at found
    obtain rfl := Option.some.inj found
  · exact E.survive t _ obj (Or.inl kernel.1)
  · exact E.survive t _ obj (Or.inr held)

/-- A footprint page whose first word is owned stays in the footprint. -/
theorem placed (footprint : PtHG H Pt) {t : U64} (member : t ∈ Pt) (own : S1aRetypeWordOwner st H OS Kt s t) :
    t ∈ s1aKeptPt H' Pt := by
  obtain ⟨al, base, z, object, low, high⟩ := footprint t member
  refine ⟨member, fun u hu => ?_⟩
  obtain rfl := Set.mem_singleton_iff.mp hu
  refine ⟨al, base, z, ?_, low, high⟩
  obtain ⟨r, kind, found, inside, held⟩ := own
  have same : r = base := by
    by_contra different
    have disjoint := E.heap.disj r kind base (.other z) found object different
    unfold InObj at inside
    rw [show HKind.bits (.other z) = z from rfl] at disjoint
    generalize kind.bits = width at disjoint inside
    generalize (2 : Nat) ^ z = Z at disjoint high
    generalize (2 : Nat) ^ width = K at disjoint inside
    omega
  subst r
  rw [object] at found
  obtain rfl := Option.some.inj found
  rcases held with kernel | held
  · exact E.survive _ _ object (Or.inl kernel.1)
  · exact E.survive _ _ object (Or.inr held)

/-- A page inside a surviving object stays in the footprint. -/
theorem inside {t q : U64} {z : Nat} (member : t ∈ Pt) (al : t.val % 4096 = 0) (obj : H' q = some (.other z))
    (low : q.val ≤ t.val) (high : t.val + 4096 ≤ q.val + 2 ^ z) : t ∈ s1aKeptPt H' Pt := by
  refine ⟨member, fun u hu => ?_⟩
  obtain rfl := Set.mem_singleton_iff.mp hu
  exact ⟨al, q, z, obj, low, high⟩

/-- Both granules of a surviving 8 KiB object, and the page of a surviving 4 KiB one, stay placed. -/
theorem granule {t g : U64} {z : Nat} (obj : H' t = some (.other z)) (size : z = 12 ∨ z = 13)
    (which : g = t ∨ (z = 13 ∧ g = wa t 4096#u64)) (member : g ∈ Pt) : g ∈ s1aKeptPt H' Pt := by
  have al := E.heapOK.align t _ obj
  have fit := E.heapOK.fits t _ obj
  change t.val % 2 ^ z = 0 at al
  change t.val + 2 ^ z ≤ 2 ^ 64 at fit
  have base : t.val % 4096 = 0 := by rcases size with rfl | rfl <;> norm_num at al <;> omega
  rcases which with rfl | ⟨wide, rfl⟩
  · exact E.inside member base obj le_rfl (by rcases size with rfl | rfl <;> norm_num)
  · subst wide
    norm_num at al fit
    have v : (wa t 4096#u64).val = t.val + 4096 := wadd_val (by change t.val + 4096 < 2 ^ 64; omega)
    exact E.inside member (by rw [v]; omega) obj (by rw [v]; omega) (by rw [v]; norm_num)

end S1aRestrict

set_option maxHeartbeats 4000000 in
/-- R2 over the smaller heap and slot set, with the table witnesses pruned to surviving objects. -/
theorem S1aR2.restrict (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (E : S1aRestrict st H H' OS O' Kt s) (kinds : KindA st OS s) (frames : FrameOK st H' O' s) :
    S1aR2 st H' O' (s1aKeptPt H' Pt) Pp {t | t ∈ Tb ∧ t ∈ s1aKeptPt H' Pt} (HvRt st O' s)
      {t | t ∈ Te ∧ H' t = some (.other (bits t))} Kt Lv Re bits n s := by
  have roots : HvRt st O' s ⊆ Hr := by
    rintro R ⟨y, hy, m, a, cap⟩
    rw [h.highRoots]
    exact ⟨y, E.slots hy, m, a, cap⟩
  have kinds' : KindA st O' s := ⟨fun x hx y hy => kinds.kind x (E.slots hx) y (E.slots hy)⟩
  have heap' := E.heapOK
  have pageObj : PtObjects st H' O' s := fun y hy t m a v cap =>
    E.named (E.slots hy) cap (RngKeyA.pt t m a v) (ptrA_pt t m a v) (h.pageObjects y (E.slots hy) t m a v cap)
  have highObj : HvObjects st H' O' s := fun y hy t m a cap =>
    E.named (E.slots hy) cap (RngKeyA.hv t m a) (ptrA_hv t m a) (h.highObjects y (E.slots hy) t m a cap)
  have nativeObj : ∀ y ∈ O', ∀ t m a, capA st s y = .Pml4 t m a →
      H' t = some (.other 12) ∧ t ∈ s1aKeptPt H' Pt := by
    intro y hy t m a cap
    obtain ⟨obj, member⟩ := h.nativeRoots y (E.slots hy) t m a cap
    have kept := E.named (E.slots hy) cap (RngKeyA.pml4 t m a) (ptrA_pml4 t m a) obj
    exact ⟨kept, E.granule kept (Or.inl rfl) (Or.inl rfl) member⟩
  have ept : EptPlaced st H' O' (s1aKeptPt H' Pt) s := by
    intro y hy t l m a v cap
    obtain ⟨obj, granules⟩ := h.eptRoots y (E.slots hy) t l m a v cap
    have kept := E.named (E.slots hy) cap (RngKeyA.ept t l m a v) (ptrA_ept t l m a v) obj
    refine ⟨kept, fun g member => ?_⟩
    have placed := granules member
    obtain ⟨u, hu, which⟩ := member
    obtain rfl := Set.mem_singleton_iff.mp hu
    exact E.granule kept (Or.inr rfl) which placed
  have highPages : Gran (HvRt st O' s) (fun _ => 13) ⊆ s1aKeptPt H' Pt := by
    rintro g ⟨R, member, which⟩
    have placed : g ∈ Pt := h.highFootprint ⟨R, roots member, which⟩
    obtain ⟨y, hy, m, a, cap⟩ := member
    exact E.granule (highObj y hy R m a cap) (Or.inr rfl) which placed
  have poolPage {t : U64} (active : t ∈ PoolSet st Pp s) : t ∈ s1aKeptPt H' Pt := by
    have own := (h.poolWordOwner E.heap active (o := 0#u64) (by decide) (by decide)).2
    rw [baseWord] at own
    exact E.placed h.footprint (h.place.pools active) own
  have reach1 {t : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s t) (member : t ∈ Tb) :
      t ∈ s1aKeptPt H' Pt := by
    have own := (h.reachWord1 E.heap reach (o := 0#u64) (by decide) (by decide)).2
    rw [baseWord] at own
    exact E.placed h.footprint (h.place.tables member) own
  have reach2 {t : U64} (reach : S2Reach st (PoolSet st Pp s) Re bits s t) (member : t ∈ Te) :
      H' t = some (.other (bits t)) := by
    have own := (h.reachWord2 E.heap reach (o := 0#u64) (Nat.two_pow_pos _) (by decide)).2
    rw [baseWord] at own
    exact E.objKeep (h.core.heap t member).1 own
  have mapped {y t : U64} (hy : y ∈ OS) (named : MapV (capA st s y) t) : y ∈ O' := by
    refine E.nonnull y hy fun empty => ?_
    rw [empty] at named
    rcases named with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e, _⟩ | ⟨_, _, _, e⟩ <;> cases e
  have lookup : VsLk st H' O' Pp {t | t ∈ Tb ∧ t ∈ s1aKeptPt H' Pt} {t | t ∈ Te ∧ H' t = some (.other (bits t))}
      Kt Lv Re bits s := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t reach member outside
      obtain ⟨y, hy, named⟩ := h.core.lookup.bk1 t reach member.1 outside
      exact ⟨y, mapped hy named, named⟩
    · intro t reach member
      obtain ⟨y, hy, named⟩ := h.core.lookup.bk2 t reach member.1
      exact ⟨y, mapped hy named, named⟩
    · exact fun t kernel y hy => h.core.lookup.kt t kernel y (E.slots hy)
    · exact fun x hx y hy => h.core.lookup.ex x (E.slots hx) y (E.slots hy)
    · exact fun x hx => h.core.lookup.zr x (E.slots hx)
    · intro x hx t width unm
      obtain ⟨z, exactSize, obj⟩ := h.core.lookup.vh.1 x (E.slots hx) t width unm
      refine ⟨z, exactSize, ?_⟩
      rcases unm with ⟨_, a, v, cap⟩ | ⟨_, a, v, cap⟩
      · exact E.named (E.slots hx) cap (RngKeyA.pt _ _ _ _) (ptrA_pt _ _ _ _) obj
      · exact E.named (E.slots hx) cap (RngKeyA.ept _ _ _ _ _) (ptrA_ept _ _ _ _ _) obj
    · intro t reach member outside
      rcases h.core.lookup.vh.2.1 t reach member.1 outside with plain | ⟨R, obj, which, y, hy, a, cap⟩
      · have own := (h.reachWord1 E.heap reach (o := 0#u64) (by decide) (by decide)).2
        rw [baseWord] at own
        exact Or.inl (E.objKeep plain own)
      · have live := E.keep hy cap (fun e => by cases e)
        exact Or.inr ⟨R, E.named hy cap (RngKeyA.hv _ _ _) (ptrA_hv _ _ _) obj, which, y, live, a, cap⟩
    · exact fun t _ member => member.2
  have agreement : RootAgreement st O' Pp s := by
    refine ⟨fun asid raw entry => ?_, fun x hx y hy => h.core.root.agree x (E.slots hx) y (E.slots hy)⟩
    obtain ⟨x, hx, backed⟩ := h.core.root.backed asid raw entry
    refine ⟨x, E.nonnull x hx (fun empty => ?_), backed⟩
    rw [empty] at backed
    rcases backed with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e
  have capRefs : S1aTableCaps st O' s :=
    ⟨fun x hx y hy => h.capRefs.references x (E.slots hx) y (E.slots hy),
      fun x hx y hy => h.capRefs.unique x (E.slots hx) y (E.slots hy),
      fun x hx => h.capRefs.nativeEmpty x (E.slots hx), fun x hx => h.capRefs.highEmpty x (E.slots hx)⟩
  have exactPaths : S1aPathBacking st H' O' Pp {t | t ∈ Tb ∧ t ∈ s1aKeptPt H' Pt}
      {t | t ∈ Te ∧ H' t = some (.other (bits t))} Lv Re bits n s := by
    have pathOwn {tag asid t : U64} {sh va : Nat} (path : S1aPath st Pp n s tag asid sh va t) :
        S1aRetypeWordOwner st H OS Kt s t := by
      have positive : 0 < s1aTableStorage tag n sh := by
        unfold s1aTableStorage
        split <;> decide
      have own := (h.storageWord E.heap path (o := 0#u64) positive (by decide)).2
      rwa [baseWord] at own
    refine ⟨fun tag asid sh va t path => ?_, fun tag asid sh va t path child => ?_,
      fun tag asid sh va t path o bound al range valid => ?_⟩
    · have typed := h.paths.tables tag asid sh va t path
      by_cases stage : tag = 1#u64
      · rw [ite_eq_left stage] at typed ⊢
        exact ⟨⟨typed.1, E.objKeep (h.core.heap t typed.1).1 (pathOwn path)⟩, typed.2⟩
      · rw [ite_eq_right stage] at typed ⊢
        exact ⟨⟨typed.1, E.placed h.footprint (h.place.tables typed.1) (pathOwn path)⟩, typed.2⟩
    · obtain ⟨x, hx, address, cap, ref⟩ := h.paths.children tag asid sh va t path child
      exact ⟨x, E.keep hx cap (fun e => by cases e), address, cap, ref⟩
    · obtain ⟨x, hx, sz, rights, device, address, size, cap, ref, _⟩ :=
        h.paths.leaves tag asid sh va t path o bound al range valid
      have live := E.keep hx cap (fun e => by cases e)
      refine ⟨x, live, sz, rights, device, address, size, cap, ref, ?_⟩
      cases device
      · have placed := (frames x live _ sz rights _ _ _ _ cap _ size).toObj_exact
        have exponent : (⟨BitVec.ofNat 64 sh⟩ : U64).val = sh := by
          rcases path.geometry.1 with e | e | e | e <;> rw [e] <;> rfl
        rw [exponent] at placed
        exact Or.inr ⟨_, _, placed, le_rfl, le_rfl⟩
      · exact Or.inl rfl
  have typedHeap : TeH H' {t | t ∈ Te ∧ H' t = some (.other (bits t))} Re bits n :=
    fun t member => ⟨member.2, (h.core.heap t member.1).2⟩
  have highPlace : HrOK (L.ksb s) (PoolSet st Pp s) {t | t ∈ Tb ∧ t ∈ s1aKeptPt H' Pt} Lv (HvRt st O' s) := by
    refine ⟨fun R member => ⟨h.place.high.sub (roots member), highPages ⟨R, member, Or.inl rfl⟩⟩,
      fun R member => h.place.high.lv R (roots member),
      fun t table o bound al R member => h.place.high.tb t table.1 o bound al R (roots member),
      fun t active o bound al R member => h.place.high.pp t active o bound al R (roots member),
      fun R member => h.place.high.asw R (roots member)⟩
  have stage2Place : S2OK {t | t ∈ Te ∧ H' t = some (.other (bits t))} bits (HvRt st O' s) := by
    refine ⟨fun t member => h.place.stage2.sz t member.1, fun t member => h.place.stage2.al t member.1, ?_⟩
    rintro b ⟨t, member, o, bound, al, rfl⟩ R root
    exact h.place.stage2.hr _ ⟨t, member.1, o, bound, al, rfl⟩ R (roots root)
  have highLink : ∀ R ∈ HvRt st O' s,
      wa (L.mem s (wa R 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE = wa R 4096#u64 :=
    fun R member => h.highLink R (roots member)
  have closed := h.kernelClosed
  have rootSlots : S1aRootSlots st O' Kt n s :=
    ⟨fun x hx => h.rootSlots.native x (E.slots hx), fun x hx => h.rootSlots.stage2 x (E.slots hx),
      fun x hx => h.rootSlots.highCopies x (E.slots hx), fun x hx => h.rootSlots.highPrivate x (E.slots hx)⟩
  have routes : S1aRouteFacts st H' O' (s1aKeptPt H' Pt) Pp {t | t ∈ Tb ∧ t ∈ s1aKeptPt H' Pt} (HvRt st O' s)
      {t | t ∈ Te ∧ H' t = some (.other (bits t))} Kt Lv Re bits n s :=
    ⟨lookup, agreement, typedHeap, exactPaths, capRefs, rootSlots, rfl, highLink, highObj, ept, pageObj, closed⟩
  have kernel {t : U64} (member : t ∈ Kt) : H' t = some (.other 12) :=
    E.survive t _ (h.kernelTables.2 t member) (Or.inl member)
  refine {
    core := ⟨lookup, routes.recoverWalk heap' kinds', agreement, ?_, ?_, typedHeap⟩
    place := ⟨fun t active => poolPage active, fun t member => member.2, ?_, highPlace, stage2Place⟩
    poolCaps := ?_
    capRefs := capRefs
    paths := exactPaths
    pageTables := fun y hy t m a v cap => ?_
    footprint := fun t member => member.2 t rfl
    pageObjects := pageObj
    nativeRoots := nativeObj
    eptRoots := ept
    highObjects := highObj
    highHeaders := fun x hx => h.highHeaders x (E.slots hx)
    highLink := highLink
    highRoots := rfl
    highFootprint := highPages
    kernelTables := ⟨fun t member => ⟨h.kernelTables.1 member,
      E.granule (kernel member) (Or.inl rfl) (Or.inl rfl) (h.place.tables (h.kernelTables.1 member))⟩,
      fun t member => kernel member⟩
    kernelClosed := closed
    rootSlots := rootSlots }
  · refine ⟨h.core.stage1.tbl, fun t active o bound al nz => ?_, fun t member reach level o bound al edge => ?_⟩
    · have old := h.core.stage1.pool t active o bound al nz
      refine ⟨fun tag => ?_, fun tag => ?_⟩
      · have walk := VsReach.root0 (Hr := ∅) (Lv := Lv) active bound al nz tag
        exact ⟨⟨(old.1 tag).1, reach1 walk (old.1 tag).1⟩, (old.1 tag).2⟩
      · have walk := VsReach.root2 (Hr := ∅) (Lv := Lv) active bound al tag
        exact ⟨⟨(old.2 tag).1, reach1 walk (old.2 tag).1⟩, (old.2 tag).2⟩
    · obtain ⟨target, next⟩ := h.core.stage1.desc t member.1 reach level o bound al edge
      exact ⟨⟨target, reach1 (VsReach.step reach level bound al edge) target⟩, next⟩
  · refine ⟨fun t active o bound al nz => ?_, fun R member => h.core.stage2.hi R (roots member),
      fun t member reach level o bound al edge => ?_⟩
    · rcases h.core.stage2.tag t active o bound al nz with ⟨tag, outside⟩ | ⟨tag, held⟩ | ⟨tag, member, level, size⟩
      · exact Or.inl ⟨tag, fun member => outside (roots member)⟩
      · rw [h.highRoots] at held
        obtain ⟨y, hy, m, a, cap⟩ := held
        exact Or.inr (Or.inl ⟨tag, y, E.keep hy cap (fun e => by cases e), m, a, cap⟩)
      · have walk := S2Reach.root (Re := Re) (bits := bits) active bound al tag
        exact Or.inr (Or.inr ⟨tag, ⟨member, reach2 walk member⟩, level, size⟩)
    · obtain ⟨target, next⟩ := h.core.stage2.desc t member.1 reach level o bound al edge
      exact ⟨⟨target, reach2 (S2Reach.step reach level bound al edge) target⟩, next⟩
  · rintro g ⟨t, member, which⟩
    exact E.granule member.2 (h.place.stage2.sz t member.1) which (h.place.granules ⟨t, member.1, which⟩)
  · refine ⟨fun i hi p word nz => ?_, fun x hx p base cap => h.poolCaps.cap x (E.slots hx) p base cap,
      h.poolCaps.index, h.poolCaps.noZero⟩
    obtain ⟨active, member, obj, x, hx, base, cap, low⟩ := h.poolCaps.present i hi p word nz
    have kept := E.named hx cap (RngKeyA.ap p base) (ptrA_ap p base) obj
    exact ⟨active, E.granule kept (Or.inl rfl) (Or.inl rfl) member, kept, x,
      E.keep hx cap (fun e => by cases e), base, cap, low⟩
  · have member := h.pageTables y (E.slots hy) t m a v cap
    exact E.granule (pageObj y hy t m a v cap) (Or.inl rfl) (Or.inl rfl) member

end Fl4ProofsA64.P1.W7.R.ST
