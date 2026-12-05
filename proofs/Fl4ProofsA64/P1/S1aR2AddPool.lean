/-
P1 (aarch64): publishing one empty ASID pool keeps R2.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Restrict

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {O Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s q : S}

private theorem pageBase (t : U64) : wa t 0#u64 = t := by
  apply UScalar.eq_of_val_eq
  rw [wa_val]
  have : t.val < 2 ^ 64 := by scalar_tac
  simp [Nat.mod_eq_of_lt this]

/-- Exact paths depend on the live ASID entries, the High headers and the walked words. -/
theorem S1aPath.congrRoots {Pq : Set U64} {tag asid t : U64} {sh base : Nat}
    (roots : ∀ a raw, ActiveAsidRoot st Pq q a raw ↔ ActiveAsidRoot st Pp s a raw)
    (header : ∀ a raw, ActiveAsidRoot st Pp s a raw → raw &&& 3#u64 = 2#u64 →
      L.mem q (wa (raw &&& ~~~3#u64) 4088#u64) = L.mem s (wa (raw &&& ~~~3#u64) 4088#u64))
    (words : ∀ tag a sh base t, S1aPath st Pp n s tag a sh base t →
      ∀ o : U64, o.val < s1aTableWidth tag n sh → o.val % 8 = 0 → L.mem q (wa t o) = L.mem s (wa t o)) :
    S1aPath st Pq n q tag asid sh base t ↔ S1aPath st Pp n s tag asid sh base t := by
  constructor
  · intro path
    induction path with
    | native entry kind => exact .native ((roots _ _).mp entry) kind
    | high entry kind valid =>
      have before := (roots _ _).mp entry
      have same := header _ _ before kind
      rw [same] at valid ⊢
      exact .high before kind valid
    | stage2 entry kind => exact .stage2 ((roots _ _).mp entry) kind
    | child _ depth width al range valid before =>
      have same := words _ _ _ _ _ before _ width al
      rw [same] at valid ⊢
      exact .child before depth width al range valid
  · intro path
    induction path with
    | native entry kind => exact .native ((roots _ _).mpr entry) kind
    | high entry kind valid =>
      have same := header _ _ entry kind
      rw [← same] at valid ⊢
      exact .high ((roots _ _).mpr entry) kind valid
    | stage2 entry kind => exact .stage2 ((roots _ _).mpr entry) kind
    | child old depth width al range valid after =>
      have same := words _ _ _ _ _ old _ width al
      rw [← same] at valid ⊢
      exact .child after depth width al range valid

/-- An all-zero pool page contributes no Stage-1 reachability. -/
theorem VsReach.zeroPool {P : Set U64} {p t : U64}
    (zero : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa p o) = 0#u64) :
    VsReach st (insert p P) ∅ Lv s t ↔ VsReach st P ∅ Lv s t := by
  refine ⟨fun reach => ?_, fun reach => reach.poolMono (Set.subset_insert _ _)⟩
  induction reach with
  | hr bad => exact (Set.notMem_empty _ bad).elim
  | root0 member bound al nz tag =>
    rcases member with rfl | member
    · exact (nz (zero _ bound al)).elim
    · exact .root0 member bound al nz tag
  | root2 member bound al tag =>
    rcases member with rfl | member
    · rw [zero _ bound al] at tag
      exact ((by decide : (0#u64 &&& 3#u64) ≠ 2#u64) tag).elim
    · exact .root2 member bound al tag
  | step _ level bound al tag ih => exact .step ih level bound al tag

/-- An all-zero pool page contributes no Stage-2 reachability. -/
theorem S2Reach.zeroPool {P : Set U64} {p t : U64}
    (zero : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa p o) = 0#u64) :
    S2Reach st (insert p P) Re bits s t ↔ S2Reach st P Re bits s t := by
  refine ⟨fun reach => ?_, fun reach => reach.poolMono (Set.subset_insert _ _)⟩
  induction reach with
  | root member bound al tag =>
    rcases member with rfl | member
    · rw [zero _ bound al] at tag
      exact ((by decide : (0#u64 &&& 3#u64) ≠ 1#u64) tag).elim
    · exact .root member bound al tag
  | step _ level bound al tag ih => exact .step ih level bound al tag

/-- The effects of publishing the zeroed page `p` as the pool of a free ASID-table entry. -/
structure S1aPoolAdded (st : machine.Store S) [L : LawfulStore st] (H : Heap) (O Pt : Set U64) (s q : S)
    (x v p sb fi base i : U64) : Prop where
  before : HeapOK H
  after : HeapOK (PoolH H p sb.val)
  page : sb.val = 12
  off : ∀ t k, H t = some k → t.val + 2 ^ k.bits ≤ p.val ∨ p.val + 4096 ≤ t.val
  nonzero : p ≠ 0#u64
  ksb : L.ksb q = L.ksb s
  index : i.val < 128
  low : base.val = i.val * 512
  free : L.mem s (wa (L.ksb s) (AtOff i)) = 0#u64
  written : L.mem q (wa (L.ksb s) (AtOff i)) = p
  table : ∀ j, AtOff j ≠ AtOff i → L.mem q (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j))
  words : ∀ b, PtW Pt b → L.mem q b = L.mem s b
  zero : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa p o) = 0#u64
  source : capA st s x = .Untyped p sb fi false
  sourceAfter : capA st q x = .Untyped p sb 4096#u64 false
  empty : capA st s v = .Null
  published : capA st q v = .AsidPool p base
  target : v ∈ O
  other : ∀ y ∈ O, y ≠ x → y ≠ v → capA st q y = capA st s y

namespace S1aPoolAdded

variable {x v p sb fi base i : U64} (E : S1aPoolAdded st H O Pt s q x v p sb fi base i)
include E

theorem fresh : H p = none := by
  cases found : H p with
  | none => rfl
  | some k =>
    have := E.off p k found
    have := Nat.two_pow_pos k.bits
    omega

theorem grow {t : U64} {k : HKind} (obj : H t = some k) : PoolH H p sb.val t = some k := by
  refine Heap.add_eq_some.2 (Or.inr ⟨?_, obj⟩)
  rintro rfl
  rw [E.fresh] at obj
  cases obj

theorem pool : PoolH H p sb.val p = some (.other 12) := by
  rw [← E.page]
  exact Heap.add_eq_some.2 (Or.inl ⟨rfl, rfl⟩)

/-- Capabilities other than Null, Untyped and AsidPool are unchanged. -/
theorem caps {y : U64} (hy : y ∈ O) {c : capability.Cap} (nonnull : c ≠ .Null)
    (ut : ∀ a b d e, c ≠ .Untyped a b d e) (pool : ∀ a b, c ≠ .AsidPool a b) :
    capA st q y = c ↔ capA st s y = c := by
  by_cases source : y = x
  · subst y
    rw [E.source, E.sourceAfter]
    exact ⟨fun h => (ut _ _ _ _ h.symm).elim, fun h => (ut _ _ _ _ h.symm).elim⟩
  by_cases target : y = v
  · subst y
    rw [E.empty, E.published]
    exact ⟨fun h => (pool _ _ h.symm).elim, fun h => (nonnull h.symm).elim⟩
  rw [E.other y hy source target]

theorem offset {j : U64} {t : U64} (word : L.mem s (wa (L.ksb s) (AtOff j)) = t) (nz : t ≠ 0#u64) :
    AtOff j ≠ AtOff i := by
  intro same
  rw [same, E.free] at word
  exact nz word.symm

end S1aPoolAdded

set_option maxHeartbeats 4000000 in
/-- R2 after the pool publication, over the grown heap, with the new page in both ghost sets. -/
theorem S1aR2.addPool {x v p sb fi base i : U64} (h : S1aR2 st H O Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (E : S1aPoolAdded st H O Pt s q x v p sb fi base i)
    (kinds : KindA st O q) (frames : FrameOK st (PoolH H p sb.val) O q) :
    S1aR2 st (PoolH H p sb.val) O (insert p Pt) (insert p Pp) Tb (HvRt st O q) Te Kt Lv Re bits n q := by
  -- the live pools
  have noPage {t : U64} (active : t ∈ PoolSet st Pp s) : t ≠ p := by
    rintro rfl
    obtain ⟨_, j, lo, hi, al, word, nz⟩ := active
    obtain ⟨index, eq⟩ := atOff_of_off lo hi al
    let masked := index &&& 127#u64
    have small : masked.val < 128 := by
      change (index &&& 127#u64).val < 128
      rw [and127_val]
      omega
    rw [← eq, ← AtOff.mask] at word
    obtain ⟨_, _, obj, _⟩ := h.poolCaps.present masked small t word nz
    rw [E.fresh] at obj
    cases obj
  have poolSet : PoolSet st (insert p Pp) q = insert p (PoolSet st Pp s) := by
    ext t
    constructor
    · rintro ⟨member, o, lo, hi, al, word, nz⟩
      obtain ⟨j, eq⟩ := atOff_of_off lo hi al
      rw [E.ksb, ← eq] at word
      by_cases same : AtOff j = AtOff i
      · rw [same, E.written] at word
        exact Or.inl word.symm
      rw [E.table j same] at word
      have old : t ∈ Pp := by
        rcases member with rfl | member
        · have bounds := AtOff.v j
          let masked := j &&& 127#u64
          have small : masked.val < 128 := by
            change (j &&& 127#u64).val < 128
            rw [and127_val]
            omega
          rw [← AtOff.mask] at word
          obtain ⟨_, _, obj, _⟩ := h.poolCaps.present masked small t word nz
          rw [E.fresh] at obj
          cases obj
        · exact member
      exact Or.inr ⟨old, AtOff j, (AtOff.v j).1, (AtOff.v j).2.1, (AtOff.v j).2.2, word, nz⟩
    · rintro (rfl | ⟨member, o, lo, hi, al, word, nz⟩)
      · refine ⟨Set.mem_insert _ _, AtOff i, (AtOff.v i).1, (AtOff.v i).2.1, (AtOff.v i).2.2, ?_, E.nonzero⟩
        rw [E.ksb]
        exact E.written
      · obtain ⟨j, eq⟩ := atOff_of_off lo hi al
        rw [← eq] at word lo hi al
        refine ⟨Set.mem_insert_of_mem _ member, AtOff j, lo, hi, al, ?_, nz⟩
        rw [E.ksb, E.table j (E.offset word nz)]
        exact word
  have keep {b : U64} (placed : PtW Pt b) : L.mem q b = L.mem s b := E.words b placed
  have poolWords : ∀ t ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem q (wa t o) = L.mem s (wa t o) :=
    fun t active o bound al => keep ⟨t, h.place.pools active, o, bound, al, rfl⟩
  have roots (asid raw : U64) : ActiveAsidRoot st (insert p Pp) q asid raw ↔ ActiveAsidRoot st Pp s asid raw := by
    constructor
    · rintro ⟨j, o, small, bound, al, value, t, active, entry, word, nz⟩
      rw [poolSet] at active
      rcases active with rfl | active
      · rw [E.zero o bound al] at word
        exact (nz word.symm).elim
      have different : AtOff j ≠ AtOff i := by
        intro same
        rw [E.ksb, same, E.written] at entry
        exact noPage active entry.symm
      rw [E.ksb, E.table j different] at entry
      rw [poolWords t active o bound al] at word
      exact ⟨j, o, small, bound, al, value, t, active, entry, word, nz⟩
    · rintro ⟨j, o, small, bound, al, value, t, active, entry, word, nz⟩
      have live : t ≠ 0#u64 := by
        obtain ⟨_, _, _, _, _, _, live⟩ := active
        exact live
      refine ⟨j, o, small, bound, al, value, t, poolSet.symm ▸ Set.mem_insert_of_mem _ active, ?_, ?_, nz⟩
      · rw [E.ksb, E.table j (E.offset entry live)]
        exact entry
      · rw [poolWords t active o bound al]
        exact word
  -- reachability
  have words1 {t : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s t) (o : U64) (bound : o.val < 4096)
      (al : o.val % 8 = 0) : L.mem q (wa t o) = L.mem s (wa t o) :=
    keep (h.reachWord1 E.before reach bound al).1
  have words2 {t : U64} (reach : S2Reach st (PoolSet st Pp s) Re bits s t) (o : U64) (bound : o.val < 2 ^ bits t)
      (al : o.val % 8 = 0) : L.mem q (wa t o) = L.mem s (wa t o) :=
    keep (h.reachWord2 E.before reach bound al).1
  have reach1 {t : U64} : VsReach st (PoolSet st (insert p Pp) q) ∅ Lv q t ↔
      VsReach st (PoolSet st Pp s) ∅ Lv s t := by
    rw [poolSet, VsReach.zeroPool E.zero]
    exact VsReach.congrWords poolWords (fun r reach => ⟨rfl, words1 reach⟩)
  have reach2 {t : U64} : S2Reach st (PoolSet st (insert p Pp) q) Re bits q t ↔
      S2Reach st (PoolSet st Pp s) Re bits s t := by
    rw [poolSet, S2Reach.zeroPool E.zero]
    exact S2Reach.congrWords poolWords (fun r reach => words2 reach)
  have tableCap {y : U64} (hy : y ∈ O) {c : capability.Cap} (cap : capA st q y = c) (nonnull : c ≠ .Null)
      (ut : ∀ a b d e, c ≠ .Untyped a b d e) (pool : ∀ a b, c ≠ .AsidPool a b) : capA st s y = c :=
    (E.caps hy nonnull ut pool).mp cap
  have keepCap {y : U64} (hy : y ∈ O) {c : capability.Cap} (cap : capA st s y = c) (nonnull : c ≠ .Null)
      (ut : ∀ a b d e, c ≠ .Untyped a b d e) (pool : ∀ a b, c ≠ .AsidPool a b) : capA st q y = c :=
    (E.caps hy nonnull ut pool).mpr cap
  have mappedShape {c : capability.Cap} {t : U64} (mapped : MapV c t) :
      c ≠ .Null ∧ (∀ a b d e, c ≠ .Untyped a b d e) ∧ ∀ a b, c ≠ .AsidPool a b := by
    rcases mapped with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e, _⟩ | ⟨_, _, _, e⟩ <;> rw [e] <;>
      exact ⟨(fun h => by cases h), (fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have namedShape {c : capability.Cap} {t : U64} (named : NamesV c t) :
      c ≠ .Null ∧ (∀ a b d e, c ≠ .Untyped a b d e) ∧ ∀ a b, c ≠ .AsidPool a b := by
    rcases named with ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e, _⟩ | ⟨_, _, _, _, e⟩ <;> rw [e] <;>
      exact ⟨(fun h => by cases h), (fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have rootShape {c : capability.Cap} {r a g : U64} (mapped : MappedAsidRoot c r a g) :
      c ≠ .Null ∧ (∀ a b d e, c ≠ .Untyped a b d e) ∧ ∀ a b, c ≠ .AsidPool a b := by
    rcases mapped with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] <;>
      exact ⟨(fun h => by cases h), (fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have keyShape {c : capability.Cap} {k : Nat × U64} (key : s1aTableKey c = some k) :
      c ≠ .Null ∧ (∀ a b d e, c ≠ .Untyped a b d e) ∧ ∀ a b, c ≠ .AsidPool a b := by
    refine ⟨fun e => ?_, fun _ _ _ _ e => ?_, fun _ _ e => ?_⟩ <;> rw [e] at key <;> cases key
  have capKey {y : U64} (hy : y ∈ O) {k : Nat × U64} (key : s1aTableKey (capA st q y) = some k) :
      capA st s y = capA st q y := by
    obtain ⟨a, b, c⟩ := keyShape key
    exact tableCap hy rfl a b c
  -- High roots
  have highSet : HvRt st O q = HvRt st O s := by
    ext R
    constructor <;> rintro ⟨y, hy, m, a, cap⟩
    · exact ⟨y, hy, m, a, tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)⟩
    · exact ⟨y, hy, m, a, keepCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)⟩
  have oldRoots : HvRt st O s = Hr := h.highRoots.symm
  have rootWord {R o : U64} (member : R ∈ Hr) (bound : o.val < 4096) (al : o.val % 8 = 0) :
      L.mem q (wa R o) = L.mem s (wa R o) :=
    keep ⟨R, h.place.tables (h.place.high.sub member), o, bound, al, rfl⟩
  have privateWord {R o : U64} (member : R ∈ Hr) (bound : o.val < 4096) (al : o.val % 8 = 0) :
      L.mem q (wa (wa R 4096#u64) o) = L.mem s (wa (wa R 4096#u64) o) :=
    keep ⟨_, h.highFootprint ⟨R, member, Or.inr ⟨rfl, rfl⟩⟩, o, bound, al, rfl⟩
  have header (R : U64) (member : R ∈ Hr) : L.mem q (wa R 4088#u64) = L.mem s (wa R 4088#u64) :=
    rootWord member (by decide) (by decide)
  have highMember {y R a : U64} {m : Bool} (hy : y ∈ O) (cap : capA st s y = .HighVSpace R m a) : R ∈ Hr := by
    rw [h.highRoots]
    exact ⟨y, hy, m, a, cap⟩
  have headerRoot (asid raw : U64) (active : ActiveAsidRoot st Pp s asid raw) (tag : raw &&& 3#u64 = 2#u64) :
      L.mem q (wa (raw &&& ~~~3#u64) 4088#u64) = L.mem s (wa (raw &&& ~~~3#u64) 4088#u64) := by
    obtain ⟨y, hy, backed⟩ := h.core.root.backed asid raw active
    rw [tag] at backed
    rcases backed with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
    · cases bad
    · cases bad
    exact header _ (highMember hy cap)
  have pathWords {tag asid t o : U64} {sh va : Nat} (path : S1aPath st Pp n s tag asid sh va t)
      (bound : o.val < s1aTableWidth tag n sh) (al : o.val % 8 = 0) : L.mem q (wa t o) = L.mem s (wa t o) :=
    keep (h.storageWord E.before path (lt_of_lt_of_le bound (s1aTableWidth.leStorage tag n sh)) al).1
  have paths (tag asid t : U64) (sh va : Nat) : S1aPath st (insert p Pp) n q tag asid sh va t ↔
      S1aPath st Pp n s tag asid sh va t :=
    S1aPath.congrRoots roots headerRoot (fun _ _ _ _ _ path _ bound al => pathWords path bound al)
  have lookup : VsLk st (PoolH H p sb.val) O (insert p Pp) Tb Te Kt Lv Re bits q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t reach member outside
      obtain ⟨y, hy, mapped⟩ := h.core.lookup.bk1 t (reach1.mp reach) member outside
      obtain ⟨a, b, c⟩ := mappedShape mapped
      exact ⟨y, hy, (keepCap hy rfl a b c).symm ▸ mapped⟩
    · intro t reach member
      obtain ⟨y, hy, mapped⟩ := h.core.lookup.bk2 t (reach2.mp reach) member
      obtain ⟨a, b, c⟩ := mappedShape mapped
      exact ⟨y, hy, (keepCap hy rfl a b c).symm ▸ mapped⟩
    · intro t kernel y hy named
      obtain ⟨a, b, c⟩ := namedShape named
      exact h.core.lookup.kt t kernel y hy ((tableCap hy rfl a b c).symm ▸ named)
    · intro y hy z hz t width unm mapped
      obtain ⟨a, b, c⟩ := namedShape unm.names
      obtain ⟨a', b', c'⟩ := mappedShape mapped
      exact h.core.lookup.ex y hy z hz t width ((tableCap hy rfl a b c).symm ▸ unm)
        ((tableCap hz rfl a' b' c').symm ▸ mapped)
    · intro y hy t width unm o bound al
      obtain ⟨a, b, c⟩ := namedShape unm.names
      have old : UnmCap (capA st s y) t width := (tableCap hy rfl a b c).symm ▸ unm
      have same : L.mem q (wa t o) = L.mem s (wa t o) := by
        rcases old with ⟨wide, asid, va, cap⟩ | ⟨wide, asid, va, cap⟩
        · exact keep ⟨t, h.pageTables y hy t false asid va cap, o, wide ▸ bound, al, rfl⟩
        · have granules := (h.eptRoots y hy t 0#u64 false asid va cap).2
          have word : PtWb {t} (fun _ => 13) (wa t o) :=
            ⟨t, Set.mem_singleton t, o, show o.val < 2 ^ 13 by rw [wide] at bound; exact bound, al, rfl⟩
          exact keep (ptw_mono granules (ptwb_gran (fun _ _ => Or.inr rfl) word))
      rw [same]
      exact h.core.lookup.zr y hy t width old o bound al
    · intro y hy t width unm
      obtain ⟨a, b, c⟩ := namedShape unm.names
      obtain ⟨z, exactSize, obj⟩ := h.core.lookup.vh.1 y hy t width ((tableCap hy rfl a b c).symm ▸ unm)
      exact ⟨z, exactSize, E.grow obj⟩
    · intro t reach member outside
      rcases h.core.lookup.vh.2.1 t (reach1.mp reach) member outside with plain | ⟨R, obj, which, y, hy, a, cap⟩
      · exact Or.inl (E.grow plain)
      · exact Or.inr ⟨R, E.grow obj, which, y, hy, a,
          keepCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)⟩
    · intro t reach member
      exact E.grow (h.core.lookup.vh.2.2 t (reach2.mp reach) member)
  have agreement : RootAgreement st O (insert p Pp) q := by
    refine ⟨fun asid raw entry => ?_, fun y hy z hz root a b tag tag' cy cz => ?_⟩
    · obtain ⟨y, hy, backed⟩ := h.core.root.backed asid raw ((roots asid raw).mp entry)
      obtain ⟨a, b, c⟩ := rootShape backed
      exact ⟨y, hy, (keepCap hy rfl a b c).symm ▸ backed⟩
    · obtain ⟨a1, b1, c1⟩ := rootShape cy
      obtain ⟨a2, b2, c2⟩ := rootShape cz
      exact h.core.root.agree y hy z hz root a b tag tag' ((tableCap hy rfl a1 b1 c1).symm ▸ cy)
        ((tableCap hz rfl a2 b2 c2).symm ▸ cz)
  have capRefs : S1aTableCaps st O q := by
    refine ⟨fun y hy z hz k ky kz => ?_, fun y hy z hz k ky kz none => ?_, fun y hy t a cap o bound al => ?_,
      fun y hy t a cap o bound al => ?_⟩
    · have sy := capKey hy ky
      have sz := capKey hz kz
      rw [← sy, ← sz]
      exact h.capRefs.references y hy z hz k (sy ▸ ky) (sz ▸ kz)
    · have sy := capKey hy ky
      have sz := capKey hz kz
      exact h.capRefs.unique y hy z hz k (sy ▸ ky) (sz ▸ kz) (sy ▸ none)
    · have old := tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [keep ⟨t, (h.nativeRoots y hy t false a old).2, o, bound, al, rfl⟩]
      exact h.capRefs.nativeEmpty y hy t a old o bound al
    · have old := tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [privateWord (highMember hy old) bound al]
      exact h.capRefs.highEmpty y hy t a old o bound al
  have exactPaths : S1aPathBacking st (PoolH H p sb.val) O (insert p Pp) Tb Te Lv Re bits n q := by
    refine ⟨fun tag asid sh va t path => h.paths.tables tag asid sh va t ((paths _ _ _ _ _).mp path),
      fun tag asid sh va t path child => ?_, fun tag asid sh va t path o bound al range valid => ?_⟩
    · obtain ⟨y, hy, address, cap, ref⟩ := h.paths.children tag asid sh va t ((paths _ _ _ _ _).mp path) child
      exact ⟨y, hy, address, keepCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e)
        (fun _ _ e => by cases e), ref⟩
    · have before := (paths _ _ _ _ _).mp path
      rw [pathWords before bound al] at valid ⊢
      obtain ⟨y, hy, sz, rights, device, address, size, cap, ref, _⟩ :=
        h.paths.leaves tag asid sh va t before o bound al range valid
      have live := keepCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)
      refine ⟨y, hy, sz, rights, device, address, size, live, ref, ?_⟩
      cases device
      · have placed := (frames y hy _ sz rights _ _ _ _ live _ size).toObj_exact
        have exponent : (⟨BitVec.ofNat 64 sh⟩ : U64).val = sh := by
          rcases before.geometry.1 with e | e | e | e <;> rw [e] <;> rfl
        rw [exponent] at placed
        exact Or.inr ⟨_, _, placed, le_rfl, le_rfl⟩
      · exact Or.inl rfl
  have typedHeap : TeH (PoolH H p sb.val) Te Re bits n :=
    fun t member => ⟨E.grow (h.core.heap t member).1, (h.core.heap t member).2⟩
  have highLink : ∀ R ∈ HvRt st O q,
      wa (L.mem q (wa R 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE = wa R 4096#u64 := by
    intro R member
    rw [highSet, oldRoots] at member
    rw [header R member]
    exact h.highLink R member
  have highObj : HvObjects st (PoolH H p sb.val) O q := fun y hy t m a cap =>
    E.grow (h.highObjects y hy t m a
      (tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)))
  have ept : EptPlaced st (PoolH H p sb.val) O (insert p Pt) q := by
    intro y hy t l m a va cap
    have old := tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)
    obtain ⟨obj, granules⟩ := h.eptRoots y hy t l m a va old
    exact ⟨E.grow obj, fun g member => Set.mem_insert_of_mem _ (granules member)⟩
  have pageObj : PtObjects st (PoolH H p sb.val) O q := fun y hy t m a va cap =>
    E.grow (h.pageObjects y hy t m a va
      (tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)))
  have closed : ∀ t ∈ Kt, Lv t < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (L.mem q (wa t o) &&& 3#u64) = 3#u64 →
      wa (L.mem q (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt := by
    intro t member level o bound al edge
    rw [keep ⟨t, h.place.tables (h.kernelTables.1 member), o, bound, al, rfl⟩] at edge ⊢
    exact h.kernelClosed t member level o bound al edge
  have rootSlots : S1aRootSlots st O Kt n q := by
    refine ⟨fun y hy t m a cap o bound al => ?_, fun y hy t m a va cap o bound al => ?_,
      fun y hy t m a cap o bound al edge => ?_, fun y hy t m a cap o bound al => ?_⟩
    · have old := tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [keep ⟨t, (h.nativeRoots y hy t m a old).2, o, bound.2, al, rfl⟩]
      exact h.rootSlots.native y hy t m a old o bound al
    · have old := tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)
      have granules := (h.eptRoots y hy t _ m a va old).2
      have word : PtWb {t} (fun _ => 13) (wa t o) := ⟨t, Set.mem_singleton t, o, bound.2, al, rfl⟩
      rw [keep (ptw_mono granules (ptwb_gran (fun _ _ => Or.inr rfl) word))]
      exact h.rootSlots.stage2 y hy t m a va old o bound al
    · have old := tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [rootWord (highMember hy old) (by omega) al] at edge ⊢
      exact h.rootSlots.highCopies y hy t m a old o bound al edge
    · have old := tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [privateWord (highMember hy old) bound.1 al]
      exact h.rootSlots.highPrivate y hy t m a old o bound al
  have routes : S1aRouteFacts st (PoolH H p sb.val) O (insert p Pt) (insert p Pp) Tb (HvRt st O q) Te Kt
      Lv Re bits n q :=
    ⟨lookup, agreement, typedHeap, exactPaths, capRefs, rootSlots, rfl, highLink, highObj, ept, pageObj, closed⟩
  have pageAl : p.val % 4096 = 0 := by
    have al := E.after.align p _ E.pool
    simpa [HKind.bits] using al
  have footprint : PtHG (PoolH H p sb.val) (insert p Pt) := by
    rintro t (rfl | member)
    · exact ⟨pageAl, t, 12, E.pool, le_rfl, by norm_num⟩
    · obtain ⟨al, b, z, obj, low, high⟩ := h.footprint t member
      exact ⟨al, b, z, E.grow obj, low, high⟩
  have poolCaps : S1aPoolCaps st (PoolH H p sb.val) O (insert p Pt) (insert p Pp) q := by
    have sameIndex {j k : U64} (hj : j.val < 128) (hk : k.val < 128) (same : AtOff j = AtOff k) : j = k := by
      have := AtOff.eq_iff.1 same
      exact UScalar.eq_of_val_eq (by omega)
    have oldWord {j t : U64} (nz : t ≠ 0#u64) (different : AtOff j ≠ AtOff i)
        (word : L.mem q (wa (L.ksb q) (AtOff j)) = t) : L.mem s (wa (L.ksb s) (AtOff j)) = t := by
      rwa [E.ksb, E.table j different] at word
    have newWord {j t : U64} (same : AtOff j = AtOff i) (word : L.mem q (wa (L.ksb q) (AtOff j)) = t) : t = p := by
      rw [E.ksb, same, E.written] at word
      exact word.symm
    have absent {j : U64} (hj : j.val < 128) (word : L.mem s (wa (L.ksb s) (AtOff j)) = p) : False := by
      obtain ⟨_, _, obj, _⟩ := h.poolCaps.present j hj p word E.nonzero
      rw [E.fresh] at obj
      cases obj
    refine ⟨fun j hj t word nz => ?_, fun y hy t b cap => ?_, fun j k t hj hk nz wj wk => ?_, fun raw entry => ?_⟩
    · by_cases same : AtOff j = AtOff i
      · obtain rfl := newWord same word
        obtain rfl := sameIndex hj E.index same
        exact ⟨Set.mem_insert _ _, Set.mem_insert _ _, E.pool, v, E.target, base, E.published, E.low⟩
      · obtain ⟨active, member, obj, y, hy, b, cap, low⟩ := h.poolCaps.present j hj t (oldWord nz same word) nz
        have source : y ≠ x := fun e => by rw [e, E.source] at cap; cases cap
        have target : y ≠ v := fun e => by rw [e, E.empty] at cap; cases cap
        exact ⟨Set.mem_insert_of_mem _ active, Set.mem_insert_of_mem _ member, E.grow obj, y, hy, b,
          (E.other y hy source target).trans cap, low⟩
    · by_cases target : y = v
      · rw [target, E.published] at cap
        cases cap
        refine ⟨i, E.index, E.low, E.nonzero, ?_⟩
        rw [E.ksb]
        exact E.written
      have source : y ≠ x := fun e => by rw [e, E.sourceAfter] at cap; cases cap
      rw [E.other y hy source target] at cap
      obtain ⟨j, hj, low, nz, word⟩ := h.poolCaps.cap y hy t b cap
      refine ⟨j, hj, low, nz, ?_⟩
      rw [E.ksb, E.table j (E.offset word nz)]
      exact word
    · by_cases first : AtOff j = AtOff i
      · by_cases second : AtOff k = AtOff i
        · exact sameIndex hj hk (first.trans second.symm)
        · obtain rfl := newWord first wj
          exact (absent hk (oldWord nz second wk)).elim
      · by_cases second : AtOff k = AtOff i
        · obtain rfl := newWord second wk
          exact (absent hj (oldWord nz first wj)).elim
        · exact h.poolCaps.index j k t hj hk nz (oldWord nz first wj) (oldWord nz second wk)
    · exact h.poolCaps.noZero raw ((roots _ _).mp entry)
  have stage1 : VsTyR st (L.ksb s) (PoolSet st (insert p Pp) q) ∅ Tb Lv q := by
    refine ⟨fun o lo hi al nz => ?_, fun t active o bound al nz => ?_, fun t member reach level o bound al edge => ?_⟩
    · refine ⟨?_, o, lo, hi, al, by rw [E.ksb], nz⟩
      obtain ⟨j, eq⟩ := atOff_of_off lo hi al
      rw [← eq] at nz ⊢
      by_cases same : AtOff j = AtOff i
      · rw [same, E.written]
        exact Set.mem_insert _ _
      · rw [E.table j same] at nz ⊢
        have b := AtOff.v j
        exact Set.mem_insert_of_mem _ (h.core.stage1.tbl _ b.1 b.2.1 b.2.2 nz).1
    · rw [poolSet] at active
      rcases active with rfl | active
      · exact (nz (E.zero o bound al)).elim
      rw [poolWords t active o bound al] at nz ⊢
      exact h.core.stage1.pool t active o bound al nz
    · have before := reach1.mp reach
      rw [words1 before o bound al] at edge ⊢
      exact h.core.stage1.desc t member before level o bound al edge
  have stage2 : S2TyR st n (PoolSet st (insert p Pp) q) (HvRt st O q) Te Re bits q := by
    rw [highSet, oldRoots]
    refine ⟨fun t active o bound al nz => ?_, fun R member => ?_, fun t member reach level o bound al edge => ?_⟩
    · rw [poolSet] at active
      rcases active with rfl | active
      · exact (nz (E.zero o bound al)).elim
      rw [poolWords t active o bound al] at nz ⊢
      exact h.core.stage2.tag t active o bound al nz
    · rw [header R member]
      exact h.core.stage2.hi R member
    · have before := reach2.mp reach
      rw [words2 before o bound al] at edge ⊢
      exact h.core.stage2.desc t member before level o bound al edge
  have place : S1aR2Place (insert p Pt) (PoolSet st (insert p Pp) q) Tb (HvRt st O q) Te Lv bits (L.ksb q) := by
    rw [highSet, oldRoots, E.ksb]
    refine ⟨?_, fun t member => Set.mem_insert_of_mem _ (h.place.tables member),
      fun g member => Set.mem_insert_of_mem _ (h.place.granules member), ?_, h.place.stage2⟩
    · rw [poolSet]
      rintro t (rfl | active)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (h.place.pools active)
    · refine ⟨h.place.high.sub, h.place.high.lv, h.place.high.tb, ?_, h.place.high.asw⟩
      intro t active o bound al R member
      rw [poolSet] at active
      rcases active with rfl | active
      · have obj : H R = some (.other 13) := by
          rw [h.highRoots] at member
          obtain ⟨y, hy, m, a, cap⟩ := member
          exact h.highObjects y hy R m a cap
        have different : t ≠ R := by
          rintro rfl
          rw [E.fresh] at obj
          cases obj
        exact heap_wa_ne E.after E.pool (E.grow obj) different (by simpa [HKind.bits] using bound)
          (by simp [HKind.bits])
      · exact h.place.high.pp t active o bound al R member
  exact {
    core := ⟨lookup, routes.recoverWalk E.after kinds, agreement, by rw [E.ksb]; exact stage1, stage2, typedHeap⟩
    place := place
    poolCaps := poolCaps
    capRefs := capRefs
    paths := exactPaths
    pageTables := fun y hy t m a va cap => Set.mem_insert_of_mem _ (h.pageTables y hy t m a va
      (tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)))
    footprint := footprint
    pageObjects := pageObj
    nativeRoots := fun y hy t m a cap => by
      obtain ⟨obj, member⟩ := h.nativeRoots y hy t m a
        (tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e))
      exact ⟨E.grow obj, Set.mem_insert_of_mem _ member⟩
    eptRoots := ept
    highObjects := highObj
    highHeaders := fun y hy t m a cap => by
      have old := tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)
      rw [header t (highMember hy old)]
      exact h.highHeaders y hy t m a old
    highLink := highLink
    highRoots := rfl
    highFootprint := fun g member => by
      rw [highSet, oldRoots] at member
      exact Set.mem_insert_of_mem _ (h.highFootprint member)
    kernelTables := ⟨h.kernelTables.1, fun t member => E.grow (h.kernelTables.2 t member)⟩
    kernelClosed := closed
    rootSlots := rootSlots }

end Fl4ProofsA64.P1.W7.R.ST
