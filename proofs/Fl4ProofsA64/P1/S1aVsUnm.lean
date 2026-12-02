/-
P1 (aarch64, A64-S1A gen 26): **R2 — `valid_vs_lookup` over `Pt \ Kt` and the unmapped-object facts over the
reachable tables** (Architect ruling for gen 26; §167's B3; handoff gens 24–26).

l4v's `valid_vs_lookup` ("a table reachable from a live ASID-pool entry is live and backed by a mapped cap") in
S1A's ghost terms, with reachability from the active pools `PoolSet st Pp s` and an empty extra Stage-1 root set:

* **`MapV c t`** (`c` names `t` as a mapped VSpace table: a mapped `PageTable`, an assigned `Pml4` (`ROOT_S1`) or
  `HighVSpace` (`ROOT_HIGH`) root, the own level-1 table `R + 4096` of an assigned `HighVSpace R`, a mapped `Ept`),
  **`NamesV c t`** (any VSpace cap naming `t`, mapped or not; `MapV.names`, `UnmCap.names`).
* **`VsLk st H OS Pp Tb Te Kt Lv Re bits s`** (record, the R2 invariant):
  `bk1` every Stage-1 table reachable from an active pool that is a `Tb` table **outside `Kt`** is backed by a
  mapped cap of `OS`; `bk2` every reachable Stage-2 object of `Te` likewise; `kt` no cap of `OS` names a kernel
  TTBR1 table (F1: the `Kt` tables are capless, referenced only by kernel TTBR1 L0 entries `0 … 510` and their
  copies, so `ARMPageTableUnmap` / deletion never reach them through a cap); `ex` an unmapped `PageTable` /
  level-0 `Ept` cap's object is named by no mapped cap (derive refuses unmapped caps, Map turns the one cap mapped
  in place, Unmap only acts on the final cap: objects.rs:215–232, vspace.rs:1097–1157); `zr` an unmapped cap's
  object is zero (`create_new_objects` zeroes, objects.rs:46–58; PageTable Unmap zeroes, vspace.rs:1097–1107).
* **The unmapped-object facts over the reachable tables** (the Queue line's case facts `UnmT` / `UnmZ`, object
  level): **`VsLk.unmR1`** / **`VsLk.unmR2`** (an unmapped cap's object is no reachable `Tb` / `Te` table:
  `p ∉ VsRt …` / `p ∉ S2Rt …`), **`VsLk.unmKt`** (nor a kernel table), **`VsLk.unmZ`** (its words are zero), and
  the `UnmC` (QueueS2Unm, `obj.Slot.cap` form) versions **`VsLk.unmCR1`** / **`unmCR2`** / **`unmCZ`**.
* **Frame**: **`VsReach.back`** / **`S2Reach.back`** (reachability at `s'` is reachability at `s` when the pool
  words and the reachable tables' words are kept), **`VsLk.keep`** (caps of `OS`, pool words, reachable tables'
  words and unmapped objects' words kept).

(gen 27, Architect 20:56Z, S1A-a) **`VsLk.vh`** (new field; `VsLk` gains the heap parameter `H`): unmapped caps'
objects, reachable non-`Kt` Stage-1 tables and reachable Stage-2 objects are exact `other` objects of `H`. The
word-level case facts follow by `HeapOK.disj` (**`heap_wa_ne`**): **`VsLk.unmT`** (QueueS1Map's `UnmT` at the
reachable tables `VsRt`, with the `Kt` tables `other 12` objects of `H`, **`KtH.kt`**), **`VsLk.unmTZ`** (`UnmZ`'s
"no `Te` word" at `S2Rt`), and their `UnmC` forms **`unmCT`** / **`unmCTZ`**. `VsLk.keep` carries `vh`.

Preservation across the arms (every VSpace arm, MakePool, Assign, Retype, the deletion family) is the remaining R2
work (handoff gen 26: sizing and order). Named premises: none. Case facts: none (`VsLk` is the invariant record).
-/
import Fl4ProofsA64.P1.S1aNonUser
import Fl4ProofsA64.P1.MdbTabKeep
import Fl4ProofsA64.P1.QueueReach
import Fl4ProofsA64.P1.MdbDer
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-! ## The caps -/

/-- **`c` names `t` as a mapped VSpace table** (module docstring). -/
def MapV (c : capability.Cap) (t : U64) : Prop :=
  (∃ a v, c = .PageTable t true a v) ∨ (∃ a, c = .Pml4 t true a) ∨ (∃ a, c = .HighVSpace t true a) ∨
    (∃ R a, c = .HighVSpace R true a ∧ t = wa R 4096#u64) ∨ (∃ l a v, c = .Ept t l true a v)

/-- **`c` names `t` as a VSpace table**, mapped or not. -/
def NamesV (c : capability.Cap) (t : U64) : Prop :=
  (∃ m a v, c = .PageTable t m a v) ∨ (∃ m a, c = .Pml4 t m a) ∨ (∃ m a, c = .HighVSpace t m a) ∨
    (∃ R m a, c = .HighVSpace R m a ∧ t = wa R 4096#u64) ∨ (∃ l m a v, c = .Ept t l m a v)

theorem MapV.names {c : capability.Cap} {t : U64} (h : MapV c t) : NamesV c t := by
  rcases h with ⟨a, v, e⟩ | ⟨a, e⟩ | ⟨a, e⟩ | ⟨R, a, e, et⟩ | ⟨l, a, v, e⟩
  · exact Or.inl ⟨true, a, v, e⟩
  · exact Or.inr (Or.inl ⟨true, a, e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨true, a, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨R, true, a, e, et⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨l, true, a, v, e⟩)))

theorem UnmCap.names {c : capability.Cap} {p : U64} {n : Nat} (h : UnmCap c p n) : NamesV c p := by
  rcases h with ⟨-, a, v, e⟩ | ⟨-, a, v, e⟩
  · exact Or.inl ⟨false, a, v, e⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0#u64, false, a, v, e⟩)))

theorem UnmC.capA {x p : U64} {n : Nat} {s : S} (h : UnmC st x p n s) : UnmCap (capA st s x) p n := by
  rcases h with ⟨hn, a, v, e⟩ | ⟨hn, a, v, e⟩
  · exact Or.inl ⟨hn, a, v, (okinj ((capA_eq s x).symm.trans e))⟩
  · exact Or.inr ⟨hn, a, v, (okinj ((capA_eq s x).symm.trans e))⟩

/-! ## The invariant -/

/-- The heap object backing a non-kernel Stage-1 table granule.
A mapped HighVSpace names one object at its base, covering both its granules. -/
def S1GranuleH (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) (t : U64) : Prop :=
  H t = some (.other 12) ∨ ∃ R, H R = some (.other 13) ∧
    (t = R ∨ t = wa R 4096#u64) ∧ ∃ y ∈ OS, ∃ a, capA st s y = .HighVSpace R true a

variable (st) in
/-- **`valid_vs_lookup` over `Pt \ Kt` with the unmapped-object facts** (module docstring). -/
structure VsLk (H : Heap) (OS Pp Tb Te Kt : Set U64) (Lv Re bits : U64 → Nat) (s : S) : Prop where
  bk1 : ∀ t, VsReach st (PoolSet st Pp s) ∅ Lv s t → t ∈ Tb → t ∉ Kt → ∃ y ∈ OS, MapV (capA st s y) t
  bk2 : ∀ t, S2Reach st (PoolSet st Pp s) Re bits s t → t ∈ Te → ∃ y ∈ OS, MapV (capA st s y) t
  kt : ∀ t ∈ Kt, ∀ y ∈ OS, ¬ NamesV (capA st s y) t
  ex : ∀ x ∈ OS, ∀ y ∈ OS, ∀ p n, UnmCap (capA st s x) p n → ¬ MapV (capA st s y) p
  zr : ∀ x ∈ OS, ∀ p n, UnmCap (capA st s x) p n → ∀ o : U64, o.val < n → o.val % 8 = 0 → L.mem s (wa p o) = 0#u64
  /-- Object exactness for unmapped caps and reachable Stage-2 objects, and the enclosing object
  of each reachable non-kernel Stage-1 table granule. -/
  vh : (∀ x ∈ OS, ∀ p n, UnmCap (capA st s x) p n → ∃ z, n = 2 ^ z ∧ H p = some (.other z)) ∧
    (∀ t, VsReach st (PoolSet st Pp s) ∅ Lv s t → t ∈ Tb → t ∉ Kt → S1GranuleH st H OS s t) ∧
    (∀ t, S2Reach st (PoolSet st Pp s) Re bits s t → t ∈ Te → H t = some (.other (bits t)))

variable {H : Heap} {OS Pp Tb Te Kt : Set U64} {Lv Re bits : U64 → Nat} {s : S}

/-- Every mapped PageTable cap is consistent with its active ASID walk. -/
def PtFndAll (st : machine.Store S) [L : LawfulStore st] (OS Pp : Set U64) (Lv Re bits : U64 → Nat)
    (n : U64) (s : S) : Prop :=
  ∀ y ∈ OS, ∀ p asid va, capA st s y = .PageTable p true asid va →
    PtFnd st n (PoolSet st Pp s) ∅ Lv Re bits s asid va p

/-- **The Stage-2 objects in the typed heap** (module docstring; the authorised `Te`–`H` link, a case fact of the
`hvs` witness): every object of `Te` is an `other (bits p)` object of `H`, and a top-level one (`Re p + 1 = s2lv n`,
a Stage-2 root) has 13 bits (`STAGE2_VSPACE = 13`, fl4-abi consts.rs:98; objects.rs:42). -/
def TeH (H : Heap) (Te : Set U64) (Re bits : U64 → Nat) (n : U64) : Prop :=
  ∀ p ∈ Te, H p = some (.other (bits p)) ∧ (Re p + 1 = s2lv n → bits p = 13)

/-- R2's lookup and typing facts over the same active ASID pools. The Stage-2 typing retains its all-live
root set for the reserved entry clause. -/
structure S1aR2 (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS Pp Tb Hr Te Kt : Set U64)
    (Lv Re bits : U64 → Nat) (n : U64) (s : S) : Prop where
  lookup : VsLk st H OS Pp Tb Te Kt Lv Re bits s
  walk : PtFndAll st OS Pp Lv Re bits n s
  stage1 : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s
  stage2 : S2TyR st n (PoolSet st Pp s) Hr Te Re bits s
  heap : TeH H Te Re bits n

/-- The existing full typings provide the narrowed active-pool entry facts. -/
theorem S1aR2.ofTy {Hr : Set U64} {n : U64} (lookup : VsLk st H OS Pp Tb Te Kt Lv Re bits s)
    (walk : PtFndAll st OS Pp Lv Re bits n s) (vs : VsTy st (L.ksb s) Pp Tb Lv s)
    (s2 : S2Ty st n Pp Hr Te Re bits s) (heap : TeH H Te Re bits n) :
    S1aR2 st H OS Pp Tb Hr Te Kt Lv Re bits n s :=
  ⟨lookup, walk, (vsTy_entries vs).toR,
    ⟨fun p hp o ho h8 nz => s2.tag p hp.1 o ho h8 nz, s2.hi, fun p hp _ => s2.desc p hp⟩, heap⟩

/-- The lookup fact needed by PageTableUnmap at the invoked mapped cap. -/
theorem S1aR2.invoked {Hr : Set U64} {n : U64} (h : S1aR2 st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    {slot ptr asid va : U64} (hs : slot ∈ OS)
    (hc : obj.Slot.cap st slot s = ok (.PageTable ptr true asid va)) :
    PtFnd st n (PoolSet st Pp s) ∅ Lv Re bits s asid va ptr :=
  h.walk slot hs ptr asid va (okinj ((capA_eq s slot).symm.trans hc))

/-! ## The unmapped-object facts over the reachable tables -/

/-- **An unmapped cap's object is no kernel table.** -/
theorem VsLk.unmKt (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmCap (capA st s x) p n) : p ∉ Kt := fun hk => h.kt p hk x hx hu.names

/-- **An unmapped cap's object is no reachable Stage-1 table** (`UnmT` over `VsRt`, object level). -/
theorem VsLk.unmR1 (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmCap (capA st s x) p n) : p ∉ VsRt st (PoolSet st Pp s) ∅ Tb Lv s := fun ⟨ht, hr⟩ => by
  obtain ⟨y, hy, m⟩ := h.bk1 p hr ht (h.unmKt hx hu)
  exact h.ex x hx y hy p n hu m

/-- **An unmapped cap's object is no reachable Stage-2 object** (`UnmZ`'s "off `Te`" over `S2Rt`, object level). -/
theorem VsLk.unmR2 (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmCap (capA st s x) p n) : p ∉ S2Rt st (PoolSet st Pp s) Te Re bits s := fun ⟨ht, hr⟩ => by
  obtain ⟨y, hy, m⟩ := h.bk2 p hr ht
  exact h.ex x hx y hy p n hu m

/-- **An unmapped cap's object is zero** (`UnmZ`'s zero words). -/
theorem VsLk.unmZ (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmCap (capA st s x) p n) {o : U64} (ho : o.val < n) (h8 : o.val % 8 = 0) : L.mem s (wa p o) = 0#u64 :=
  h.zr x hx p n hu o ho h8

theorem VsLk.unmCR1 (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmC st x p n s) : p ∉ VsRt st (PoolSet st Pp s) ∅ Tb Lv s := h.unmR1 hx hu.capA

theorem VsLk.unmCR2 (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmC st x p n s) : p ∉ S2Rt st (PoolSet st Pp s) Te Re bits s := h.unmR2 hx hu.capA

theorem VsLk.unmCZ (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmC st x p n s) {o : U64} (ho : o.val < n) (h8 : o.val % 8 = 0) : L.mem s (wa p o) = 0#u64 :=
  h.unmZ hx hu.capA ho h8

/-! ## Word level (gen 27, S1A-a): `UnmT` / `UnmZ` over the reachable tables -/

/-- **Words of two distinct heap objects differ** (`HeapOK.disj`, `fits`). -/
theorem heap_wa_ne {p q o o' : U64} {k k' : HKind} (hH : HeapOK H) (hp : H p = some k) (hq : H q = some k')
    (hpq : p ≠ q) (ho : o.val < 2 ^ k.bits) (ho' : o'.val < 2 ^ k'.bits) : wa p o ≠ wa q o' := fun e => by
  have f1 := hH.fits p k hp
  have f2 := hH.fits q k' hq
  have d := hH.disj p k q k' hp hq hpq
  have e1 : (wa p o).val = p.val + o.val := wadd_val (by omega)
  have e2 : (wa q o').val = q.val + o'.val := wadd_val (by omega)
  have := congrArg UScalar.val e
  omega

/-- **Word-level `UnmT` over the reachable tables** (QueueS1Map's `UnmT` at `VsRt`): no word of an unmapped cap's
object is a word of a reachable Stage-1 table (`VsLk.vh` + `HeapOK.disj`; the `Kt` tables are `other 12` objects of
`H`, as in `KtH H Kt`). -/
theorem VsLk.unmT (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) (hH : HeapOK H)
    (hK : ∀ t ∈ Kt, H t = some (.other 12)) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmCap (capA st s x) p n) {o : U64} (ho : o.val < n) :
    ¬ PtW (VsRt st (PoolSet st Pp s) ∅ Tb Lv s) (wa p o) := by
  rintro ⟨q, hq, o', ho', -, e⟩
  obtain ⟨z, rfl, hp⟩ := h.vh.1 x hx p _ hu
  have exact4 (hqH : H q = some (.other 12)) : False :=
    heap_wa_ne hH hp hqH (fun eq => h.unmR1 hx hu (by rw [eq]; exact hq)) (by simpa [HKind.bits] using ho)
      (by simpa [HKind.bits] using ho') e
  by_cases hk : q ∈ Kt
  · exact exact4 (hK q hk)
  rcases h.vh.2.1 q hq.2 hq.1 hk with ordinary | ⟨R, hR, granule, y, hy, a, hc⟩
  · exact exact4 ordinary
  have diff : p ≠ R := by
    intro eq
    subst p
    exact h.ex x hx y hy R _ hu (Or.inr (Or.inr (Or.inl ⟨a, hc⟩)))
  have cover : R.val ≤ q.val ∧ q.val + 4096 ≤ R.val + 2 ^ (HKind.other 13).bits := by
    rcases granule with rfl | rfl
    · simp [HKind.bits]
    · have fit := hH.fits R _ hR
      change R.val + 8192 ≤ 2 ^ 64 at fit
      have offset : (wa R 4096#u64).val = R.val + 4096 :=
        wadd_val (by change R.val + 4096 < 2 ^ 64; omega)
      rw [offset]
      simp [HKind.bits]
  have fitP := hH.fits p _ hp
  have fitR := hH.fits R _ hR
  have disj := hH.disj p _ R _ hp hR diff
  change p.val + 2 ^ z ≤ 2 ^ 64 at fitP
  change R.val + 2 ^ (HKind.other 13).bits ≤ 2 ^ 64 at fitR
  have valueP := wadd_val (x := p) (y := o) (by omega)
  have valueQ := wadd_val (x := q) (y := o') (by omega)
  have value := congrArg UScalar.val e
  rw [valueP, valueQ] at value
  change p.val + 2 ^ z ≤ R.val ∨ R.val + 2 ^ (HKind.other 13).bits ≤ p.val at disj
  omega

/-- **Word-level `UnmZ`'s "off `Te`" over the reachable Stage-2 objects** (QueueS2Map's `UnmZ` at `S2Rt`). -/
theorem VsLk.unmTZ (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) (hH : HeapOK H) {x p : U64} {n : Nat}
    (hx : x ∈ OS) (hu : UnmCap (capA st s x) p n) {o : U64} (ho : o.val < n) :
    ¬ PtWb (S2Rt st (PoolSet st Pp s) Te Re bits s) bits (wa p o) := by
  rintro ⟨q, hq, o', ho', -, e⟩
  obtain ⟨z, rfl, hp⟩ := h.vh.1 x hx p _ hu
  have hpq : p ≠ q := fun e' => h.unmR2 hx hu (by rw [e']; exact hq)
  exact heap_wa_ne hH hp (h.vh.2.2 q hq.2 hq.1) hpq (by simpa [HKind.bits] using ho)
    (by simpa [HKind.bits] using ho') e

/-- `VsLk.unmT` in `UnmC` form. -/
theorem VsLk.unmCT (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) (hH : HeapOK H)
    (hK : ∀ t ∈ Kt, H t = some (.other 12)) {x p : U64} {n : Nat} (hx : x ∈ OS) (hu : UnmC st x p n s) {o : U64}
    (ho : o.val < n) : ¬ PtW (VsRt st (PoolSet st Pp s) ∅ Tb Lv s) (wa p o) := h.unmT hH hK hx hu.capA ho

/-- `VsLk.unmTZ` in `UnmC` form. -/
theorem VsLk.unmCTZ (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) (hH : HeapOK H) {x p : U64} {n : Nat}
    (hx : x ∈ OS) (hu : UnmC st x p n s) {o : U64} (ho : o.val < n) :
    ¬ PtWb (S2Rt st (PoolSet st Pp s) Te Re bits s) bits (wa p o) := h.unmTZ hH hx hu.capA ho

/-! ## Frame -/

/-- **Stage-1 reachability at `s'` is reachability at `s`** when the pool words and the reachable tables' words
are kept. -/
theorem VsReach.backOf {Pp' : Set U64} {s' : S} (sub : Pp' ⊆ Pp)
    (hP : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa p o) = L.mem s (wa p o))
    (hT : ∀ p, VsReach st Pp ∅ Lv s p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    {t : U64} (h : VsReach st Pp' ∅ Lv s' t) : VsReach st Pp ∅ Lv s t := by
  induction h with
  | hr hR => exact absurd hR (by simp)
  | @root0 p o hp ho h8 hne h0 =>
    rw [hP p (sub hp) o ho h8] at hne h0 ⊢
    exact .root0 (sub hp) ho h8 hne h0
  | @root2 p o hp ho h8 h2 =>
    rw [hP p (sub hp) o ho h8] at h2 ⊢
    exact .root2 (sub hp) ho h8 h2
  | @step p o _ hl ho h8 h3 ih =>
    rw [hT p ih o ho h8] at h3 ⊢
    exact .step ih hl ho h8 h3

theorem VsReach.back {s' : S}
    (hP : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa p o) = L.mem s (wa p o))
    (hT : ∀ p, VsReach st Pp ∅ Lv s p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    {t : U64} (h : VsReach st Pp ∅ Lv s' t) : VsReach st Pp ∅ Lv s t :=
  VsReach.backOf (Set.Subset.refl _) hP hT h

/-- **Stage-2 reachability at `s'` is reachability at `s`** (as `VsReach.back`). -/
theorem S2Reach.backOf {Pp' : Set U64} {s' : S} (sub : Pp' ⊆ Pp)
    (hP : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa p o) = L.mem s (wa p o))
    (hT : ∀ p, S2Reach st Pp Re bits s p → ∀ o : U64, o.val < 2 ^ bits p → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    {t : U64} (h : S2Reach st Pp' Re bits s' t) : S2Reach st Pp Re bits s t := by
  induction h with
  | @root p o hp ho h8 h1 =>
    rw [hP p (sub hp) o ho h8] at h1 ⊢
    exact .root (sub hp) ho h8 h1
  | @step p o _ hr ho h8 h3 ih =>
    rw [hT p ih o ho h8] at h3 ⊢
    exact .step ih hr ho h8 h3

theorem S2Reach.back {s' : S}
    (hP : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa p o) = L.mem s (wa p o))
    (hT : ∀ p, S2Reach st Pp Re bits s p → ∀ o : U64, o.val < 2 ^ bits p → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    {t : U64} (h : S2Reach st Pp Re bits s' t) : S2Reach st Pp Re bits s t :=
  S2Reach.backOf (Set.Subset.refl _) hP hT h

/-- Zeroing ASID table entries can only remove active pools. -/
theorem TabKeepOrZero.poolSet {s' : S} (h : TabKeepOrZero st s s') :
    PoolSet st Pp s' ⊆ PoolSet st Pp s := by
  rintro p ⟨hp, o, lo, hi, aligned, word, nz⟩
  obtain ⟨j, eq⟩ := atOff_of_off lo hi aligned
  rw [← eq] at word
  rcases h.2 j with keep | zero
  · obtain ⟨a, b, c⟩ := AtOff.v j
    exact ⟨hp, AtOff j, a, b, c, keep.symm.trans word, nz⟩
  · exact (nz (word.symm.trans zero)).elim

/-- **`VsLk` along a step keeping the caps of `OS`, the pool words, the reachable tables' words and the unmapped
objects' words** (module docstring). -/
theorem VsLk.keep {s' : S} (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) (hc : ∀ y ∈ OS, capA st s' y = capA st s y)
    (table : TabKeepOrZero st s s')
    (hP : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa p o) = L.mem s (wa p o))
    (hT1 : ∀ p, VsReach st (PoolSet st Pp s) ∅ Lv s p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    (hT2 : ∀ p, S2Reach st (PoolSet st Pp s) Re bits s p → ∀ o : U64, o.val < 2 ^ bits p → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    (hz : ∀ x ∈ OS, ∀ p n, UnmCap (capA st s x) p n → ∀ o : U64, o.val < n → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o)) :
    VsLk st H OS Pp Tb Te Kt Lv Re bits s' where
  bk1 t hr ht hk := by
    obtain ⟨y, hy, m⟩ := h.bk1 t (VsReach.backOf table.poolSet hP hT1 hr) ht hk
    exact ⟨y, hy, by rw [hc y hy]; exact m⟩
  bk2 t hr ht := by
    obtain ⟨y, hy, m⟩ := h.bk2 t (S2Reach.backOf table.poolSet hP hT2 hr) ht
    exact ⟨y, hy, by rw [hc y hy]; exact m⟩
  kt t ht y hy := by rw [hc y hy]; exact h.kt t ht y hy
  ex x hx y hy p n hu := by rw [hc y hy]; rw [hc x hx] at hu; exact h.ex x hx y hy p n hu
  zr x hx p n hu o ho h8 := by
    rw [hc x hx] at hu
    rw [hz x hx p n hu o ho h8]
    exact h.zr x hx p n hu o ho h8
  vh := ⟨fun x hx p n hu => by rw [hc x hx] at hu; exact h.vh.1 x hx p n hu,
    fun t hr ht hk => by
      rcases h.vh.2.1 t (VsReach.backOf table.poolSet hP hT1 hr) ht hk with ordinary | ⟨R, hR, granule, y, hy, a, eq⟩
      · exact Or.inl ordinary
      · exact Or.inr ⟨R, hR, granule, y, hy, a, (hc y hy).trans eq⟩,
    fun t hr ht => h.vh.2.2 t (S2Reach.backOf table.poolSet hP hT2 hr) ht⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
