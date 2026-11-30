/-
P1 (aarch64, A64-S1A gen 26): **R2 — `valid_vs_lookup` over `Pt \ Kt` and the unmapped-object facts over the
reachable tables** (Architect ruling for gen 26; §167's B3; handoff gens 24–26).

l4v's `valid_vs_lookup` ("a table reachable from a live ASID-pool entry is live and backed by a mapped cap") in
S1A's ghost terms, with the reachability of QueueReach (`VsReach` from the pools with no extra roots, `S2Reach`):

* **`MapV c t`** (`c` names `t` as a mapped VSpace table: a mapped `PageTable`, an assigned `Pml4` (`ROOT_S1`) or
  `HighVSpace` (`ROOT_HIGH`) root, the own level-1 table `R + 4096` of an assigned `HighVSpace R`, a mapped `Ept`),
  **`NamesV c t`** (any VSpace cap naming `t`, mapped or not; `MapV.names`, `UnmCap.names`).
* **`VsLk st OS Pp Tb Te Kt Lv Re bits s`** (record, the R2 invariant):
  `bk1` every Stage-1 table reachable from the pools `Pp` that is a `Tb` table **outside `Kt`** is backed by a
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

Preservation across the arms (every VSpace arm, MakePool, Assign, Retype, the deletion family) is the remaining R2
work (handoff gen 26: sizing and order). Named premises: none. Case facts: none (`VsLk` is the invariant record).
-/
import Fl4ProofsA64.P1.S1aKTab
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

variable (st) in
/-- **`valid_vs_lookup` over `Pt \ Kt` with the unmapped-object facts** (module docstring). -/
structure VsLk (OS Pp Tb Te Kt : Set U64) (Lv Re bits : U64 → Nat) (s : S) : Prop where
  bk1 : ∀ t, VsReach st Pp ∅ Lv s t → t ∈ Tb → t ∉ Kt → ∃ y ∈ OS, MapV (capA st s y) t
  bk2 : ∀ t, S2Reach st Pp Re bits s t → t ∈ Te → ∃ y ∈ OS, MapV (capA st s y) t
  kt : ∀ t ∈ Kt, ∀ y ∈ OS, ¬ NamesV (capA st s y) t
  ex : ∀ x ∈ OS, ∀ y ∈ OS, ∀ p n, UnmCap (capA st s x) p n → ¬ MapV (capA st s y) p
  zr : ∀ x ∈ OS, ∀ p n, UnmCap (capA st s x) p n → ∀ o : U64, o.val < n → o.val % 8 = 0 → L.mem s (wa p o) = 0#u64

variable {OS Pp Tb Te Kt : Set U64} {Lv Re bits : U64 → Nat} {s : S}

/-! ## The unmapped-object facts over the reachable tables -/

/-- **An unmapped cap's object is no kernel table.** -/
theorem VsLk.unmKt (h : VsLk st OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmCap (capA st s x) p n) : p ∉ Kt := fun hk => h.kt p hk x hx hu.names

/-- **An unmapped cap's object is no reachable Stage-1 table** (`UnmT` over `VsRt`, object level). -/
theorem VsLk.unmR1 (h : VsLk st OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmCap (capA st s x) p n) : p ∉ VsRt st Pp ∅ Tb Lv s := fun ⟨ht, hr⟩ => by
  obtain ⟨y, hy, m⟩ := h.bk1 p hr ht (h.unmKt hx hu)
  exact h.ex x hx y hy p n hu m

/-- **An unmapped cap's object is no reachable Stage-2 object** (`UnmZ`'s "off `Te`" over `S2Rt`, object level). -/
theorem VsLk.unmR2 (h : VsLk st OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmCap (capA st s x) p n) : p ∉ S2Rt st Pp Te Re bits s := fun ⟨ht, hr⟩ => by
  obtain ⟨y, hy, m⟩ := h.bk2 p hr ht
  exact h.ex x hx y hy p n hu m

/-- **An unmapped cap's object is zero** (`UnmZ`'s zero words). -/
theorem VsLk.unmZ (h : VsLk st OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmCap (capA st s x) p n) {o : U64} (ho : o.val < n) (h8 : o.val % 8 = 0) : L.mem s (wa p o) = 0#u64 :=
  h.zr x hx p n hu o ho h8

theorem VsLk.unmCR1 (h : VsLk st OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmC st x p n s) : p ∉ VsRt st Pp ∅ Tb Lv s := h.unmR1 hx hu.capA

theorem VsLk.unmCR2 (h : VsLk st OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmC st x p n s) : p ∉ S2Rt st Pp Te Re bits s := h.unmR2 hx hu.capA

theorem VsLk.unmCZ (h : VsLk st OS Pp Tb Te Kt Lv Re bits s) {x p : U64} {n : Nat} (hx : x ∈ OS)
    (hu : UnmC st x p n s) {o : U64} (ho : o.val < n) (h8 : o.val % 8 = 0) : L.mem s (wa p o) = 0#u64 :=
  h.unmZ hx hu.capA ho h8

/-! ## Frame -/

/-- **Stage-1 reachability at `s'` is reachability at `s`** when the pool words and the reachable tables' words
are kept. -/
theorem VsReach.back {s' : S}
    (hP : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa p o) = L.mem s (wa p o))
    (hT : ∀ p, VsReach st Pp ∅ Lv s p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    {t : U64} (h : VsReach st Pp ∅ Lv s' t) : VsReach st Pp ∅ Lv s t := by
  induction h with
  | hr hR => exact absurd hR (by simp)
  | @root0 p o hp ho h8 hne h0 =>
    rw [hP p hp o ho h8] at hne h0 ⊢
    exact .root0 hp ho h8 hne h0
  | @root2 p o hp ho h8 h2 =>
    rw [hP p hp o ho h8] at h2 ⊢
    exact .root2 hp ho h8 h2
  | @step p o _ hl ho h8 h3 ih =>
    rw [hT p ih o ho h8] at h3 ⊢
    exact .step ih hl ho h8 h3

/-- **Stage-2 reachability at `s'` is reachability at `s`** (as `VsReach.back`). -/
theorem S2Reach.back {s' : S}
    (hP : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa p o) = L.mem s (wa p o))
    (hT : ∀ p, S2Reach st Pp Re bits s p → ∀ o : U64, o.val < 2 ^ bits p → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    {t : U64} (h : S2Reach st Pp Re bits s' t) : S2Reach st Pp Re bits s t := by
  induction h with
  | @root p o hp ho h8 h1 =>
    rw [hP p hp o ho h8] at h1 ⊢
    exact .root hp ho h8 h1
  | @step p o _ hr ho h8 h3 ih =>
    rw [hT p ih o ho h8] at h3 ⊢
    exact .step ih hr ho h8 h3

/-- **`VsLk` along a step keeping the caps of `OS`, the pool words, the reachable tables' words and the unmapped
objects' words** (module docstring). -/
theorem VsLk.keep {s' : S} (h : VsLk st OS Pp Tb Te Kt Lv Re bits s) (hc : ∀ y ∈ OS, capA st s' y = capA st s y)
    (hP : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa p o) = L.mem s (wa p o))
    (hT1 : ∀ p, VsReach st Pp ∅ Lv s p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    (hT2 : ∀ p, S2Reach st Pp Re bits s p → ∀ o : U64, o.val < 2 ^ bits p → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    (hz : ∀ x ∈ OS, ∀ p n, UnmCap (capA st s x) p n → ∀ o : U64, o.val < n → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o)) :
    VsLk st OS Pp Tb Te Kt Lv Re bits s' where
  bk1 t hr ht hk := by
    obtain ⟨y, hy, m⟩ := h.bk1 t (VsReach.back hP hT1 hr) ht hk
    exact ⟨y, hy, by rw [hc y hy]; exact m⟩
  bk2 t hr ht := by
    obtain ⟨y, hy, m⟩ := h.bk2 t (S2Reach.back hP hT2 hr) ht
    exact ⟨y, hy, by rw [hc y hy]; exact m⟩
  kt t ht y hy := by rw [hc y hy]; exact h.kt t ht y hy
  ex x hx y hy p n hu := by rw [hc y hy]; rw [hc x hx] at hu; exact h.ex x hx y hy p n hu
  zr x hx p n hu o ho h8 := by
    rw [hc x hx] at hu
    rw [hz x hx p n hu o ho h8]
    exact h.zr x hx p n hu o ho h8

end ST
end R
end W7

end

end Fl4ProofsA64.P1
