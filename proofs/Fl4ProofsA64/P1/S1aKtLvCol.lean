/-
P1 (aarch64, A64-S1A gen 41): the kernel-table levels column `S1aHiK` (module `S1aKtLvCol`; not the gen-40 module `S1aHiK`) (Architect ruling D3, form C, 2026-12-03).

A tag-2 ASIDPool Assign makes the kernel TTBR1 tables `Kt` and the new root's header reachable; R2 types only reachable
tables, so the levels of those tables are carried here, witness-free, at the platform levels `KLv` of `[P] KTab`:

* `S1aHiK st OS Kt KLv s`: (kt) a table descriptor in a `Kt` table above level 3 names a `Kt` table one level down;
  (hdr) a table descriptor in a header word `R + o` (`o < 4088`) of a live HighVSpace cap names a `Kt` table at level 1.
* `S1aHiKeep st OS OS' Kt s s'`: every descriptor of a `Kt` or old-header word at `s'` is that word at `s`, and every
  HighVSpace cap of `OS'` at `s'` is one of `OS` at `s` with the same root. `S1aHiK.keep`.
* `EdgeKeepOn`: the word half, from a `VsZ` step (`EdgeKeepOn.ofVsZ`) over R2's footprint.

Named premises: none. New definitions and theorems only.
-/
import Fl4ProofsA64.P1.S1aStepR2A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {OS OS' Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64}

/-- The table descriptor target of a word. -/
def kChild (v : U64) : U64 := wa (v &&& vspace.ADDR_MASK) layout.PPTR_BASE

variable (st) in
/-- **The kernel-table levels column** (module docstring). -/
structure S1aHiK (OS Kt : Set U64) (KLv : U64 → Nat) (s : S) : Prop where
  kt : ∀ t ∈ Kt, KLv t < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (L.mem s (wa t o) &&& 3#u64) = 3#u64 →
    kChild (L.mem s (wa t o)) ∈ Kt ∧ KLv (kChild (L.mem s (wa t o))) = KLv t + 1
  hdr : ∀ y ∈ OS, ∀ R m a, capA st s y = .HighVSpace R m a → ∀ o : U64, o.val < 4088 → o.val % 8 = 0 →
    (L.mem s (wa R o) &&& 3#u64) = 3#u64 → kChild (L.mem s (wa R o)) ∈ Kt ∧ KLv (kChild (L.mem s (wa R o))) = 1

variable (st) in
/-- The `Kt` words and the header words of the live HighVSpace roots of `OS` at `s`. -/
def KtHdrW (OS Kt : Set U64) (s : S) (b : U64) : Prop :=
  (∃ t ∈ Kt, ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa t o) ∨
    (∃ R ∈ HvRt st OS s, ∃ o : U64, o.val < 4088 ∧ o.val % 8 = 0 ∧ b = wa R o)

variable (st) in
/-- Every word of `F` holding a table descriptor at `s'` held one at `s`, to the same table. -/
def EdgeKeepOn (F : U64 → Prop) (s s' : S) : Prop :=
  ∀ b, F b → (L.mem s' b &&& 3#u64) = 3#u64 →
    (L.mem s b &&& 3#u64) = 3#u64 ∧ kChild (L.mem s' b) = kChild (L.mem s b)

variable (st) in
/-- **The step relation keeping `S1aHiK`** (module docstring). -/
def S1aHiKeep (OS OS' Kt : Set U64) (s s' : S) : Prop :=
  EdgeKeepOn st (KtHdrW st OS Kt s) s s' ∧
    ∀ y ∈ OS', ∀ R m a, capA st s' y = .HighVSpace R m a → R ∈ HvRt st OS s

/-- **`S1aHiK` along a keeping step.** -/
theorem S1aHiK.keep {s s' : S} (h : S1aHiK st OS Kt KLv s) (k : S1aHiKeep st OS OS' Kt s s') :
    S1aHiK st OS' Kt KLv s' := by
  refine ⟨fun t ht hl o ho h8 e => ?_, fun y hy R m a c o ho h8 e => ?_⟩
  · obtain ⟨e0, w⟩ := k.1 _ (Or.inl ⟨t, ht, o, ho, h8, rfl⟩) e
    rw [w]
    exact h.kt t ht hl o ho h8 e0
  · obtain ⟨y0, hy0, m0, a0, c0⟩ := k.2 y hy R m a c
    obtain ⟨e0, w⟩ := k.1 _ (Or.inr ⟨R, ⟨y0, hy0, m0, a0, c0⟩, o, ho, h8, rfl⟩) e
    rw [w]
    exact h.hdr y0 hy0 R m0 a0 c0 o ho h8 e0

theorem EdgeKeepOn.mono {F G : U64 → Prop} {s s' : S} (h : EdgeKeepOn st G s s') (sub : ∀ b, F b → G b) :
    EdgeKeepOn st F s s' := fun b hb e => h b (sub b hb) e

theorem EdgeKeepOn.refl (F : U64 → Prop) (s : S) : EdgeKeepOn st F s s := fun _ _ e => ⟨e, rfl⟩

theorem EdgeKeepOn.trans {F : U64 → Prop} {s1 s2 s3 : S} (h1 : EdgeKeepOn st F s1 s2) (h2 : EdgeKeepOn st F s2 s3) :
    EdgeKeepOn st F s1 s3 := fun b hb e => by
  obtain ⟨e2, c2⟩ := h2 b hb e
  obtain ⟨e1, c1⟩ := h1 b hb e2
  exact ⟨e1, c2.trans c1⟩

/-- A word kept whenever it holds a descriptor keeps the descriptor. -/
theorem EdgeKeepOn.ofKept {F : U64 → Prop} {s s' : S}
    (h : ∀ b, F b → (L.mem s' b &&& 3#u64) = 3#u64 → L.mem s' b = L.mem s b) : EdgeKeepOn st F s s' :=
  fun b hb e => by have w := h b hb e; rw [w] at e ⊢; exact ⟨e, rfl⟩

/-- **The column's words are R2 footprint words.** -/
theorem S1aR2.ktHdrW {s : S} (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) {b : U64}
    (hb : KtHdrW st OS Kt s b) : PtW Pt b := by
  rcases hb with ⟨t, ht, o, ho, h8, rfl⟩ | ⟨r, hr, o, ho, h8, rfl⟩
  · exact ⟨t, R.place.tables (R.kernelTables.1 ht), o, ho, h8, rfl⟩
  · have hr' : r ∈ Hr := R.highRoots ▸ hr
    exact ⟨r, R.place.tables (R.place.high.sub hr'), o, by omega, h8, rfl⟩

/-- **A `VsZ` step over R2's footprint keeps every descriptor of the column's words.** -/
theorem EdgeKeepOn.ofVsZ {s s' : S} (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (z : VsZ st (L.ksb s) Pt s s') : EdgeKeepOn st (KtHdrW st OS Kt s) s s' := by
  refine EdgeKeepOn.ofKept fun b hb e => ?_
  rcases z b (Or.inl (R.ktHdrW hb)) with k | k
  · exact k
  · rw [k] at e; exact absurd e (by decide)

/-- **A `VsKeep` step keeps them.** -/
theorem EdgeKeepOn.ofVsKeep {s s' : S} (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (k : VsKeep st (L.ksb s) Pt s s') : EdgeKeepOn st (KtHdrW st OS Kt s) s s' :=
  EdgeKeepOn.ofVsZ R k.vsz

/-- **The root half from `ArmQIAt` and `HiCap511`.** -/
theorem ArmQIAt.hiRoots {Cs Vc : Set U64} {ia ie : Nat} {s s' : S} (h : ArmQIAt st H Cs OS Vc ia ie s s')
    (h0 : HiCap511 st OS s) : ∀ y ∈ OS, ∀ R m a, capA st s' y = .HighVSpace R m a → R ∈ HvRt st OS s :=
  fun y hy R m a c => (h.hiCapP h0 y hy R m a c).1

end Fl4ProofsA64.P1.W7.R.ST
