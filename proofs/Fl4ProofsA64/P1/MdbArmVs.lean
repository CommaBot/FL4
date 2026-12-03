/-
P1 (aarch64, A64-S1A gen 27, Architect 20:56Z ruling item S1A-b (i)): **the memory-frame clause for `ArmQIAt`**
(designed once, for R2's `VsLk` and R3's `HiCap511` / `hvs` / `TeH` / `KtOut`; the field itself is added to MdbPoolA's
`ArmQIAt` in gen 28, once every producer proves it — adding it now would leave the unconverted producers red).

`ArmQIAt` has no ghost VSpace set, so the clause quantifies over every `(Ub, Pt)` that the decode's state places
(`VrOK` at the decode's state block base, with `FrUb`: every non-device frame of an `OS` cap has its words in
`Ub`). S1A instantiates it at its own `DelIn` `(Ub, Pt)` (`DelIn.del.vr`, `DelIn.fu`). The words it speaks of are
`VsR kb Pt`: every page-table / root / pool word of `Pt` (the reachable tables, every `HighVSpace` root's
`R + 4088` word and the ASID pools are `Pt` objects) and the ASID-table words `AsW`.

* **`VsWr st OS kb s0 s b`** (the exact VSpace edit records; all of them read the arm's end `s`, the cap sources
  read the decode's state `s0`):
  * `zero` — the word is `0` at `s` (Page / PageTable Unmap's clear, PageTable Unmap's `zero(ptr, 4096)`, the
    deletion family's finalisers);
  * `af` — the word differs from `s0` at most in the access flag `D_AF = 1 <<< 10` (TestAndClearAccessed's
    `fetch_and(pte, !D_AF)`, vspace.rs:970);
  * `leaf` — the word's output address (`vspace.ADDR_MASK` or `ept.ADDR_MASK`, from `PPTR_BASE`, **`DescTo`**) is
    the object of a `Frame` cap of `OS` at `s0` (Page Map, Stage 1, high and Stage 2);
  * `tab` — the word's output address is an object `q` that an `OS` slot held as an unmapped `PageTable` / `Ept`
    cap at `s0` and holds as the mapped cap at `s` (PageTable Map, Stage 1, high and Stage 2);
  * `pool` — an ASID-table word `AsW kb b` naming the object of an `AsidPool` cap of `OS` at `s`, whose 4 KiB are
    zero at `s` (ASIDControl MakePool: `clear_free`, then `set_asid_table`).
* **`ArmVs st H OS Vc s0 s`** (the clause): the block base kept, and for every placed `(Ub, Pt)` every `VsR` word
  kept or a `VsWr` word. Non-VSpace arms prove the first disjunct throughout (**`ArmVsK`**, `ArmVsK.toVs`); the
  consumer reads it by **`ArmVs.get`** / **`ArmVsK.vsKeep`** (instantiated `VsKeep`).
* Algebra for the producers: **`ArmVs.refl`**, **`ArmVsK.refl`**, **`ArmVsK.trans`**, **`ArmVsK.ofW`** (a footprint
  missing every placed `VsR` word, the shape of every non-VSpace arm), **`ArmVsK.ofWA`** (its `¬ AsW` / `¬ PtW`
  halves apart), **`ArmVs.keepL`** (a keeping step with
  `OSKeep` before a VSpace step: the restart), **`ArmVs.keepR`** (one after it: the reply).

Named premises: none. Case facts: none (definitions and their algebra).
-/
import Fl4ProofsA64.P1.MdbPtCapA
import Fl4ProofsA64.P1.MdbFrUb
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {H : Heap} {OS Vc : Set U64}

/-! ## The clause -/

/-- **A descriptor's output address is `q`** (Stage-1 or Stage-2 address mask, from `PPTR_BASE`). -/
def DescTo (v q : U64) : Prop :=
  wa (v &&& vspace.ADDR_MASK) layout.PPTR_BASE = q ∨ wa (v &&& ept.ADDR_MASK) layout.PPTR_BASE = q

variable (st) in
/-- **The exact VSpace edit records** of a `VsR` word `b` from `s0` to `s` (module docstring). -/
def VsWr (OS : Set U64) (kb : U64) (s0 s : S) (b : U64) : Prop :=
  L.mem s b = 0#u64 ∨
  (L.mem s b ||| 1024#u64) = (L.mem s0 b ||| 1024#u64) ∨
  (∃ y ∈ OS, ∃ p sz r d m e a v, capA st s0 y = .Frame p sz r d m e a v ∧ DescTo (L.mem s b) p) ∨
  (∃ y ∈ OS, ∃ q, ((∃ a v, capA st s0 y = .PageTable q false a v) ∧ (∃ a v, capA st s y = .PageTable q true a v) ∨
      ∃ l, (∃ a v, capA st s0 y = .Ept q l false a v) ∧ (∃ a v, capA st s y = .Ept q l true a v)) ∧
    DescTo (L.mem s b) q) ∨
  (AsW kb b ∧ ∃ y ∈ OS, ∃ base, capA st s y = .AsidPool (L.mem s b) base ∧
    ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa (L.mem s b) o) = 0#u64)

variable (st) in
/-- **The memory-frame clause** (module docstring): every placed `VsR` word kept or a `VsWr` word. -/
def ArmVs (H : Heap) (OS Vc : Set U64) (s0 s : S) : Prop :=
  L.ksb s = L.ksb s0 ∧ ∀ Ub Pt, VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt → FrUb st Ub OS s0 →
    ∀ b, VsR (L.ksb s0) Pt b → L.mem s b = L.mem s0 b ∨ VsWr st OS (L.ksb s0) s0 s b

variable (st) in
/-- **The keeping form** (the non-VSpace arms): every placed `VsR` word kept. -/
def ArmVsK (H : Heap) (OS Vc : Set U64) (s0 s : S) : Prop :=
  L.ksb s = L.ksb s0 ∧ ∀ Ub Pt, VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt → FrUb st Ub OS s0 →
    VsKeep st (L.ksb s0) Pt s0 s

/-! ## Consumers -/

/-- **The clause at a placed `(Ub, Pt)`.** -/
theorem ArmVs.get {s0 s : S} (h : ArmVs st H OS Vc s0 s) {Ub Pt : Set U64}
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hf : FrUb st Ub OS s0) {b : U64}
    (hb : VsR (L.ksb s0) Pt b) : L.mem s b = L.mem s0 b ∨ VsWr st OS (L.ksb s0) s0 s b :=
  h.2 Ub Pt hvr hf b hb

/-- **The keeping form at a placed `(Ub, Pt)`**: a `VsKeep` step. -/
theorem ArmVsK.vsKeep {s0 s : S} (h : ArmVsK st H OS Vc s0 s) {Ub Pt : Set U64}
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hf : FrUb st Ub OS s0) :
    VsKeep st (L.ksb s0) Pt s0 s :=
  h.2 Ub Pt hvr hf

/-! ## Producers -/

theorem ArmVsK.toVs {s0 s : S} (h : ArmVsK st H OS Vc s0 s) : ArmVs st H OS Vc s0 s :=
  ⟨h.1, fun Ub Pt hvr hf b hb => Or.inl (h.2 Ub Pt hvr hf b hb)⟩

theorem ArmVsK.refl (s : S) : ArmVsK st H OS Vc s s := ⟨rfl, fun _ _ _ _ => VsKeep.refl s⟩

theorem ArmVs.refl (s : S) : ArmVs st H OS Vc s s := (ArmVsK.refl s).toVs

/-- Two keeping steps, the second with the caps of `OS` (so the placement carries). -/
theorem ArmVsK.trans {s1 s2 s3 : S} (h1 : ArmVsK st H OS Vc s1 s2) (k : OSKeep st OS s1 s2)
    (h2 : ArmVsK st H OS Vc s2 s3) : ArmVsK st H OS Vc s1 s3 := by
  refine ⟨h2.1.trans h1.1, fun Ub Pt hvr hf => ?_⟩
  have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s2) Pt := by rw [h1.1]; exact hvr
  have k2 := h2.2 Ub Pt hvr2 (CapInv.keepO hf k)
  rw [h1.1] at k2
  exact (h1.2 Ub Pt hvr hf).trans k2

/-- **A footprint missing every placed `VsR` word** is a keeping step (`VsKeep.of_w`, `VrOK.al`). -/
theorem ArmVsK.ofW {s0 s : S} {W : U64 → Prop} (w : WritesIn st s0 s W)
    (hW : ∀ Ub Pt, VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt → FrUb st Ub OS s0 →
      ∀ b, W b → ¬ VsR (L.ksb s0) Pt b) : ArmVsK st H OS Vc s0 s :=
  ⟨w.1, fun Ub Pt hvr hf => VsKeep.of_w hvr.al w fun b hb hw => hW Ub Pt hvr hf b hw hb⟩

/-- **`ofW` with the two halves of `VsR` apart**: the footprint's `¬ AsW` (state-independent of the placement) and
its `¬ PtW` at every placement. -/
theorem ArmVsK.ofWA {s0 s : S} {W : U64 → Prop} (w : WritesIn st s0 s W)
    (hA : ∀ b, W b → ¬ AsW (L.ksb s0) b)
    (hP : ∀ Ub Pt, VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt → FrUb st Ub OS s0 →
      ∀ b, W b → ¬ PtW Pt b) : ArmVsK st H OS Vc s0 s :=
  ArmVsK.ofW w fun Ub Pt hvr hf b hw hv => hv.elim (hP Ub Pt hvr hf b hw) (hA b hw)

/-- `VsWr` read back through a step keeping the caps of `OS` before it and the `VsR` word itself. -/
theorem VsWr.keepL {kb b : U64} {s0 s1 s : S} (k : OSKeep st OS s0 s1) (hb : L.mem s1 b = L.mem s0 b)
    (h : VsWr st OS kb s1 s b) : VsWr st OS kb s0 s b := by
  rcases h with h | h | ⟨y, hy, p, sz, r, d, m, e, a, v, hc, ht⟩ | ⟨y, hy, q, hq, ht⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by rw [h, hb]))
  · exact Or.inr (Or.inr (Or.inl ⟨y, hy, p, sz, r, d, m, e, a, v, by rw [← k.capA hy]; exact hc, ht⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, q, ?_, ht⟩)))
    rw [← k.capA hy]; exact hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- **A keeping step with the caps of `OS`, then a VSpace step** (the caller's restart, then the arm's write). -/
theorem ArmVs.keepL {s0 s1 s : S} (h1 : ArmVsK st H OS Vc s0 s1) (k : OSKeep st OS s0 s1)
    (h2 : ArmVs st H OS Vc s1 s) : ArmVs st H OS Vc s0 s := by
  refine ⟨h2.1.trans h1.1, fun Ub Pt hvr hf b hb => ?_⟩
  have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s1) Pt := by rw [h1.1]; exact hvr
  have e1 := h1.2 Ub Pt hvr hf b hb
  rw [← h1.1] at hb
  rcases h2.2 Ub Pt hvr1 (CapInv.keepO hf k) b hb with e | w
  · exact Or.inl (e.trans e1)
  · rw [h1.1] at w
    exact Or.inr (w.keepL k e1)

/-- `VsWr` carried through a later step keeping the caps of `OS`, the `VsR` word and the words of every pool
named by an `AsidPool` cap of `OS`. -/
theorem VsWr.keepR {kb b : U64} {s0 s s' : S} (k : OSKeep st OS s s') (hb : L.mem s' b = L.mem s b)
    (hP : ∀ y ∈ OS, ∀ p base, capA st s y = .AsidPool p base → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    (h : VsWr st OS kb s0 s b) : VsWr st OS kb s0 s' b := by
  rcases h with h | h | ⟨y, hy, p, sz, r, d, m, e, a, v, hc, ht⟩ | ⟨y, hy, q, hq, ht⟩ | ⟨ha, y, hy, base, hc, hz⟩
  · exact Or.inl (by rw [hb, h])
  · exact Or.inr (Or.inl (by rw [hb, h]))
  · exact Or.inr (Or.inr (Or.inl ⟨y, hy, p, sz, r, d, m, e, a, v, hc, by rw [hb]; exact ht⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, q, ?_, by rw [hb]; exact ht⟩)))
    rw [k.capA hy]; exact hq
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, y, hy, base, by rw [k.capA hy, hb]; exact hc, fun o ho h8 => ?_⟩)))
    rw [hb, hP y hy _ base hc o ho h8]
    exact hz o ho h8

/-- **A VSpace step, then a keeping step with the caps of `OS` and the named pools' words** (the reply). The keeping
step is stated at the decode's placement (`hk`), as every footprint argument is. -/
theorem ArmVs.keepR {s0 s s' : S} (h1 : ArmVs st H OS Vc s0 s) (k : OSKeep st OS s s')
    (hk : L.ksb s' = L.ksb s)
    (h2 : ∀ Ub Pt, VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt → FrUb st Ub OS s0 →
      VsKeep st (L.ksb s0) Pt s s')
    (hP : ∀ y ∈ OS, ∀ p base, capA st s y = .AsidPool p base → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o)) : ArmVs st H OS Vc s0 s' := by
  refine ⟨hk.trans h1.1, fun Ub Pt hvr hf b hb => ?_⟩
  have e2 := h2 Ub Pt hvr hf b hb
  rcases h1.2 Ub Pt hvr hf b hb with e | w
  · exact Or.inl (e2.trans e)
  · exact Or.inr (w.keepR k e2 hP)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
