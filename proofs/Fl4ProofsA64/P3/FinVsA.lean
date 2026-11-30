/-
P3 (aarch64, A64-P3 S3 gen 23, ruling 21:26Z item 2): **the S4 finaliser leaves of the VSpace caps** — FL4's
`objects::finalise_cap_object` arms `Cap::PageTable` (final, mapped: `vspace::unmap_page_table`) and `Cap::Frame`
(mapped, ASID ≠ 0: `is_ept ? ept::unmap : vspace::unmap_page`, then a final device frame's `retire_dma_frame`, an arch
step) against the spec's `fl4FinaliseCap` (`Ext/Finalise`) of their abstract caps, with **both** VSpace relations
(`VsRelA`, `ExtVsRelA`) at every outcome. The x86 counterparts are `P3/EptFinUnmap`'s `EptCore.finTblF` /
`finFrameFG` (and `P3/VsFin`'s `vs_fin` for the native tables); the `JAtZAX` lift (x86 `JAtZ.finVsJ`) is later work.

* **`FinVsA`** (the leaves' post, over FL4's unmap result `u` and the finaliser's spec run `W`): nothing changed on
  both sides (`u = ok (s, a)`, `W = {((nullCap, nullCap), σ)}`), or FL4 writes `0` at one word `slot` and then runs an
  arch step `fa` (its flush), and the spec run never fails, has an outcome, and every outcome is `(nullCap, nullCap)`
  with `VsRelA` and `ExtVsRelA` at the written memory.
* **`UnmapRelA.finVsA`** (the Stage-1 / no-root branch: `P3/ExtVsRelA`'s **`UnmapRelA.extE`** adds `ExtVsRelA` to
  `UnmapRelA`'s `SpecOkA`; `finRetA` reads `do unmap…; return (nullCap, nullCap)`'s outcomes) and
  **`ExtUnmapRelE.finVsA`** (the Stage-2 / high branches, the continuation an arch step `ArchContE`, from the `…XGE`
  tops of `P3/ExtVsTopA`).
* **`fin_ptVA`** (from `unmap_page_tableXGE`) and **`fin_frameVA`** (from `unmap_frameXGE`): the leaves.
* **`fin_pt_eqA`** / **`fin_frame_eqA`**: FL4's two arms are their unmap followed by an arch-only tail (the frame's
  `retire_dma_frame` changes only the arch state), so `FinVsA`'s store state is the arm's.

Named premises: none new (`S2IpaE` [P] of `P3/ExtVsTopA`, as the tops it reads). Lemma hypotheses as
`unmap_page_tableXE` / `unmap_frameXE` (`hK`, `hT`, `hX`, `hVa` — `VaOkE` from `JAtZA.cv` for a plain frame).
Changed statements: none (`P3/ExtVsTopA`'s `unmap_page_tableXE`, `unmap_frame_s1XE`, `unmap_frameXE` are now
corollaries of their `…XGE` forms, statements unchanged).
-/
import Fl4ProofsA64.P3.ExtVsTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- **The finaliser leaves' post** (module docstring). -/
def FinVsA (Pp Tb : Set U64) (Lv : U64 → Nat) (X Y T2 : Set U64) (Sh2 : U64 → Nat) (σ : Fl4SpecA64.State Unit)
    {S A : Type} (st : machine.Store S) [L : LawfulStore st] (s : S) (a : A) (u : Result (S × A))
    (W : Set ((Fl4SpecA64.Cap × Fl4SpecA64.Cap) × Fl4SpecA64.State Unit) × Prop) : Prop :=
  (u = ok (s, a) ∧ W = ({((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ)}, False)) ∨
    ∃ (slot : U64) (fa : Result A), u = (do let a1 ← fa; ok (L.wr s slot 0#u64, a1)) ∧ ¬ W.2 ∧ (∃ x, x ∈ W.1) ∧
      ∀ x ∈ W.1, x.1 = (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) ∧
        VsRelA Pp Tb Lv X Y (L.mem (L.wr s slot 0#u64)) (L.ksb (L.wr s slot 0#u64)) x.2 ∧
        ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem (L.wr s slot 0#u64)) x.2

/-- The outcomes of `do m; return c`. -/
theorem finRetA (m : Fl4SpecA64.SMonad Unit Unit) (c : Fl4SpecA64.Cap × Fl4SpecA64.Cap) (σ : Fl4SpecA64.State Unit) :
    ((do m; return c : Fl4SpecA64.SMonad Unit (Fl4SpecA64.Cap × Fl4SpecA64.Cap)) σ).2 = (m σ).2 ∧
    ∀ x, x ∈ ((do m; return c : Fl4SpecA64.SMonad Unit (Fl4SpecA64.Cap × Fl4SpecA64.Cap)) σ).1 ↔
      ∃ y ∈ (m σ).1, x = (c, y.2) := by
  have hp : ∀ σ' : Fl4SpecA64.State Unit,
      (pure c : Fl4SpecA64.SMonad Unit (Fl4SpecA64.Cap × Fl4SpecA64.Cap)) σ' = ({(c, σ')}, False) := fun _ => rfl
  refine ⟨?_, fun x => ?_⟩
  · simp [nd_bind_applyD, hp]
  · simp [nd_bind_applyD, hp]

/-- **The Stage-1 / no-root branch** (module docstring: `UnmapRelA.extE`). -/
theorem UnmapRelA.finVsA {A : Type} {s : S} {a : A} {fl : Result A} {u : Result (S × A)}
    {m : Fl4SpecA64.SMonad Unit Unit}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (h : UnmapRelA Pp Tb Lv X Y σ st s a fl u (m σ)) :
    FinVsA Pp Tb Lv X Y T2 Sh2 σ st s a u
      ((do m; return (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) :
        Fl4SpecA64.SMonad Unit (Fl4SpecA64.Cap × Fl4SpecA64.Cap)) σ) := by
  obtain ⟨hf, hm⟩ := finRetA m (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) σ
  rcases UnmapRelA.extE R E h with ⟨hu, hW⟩ | ⟨slot, -, hu, ⟨h1, ⟨x0, hx0⟩, h3⟩, h4⟩
  · exact Or.inl ⟨hu, by rw [nd_bind_oneD hW]; rfl⟩
  · refine Or.inr ⟨slot, fl, hu, by rw [hf]; exact h1, ⟨_, (hm _).2 ⟨x0, hx0, rfl⟩⟩, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (hm x).1 hx
    exact ⟨rfl, (h3 y hy).1, h4 y hy⟩

/-- **The Stage-2 / high branches** (module docstring). -/
theorem ExtUnmapRelE.finVsA {A : Type} {s : S} {a : A} {fk : S → Result (S × A)} (hk : ArchContE fk)
    {u : Result (S × A)} {σ1 : Fl4SpecA64.State Unit}
    (h : ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk u ({((), σ1)}, False)) :
    FinVsA Pp Tb Lv X Y T2 Sh2 σ st s a u
      ({((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ1)}, False) := by
  rcases h with ⟨hu, hW⟩ | ⟨slot, σ', hu, hW, hR, hE, -⟩
  · have e := congrArg Prod.fst hW
    simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at e
    exact Or.inl ⟨hu, by rw [e]⟩
  · have e := congrArg Prod.fst hW
    simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at e
    subst e
    obtain ⟨fa, hfa⟩ := hk (L.wr s slot 0#u64)
    refine Or.inr ⟨slot, fa, hu.trans hfa, fun h => h, ⟨_, Set.mem_singleton _⟩, fun x hx => ?_⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨rfl, hR, hE⟩

/-! ## The leaves -/

/-- **The final mapped page table cap's finaliser leaf** (module docstring). -/
theorem fin_ptVA {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (va pt : U64) :
    FinVsA Pp Tb Lv X Y T2 Sh2 σ st s a (vspace.unmap_page_table st ar s a asid va pt)
      (Fl4SpecA64.fl4FinaliseCap (Z := Unit)
        (.archObjectCap (.pageTableCap (specPtr pt) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv)))) true σ) := by
  rcases unmap_page_tableXGE R E hK hT hX hIpa h16 va pt with ⟨-, hF, hU⟩ | ⟨k, fk, -, hk, hF, hU⟩
  · rw [hF]; exact UnmapRelA.finVsA R E hU
  · rw [hF]; rw [extUnmapTable_runX] at hU; exact ExtUnmapRelE.finVsA hk.cont hU

/-- **A mapped frame cap's finaliser leaf** (module docstring; `hVa` only for a plain frame). -/
theorem fin_frameVA {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (sz : capability.FrameSize) (va pptr : U64)
    (isEpt : Bool) (hVa : isEpt = false → VaOkE va) (Rt : Fl4SpecA64.CapRights) (dev final : Bool) :
    FinVsA Pp Tb Lv X Y T2 Sh2 σ st s a
      (if isEpt then (do let i ← capability.FrameSize.bits sz; ept.unmap st ar s a asid va pptr i false)
        else vspace.unmap_page st ar s a sz asid va pptr)
      (Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (absFrameE isEpt (specPtr pptr) Rt (frameSizeOfA sz)
        dev (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ) := by
  rcases unmap_frameXGE R E hK hT hX hIpa h16 sz va pptr isEpt hVa Rt dev final with
    ⟨rfl, -, hF, hU⟩ | ⟨σ', fk, hk, hF, hU⟩
  · rw [hF, if_neg Bool.false_ne_true]; exact UnmapRelA.finVsA R E hU
  · rw [hF]; exact ExtUnmapRelE.finVsA hk.cont hU

/-! ## FL4's arms -/

/-- FL4's final mapped `Cap::PageTable` arm is its unmap. -/
theorem fin_pt_eqA {A : Type} (ar : machine.Arch A) (s : S) (a : A) (pt asid va : U64) :
    objects.finalise_cap_object st ar s a (.PageTable pt true asid va) true =
      (do let (s1, a1) ← vspace.unmap_page_table st ar s a asid va pt
          ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)) := by
  simp only [objects.finalise_cap_object, ↓reduceIte]

/-- FL4's mapped `Cap::Frame` arm (ASID ≠ 0) is its unmap followed by an arch-only tail. -/
theorem fin_frame_eqA {A : Type} (ar : machine.Arch A) (s : S) (a : A) (ptr asid va : U64)
    (sz : capability.FrameSize) (rt : U64) (dev isEpt fin : Bool) (h0 : asid ≠ 0#u64) :
    objects.finalise_cap_object st ar s a (.Frame ptr sz rt dev true isEpt asid va) fin =
      (do let (s1, a1) ← (if isEpt then (do let i ← capability.FrameSize.bits sz; ept.unmap st ar s a asid va ptr i false)
            else vspace.unmap_page st ar s a sz asid va ptr)
          if fin then
            if dev then
              let a2 ← objects.retire_dma_frame st ar s1 a1 ptr sz
              ok ((capability.Cap.Null, capability.Cap.Null), s1, a2)
            else ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)
          else ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)) := by
  have hb : (asid != 0#u64) = true := by simp [h0]
  simp only [objects.finalise_cap_object, ↓reduceIte, hb]

end

end

end Fl4ProofsA64.P3
