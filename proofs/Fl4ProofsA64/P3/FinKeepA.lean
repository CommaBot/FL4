/-
P3 (aarch64, A64-P3 S3 gen 28, ruling 23:55Z item 4, first part): **the generic keepers of the carried invariants**
— `FinInvA` (gen 27, `P3/FinDefsA`) across steps that rewrite caps in place without changing what finality reads,
and the standalone **`PtCapInA`** (the mapped page-table caps name relation tables; ruling Q2, `hp` of
`pt_unmap_decJA` / `pt_unmapS1_decJA`). The x86 counterparts are `P3/FinKeep`'s `FinM.of_same` / `KTyped.of_types`
and `EptCore.capTbl`.

* **`CapFinEqA c c'`**: `c` and `c'` agree on everything `FinMA` reads — the abstract cap's generic references
  (`genObjRefs ∘ absCapA`), the object key `okeyA`, `isZbA`, `isFrameA`. **`CapFinEqA.frameA`** /
  **`CapFinEqA.ptA`**: an unmap's cap write (`Frame … false false 0 0`, `PageTable … false 0 0`) is `CapFinEqA` to
  the cap it replaces (FL4's in-place `set_cap` keeps the object; ruling Q3's "in-place `set_cap` updating mapped
  ASID / vaddr keeps `okeyA`").
* **`FinMA.of_capEqA`**: `FinMA` over the same chains is kept when every chain member's cap is `CapFinEqA` to its
  old one. **`KTypedA.of_typesA`**: `KTypedA` is kept by a spec step whose CNodes and TCBs were already CNodes (same
  radix) and TCBs. **`FinInvA.of_keepA`**: the two together.
* **`PtCapInA Z mem`**: every relation slot holding a mapped `PageTable ptr true asid va` has `ptr ∈ Z.S1` at depth
  ≥ 1 or `ptr ∈ Z.T2`. **`PtCapInA.hpA`** gives `hp` at the invoked slot; **`PtCapInA.of_capsA`** keeps it across a
  step whose slot caps are unchanged or are no mapped page-table cap (the unmap tops' writes).

Not a [J] premise and not in `JEntA` / `JAtZA` (ruling 23:55Z: bundling waits for the S3 + IPC + MCS join). No named
premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.FinDefsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

/-! ## `FinInvA` -/

/-- **Two caps agree on what finality reads** (module docstring). -/
def CapFinEqA (c c' : capability.Cap) : Prop :=
  Fl4SpecA64.genObjRefs (absCapA c) = Fl4SpecA64.genObjRefs (absCapA c') ∧ okeyA c = okeyA c' ∧
    isZbA c = isZbA c' ∧ isFrameA c = isFrameA c'

theorem CapFinEqA.refl (c : capability.Cap) : CapFinEqA c c := ⟨rfl, rfl, rfl, rfl⟩

/-- An unmapped frame cap against the frame cap it replaces. -/
theorem CapFinEqA.frameA (p rt asid va : U64) (sz : capability.FrameSize) (d m e : Bool) :
    CapFinEqA (.Frame p sz rt d false false 0#u64 0#u64) (.Frame p sz rt d m e asid va) :=
  ⟨Set.ext fun r => by rw [genObjRefs_absA, genObjRefs_absA]; exact Iff.rfl, rfl, rfl, rfl⟩

/-- An unmapped page-table cap against the page-table cap it replaces. -/
theorem CapFinEqA.ptA (p asid va : U64) (m : Bool) :
    CapFinEqA (.PageTable p false 0#u64 0#u64) (.PageTable p m asid va) :=
  ⟨Set.ext fun r => by rw [genObjRefs_absA, genObjRefs_absA]; exact Iff.rfl, rfl, rfl, rfl⟩

/-- **`FinMA` across in-place cap rewrites that finality does not see** (module docstring). -/
theorem FinMA.of_capEqA {mem mem' : U64 → U64} {G : List (List U64)} (h : FinMA mem G)
    (he : ∀ y ∈ G.flatten, CapFinEqA (capAtA mem' y) (capAtA mem y)) : FinMA mem' G := by
  have hO : ∀ x ∈ G.flatten, ∀ y ∈ G.flatten, OvlA (absCapA (capAtA mem' x)) (absCapA (capAtA mem' y)) ↔
      OvlA (absCapA (capAtA mem x)) (absCapA (capAtA mem y)) := fun x hx y hy => by
    unfold OvlA; rw [(he x hx).1, (he y hy).1]
  have hm : ∀ ch ∈ G, ∀ x ∈ ch, x ∈ G.flatten := fun ch hch x hx => List.mem_flatten.2 ⟨ch, hch, hx⟩
  refine ⟨fun ch1 h1 ch2 h2 x hx y hy ho => h.conn ch1 h1 ch2 h2 x hx y hy
      ((hO x (hm _ h1 _ hx) y (hm _ h2 _ hy)).1 ho), ?_, ?_, ?_⟩
  · intro ch hch i j k y z y' hy hz hy' hij hjk hk hn hnf
    have ey := (he y (hm _ hch _ (List.mem_of_getElem? hy))).2.1
    have ez := (he z (hm _ hch _ (List.mem_of_getElem? hz))).2.1
    have ey' := (he y' (hm _ hch _ (List.mem_of_getElem? hy'))).2.1
    rw [ey, ey'] at hk
    rw [ey] at hn hnf
    rw [ez, ey]
    exact h.chunk ch hch i j k y z y' hy hz hy' hij hjk hk hn hnf
  · intro x hx y hy hne ho hzx hzy hfr
    rw [(he x hx).2.1, (he y hy).2.1]
    refine h.key x hx y hy hne ((hO x hx y hy).1 ho) ?_ ?_ ?_
    · rw [← (he x hx).2.2.1]; exact hzx
    · rw [← (he y hy).2.2.1]; exact hzy
    · rw [← (he x hx).2.2.2, ← (he y hy).2.2.2]; exact hfr
  · intro x hx y hy hne hz ho
    exact h.zfin x hx y hy hne (by rw [← (he x hx).2.2.1]; exact hz) ((hO x hx y hy).1 ho)

/-- **`KTypedA` across a spec step that keeps the CNodes' radixes and the TCBs' kind** (module docstring). -/
theorem KTypedA.of_typesA {th : TypedHeapA} {σ σ' : Fl4SpecA64.State Unit} (h : KTypedA th σ)
    (hc : ∀ o r cs, σ'.kheap o = some (.cnode r cs) → ∃ cs0, σ.kheap o = some (.cnode r cs0))
    (ht : ∀ o t, σ'.kheap o = some (.tcb t) → ∃ t0, σ.kheap o = some (.tcb t0)) : KTypedA th σ' :=
  ⟨fun o r cs e => by obtain ⟨cs0, e0⟩ := hc o r cs e; exact h.cn o r cs0 e0,
   fun o t e => by obtain ⟨t0, e0⟩ := ht o t e; exact h.tc o t0 e0⟩

/-- **`FinInvA` kept** (module docstring). -/
theorem FinInvA.of_keepA {th : TypedHeapA} {mem mem' : U64 → U64} {σ σ' : Fl4SpecA64.State Unit} {G : MdbGhostA}
    (h : FinInvA th mem σ G)
    (hc : ∀ o r cs, σ'.kheap o = some (.cnode r cs) → ∃ cs0, σ.kheap o = some (.cnode r cs0))
    (ht : ∀ o t, σ'.kheap o = some (.tcb t) → ∃ t0, σ.kheap o = some (.tcb t0))
    (he : ∀ y ∈ G.chains.flatten, CapFinEqA (capAtA mem' y) (capAtA mem y)) : FinInvA th mem' σ' G :=
  ⟨h.kt.of_typesA hc ht, h.fm.of_capEqA he⟩

/-! ## `PtCapInA` -/

/-- **The mapped page-table caps name relation tables** (module docstring; x86 `EptCore.capTbl`). -/
def PtCapInA (Z : XSetsA) (mem : U64 → U64) : Prop :=
  ∀ y, IsSlotA Z.th y → ∀ ptr asid va : U64, capAtA mem y = .PageTable ptr true asid va →
    (ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr) ∨ ptr ∈ Z.T2

/-- `hp` at the invoked slot. -/
theorem PtCapInA.hpA {Z : XSetsA} {mem : U64 → U64} (h : PtCapInA Z mem) {cte : Fl4SpecA64.CslotPtr} {kb : U64}
    (hP : PlaceA Z.th kb) (hab : AbsSlotA Z.th cte) {ptr asid va : U64}
    (hcap : capAtA mem (cslotAddrA cte) = .PageTable ptr true asid va) :
    (ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr) ∨ ptr ∈ Z.T2 :=
  h _ (hab.isSlot hP) ptr asid va hcap

/-- **`PtCapInA` across a step whose slot caps are unchanged or no mapped page-table cap** (module docstring). -/
theorem PtCapInA.of_capsA {Z Z' : XSetsA} {mem mem' : U64 → U64} (h : PtCapInA Z mem) (hth : Z'.th = Z.th)
    (hS : ∀ p, p ∈ Z.S1 ∧ 1 ≤ Z.Lv p → p ∈ Z'.S1 ∧ 1 ≤ Z'.Lv p) (hT : ∀ p ∈ Z.T2, p ∈ Z'.T2)
    (hc : ∀ y, IsSlotA Z.th y → capAtA mem' y = capAtA mem y ∨ ∀ ptr asid va, capAtA mem' y ≠ .PageTable ptr true asid va) :
    PtCapInA Z' mem' := by
  intro y hy ptr asid va e
  rw [hth] at hy
  rcases hc y hy with h1 | h1
  · rw [h1] at e
    rcases h y hy ptr asid va e with h2 | h2
    · exact Or.inl (hS _ h2)
    · exact Or.inr (hT _ h2)
  · exact (h1 ptr asid va e).elim

end

end Fl4ProofsA64.P3
