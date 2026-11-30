/-
# P2 (AArch64, A64-P3 gen 10, stage S1b): the restated `PlaceA.ks` is satisfiable with the globals in `H.omega`

The a64 line's gen 135 (`bxi_heapKsOff_false`) found `EntryInvA.bxi` (`BXI` at `H.omega`, whose `SgOK.ksΩ` puts every
aligned kernel-global word `ksb + o`, `o < 223488`, into `H.omega`) and the old `PlaceA.ks` (no heap object meets
`[ksb, ksb + 788736)`) jointly unsatisfiable. The Architect's ruling of 02:37Z restates `PlaceA.ks` to x86_64's
`JKern.hks` / `JKern.hksIn` shape (`P2/S1bLay.lean`: `ks` for the non-`other` kinds, `ksIn` letting `other` objects
lie inside the globals `[ksb, ksb + 223488)` or the ASID table `[ksb + 772352, ksb + 773376)`). This module is the
ruled non-vacuity check of the S1b half:

* **`ksTiles kb`**: the heap of 256-byte `other` objects tiling both static regions from a 256-aligned `kb`
  (`223488 = 873 · 256`, `772352 = 3017 · 256`, `1024 = 4 · 256`).
* **`placeA_nonvacuous`**: at any state whose kernel base is 256-aligned and whose block does not wrap, `ksTiles`
  satisfies `HeapOK`, the whole `PlaceA` (with `OS = U = Pp = ∅`), `SgOK.ksΩ`'s shape at `H.omega` (every aligned
  global word is an `H.omega` word) and `omegaUb_eq`'s `hT` (every ASID-table word is an `H.omega` word) — the
  conjunction gen 135 proved false under the old `ks`.

Scope (not FL4-derivable here): a full `EntryInvA` witness needs a store state carrying `BXI` (the scheduler queues,
nodes, SCs), which this abstract-store module cannot build; the a64 line does the P1 half (`HeapOK ∧ BXI H.omega ∧
VrOK H.omega ∧ HeapKsOff`) on its restated `HeapKsOff`. The slot, user and pool fields hold here vacuously; at a
reachable state `slotKs` is a64's `IrqStApart` (widened to offset 0 and the table), `UbA.ksU` its untyped placement.

No named premise.
-/
import Fl4ProofsA64.P2.S1bLay
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

noncomputable section

/-- **The static tiles** (module docstring): a 256-byte `other` object at every 256-aligned offset of the globals
and of the ASID table. -/
def ksTiles (kb : U64) : Heap := fun p =>
  if ((kb.val ≤ p.val ∧ p.val < kb.val + 223488) ∨ (kb.val + 772352 ≤ p.val ∧ p.val < kb.val + 773376)) ∧
    (p.val - kb.val) % 256 = 0 then some (.other 8) else none

theorem ksTiles_some {kb p : U64} {k : HKind} (h : ksTiles kb p = some k) :
    (((kb.val ≤ p.val ∧ p.val < kb.val + 223488) ∨ (kb.val + 772352 ≤ p.val ∧ p.val < kb.val + 773376)) ∧
      (p.val - kb.val) % 256 = 0) ∧ k = .other 8 := by
  unfold ksTiles at h
  by_cases hc : ((kb.val ≤ p.val ∧ p.val < kb.val + 223488) ∨
      (kb.val + 772352 ≤ p.val ∧ p.val < kb.val + 773376)) ∧ (p.val - kb.val) % 256 = 0
  · rw [if_pos hc] at h
    exact ⟨hc, (Option.some.inj h).symm⟩
  · rw [if_neg hc] at h
    cases h

theorem ksTiles_two8 : (2 : Nat) ^ 8 = 256 := by norm_num

/-- **`ksTiles` is a typed heap.** -/
theorem ksTiles_heapOK {kb : U64} (ha : kb.val % 256 = 0) (hw : kb.val + 788736 ≤ 2 ^ 64) :
    HeapOK (ksTiles kb) where
  align p k hp := by
    obtain ⟨hc, rfl⟩ := ksTiles_some hp
    show p.val % 2 ^ 8 = 0
    rw [ksTiles_two8]; omega
  fits p k hp := by
    obtain ⟨hc, rfl⟩ := ksTiles_some hp
    show p.val + 2 ^ 8 ≤ 2 ^ 64
    rw [ksTiles_two8]; omega
  lt64 p k hp := by
    obtain ⟨-, rfl⟩ := ksTiles_some hp
    show 8 < 64
    omega
  scmin p z hp := by
    obtain ⟨-, e⟩ := ksTiles_some hp
    cases e
  disj p k q k' hp hq hne := by
    obtain ⟨hc, rfl⟩ := ksTiles_some hp
    obtain ⟨hc', rfl⟩ := ksTiles_some hq
    have hv : p.val ≠ q.val := fun e => hne (UScalar.eq_of_val_eq e)
    show p.val + 2 ^ 8 ≤ q.val ∨ q.val + 2 ^ 8 ≤ p.val
    rw [ksTiles_two8]; omega

/-- An aligned word of either static region is an `H.omega` word of `ksTiles`. -/
theorem ksTiles_mem {kb b : U64} (hw : kb.val + 788736 ≤ 2 ^ 64) (hb8 : b.val % 8 = 0)
    (hin : (kb.val ≤ b.val ∧ b.val < kb.val + 223488) ∨ (kb.val + 772352 ≤ b.val ∧ b.val < kb.val + 773376)) :
    b ∈ (ksTiles kb).omega := by
  let p : U64 := ⟨BitVec.ofNat 64 (kb.val + (b.val - kb.val) / 256 * 256)⟩
  have hpv : p.val = kb.val + (b.val - kb.val) / 256 * 256 := by
    show (BitVec.ofNat 64 (kb.val + (b.val - kb.val) / 256 * 256)).toNat = _
    simp only [BitVec.toNat_ofNat]
    omega
  have hc : ((kb.val ≤ p.val ∧ p.val < kb.val + 223488) ∨ (kb.val + 772352 ≤ p.val ∧ p.val < kb.val + 773376)) ∧
      (p.val - kb.val) % 256 = 0 := by
    rw [hpv]; omega
  refine ⟨hb8, p, .other 8, ?_, Or.inr (Or.inr (Or.inl ⟨8, rfl⟩)), ?_⟩
  · unfold ksTiles
    rw [if_pos hc]
  · show p.val ≤ b.val ∧ b.val < p.val + 2 ^ 8
    rw [ksTiles_two8, hpv]
    omega

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The non-vacuity check** (module docstring): `HeapOK`, `PlaceA` (gen 10 shape), the globals and the ASID table
in `H.omega`, jointly. -/
theorem placeA_nonvacuous (s : S) (ha : (L.ksb s).val % 256 = 0) (hw : (L.ksb s).val + 788736 ≤ 2 ^ 64) :
    ∃ H : Heap, HeapOK H ∧ PlaceA st H ∅ ∅ ∅ s ∧
      (∀ o : U64, o.val < 223488 → o.val % 8 = 0 → core.num.U64.wrapping_add (L.ksb s) o ∈ H.omega) ∧
      ∀ hi : U64, hi.val < 128 → atAF (L.ksb s) hi ∈ H.omega := by
  refine ⟨ksTiles (L.ksb s), ksTiles_heapOK ha hw, ?_, fun o ho h8 => ?_, fun hi hhi => ?_⟩
  · exact
      { ks := fun p k hp hk => absurd (ksTiles_some hp).2 (hk 8)
        ksIn := fun p z hp => by
          obtain ⟨hc, e⟩ := ksTiles_some hp
          cases e
          rw [ksTiles_two8]
          omega
        slotKs := fun x hx => absurd hx (Set.notMem_empty x)
        slot := fun x hx => absurd hx (Set.notMem_empty x)
        tslot := fun t ht => absurd (ksTiles_some ht).2 (by intro e; cases e)
        userKs := fun b hb => absurd hb (Set.notMem_empty b)
        userNt := fun b hb => absurd hb (Set.notMem_empty b)
        pool := fun p hp => absurd hp (Set.notMem_empty p)
        poolNS := fun p hp => absurd hp (Set.notMem_empty p)
        poolU := fun p hp => absurd hp (Set.notMem_empty p) }
  · have hv := ks_off_val hw (o := o) (by omega)
    have h8' := ha
    exact ksTiles_mem hw (by rw [hv]; omega) (Or.inl ⟨by rw [hv]; omega, by rw [hv]; omega⟩)
  · have hv := atAF_val hw hhi
    exact ksTiles_mem hw (by rw [hv]; omega) (Or.inr ⟨by rw [hv]; omega, by rw [hv]; omega⟩)

end

end

end Fl4ProofsA64.P2.S1b
