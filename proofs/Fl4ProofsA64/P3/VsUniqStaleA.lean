/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, RO3): **the core of `ptUnmapT2Stale`** — the unmap of a mapped Stage-2 table
`ptr ∈ Z.T2` whose ASID names no Stage-2 root (kind `none`, a deleted ASID, or `stage1`).

* `S2RootOfAsidA.kind`: a Stage-2 root installed at `asid` makes `asidRootKind σ asid = some .stage2`;
* `VsUniqA.no_reach_stale`: **no reachable valid table descriptor names `ptr`**, from `VsUniqA.t2` (every such
  descriptor would be on the walk of a Stage-2 root installed at the cap's ASID) and the ASID's kind;
* `VsUniqA.hno_stale`: the same in the dirty-bit form of `JStage3A.ptUnmapT2A`'s `hno5` (entries at `T2 \ {ptr}`).

This replaced the arm premise `hUniq` (`PtUniqT2A`) for the stale case (the non-stale case: `VsUnmapWalkS2A`). No named premise. New module.
-/
import Fl4ProofsA64.P3.ExtVsTopA
import Fl4ProofsA64.P3.VsUniqT2ShrinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

section stale
variable {th : TypedHeapA} {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {ksb : U64}
  {σ : Fl4SpecA64.State Unit}

theorem S2RootOfAsidA.kind (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) {asid r : U64}
    (h : S2RootOfAsidA Pp X σ asid r) :
    Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage2 := by
  obtain ⟨hr, p, f, h0, hp, htab, hk, hf⟩ := h
  have hv : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = some (specPtr r) := by
    rw [vspaceForAsid_posA h0, specVsA_eqA htab hk, hf]
    rfl
  rw [asidRootKind_ofE hv]
  obtain ⟨es, hes, -⟩ := E.s2root r hr
  have : Fl4SpecA64.rootKindAt σ (specPtr r) = .stage2 := by
    simp [Fl4SpecA64.rootKindAt, Fl4SpecA64.extObjAt, hes]
  rw [this]

/-- **No reachable valid table descriptor names the table of a stale mapped cap.** -/
theorem VsUniqA.no_reach_stale (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ)
    {y ptr asid va : U64} (hy : IsSlotA th y) (hcap : capAtA mem y = .PageTable ptr true asid va) (hT : ptr ∈ T2)
    (hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) :
    ∀ w, S2EntryA Pp X T2 Sh2 mem σ w → (mem w &&& 3#u64) = 3#u64 → dTabA (mem w) ≠ ptr := by
  intro w hw h3 hd
  obtain ⟨r, hr, -⟩ := U.t2 y hy ptr asid va hcap hT w hw h3 hd
  have := hr.kind E
  rcases hk with h | h <;> rw [this] at h <;> cases h

/-- The same in the form of `JStage3A.ptUnmapT2A`'s `hno5` (entries of the shrunk table set, dirty bits). -/
theorem VsUniqA.hno_stale (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ)
    {y ptr asid va : U64} (hy : IsSlotA th y) (hcap : capAtA mem y = .PageTable ptr true asid va) (hT : ptr ∈ T2)
    (hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) :
    ∀ w, S2EntryA Pp X (T2 \ {ptr}) Sh2 mem σ w → dBitA (mem w) 0 = true → dBitA (mem w) 1 = true →
      dTabA (mem w) ≠ ptr := fun w hw hb0 hb1 =>
  U.no_reach_stale E hy hcap hT hk w (hw.mono (T2 := T2) (fun _ (h : _ ∈ T2 \ {ptr}) => h.1)) ((and3_bits_sh _).2 ⟨hb0, hb1⟩)

end stale

end

end Fl4ProofsA64.P3
