/-
P4 (DESIGN.md §9), S4b-(4), AArch64: **the `spec` arm of `fl4ArchDecodeInvocation`** names a `VsArchInvOk`.
`fl4ArchDecodeInvocation` wraps l4v's `archDecodeInvocation` with FL4's Ext decoders; every ok outcome `.spec i` is an ok
outcome of `archDecodeInvocation` on the held cap (`archDecode_vs_ok`) or of FL4's EL1 flush decoders (`FlushShape`);
the other outcomes (`extVSpace`, `deriveSubframe`, `testAndClearAccessed`, `vcpu`) are not `.spec`.
Premises (arguments): those of `archDecode_vs_ok`, and `hs2f` for a Stage-2 frame cap's plain-view fall-through (S4c).
-/
import Fl4ProofsA64.P4.AcVsSpec5

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- Peel an outcome of `liftME f` into an inner outcome (`f ≠ spec` constructors never give `.spec`). -/
theorem spec_of_liftME {α : Type} {σ : State Unit} {f : α → Fl4ArchInvocation} {m : SEMonad Unit α}
    {i : ArchInvocation} {s' : State Unit}
    (h : (Except.ok (Fl4ArchInvocation.spec i), s') ∈ ((NonDetE.liftME f m : SEMonad Unit Fl4ArchInvocation) σ).1) :
    ∃ a, f a = .spec i ∧ (Except.ok a, s') ∈ (m σ).1 := by
  obtain ⟨a, hb, hm⟩ := liftME_ok h
  exact ⟨a, hb.symm, hm⟩

/-- **The `spec` arm of the arch decoder.** -/
theorem fl4ArchDecode_spec_ok {σ : State Unit} (hp : PasRefined aag σ) (hroot : RootAlignedA σ)
    (lvUniq : ∀ q sh sh', VsReach σ q sh → VsReach σ q sh' → sh = sh')
    (hunm : ∀ cte p, HeldAt aag σ cte (.archObjectCap (.pageTableCap p .normalPtT none)) → UnmTblOk σ p)
    (hptal : ∀ cte p t a v, HeldAt aag σ cte (.archObjectCap (.pageTableCap p t (some (a, v)))) → isAligned p (ptBits t))
    (hctl : ∀ {label args cte ex inv s'},
      (Except.ok inv, s') ∈ ((decodeAsidControlInvocation label args cte .asidControlCap ex : SEMonad Unit ArchInvocation) σ).1 →
      VsArchInvOk aag σ inv)
    (hpool : ∀ {label args cte p b ex inv s'},
      (Except.ok inv, s') ∈ ((decodeAsidPoolInvocation label args cte (.asidPoolCap p b) ex : SEMonad Unit ArchInvocation) σ).1 →
      VsArchInvOk aag σ inv)
    (hvcpu : ∀ {label args v ex inv s'},
      (Except.ok inv, s') ∈ ((decodeVcpuInvocation label args (.vcpuCap v) ex : SEMonad Unit ArchInvocation) σ).1 →
      VsArchInvOk aag σ inv)
    {calling : Bool} {l : Fl4Label} {args : List Data} {xSlot : CapRef} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {i : ArchInvocation} {s' : State Unit}
    (hs2f : ∀ p R sz d m, cap = .ext (.stage2FrameCap p R sz d m) →
      ∀ {i s'}, (Except.ok i, s') ∈ ((archDecodeInvocation (specLabelWord l) args xSlot cte (.frameCap p R sz d m) ex :
        SEMonad Unit ArchInvocation) σ).1 → VsArchInvOk aag σ i)
    (hc : HeldAt aag σ cte (.archObjectCap cap)) (hex : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (h : (Except.ok (Fl4ArchInvocation.spec i), s') ∈
      ((fl4ArchDecodeInvocation calling l args xSlot cte cap ex : SEMonad Unit Fl4ArchInvocation) σ).1) :
    VsArchInvOk aag σ i := by
  have A : ∀ {i s'}, (Except.ok i, s') ∈ ((archDecodeInvocation (specLabelWord l) args xSlot cte cap ex :
      SEMonad Unit ArchInvocation) σ).1 → VsArchInvOk aag σ i :=
    fun hm => archDecode_vs_ok hp hroot lvUniq hunm hptal hctl hpool hvcpu hc hex hm
  unfold fl4ArchDecodeInvocation at h
  dsimp only at h
  sorry

end

end Fl4ProofsA64.P4
