/-
P4 (DESIGN.md §9), S4b, AArch64: **l4v's `arch_decode_invocation` names a `VsArchInvOk`** — the `spec` arm's decode side.
Every ok outcome of `archDecodeInvocation` for a cap the subject holds satisfies `VsArchInvOk aag σ inv`, from the frame /
page-table / VSpace decoders (`AcVsSpec2–4`); SGI and SMC invocations are `True` there.

Premises (arguments): `RootAlignedA`, `lvUniq`, `hunm` (the unmapped-table facts, `UnmTblOk`), `hptal` (a mapped
page-table cap's object is aligned: `ptCapAligned_of_entry`), and what the other executors deliver: `hctl` / `hpool`
(ASID control / pool decoders, handoff `a64p9-s4b-asid.md`) and `hvcpu` (the VCPU decoder returns a VCPU invocation, S4d).
-/
import Fl4ProofsA64.P4.AcVsSpec4

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

theorem decodeSgi_vs {cap : ArchCap} {σ : State Unit} {inv : ArchInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeSgiSignalInvocation cap : SEMonad Unit ArchInvocation) σ).1) :
    VsArchInvOk aag σ inv := by
  unfold decodeSgiSignalInvocation at h
  cases cap with
  | sgiSignalCap i t => rw [(returnOk_ok h).1]; trivial
  | _ => exact (fail_no (liftE_ok h)).elim

theorem decodeSmc_vs {label : Data} {args : List Data} {cap : ArchCap} {σ : State Unit} {inv : ArchInvocation}
    {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeSmcInvocation label args cap : SEMonad Unit ArchInvocation) σ).1) :
    VsArchInvOk aag σ inv := by
  unfold decodeSmcInvocation at h
  obtain ⟨-, h1⟩ := unlessE_ok h
  obtain ⟨-, h2⟩ := unlessE_ok h1
  obtain ⟨a0, s0, -, h3⟩ := bindE_ok h2
  obtain ⟨b, sb, -, h4⟩ := bindE_ok h3
  obtain ⟨b2, sb2, -, h5⟩ := bindE_ok h4
  obtain ⟨-, h6⟩ := whenE_ok h5
  rw [(returnOk_ok h6).1]; trivial

/-- **The `spec` arm's decode side.** -/
theorem archDecode_vs_ok {σ : State Unit} (hp : PasRefined aag σ) (hroot : RootAlignedA σ)
    (lvUniq : ∀ q sh sh', VsReach σ q sh → VsReach σ q sh' → sh = sh')
    (hunm : ∀ cte p, HeldAt aag σ cte (.archObjectCap (.pageTableCap p .normalPtT none)) → UnmTblOk σ p)
    (hptal : ∀ cte p t a v, HeldAt aag σ cte (.archObjectCap (.pageTableCap p t (some (a, v)))) → isAligned p (ptBits t))
    (hctl : ∀ {label args cte ex inv s'}, HeldAt aag σ cte (.archObjectCap .asidControlCap) →
      (∀ c ∈ ex, HeldAt aag σ c.2 c.1) →
      (Except.ok inv, s') ∈ ((decodeAsidControlInvocation label args cte .asidControlCap ex : SEMonad Unit ArchInvocation) σ).1 →
      VsArchInvOk aag σ inv)
    (hpool : ∀ {label args cte p b ex inv s'}, HeldAt aag σ cte (.archObjectCap (.asidPoolCap p b)) →
      (∀ c ∈ ex, HeldAt aag σ c.2 c.1) →
      (Except.ok inv, s') ∈ ((decodeAsidPoolInvocation label args cte (.asidPoolCap p b) ex : SEMonad Unit ArchInvocation) σ).1 →
      VsArchInvOk aag σ inv)
    (hvcpu : ∀ {label args v ex inv s'},
      (Except.ok inv, s') ∈ ((decodeVcpuInvocation label args (.vcpuCap v) ex : SEMonad Unit ArchInvocation) σ).1 →
      VsArchInvOk aag σ inv)
    {label : Data} {args : List Data} {xSlot : CapRef} {cte : CslotPtr} {cap : ArchCap} {ex : List (Cap × CslotPtr)}
    {inv : ArchInvocation} {s' : State Unit} (hc : HeldAt aag σ cte (.archObjectCap cap))
    (hex : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (h : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xSlot cte cap ex : SEMonad Unit ArchInvocation) σ).1) :
    VsArchInvOk aag σ inv := by
  unfold archDecodeInvocation at h
  cases cap with
  | pageTableCap p t m =>
    cases t with
    | vsRootPtT =>
      dsimp only at h
      unfold decodeVspaceInvocation at h
      by_cases hf : isVSpaceFlushLabel (invocationType label)
      · rw [if_pos hf] at h
        exact (decodeVsInvFlush_shape h).ok
      · rw [if_neg hf] at h
        exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
    | normalPtT =>
      dsimp only at h
      rcases decodePageTableInvocation_cases h with e | e
      · rw [e]
        refine ⟨⟨hc.own, hc.cap⟩, fun hm => ?_⟩
        cases m with
        | none => exact absurd rfl hm
        | some av => obtain ⟨a, v⟩ := av; exact hptal cte p _ a v hc
      · exact ptMap_ok hp hroot hunm hc (fun p' t' m' h => by cases h; rfl) hex e
  | frameCap p R sz d m =>
    dsimp only at h
    rcases decodeFrameInvocation_cases h with e | ⟨q, e⟩ | ⟨t, s, en, ps, sp, a, e⟩ | e
    · rw [e]; exact ⟨hc.own, hc.cap⟩
    · rw [e]; trivial
    · rw [e]; trivial
    · exact frameMap_ok hp hroot lvUniq hc hex e
  | asidControlCap => exact hctl hc hex h
  | asidPoolCap p b => exact hpool hc hex h
  | vcpuCap v => exact hvcpu h
  | sgiSignalCap i t => exact decodeSgi_vs h
  | smcCap b => exact decodeSmc_vs h
  | ext e => exact (fail_no (liftE_ok h)).elim

end

end Fl4ProofsA64.P4
