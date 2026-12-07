/-
P4 (DESIGN.md §9), S4b-(4), AArch64: **the `spec` arm of `fl4ArchDecodeInvocation`** names a `VsArchInvOk`.
`fl4ArchDecodeInvocation` wraps l4v's `archDecodeInvocation` with FL4's Ext decoders; every ok outcome `.spec i` is an ok
outcome of `archDecodeInvocation` on the held cap (`archDecode_vs_ok`) or of FL4's EL1 flush decoders (`FlushShape`);
the other outcomes (`extVSpace`, `deriveSubframe`, `testAndClearAccessed`, `vcpu`) are not `.spec`.
Premises (arguments): those of `archDecode_vs_ok`, and `hs2f` for a Stage-2 frame cap's plain-view fall-through (S4c).
-/
import Fl4ProofsA64.P4.AcVsSpec5
import Fl4ProofsA64.P4.AcDecodeIrq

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

theorem extKindOfAsid_state {asid : Asid} {σ : State Unit} {k : Option ExtRootKind} {s1 : State Unit}
    (h : (k, s1) ∈ ((extKindOfAsid asid : SMonad Unit (Option ExtRootKind)) σ).1) : s1 = σ := by
  unfold extKindOfAsid at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (asidRootKind σ asid, σ) := hy1
  subst e1
  exact congrArg Prod.snd (pure_mem h1)

set_option maxHeartbeats 4000000 in
/-- **The `spec` arm of the arch decoder.** -/
theorem fl4ArchDecode_spec_ok {σ : State Unit} (hp : PasRefined aag σ) (hroot : RootAlignedA σ)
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
    {calling : Bool} {l : Fl4Label} {args : List Data} {xSlot : CapRef} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {i : ArchInvocation} {s' : State Unit}
    (hvset : ∀ {cap ex i s'}, (Except.ok i, s') ∈ ((decodeVcpuSetTcb cap ex : SEMonad Unit ArchInvocation) σ).1 →
      VsArchInvOk aag σ i)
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
  -- the leaves: a throw, a `liftME` / `returnOk` of a non-`spec` invocation, or the `spec` decoders
  have fin : ∀ {m : SEMonad Unit ArchInvocation}, (∀ {i s'}, (Except.ok i, s') ∈ (m σ).1 → VsArchInvOk aag σ i) →
      (Except.ok (Fl4ArchInvocation.spec i), s') ∈ ((NonDetE.liftME Fl4ArchInvocation.spec m : SEMonad Unit Fl4ArchInvocation) σ).1 →
      VsArchInvOk aag σ i := by
    intro m hm h
    obtain ⟨a, hb, hm'⟩ := spec_of_liftME h
    cases hb
    exact hm hm'
  have fin2 : ∀ {α : Type} {f : α → Fl4ArchInvocation} {m : SEMonad Unit α}, (∀ a, f a ≠ .spec i) →
      (Except.ok (Fl4ArchInvocation.spec i), s') ∈ ((NonDetE.liftME f m : SEMonad Unit Fl4ArchInvocation) σ).1 →
      VsArchInvOk aag σ i := by
    intro α f m hne h
    obtain ⟨a, hb, -⟩ := spec_of_liftME h
    exact absurd hb (hne a)
  have thr : ∀ {e : SyscallError},
      (Except.ok (Fl4ArchInvocation.spec i), s') ∈ ((NonDetE.throwError e : SEMonad Unit Fl4ArchInvocation) σ).1 → False :=
    fun h => absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
  cases cap with
  | ext e =>
    cases e with
    | stage2VSpaceCap a b =>
      try dsimp only at h
      exact fin2 (fun a e => by cases e) h
    | highVSpaceCap a b =>
      try dsimp only at h
      exact (thr h).elim
    | stage2FrameCap p R sz d m =>
      try dsimp only at h
      by_cases c1 : l = .ext .armPageDeriveSubframe
      · rw [if_pos c1] at h; exact fin2 (fun a e => by cases e) h
      rw [if_neg c1] at h
      by_cases c2 : l = .ext .armPageTestAndClearAccessed
      · rw [if_pos c2] at h; exact fin2 (fun a e => by cases e) h
      rw [if_neg c2] at h
      by_cases c3 : isPageFlushLabel (invocationType (specLabelWord l))
      · rw [if_pos c3] at h; exact fin2 (fun a e => by cases e) h
      rw [if_neg c3] at h
      by_cases c4 : l = archL .armPageMap ∧ args.length > 2 ∧ ex.length > 0
      · rw [if_pos c4] at h
        generalize (the ex[0]?).1 = vc at h
        split at h <;> first | exact fin2 (fun a e => by cases e) h | exact (thr h).elim
      rw [if_neg c4] at h
      by_cases c5 : l = archL .armPageUnmap
      · rw [if_pos c5] at h; have e := (returnOk_ok h).1; cases e
      rw [if_neg c5] at h
      exact fin (fun hm => hs2f _ _ _ _ _ rfl hm) h
  | frameCap p R sz d m =>
    try dsimp only at h
    by_cases c1 : l = .ext .armPageDeriveSubframe
    · rw [if_pos c1] at h; exact fin2 (fun a e => by cases e) h
    rw [if_neg c1] at h
    by_cases c2 : l = .ext .armPageTestAndClearAccessed
    · rw [if_pos c2] at h
      cases m with
      | none =>
        obtain ⟨k, s1, hk, h2⟩ := bindE_ok h
        have e := (returnOk_ok hk).2; subst e
        cases k <;> exact fin2 (fun a e => by cases e) h2
      | some av =>
        obtain ⟨asid, v⟩ := av
        obtain ⟨k, s1, hk, h2⟩ := bindE_ok h
        have e := extKindOfAsid_state (liftE_ok hk); subst e
        cases k <;> exact fin2 (fun a e => by cases e) h2
    rw [if_neg c2] at h
    by_cases c3 : isPageFlushLabel (invocationType (specLabelWord l))
    · rw [if_pos c3] at h
      cases m with
      | none =>
        obtain ⟨k, s1, hk, h2⟩ := bindE_ok h
        have e := (returnOk_ok hk).2; subst e
        cases k with
        | some _ => exact fin2 (fun a e => by cases e) h2
        | none => exact fin (fun hm => (decodeFl4FrInvFlush_shape hm).ok) h2
      | some av =>
        obtain ⟨asid, v⟩ := av
        obtain ⟨k, s1, hk, h2⟩ := bindE_ok h
        have e := extKindOfAsid_state (liftE_ok hk); subst e
        cases k with
        | some _ => exact fin2 (fun a e => by cases e) h2
        | none => exact fin (fun hm => (decodeFl4FrInvFlush_shape hm).ok) h2
    rw [if_neg c3] at h
    by_cases c4 : l = archL .armPageMap ∧ args.length > 2 ∧ ex.length > 0
    · rw [if_pos c4] at h
      generalize (the ex[0]?).1 = vc at h
      split at h <;> first | exact fin A h | exact fin2 (fun a e => by cases e) h
    rw [if_neg c4] at h
    by_cases c5 : l = archL .armPageUnmap
    · rw [if_pos c5] at h
      cases m with
      | some av =>
        obtain ⟨asid, v⟩ := av
        obtain ⟨k, s1, hk, h2⟩ := bindE_ok h
        have e := extKindOfAsid_state (liftE_ok hk); subst e
        cases k with
        | some _ => have e := (returnOk_ok h2).1; cases e
        | none => exact fin A h2
      | none => exact fin A h
    rw [if_neg c5] at h
    exact fin A h
  | pageTableCap p t m =>
    cases t with
    | vsRootPtT =>
      try dsimp only at h
      by_cases c1 : isVSpaceFlushLabel (invocationType (specLabelWord l))
      · rw [if_pos c1] at h; exact fin (fun hm => (decodeFl4VsInvFlush_shape hm).ok) h
      rw [if_neg c1] at h; exact fin A h
    | normalPtT =>
      try dsimp only at h
      by_cases c1 : l = archL .armPageTableMap ∧ args.length > 1 ∧ ex.length > 0
      · rw [if_pos c1] at h
        generalize (the ex[0]?).1 = vc at h
        split at h
        · obtain ⟨-, h2⟩ := whenE_ok h
          split at h2 <;> first | exact fin A h2 | exact fin2 (fun a e => by cases e) h2
        · exact fin A h
      rw [if_neg c1] at h
      by_cases c2 : l = archL .armPageTableUnmap
      · rw [if_pos c2] at h
        cases m with
        | some av =>
          obtain ⟨asid, v⟩ := av
          obtain ⟨k, s1, hk, h2⟩ := bindE_ok h
          have e := extKindOfAsid_state (liftE_ok hk); subst e
          cases k with
          | some _ =>
            obtain ⟨f, s2, -, h3⟩ := bindE_ok h2
            obtain ⟨-, h4⟩ := unlessE_ok h3
            have e := (returnOk_ok h4).1; cases e
          | none => exact fin A h2
        | none => exact fin A h
      rw [if_neg c2] at h
      exact fin A h
  | asidPoolCap p b =>
    try dsimp only at h
    split at h
    · by_cases c1 : l = archL .armASIDPoolAssign
      · rw [if_pos c1] at h; exact fin2 (fun a e => by cases e) h
      rw [if_neg c1] at h; exact fin A h
    · exact fin A h
  | vcpuCap v =>
    try dsimp only at h
    by_cases c1 : l = .ext .armVCPUReadState
    · rw [if_pos c1] at h; exact fin2 (fun a e => by cases e) h
    rw [if_neg c1] at h
    by_cases c2 : l = .ext .armVCPUWriteState
    · rw [if_pos c2] at h; exact fin2 (fun a e => by cases e) h
    rw [if_neg c2] at h
    by_cases c3 : l = .ext .armVCPURun
    · rw [if_pos c3] at h; exact fin2 (fun a e => by cases e) h
    rw [if_neg c3] at h
    by_cases c4 : l = archL .armVCPUReadReg
    · rw [if_pos c4] at h; exact fin2 (fun a e => by cases e) h
    rw [if_neg c4] at h
    by_cases c5 : l = archL .armVCPUWriteReg
    · rw [if_pos c5] at h; exact fin2 (fun a e => by cases e) h
    rw [if_neg c5] at h
    by_cases c6 : l = archL .armVCPUInjectIRQ
    · rw [if_pos c6] at h; exact fin2 (fun a e => by cases e) h
    rw [if_neg c6] at h
    by_cases c7 : l = archL .armVCPUAckVPPI
    · rw [if_pos c7] at h; exact fin2 (fun a e => by cases e) h
    rw [if_neg c7] at h
    by_cases c8 : l = archL .armVCPUSetTCB
    · rw [if_pos c8] at h
      obtain ⟨j, s1, hj, h2⟩ := bindE_ok h
      split at h2
      · have e := (returnOk_ok h2).1; cases e
      · have e := (returnOk_ok h2).1
        cases e
        exact hvset hj
    rw [if_neg c8] at h
    exact fin A h
  | asidControlCap =>
    try dsimp only at h
    exact fin A h
  | sgiSignalCap a b =>
    try dsimp only at h
    exact fin A h
  | smcCap a =>
    try dsimp only at h
    exact fin A h
end

end Fl4ProofsA64.P4
