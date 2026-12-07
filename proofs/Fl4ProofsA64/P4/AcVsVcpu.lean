/-
P4 (DESIGN.md §9), S4f, AArch64: **the VCPU decoders return VCPU invocations** (`hvcpu`/`hvset` of `fl4ArchDecode_spec_ok`).
`VsArchInvOk` of an `invokeVCPU` is `True` (the VSpace proof needs nothing of it), so what the `spec` arm needs of l4v's
`decode_vcpu_invocation` is only its shape: every ok outcome is an `invokeVCPU`. No premise.
-/
import Fl4ProofsA64.P4.AcVsSpec6

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- A VCPU invocation. -/
def IsVcpuInv : ArchInvocation → Prop
  | .invokeVCPU _ => True
  | _ => False

theorem IsVcpuInv.ok {σ : State Unit} {inv : ArchInvocation} (h : IsVcpuInv inv) : VsArchInvOk aag σ inv := by
  cases inv <;> first | trivial | exact h.elim

private theorem thrE {α : Type} {σ : State Unit} {e : SyscallError} {a : α} {s' : State Unit} :
    (Except.ok a, s') ∈ ((NonDetE.throwError e : SEMonad Unit α) σ).1 → False :=
  fun h => absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)

theorem decodeVcpuSetTcb_shape {cap : ArchCap} {ex : List (Cap × CslotPtr)} {σ : State Unit} {inv : ArchInvocation}
    {s' : State Unit} (h : (Except.ok inv, s') ∈ ((decodeVcpuSetTcb cap ex : SEMonad Unit ArchInvocation) σ).1) :
    IsVcpuInv inv := by
  unfold decodeVcpuSetTcb at h
  cases cap <;> try exact (thrE h).elim
  cases ex with
  | nil => exact (thrE h).elim
  | cons f _ =>
    obtain ⟨c, sl⟩ := f
    cases c <;> try exact (thrE h).elim
    rw [(returnOk_ok h).1]; trivial

theorem decodeVcpuReadRegister_shape {args : List Word} {cap : ArchCap} {σ : State Unit} {inv : ArchInvocation}
    {s' : State Unit} (h : (Except.ok inv, s') ∈ ((decodeVcpuReadRegister args cap : SEMonad Unit ArchInvocation) σ).1) :
    IsVcpuInv inv := by
  unfold decodeVcpuReadRegister at h
  cases args with
  | nil => exact (thrE h).elim
  | cons r _ =>
    cases cap <;> try exact (thrE h).elim
    dsimp only at h
    split_ifs at h
    · exact (thrE h).elim
    · rw [(returnOk_ok h).1]; trivial

theorem decodeVcpuWriteRegister_shape {args : List Word} {cap : ArchCap} {σ : State Unit} {inv : ArchInvocation}
    {s' : State Unit} (h : (Except.ok inv, s') ∈ ((decodeVcpuWriteRegister args cap : SEMonad Unit ArchInvocation) σ).1) :
    IsVcpuInv inv := by
  unfold decodeVcpuWriteRegister at h
  cases args with
  | nil => exact (thrE h).elim
  | cons r t =>
    cases t with
    | nil => exact (thrE h).elim
    | cons v _ =>
      cases cap <;> try exact (thrE h).elim
      dsimp only at h
      split_ifs at h
      · exact (thrE h).elim
      · rw [(returnOk_ok h).1]; trivial

theorem decodeVcpuInjectIrq_shape {args : List Word} {cap : ArchCap} {σ : State Unit} {inv : ArchInvocation}
    {s' : State Unit} (h : (Except.ok inv, s') ∈ ((decodeVcpuInjectIrq args cap : SEMonad Unit ArchInvocation) σ).1) :
    IsVcpuInv inv := by
  unfold decodeVcpuInjectIrq at h
  cases args with
  | nil => exact (thrE h).elim
  | cons r _ =>
    cases cap <;> try exact (thrE h).elim
    dsimp only at h
    obtain ⟨a1, s1, -, h1⟩ := bindE_ok h
    obtain ⟨a2, s2, -, h2⟩ := bindE_ok h1
    obtain ⟨a3, s3, -, h3⟩ := bindE_ok h2
    obtain ⟨a4, s4, -, h4⟩ := bindE_ok h3
    obtain ⟨a5, s5, -, h5⟩ := bindE_ok h4
    obtain ⟨a6, s6, -, h6⟩ := bindE_ok h5
    obtain ⟨a7, s7, -, h7⟩ := bindE_ok h6
    obtain ⟨a8, s8, -, h8⟩ := bindE_ok h7
    obtain ⟨-, h9⟩ := whenE_ok h8
    obtain ⟨a10, s10, -, h10⟩ := bindE_ok h9
    rw [(returnOk_ok h10).1]; trivial

theorem decodeVcpuAckVppi_shape {args : List Word} {cap : ArchCap} {σ : State Unit} {inv : ArchInvocation}
    {s' : State Unit} (h : (Except.ok inv, s') ∈ ((decodeVcpuAckVppi args cap : SEMonad Unit ArchInvocation) σ).1) :
    IsVcpuInv inv := by
  unfold decodeVcpuAckVppi at h
  cases args with
  | nil => exact (thrE h).elim
  | cons r _ =>
    cases cap <;> try exact (thrE h).elim
    dsimp only at h
    obtain ⟨a1, s1, -, h1⟩ := bindE_ok h
    cases hv : irqVppiEventIndex (ucast irqLen r) with
    | none => rw [hv] at h1; exact (thrE h1).elim
    | some v => rw [hv] at h1; rw [(returnOk_ok h1).1]; trivial

/-- **`decode_vcpu_invocation` returns a VCPU invocation.** -/
theorem decodeVcpuInvocation_shape {label : Word} {args : List Word} {cap : ArchCap} {ex : List (Cap × CslotPtr)}
    {σ : State Unit} {inv : ArchInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeVcpuInvocation label args cap ex : SEMonad Unit ArchInvocation) σ).1) :
    IsVcpuInv inv := by
  unfold decodeVcpuInvocation at h
  cases cap <;> try exact (thrE h).elim
  dsimp only at h
  generalize invocationType label = t at h
  rcases t with g | a
  · dsimp only at h; exact (thrE h).elim
  · cases a <;> dsimp only at h <;> first | exact decodeVcpuSetTcb_shape h | exact decodeVcpuReadRegister_shape h | exact decodeVcpuWriteRegister_shape h | exact decodeVcpuInjectIrq_shape h | exact decodeVcpuAckVppi_shape h | exact (thrE h).elim

/-- **The `spec` arm of the arch decoder**, with the VCPU decoders discharged (`fl4ArchDecode_spec_ok`). -/
theorem fl4ArchDecode_spec_ok' {σ : State Unit} (hp : PasRefined aag σ) (hroot : RootAlignedA σ)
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
    {calling : Bool} {l : Fl4Label} {args : List Data} {xSlot : CapRef} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {i : ArchInvocation} {s' : State Unit}
    (hc : HeldAt aag σ cte (.archObjectCap cap)) (hex : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (h : (Except.ok (Fl4ArchInvocation.spec i), s') ∈
      ((fl4ArchDecodeInvocation calling l args xSlot cte cap ex : SEMonad Unit Fl4ArchInvocation) σ).1) :
    VsArchInvOk aag σ i :=
  fl4ArchDecode_spec_ok hp hroot lvUniq hunm hptal hctl hpool (fun h => (decodeVcpuInvocation_shape h).ok)
    (fun h => (decodeVcpuSetTcb_shape h).ok) hc hex h

end

end Fl4ProofsA64.P4
