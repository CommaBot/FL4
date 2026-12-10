/-
P4 (DESIGN.md §9), confidentiality **C9: from the architecture decoder's outcome to the C8 and C9 arms**.

`c8Pre_of_archDecode`: the five non-VCPU C8 arms need nothing of the decode (four preconditions are `True`); the SMC arm
keeps the single-state premise `SmcOne smcR args σ`.
`c9Pre_of_archDecode`: the four register/IRQ VCPU arms (`VcPre aag vr`) of a successful `decodeVcpuInvocation` through a held VCPU cap
`v`: the invoked `vr` is `v` (`VcOwn`), owned by the subject, and the VCPU object exists.

`setTCB` is excluded (`h4`): its precondition includes the state facts `v4b_Pre`, which the decoder does not give.

Premises: **[S] `hv`**, the held VCPU cap's object exists (`vcpuAt σ v`): a state-validity invariant gap (a type-invariant
fact the entry record does not carry), not a platform axiom; `PasRefined`. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchDecBridge
import Fl4ProofsA64.P4.ConfHandleInvC8
import Fl4ProofsA64.P4.ConfHandleInvC9
import Fl4ProofsA64.P4.ConfResolve

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- **C8: the five non-VCPU arms' `c8Pre`** (the SMC arm from `SmcOne`). -/
theorem c8Pre_of_archDecode {smcR : EightTuple Word → EightTuple Word} {σ : State DetExt}
    (hsmc : ∀ args, SmcOne smcR args σ) {i : ArchInvocation} {P : State DetExt → Prop}
    (hP : c8Pre smcR (.invokeArchObject i) = some P) : P σ := by
  unfold c8Pre at hP
  split at hP <;> first | (cases hP; done) | (obtain rfl := Option.some.inj hP)
  all_goals first | trivial | exact hsmc _

/-- A VCPU invocation addresses the VCPU of the cap it was decoded from. -/
def VcOwn (v : ObjRef) : ArchInvocation → Prop
  | .invokeVCPU (.vcpuReadRegister vr _) | .invokeVCPU (.vcpuWriteRegister vr _ _)
  | .invokeVCPU (.vcpuInjectIRQ vr _ _) | .invokeVCPU (.vcpuAckVPPI vr _) => vr = v
  | _ => True

private theorem thrE {α : Type} {σ : State Unit} {e : SyscallError} {a : α} {s' : State Unit} :
    (Except.ok a, s') ∈ ((NonDetE.throwError e : SEMonad Unit α) σ).1 → False :=
  fun h => absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)

theorem dvr_set {v : ObjRef} {ex : List (Cap × CslotPtr)} {σ : State Unit} {inv : ArchInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeVcpuSetTcb (.vcpuCap v) ex : SEMonad Unit ArchInvocation) σ).1) : VcOwn v inv := by
  unfold decodeVcpuSetTcb at h
  cases ex with
  | nil => exact (thrE h).elim
  | cons f _ =>
    obtain ⟨c, sl⟩ := f
    cases c <;> try exact (thrE h).elim
    rw [(returnOk_ok h).1]; exact True.intro

theorem dvr_read {args : List Word} {v : ObjRef} {σ : State Unit} {inv : ArchInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeVcpuReadRegister args (.vcpuCap v) : SEMonad Unit ArchInvocation) σ).1) : VcOwn v inv := by
  unfold decodeVcpuReadRegister at h
  cases args with
  | nil => exact (thrE h).elim
  | cons r _ =>
    dsimp only at h
    split_ifs at h
    · exact (thrE h).elim
    · rw [(returnOk_ok h).1]; exact rfl

theorem dvr_write {args : List Word} {v : ObjRef} {σ : State Unit} {inv : ArchInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeVcpuWriteRegister args (.vcpuCap v) : SEMonad Unit ArchInvocation) σ).1) : VcOwn v inv := by
  unfold decodeVcpuWriteRegister at h
  cases args with
  | nil => exact (thrE h).elim
  | cons r t =>
    cases t with
    | nil => exact (thrE h).elim
    | cons w _ =>
      dsimp only at h
      split_ifs at h
      · exact (thrE h).elim
      · rw [(returnOk_ok h).1]; exact rfl

theorem dvr_inject {args : List Word} {v : ObjRef} {σ : State Unit} {inv : ArchInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeVcpuInjectIrq args (.vcpuCap v) : SEMonad Unit ArchInvocation) σ).1) : VcOwn v inv := by
  unfold decodeVcpuInjectIrq at h
  cases args with
  | nil => exact (thrE h).elim
  | cons r _ =>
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
    rw [(returnOk_ok h10).1]; exact rfl

theorem dvr_ack {args : List Word} {v : ObjRef} {σ : State Unit} {inv : ArchInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeVcpuAckVppi args (.vcpuCap v) : SEMonad Unit ArchInvocation) σ).1) : VcOwn v inv := by
  unfold decodeVcpuAckVppi at h
  cases args with
  | nil => exact (thrE h).elim
  | cons r _ =>
    dsimp only at h
    obtain ⟨a1, s1, -, h1⟩ := bindE_ok h
    cases hv : irqVppiEventIndex (ucast irqLen r) with
    | none => rw [hv] at h1; exact (thrE h1).elim
    | some w => rw [hv] at h1; rw [(returnOk_ok h1).1]; exact rfl

/-- **`decodeVcpuInvocation` through the VCPU cap `v` addresses `v`.** -/
theorem decodeVcpuInvocation_vr {label : Word} {args : List Word} {v : ObjRef} {ex : List (Cap × CslotPtr)}
    {σ : State Unit} {inv : ArchInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeVcpuInvocation label args (.vcpuCap v) ex : SEMonad Unit ArchInvocation) σ).1) :
    VcOwn v inv := by
  unfold decodeVcpuInvocation at h
  dsimp only at h
  generalize invocationType label = t at h
  rcases t with g | a
  · dsimp only at h; exact (thrE h).elim
  · cases a <;> dsimp only at h <;> first | exact dvr_set h | exact dvr_read h | exact dvr_write h | exact dvr_inject h | exact dvr_ack h | exact (thrE h).elim

set_option maxHeartbeats 4000000 in
theorem tsx_decodeVcpuInvocation (label : Data) (args : List Data) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    TSX (decodeVcpuInvocation label args cap ex : SEMonad DetExt ArchInvocation) (decodeVcpuInvocation label args cap ex) := by
  simp only [decodeVcpuInvocation, decodeVcpuSetTcb, decodeVcpuReadRegister, decodeVcpuWriteRegister, decodeVcpuInjectIrq,
    decodeVcpuAckVppi]; tsim

/-- **C9: the architecture decoder's outcome through a held VCPU cap satisfies its `c9Pre` arm** (not `setTCB`). -/
theorem c9Pre_of_archDecode {σ s' : State DetExt} (hp : PasRefined aag σ) {label : Data} {args : List Data}
    {xSlot : CapRef} {cte : CslotPtr} {v : ObjRef} {ex : List (Cap × CslotPtr)} {i : ArchInvocation}
    (hc : HeldAt aag (trunc σ) cte (.archObjectCap (.vcpuCap v))) (hv : ∃ g, vcpuAt σ v = some g)
    (h : (Except.ok i, s') ∈ ((archDecodeInvocation label args xSlot cte (.vcpuCap v) ex : SEMonad DetExt ArchInvocation) σ).1)
    (h4 : ∀ vr tc, i ≠ .invokeVCPU (.vcpuSetTCB vr tc)) {st : IrqState} {n : Nat} {cv : Option (ObjRef × Bool)}
    {P : State DetExt → Prop} (hP : c9Pre aag st n cv (.invokeArchObject i) = some P) : P σ := by
  have h' : (Except.ok i, s') ∈ ((decodeVcpuInvocation label args (.vcpuCap v) ex : SEMonad DetExt ArchInvocation) σ).1 := by
    unfold archDecodeInvocation at h; exact h
  obtain ⟨b, rfl, hb⟩ := tsx_decodeVcpuInvocation label args (.vcpuCap v) ex σ _ s' h'
  have ow := decodeVcpuInvocation_vr hb
  have hu : PasRefined aag (trunc σ) := pasRefined_trunc.2 hp
  have hcr : aag.canRead v := canRead_of_owned (hu.cap_ref_owned hc.own hc.cap
    (by simp [capAuthConferred, archCapAuthConferred]) (o := v) (show v ∈ objRefsAc (.archObjectCap (.vcpuCap v)) from rfl))
  unfold c9Pre at hP
  split at hP <;> rename_i heq
  all_goals first
    | (cases hP; done)
    | (cases heq; exact absurd rfl (h4 _ _))
    | (cases heq; obtain rfl := Option.some.inj hP; simp only [VcOwn] at ow; subst ow; exact ⟨hcr, hv⟩)

end

end Fl4ProofsA64.P4
