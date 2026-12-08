/-
P4 (DESIGN.md §9), X2 W4, x86: **`ArmRest` for the IRQControl cap** (`decodeFl4IrqControl`, `invokeFl4IrqControl`): l4v's issue forms with FL4's `arch_check_irq`
(`decodeIrqControlInvocationWith fl4ArchCheckIrq`, then the IOAPIC / MSI arch forms of `AcDecodeIrq`) and FL4's IOAPIC-remapped form (`decodeIrqControlRemapped`,
`ioapicRemapped`: a machine operation, then the l4v tail). `Fl4IrqCtlAuth`: the control slot holds `irqControlCap`, the control and destination slots are the subject's.
`decPost_irqControl`. `[X86HwP]`: the IOAPIC programming laws. No other premise.
-/
import Fl4Proofs.P4.AcArmRestTcb
import Fl4Proofs.P4.AcDecodeIrq
import Fl4Proofs.P4.AcIrqCtl
import Fl4Proofs.P4.AcPerformArmsS3b

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ σp : State Unit} {t0 : ObjRef}

/-- The authority of an FL4 IRQ-control invocation. -/
def Fl4IrqCtlAuth (aag : PASX L) (σ : State Unit) : Fl4IrqControlInvocation → Prop
  | .spec i => IrqCtlAuth aag σ i
  | .ioapicRemapped _ d c _ _ _ _ _ _ => capsOfState σ c = some .irqControlCap ∧ aag.objAbs c.1 = aag.subject ∧
      aag.objAbs d.1 = aag.subject

instance (w : Data) : IsROE (fl4ArchCheckIrq w : SEMonad Unit Unit) := by
  unfold fl4ArchCheckIrq; roe

/-- l4v's issue decoder with FL4's `arch_check_irq`: the destination slot is in a held CNode. -/
theorem decodeIrqControlFl4_auth {label : Data} {args : List Data} {src : CslotPtr} {cps : List Cap}
    {inv : IrqControlInvocation} {s' : State Unit} (hp : PasRefined aag σ)
    (hsrc : aag.objAbs src.1 = aag.subject ∧ capsOfState σ src = some .irqControlCap)
    (hx : ∀ c ∈ cps, HeldOwned aag σ c)
    (h : (Except.ok inv, s') ∈ ((decodeIrqControlInvocationWith fl4ArchCheckIrq label args src cps :
      SEMonad Unit IrqControlInvocation) σ).1) :
    s' = σ ∧ IrqCtlAuth aag σ inv := by
  by_cases hl : genInvocationType label = .irqIssueIRQHandler
  · unfold decodeIrqControlInvocationWith at h
    rw [if_pos hl] at h
    by_cases hc : args.length ≥ 3 ∧ cps.length ≥ 1
    · rw [if_pos hc] at h
      obtain ⟨a, s1, h1, h2⟩ := bindE_ok h
      have e1 : s1 = σ := (inferInstance : IsROE (fl4ArchCheckIrq _ : SEMonad Unit Unit)).ro σ _ h1
      rw [e1] at h2
      dL h2
      dW h2
      obtain ⟨slot, hso, h3⟩ := irqIssue_tail hp hx hc.2 h2
      obtain ⟨hinv, hs'⟩ := returnOkE_ok h3
      rw [hinv]
      exact ⟨hs', hsrc.2, hsrc.1, hso⟩
    · rw [if_neg hc] at h; thr h
  · have h' : (Except.ok inv, s') ∈ ((decodeIrqControlInvocation label args src cps :
        SEMonad Unit IrqControlInvocation) σ).1 := by
      unfold decodeIrqControlInvocationWith at h
      unfold decodeIrqControlInvocation
      rw [if_neg hl] at h ⊢
      exact h
    exact decodeIrqControl_auth hp hsrc hx h'

/-- The remapped IOAPIC issue decoder. -/
theorem decodeIrqRemapped_auth {args : List Data} {src : CslotPtr} {cps : List Cap}
    {inv : Fl4IrqControlInvocation} {s' : State Unit} (hp : PasRefined aag σ)
    (hsrc : aag.objAbs src.1 = aag.subject ∧ capsOfState σ src = some .irqControlCap)
    (hx : ∀ c ∈ cps, HeldOwned aag σ c)
    (h : (Except.ok inv, s') ∈ ((decodeIrqControlRemapped args src cps : SEMonad Unit Fl4IrqControlInvocation) σ).1) :
    s' = σ ∧ Fl4IrqCtlAuth aag σ inv := by
  unfold decodeIrqControlRemapped at h
  by_cases hc : args.length ≥ 8 ∧ cps.length ≥ 1
  · rw [if_pos hc] at h
    dW h; dL h; dW h
    obtain ⟨slot, hso, h⟩ := irqIssue_tail hp hx hc.2 h
    dL h; dL h; dW h; dW h; dW h; dW h; dW h; dW h
    obtain ⟨hinv, hs'⟩ := returnOkE_ok h
    rw [hinv]
    exact ⟨hs', hsrc.2, hsrc.1, hso⟩
  · rw [if_neg hc] at h; thr h

theorem decodeFl4IrqControl_auth {rm : Bool} {label : Data} {args : List Data} {src : CslotPtr} {cps : List Cap}
    {inv : Fl4IrqControlInvocation} {s' : State Unit} (hp : PasRefined aag σ)
    (hsrc : aag.objAbs src.1 = aag.subject ∧ capsOfState σ src = some .irqControlCap)
    (hx : ∀ c ∈ cps, HeldOwned aag σ c)
    (h : (Except.ok inv, s') ∈ ((decodeFl4IrqControl rm label args src cps : SEMonad Unit Fl4IrqControlInvocation) σ).1) :
    s' = σ ∧ Fl4IrqCtlAuth aag σ inv := by
  unfold decodeFl4IrqControl at h
  by_cases hr : rm = true
  · rw [if_pos hr] at h
    exact decodeIrqRemapped_auth hp hsrc hx h
  · rw [if_neg hr] at h
    obtain ⟨i, hi, h1⟩ := liftME_ok h
    obtain ⟨e, ha⟩ := decodeIrqControlFl4_auth hp hsrc hx h1
    subst hi
    exact ⟨e, ha⟩

/-- **`invokeFl4IrqControl` keeps `Integrity ∧ PasRefined`.** -/
theorem invokeFl4IrqControl_step [X86HwP] {inv : Fl4IrqControlInvocation} {y : Except Unit Unit × State Unit}
    (hp : PasRefined aag σ) (ha : Fl4IrqCtlAuth aag σ inv) (h : y ∈ ((invokeFl4IrqControl inv : PMonad Unit Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  cases inv with
  | spec i => exact invokeIrqControl_step hp ha h
  | ioapicRemapped irq hslot cslot ioapic pin level polarity vector handle =>
    obtain ⟨hc, hs, hd⟩ := ha
    unfold invokeFl4IrqControl withoutPreemption at h
    obtain ⟨a, s', hy, rfl⟩ := liftE_mem h
    have hirq := irqAbs_of_ctl hp hs hc (IRQ irq)
    have key : IV aag (fun s : State Unit => PasRefined aag s ∧ capsOfState s cslot = some .irqControlCap)
        (do doMachineOp (ioapicMapPinToVectorRemapped ioapic pin level polarity vector handle)
            let irqState ← pure (X64IRQState.irqIOAPIC (ioapic &&& mask 5) (pin &&& mask 5) (level &&& 1)
              (polarity &&& 1) true)
            updateIrqState irq irqState
            setIrqState .irqSignal (IRQ irq)
            capInsert (.irqHandlerCap (IRQ irq)) cslot hslot : SMonad Unit Unit) (fun _ s => PasRefined aag s) := by
      refine IV.bind (Q' := fun _ s => PasRefined aag s ∧ capsOfState s cslot = some .irqControlCap)
        (IV.doMachineOp (P := fun s : State Unit => PasRefined aag s ∧ capsOfState s cslot = some .irqControlCap)
          (ioapicMapPinToVectorRemapped ioapic pin level polarity vector handle)
          (fun ms a ms' h' => MKp.machineOpLift _ (X86HwP.laws.ioapicRemapped _ _ _ _ _ _) ms (a, ms') h')
          (fun _ s _ hs' _ => ⟨hs'.1.of_same rfl rfl rfl rfl, hs'.2⟩)) fun _ => IV.pure_bind' ?_
      exact IV.bind (Q' := fun _ s => PasRefined aag s ∧ capsOfState s cslot = some .irqControlCap)
        (updateIrqState_iv _ _) fun _ => IV.bind (setIrqState_iv (c := cslot) .irqSignal (IRQ irq) hirq)
          fun _ => ctlInsert_iv hslot _ (authDerived_irqHandler (IRQ irq)) hs hd
    exact key σ ⟨hp, hc⟩ (a, s') hy

theorem Fl4IrqCtlAuth.carry {t : ObjRef} {inv : Fl4IrqControlInvocation} (ha : Fl4IrqCtlAuth aag σ inv)
    (C : Carry t σ σp) : Fl4IrqCtlAuth aag σp inv := by
  have carry : ∀ c : CslotPtr, capsOfState σ c = some .irqControlCap → capsOfState σp c = some .irqControlCap :=
    fun c hc => by rw [C.caps]; exact hc
  cases inv with
  | spec i =>
    cases i with
    | irqControl irq h c => exact ⟨carry _ ha.1, ha.2.1, ha.2.2⟩
    | archIRQControl ai =>
      cases ai <;> exact ⟨carry _ ha.1, ha.2.1, ha.2.2⟩
  | ioapicRemapped _ _ _ _ _ _ _ _ _ => exact ⟨carry _ ha.1, ha.2.1, ha.2.2⟩

/-- **IRQControl invocation.** -/
theorem perform_irqControl [X86HwP] (hp : PasRefined aag σ) (hpp : PasRefined aag σp) (C : Carry t0 σ σp)
    {rm : Bool} {label : Data} {args : List Data} {src : CslotPtr} {cps : List Cap}
    (hsrc : aag.objAbs src.1 = aag.subject ∧ capsOfState σ src = some .irqControlCap)
    (hx : ∀ c ∈ cps, HeldOwned aag σ c) {inv : Fl4IrqControlInvocation} {s' : State Unit}
    (hdec : (Except.ok inv, s') ∈ ((decodeFl4IrqControl rm label args src cps : SEMonad Unit Fl4IrqControlInvocation) σ).1)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeIRQControl inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, ha⟩ := decodeFl4IrqControl_auth hp hsrc hx hdec
  unfold fl4PerformInvocation at h
  exact arm_unit h fun z hz => invokeFl4IrqControl_step hpp (ha.carry C) hz

section irqc
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}
variable (hS : PerfShort) (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
  (h : (r, s') ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include hS F LU h

theorem decPost_irqControl [X86HwP] (hc : cap = .irqControlCap) : DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro hS F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  refine perform_irqControl F.pas hpp C ⟨LU.cap.own, LU.cap.cap⟩ (fun c hcm => ?_) hi hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hcm
  exact HeldOwned.of_slot (LU.extra x hx).own (LU.extra x hx).cap

end irqc

end

end Fl4Proofs.P4
