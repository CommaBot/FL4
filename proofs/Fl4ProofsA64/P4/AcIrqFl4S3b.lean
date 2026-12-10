/-
P4 (DESIGN.md §9), S3b, AArch64: **FL4's IRQControl** (`decodeFl4IrqControl`, `invokeFl4IrqControl`): the plain and
trigger forms, `GetTriggerCore` and `GetMSI`, decode and perform arm. No [J]/[P]/[W] premises, no hooks.
-/
import Fl4ProofsA64.P4.AcDecodeIrq
import Fl4ProofsA64.P4.AcPerformArmsS3b

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ σp : State Unit} {t0 : ObjRef}

/-- The authority of an FL4 IRQ-control invocation. -/
def Fl4IrqCtlAuth (aag : PASA L) (σ : State Unit) : Fl4IrqControlInvocation → Prop
  | .spec i => IrqCtlAuth aag σ i
  | .triggerCore _ d c _ _ => capsOfState σ c = some .irqControlCap ∧ aag.objAbs c.1 = aag.subject ∧
      aag.objAbs d.1 = aag.subject
  | .msi _ d c _ _ _ => capsOfState σ c = some .irqControlCap ∧ aag.objAbs c.1 = aag.subject ∧
      aag.objAbs d.1 = aag.subject

theorem fl4IrqTarget_ok (hp : PasRefined aag σ) {irq : Irq} {cps : List Cap} (hx : ∀ c ∈ cps, HeldOwned aag σ c)
    (hne : cps.length ≥ 1) {index depth : Data} {d : CslotPtr} {s' : State Unit}
    (h : (Except.ok d, s') ∈ ((fl4IrqTarget irq (the cps[0]?) index depth : SEMonad Unit CslotPtr) σ).1) :
    s' = σ ∧ aag.objAbs d.1 = aag.subject := by
  unfold fl4IrqTarget at h
  dL h; dW h
  obtain ⟨slot, hso, h⟩ := irqIssue_tail hp hx hne h
  obtain ⟨hd, hs'⟩ := returnOkE_ok h
  exact ⟨hs', hd ▸ hso⟩

theorem decodeFl4IrqIssue_auth (hp : PasRefined aag σ) {kind : Nat} {args : List Data} {src : CslotPtr}
    {cps : List Cap} (hsrc : aag.objAbs src.1 = aag.subject ∧ capsOfState σ src = some .irqControlCap)
    (hx : ∀ c ∈ cps, HeldOwned aag σ c) {inv : Fl4IrqControlInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeFl4IrqIssue kind args src cps : SEMonad Unit Fl4IrqControlInvocation) σ).1) :
    s' = σ ∧ Fl4IrqCtlAuth aag σ inv := by
  unfold decodeFl4IrqIssue at h
  dsimp only at h
  by_cases hc : args.length ≥ (if kind = 0 then 3 else if kind = 2 then 5 else 4) ∧ cps.length ≥ 1
  · rw [if_pos hc] at h
    dW h; dW h; dW h
    obtain ⟨d, s1, h1, h2⟩ := bindE_ok h
    obtain ⟨e1, hd⟩ := fl4IrqTarget_ok hp hx hc.2 h1
    rw [e1] at h2
    by_cases hk : kind = 0
    · rw [if_pos hk] at h2
      obtain ⟨hinv, hs'⟩ := returnOkE_ok h2
      rw [hinv]
      exact ⟨hs', hsrc.2, hsrc.1, hd⟩
    · rw [if_neg hk] at h2
      obtain ⟨hinv, hs'⟩ := returnOkE_ok h2
      rw [hinv]
      exact ⟨hs', hsrc.2, hsrc.1, hd⟩
  · rw [if_neg hc] at h; thr h

theorem decodeFl4IrqMsi_auth (hp : PasRefined aag σ) {args : List Data} {src : CslotPtr} {cps : List Cap}
    (hsrc : aag.objAbs src.1 = aag.subject ∧ capsOfState σ src = some .irqControlCap)
    (hx : ∀ c ∈ cps, HeldOwned aag σ c) {inv : Fl4IrqControlInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeFl4IrqMsi args src cps : SEMonad Unit Fl4IrqControlInvocation) σ).1) :
    s' = σ ∧ Fl4IrqCtlAuth aag σ inv := by
  unfold decodeFl4IrqMsi at h
  dsimp only at h
  by_cases hc : args.length ≥ 6 ∧ cps.length ≥ 1
  · rw [if_pos hc] at h
    dW h; dW h
    obtain ⟨d, s1, h1, h2⟩ := bindE_ok h
    obtain ⟨e1, hd⟩ := fl4IrqTarget_ok hp hx hc.2 h1
    rw [e1] at h2
    obtain ⟨answer, s2, h3, h4⟩ := bindE_ok h2
    have e2 : s2 = σ := by
      obtain ⟨a, s3, ha, e⟩ := liftE_mem h3
      have es : s2 = s3 := (Prod.mk.inj e).2
      have : s3 = σ := ha.2
      rw [es, this]
    rw [e2] at h4
    cases answer with
    | ok =>
      obtain ⟨hinv, hs'⟩ := returnOkE_ok h4
      rw [hinv]
      exact ⟨hs', hsrc.2, hsrc.1, hd⟩
    | badDevice => thr h4
    | badEvent => thr h4
    | refused => thr h4
  · rw [if_neg hc] at h; thr h

theorem decodeFl4IrqControl_auth (hp : PasRefined aag σ) {l : Fl4Label} {args : List Data} {src : CslotPtr}
    {cps : List Cap} (hsrc : aag.objAbs src.1 = aag.subject ∧ capsOfState σ src = some .irqControlCap)
    (hx : ∀ c ∈ cps, HeldOwned aag σ c) {inv : Fl4IrqControlInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeFl4IrqControl l args src cps : SEMonad Unit Fl4IrqControlInvocation) σ).1) :
    s' = σ ∧ Fl4IrqCtlAuth aag σ inv := by
  unfold decodeFl4IrqControl at h
  split at h
  · exact decodeFl4IrqIssue_auth hp hsrc hx h
  · exact decodeFl4IrqIssue_auth hp hsrc hx h
  · exact decodeFl4IrqIssue_auth hp hsrc hx h
  · exact decodeFl4IrqMsi_auth hp hsrc hx h
  · thr h

/-- The two FL4-only issue forms: a machine operation, then the l4v tail. -/
theorem fl4IrqIssue_step (hp : PasRefined aag σ) {irq : Irq} {d c : CslotPtr} (op : MachineMonad Unit)
    (hop : MKp op) (hc : capsOfState σ c = some .irqControlCap) (hs : aag.objAbs c.1 = aag.subject)
    (hd : aag.objAbs d.1 = aag.subject) {x : Unit × State Unit}
    (h : x ∈ ((do
      doMachineOp op
      setIrqState .irqSignal irq
      capInsert (.irqHandlerCap irq) c d : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have hirq := irqAbs_of_ctl hp hs hc irq
  exact (IV.bind (Q' := fun _ s => PasRefined aag s ∧ capsOfState s c = some .irqControlCap)
    (IV.doMachineOp (P := fun s : State Unit => PasRefined aag s ∧ capsOfState s c = some .irqControlCap)
      op (fun ms a ms' h' => hop ms (a, ms') h')
      (fun _ s _ hs' _ => ⟨hs'.1.of_same rfl rfl rfl rfl, hs'.2⟩))
    (fun _ => IV.bind (setIrqState_iv (c := c) .irqSignal irq hirq)
      (fun _ => ctlInsert_iv d _ (authDerived_irqHandler irq) hs hd)) σ ⟨hp, hc⟩ x h)

/-- **IRQControl invocation.** -/
theorem perform_irqControl (hp : PasRefined aag σ) (hpp : PasRefined aag σp) (C : Carry t0 σ σp) {l : Fl4Label}
    {args : List Data} {src : CslotPtr} {cps : List Cap}
    (hsrc : aag.objAbs src.1 = aag.subject ∧ capsOfState σ src = some .irqControlCap)
    (hx : ∀ c ∈ cps, HeldOwned aag σ c) {inv : Fl4IrqControlInvocation} {s' : State Unit}
    (hdec : (Except.ok inv, s') ∈ ((decodeFl4IrqControl l args src cps : SEMonad Unit Fl4IrqControlInvocation) σ).1)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeIRQControl inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, ha⟩ := decodeFl4IrqControl_auth hp hsrc hx hdec
  have carry : ∀ c : CslotPtr, capsOfState σ c = some .irqControlCap → capsOfState σp c = some .irqControlCap :=
    fun c hc => by rw [C.caps]; exact hc
  unfold fl4PerformInvocation at h
  refine arm_unit h fun z hz => ?_
  cases inv with
  | spec i =>
    have ha' : IrqCtlAuth aag σp i := by
      cases i with
      | irqControl irq hs c => exact ⟨carry _ ha.1, ha.2⟩
      | archIRQControl ai => cases ai <;> exact ⟨carry _ ha.1, ha.2⟩
    exact invokeIrqControl_step hpp ha' hz
  | triggerCore irq d c trig cpu =>
    unfold invokeFl4IrqControl withoutPreemption at hz
    obtain ⟨a, s1, h1, e⟩ := liftE_mem hz
    have ez : z.2 = s1 := (Prod.mk.inj e).2
    rw [ez]
    exact fl4IrqIssue_step hpp _ (fun ms x hx => MKp.machineOpLift _ ms x hx) (carry _ ha.1) ha.2.1 ha.2.2 h1
  | msi irq d c dev ev cpu =>
    unfold invokeFl4IrqControl withoutPreemption at hz
    obtain ⟨a, s1, h1, e⟩ := liftE_mem hz
    have ez : z.2 = s1 := (Prod.mk.inj e).2
    rw [ez]
    exact fl4IrqIssue_step hpp _ (fun ms x hx => MKp.machineOpLift _ ms x hx) (carry _ ha.1) ha.2.1 ha.2.2 h1

end

end Fl4ProofsA64.P4
