/-
P4 (DESIGN.md §9), S3b, AArch64: **IRQ-control / IRQ-handler decode ⇒ authority** (`IrqCtlAuth`, `IrqHdlAuth` of `P4/AcIrqCtl`).
The destination slot of an IRQ-control invocation is found by `lookupTargetSlot` in a held CNode cap (S2a's
`bindE_lookup`: it belongs to the subject's CNode), the source slot is the slot the invoked IRQ-control cap was found in
(`lookupCapAndSlot_owned`), and the SetIRQHandler notification cap is an extra cap held in a slot of the subject's objects
(`lookupExtraCaps_owned`). No premises beyond those the lookups give.
-/
import Fl4ProofsA64.P4.AcDecodeS2c
import Fl4ProofsA64.P4.AcIrqCtl
import Fl4ProofsA64.P4.AcCsDecodeInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem HeldOwned.cnodeCap {σ : State Z} (hp : PasRefined aag σ) {o : ObjRef} {r : Nat} {g : List Bool}
    (h : HeldOwned aag σ (.cnodeCap o r g)) : aag.objAbs o = aag.subject := by
  obtain ⟨slot, hs, hc⟩ := h
  exact hp.cnodeCap_owned hs hc

theorem isIrqActive_ro (irq : Irq) (σ : State Z) : ∀ x ∈ ((isIrqActive irq : SMonad Z Bool) σ).1, x.2 = σ := by
  intro x hx
  unfold isIrqActive NonDet.liftM getIrqState at hx
  obtain ⟨⟨a, s1⟩, hy1, h1⟩ := bind_mem hx
  have e1 : (a, s1) = (σ.interruptStates irq, σ) := hy1
  have e2 := pure_mem h1
  have : s1 = σ := (Prod.mk.inj e1).2
  rw [e2]
  exact this

instance roIsIrqActive (irq : Irq) : IsRO (isIrqActive irq : SMonad Z Bool) := ⟨isIrqActive_ro irq⟩

theorem liftME_ok {ε α β : Type} {σ : State Z} {f : α → β} {m : NonDetE (State Z) ε α} {b : β} {s' : State Z}
    (h : (Except.ok b, s') ∈ ((NonDetE.liftME f m : NonDetE (State Z) ε β) σ).1) :
    ∃ a, b = f a ∧ (Except.ok a, s') ∈ (m σ).1 := by
  unfold NonDetE.liftME at h
  obtain ⟨a, s1, h1, h2⟩ := bindE_ok h
  have e := returnOkE_mem h2
  simp only [Prod.mk.injEq, Except.ok.injEq] at e
  obtain ⟨hb, hs⟩ := e
  subst hs
  exact ⟨a, hb, h1⟩

/-- The common tail of the three issue decoders: destination slot in a held CNode, empty. -/
theorem irqIssue_tail {σ : State Z} {cps : List Cap} {index depth : Data} {β : Type} {f : CslotPtr → NonDetE (State Z) SyscallError β}
    {b : β} {s' : State Z} (hp : PasRefined aag σ) (hx : ∀ c ∈ cps, HeldOwned aag σ c) (hne : cps.length ≥ 1)
    (h : (Except.ok b, s') ∈ ((lookupTargetSlot (the cps[0]?) (dataToCptr index) (unat depth) >>= fun destSlot =>
      ensureEmpty destSlot >>= fun _ => f destSlot : NonDetE (State Z) SyscallError β) σ).1) :
    ∃ slot, aag.objAbs slot.1 = aag.subject ∧ (Except.ok b, s') ∈ ((f slot) σ).1 := by
  unfold lookupTargetSlot at h
  rcases cps with _ | ⟨c, cs⟩
  · exact absurd hne (by simp)
  have hxc : HeldOwned aag σ c := hx c List.mem_cons_self
  obtain ⟨slot, hso, h⟩ := bindE_lookup hp (fun o r g e => by
    have e' : c = .cnodeCap o r g := e
    rw [e'] at hxc; exact hxc.cnodeCap hp) h
  exact ⟨slot, hso, bindE_ensureEmpty h⟩

theorem ite_mem_cases {β : Type} {σ : State Z} {c : Prop} [Decidable c] {A B : SEMonad Z β}
    {y : Except SyscallError β × State Z} (h : y ∈ (((if c then A else B : SEMonad Z β)) σ).1) :
    (c ∧ y ∈ (A σ).1) ∨ (¬ c ∧ y ∈ (B σ).1) := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl ⟨hc, h⟩
  · rw [if_neg hc] at h; exact Or.inr ⟨hc, h⟩

/-- **`IssueIRQHandler`** (the generic and the two arch forms): the destination slot is in a held CNode. -/
theorem decodeIrqControl_auth {σ : State Z} {label : Data} {args : List Data} {src : CslotPtr} {cps : List Cap}
    {inv : IrqControlInvocation} {s' : State Z} (hp : PasRefined aag σ)
    (hsrc : aag.objAbs src.1 = aag.subject ∧ capsOfState σ src = some .irqControlCap)
    (hx : ∀ c ∈ cps, HeldOwned aag σ c)
    (h : (Except.ok inv, s') ∈ ((decodeIrqControlInvocation label args src cps : SEMonad Z IrqControlInvocation) σ).1) :
    s' = σ ∧ IrqCtlAuth aag σ inv := by
  unfold decodeIrqControlInvocation at h
  by_cases hl : genInvocationType label = .irqIssueIRQHandler
  · rw [if_pos hl] at h
    by_cases hc : args.length ≥ 3 ∧ cps.length ≥ 1
    · rw [if_pos hc] at h
      unfold archCheckIrq at h
      dW h; dL h; dW h
      obtain ⟨slot, hso, h⟩ := irqIssue_tail hp hx hc.2 h
      obtain ⟨hinv, hs'⟩ := returnOkE_ok h
      rw [hinv]
      exact ⟨hs', hsrc.2, hsrc.1, hso⟩
    · rw [if_neg hc] at h; thr h
  · rw [if_neg hl] at h
    obtain ⟨a, hb, h1⟩ := liftME_ok h
    unfold archDecodeIrqControlInvocation at h1
    by_cases hl1 : invocationType label = .archInvocationLabel .armIRQIssueIRQHandlerTrigger
    · rw [if_pos hl1] at h1
      by_cases hc : args.length ≥ 4 ∧ cps.length ≥ 1
      · rw [if_pos hc] at h1
        unfold archCheckIrq at h1
        dW h1; dL h1; dW h1
        obtain ⟨slot, hso, h1⟩ := irqIssue_tail hp hx hc.2 h1
        obtain ⟨hinv, hs'⟩ := returnOkE_ok h1
        rw [hb, hinv]
        exact ⟨hs', hsrc.2, hsrc.1, hso⟩
      · rw [if_neg hc] at h1; thr h1
    · rw [if_neg hl1] at h1
      by_cases hl2 : invocationType label = .archInvocationLabel .armIRQIssueSGISignal
      · rw [if_pos hl2] at h1
        by_cases hc : args.length ≥ 4 ∧ cps.length ≥ 1
        · rw [if_pos hc] at h1
          unfold rangeCheck at h1
          dU h1; dU h1
          obtain ⟨slot, hso, h1⟩ := irqIssue_tail hp hx hc.2 h1
          obtain ⟨hinv, hs'⟩ := returnOkE_ok h1
          rw [hb, hinv]
          exact ⟨hs', hsrc.2, hsrc.1, hso⟩
        · rw [if_neg hc] at h1; thr h1
      · rw [if_neg hl2] at h1; thr h1

/-- **`IRQHandler` invocations**: `SetIRQHandler`'s cap and slot come from a held extra cap (`lookupExtraCaps_owned`). -/
theorem decodeIrqHandler_auth {σ : State Z} {label : Data} {irq : Irq} {cps : List (Cap × CslotPtr)}
    {inv : IrqHandlerInvocation} {s' : State Z} (hp : PasRefined aag σ)
    (hh : HeldOwned aag σ (.irqHandlerCap irq))
    (hx : ∀ c ∈ cps, aag.objAbs c.2.1 = aag.subject ∧ capsOfState σ c.2 = some c.1)
    (h : (Except.ok inv, s') ∈ ((decodeIrqHandlerInvocation label irq cps : SEMonad Z IrqHandlerInvocation) σ).1) :
    s' = σ ∧ IrqHdlAuth aag σ inv := by
  unfold decodeIrqHandlerInvocation at h
  by_cases h1 : genInvocationType label = .irqAckIRQ
  · rw [if_pos h1] at h
    obtain ⟨hinv, hs'⟩ := returnOkE_ok h
    rw [hinv]; exact ⟨hs', trivial⟩
  · rw [if_neg h1] at h
    by_cases h2 : genInvocationType label = .irqSetIRQHandler
    · rw [if_pos h2] at h
      by_cases hne : cps ≠ []
      · rw [if_pos hne] at h
        rcases cps with _ | ⟨⟨cap, slot⟩, cs⟩
        · exact absurd rfl hne
        have hxc := hx (cap, slot) List.mem_cons_self
        simp only [the, List.head?] at h
        rcases ite_mem_cases h with ⟨h3, h⟩ | ⟨h3, h⟩
        · obtain ⟨hinv, hs'⟩ := returnOkE_ok h
          rw [hinv]
          exact ⟨hs', hh, hxc.1, hxc.2, fun r r' e => by subst e; simp [isNtfnCap] at h3⟩
        · thr h
      · rw [if_neg hne] at h; thr h
    · rw [if_neg h2] at h
      by_cases h3 : genInvocationType label = .irqClearIRQHandler
      · rw [if_pos h3] at h
        obtain ⟨hinv, hs'⟩ := returnOkE_ok h
        rw [hinv]; exact ⟨hs', hh⟩
      · rw [if_neg h3] at h; thr h

end

end Fl4ProofsA64.P4
