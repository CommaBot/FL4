/-
P4 (DESIGN.md §9), S3b, AArch64: **the words a performed invocation returns fit the message registers**, except an
SMC call's eight (`fl4PerformInvocation_short`). The syscall shell's reply epilogue (`replyFromKernel_own`) then needs
no IPC-buffer facts after the invocation, except after SMC, which leaves the kernel state unchanged but for the machine
state (`smc_machine`). No premises. New module.
-/
import Fl4ProofsA64.P4.AcS3bTops
import Fl4ProofsA64.P4.AcUtReset1

set_option maxHeartbeats 2000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

/-- Every word list `m` returns has at most four words. -/
def ShortS (m : SMonad Z (List Data)) : Prop := ∀ σ, ∀ x ∈ (m σ).1, x.1.length ≤ 4

/-- The same for the normal results of an exceptional computation. -/
def ShortE {ε : Type} (m : NonDetE (State Z) ε (List Data)) : Prop :=
  ∀ σ, ∀ x ∈ (m σ).1, ∀ r, x.1 = Except.ok r → r.length ≤ 4

theorem ShortS.pure (l : List Data) (h : l.length ≤ 4) : ShortS (Pure.pure l : SMonad Z (List Data)) :=
  fun σ x hx => by
    have : x = (l, σ) := hx
    rw [this]; exact h

theorem ShortS.bind {α : Type} {m : SMonad Z α} {f : α → SMonad Z (List Data)} (h : ∀ a, ShortS (f a)) :
    ShortS (m >>= f) := fun σ x hx => by
  obtain ⟨y, _, hx'⟩ := hx
  exact h y.1 y.2 x hx'

theorem ShortS.fail : ShortS (NonDet.fail : SMonad Z (List Data)) := fun σ x hx => absurd hx (by simp [NonDet.fail])

theorem ShortE.returnOk {ε : Type} (l : List Data) (h : l.length ≤ 4) :
    ShortE (NonDetE.returnOk l : NonDetE (State Z) ε (List Data)) := fun σ x hx r hr => by
  have : x = (Except.ok l, σ) := hx
  rw [this] at hr
  cases hr; exact h

theorem ShortE.bind {ε α : Type} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε (List Data)}
    (h : ∀ a, ShortE (f a)) : ShortE (m >>= f) := fun σ x hx r hr => by
  rcases bindE_mem hx with ⟨a, s1, -, g2⟩ | ⟨e, s1, -, g2⟩
  · exact h a s1 x g2 r hr
  · rw [g2] at hr; cases hr

theorem ShortE.liftE {ε : Type} {m : SMonad Z (List Data)} (h : ShortS m) :
    ShortE (NonDetE.liftE m : NonDetE (State Z) ε (List Data)) := fun σ x hx r hr => by
  obtain ⟨a, s', ha, e⟩ := liftE_mem hx
  rw [e] at hr
  cases hr
  exact h σ _ ha

macro "short" : tactic => `(tactic|
  repeat' (first
    | exact ShortS.fail
    | exact ShortS.pure _ (by simp [wordsFromTime])
    | exact ShortE.returnOk _ (by simp [wordsFromTime])
    | refine ShortS.bind (fun _ => ?_)
    | refine ShortE.bind (fun _ => ?_)
    | refine ShortE.liftE ?_
    | split
    | dsimp only))

theorem invokeSchedContext_short (i : SchedContextInvocation) :
    ShortS (invokeSchedContext i : SMonad Z (List Data)) := by
  unfold invokeSchedContext returnConsumed schedContextYieldTo; short

theorem invokeFl4Tcb_short (i : Fl4TcbInvocation) : ShortE (invokeFl4Tcb i : PMonad Z (List Data)) := by
  unfold invokeFl4Tcb; cases i <;> dsimp only <;> short

theorem invokeTcb_short (i : TcbInvocation) (h : ∀ a b c d, i ≠ .readRegisters a b c d) :
    ShortE (invokeTcb i : PMonad Z (List Data)) := by
  cases i with
  | readRegisters => exact absurd rfl (h _ _ _ _)
  | notificationControl t o => cases o <;> (unfold invokeTcb; short)
  | _ => unfold invokeTcb; short

theorem fl4InvokeTcb_short (i : TcbInvocation) (h : ∀ a b c d, i ≠ .readRegisters a b c d) :
    ShortE (fl4InvokeTcb i : PMonad Z (List Data)) := by
  cases i with
  | readRegisters => exact absurd rfl (h _ _ _ _)
  | suspend t =>
    unfold fl4InvokeTcb
    exact ShortE.bind (fun _ => invokeTcb_short _ (fun _ _ _ _ e => by cases e))
  | threadControlCaps => unfold fl4InvokeTcb; short
  | threadControlSched => unfold fl4InvokeTcb; short
  | resume => unfold fl4InvokeTcb; short
  | copyRegisters => unfold fl4InvokeTcb; short
  | writeRegisters => unfold fl4InvokeTcb; short
  | notificationControl t o =>
    cases o <;> exact invokeTcb_short _ h
  | setTLSBase => exact invokeTcb_short _ h
  | setFlags => exact invokeTcb_short _ h

/-- The SMC invocation: the one that returns more than four words. -/
def IsSmc (i : Fl4Invocation) : Prop := ∃ s, i = .invokeArchObject (.spec (.invokeSMCCall s))

theorem fl4ArchPerform_short (i : Fl4ArchInvocation) (h : ∀ s, i ≠ .spec (.invokeSMCCall s)) :
    ShortE (fl4ArchPerformInvocation i : PMonad Z (List Data)) := by
  cases i with
  | spec j =>
    cases j with
    | invokeSMCCall s => exact absurd rfl (h s)
    | invokePage o =>
      show ShortE (NonDetE.liftE (performPageInvocation o) : PMonad Z (List Data))
      refine ShortE.liftE ?_
      unfold performPageInvocation performPgInvGetAddr; short
    | invokeVCPU o =>
      show ShortE (NonDetE.liftE (performVcpuInvocation o) : PMonad Z (List Data))
      refine ShortE.liftE ?_
      unfold performVcpuInvocation invokeVcpuReadRegister; short
    | _ => unfold fl4ArchPerformInvocation archPerformInvocation; short
  | deriveSubframe j => unfold fl4ArchPerformInvocation; short
  | testAndClearAccessed f =>
    unfold fl4ArchPerformInvocation performTestAndClearAccessed
    refine ShortE.liftE (fun σ x hx => ?_)
    obtain ⟨h, -⟩ := hx
    rcases h with h | h <;> rw [h] <;> simp
  | extVSpace j => unfold fl4ArchPerformInvocation performExtVSpace; short
  | vcpu j => unfold fl4ArchPerformInvocation fl4PerformVcpuInv; short

/-- **Every performed invocation but SMC returns at most four words.** -/
theorem fl4PerformInvocation_short (block call donate : Bool) (i : Fl4Invocation) (h : ¬ IsSmc i) :
    ShortE (fl4PerformInvocation block call donate i : PMonad Z (List Data)) := by
  cases i with
  | invokeTCB j =>
    cases j with
    | readRegisters => unfold fl4PerformInvocation; short
    | _ =>
      unfold fl4PerformInvocation
      exact fl4InvokeTcb_short _ (fun _ _ _ _ e => by cases e)
  | invokeFl4TCB j =>
    cases j with
    | setFlags => unfold fl4PerformInvocation; short
    | _ => unfold fl4PerformInvocation; exact invokeFl4Tcb_short _
  | invokeSchedContext j =>
    unfold fl4PerformInvocation
    exact ShortE.liftE (invokeSchedContext_short j)
  | invokeArchObject j =>
    unfold fl4PerformInvocation
    exact fl4ArchPerform_short j (fun s e => h ⟨s, by rw [e]⟩)
  | _ => unfold fl4PerformInvocation; short

/-- **SMC changes only the machine state.** -/
theorem smc_machine (block call donate : Bool) (s : SmcInvocation) {σ : State Z}
    {y : Except Unit (List Data) × State Z}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeArchObject (.spec (.invokeSMCCall s))) :
      PMonad Z (List Data)) σ).1) : ∃ ms, y.2 = { σ with machineState := ms } := by
  unfold fl4PerformInvocation fl4ArchPerformInvocation archPerformInvocation performSmcInvocation at h
  cases s with
  | smcCall args =>
    obtain ⟨a, s', ha, e⟩ := liftE_mem h
    obtain ⟨⟨r, s1⟩, h1, h2⟩ := bind_mem ha
    obtain ⟨ms, e1, -⟩ := doMachineOp_mem h1
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := r
    have e2 : (a, s') = ([r0, r1, r2, r3, r4, r5, r6, r7], s1) := h2
    exact ⟨ms, by rw [e]; exact (Prod.mk.inj e2).2.trans e1⟩

end

end Fl4ProofsA64.P4
