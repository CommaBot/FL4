/-
P3 (aarch64, A64-P3 Stage-3 integration, hpre): **the callers' `hPre` from `afterPreemptA`**.

* `hPre_ofA`: the body of every caller's plug-in `hPre` (`sendBodyScopeA`, `cnodeCopyBodyA`, `VsBodyA`,
  `sendBodyErrA`, `SendScopeA`) with `pending := pendingIrqA poll preemptServiceA`: `afterPreemptA` at the exit state,
  with `T` (`JStage3A.entryValidA`) and `hX` (`BufOffXA.ofBufOff`) derived from the record there, and `clk` the
  `Clock` the delete/revoke loop carries to its preempted exit (`DispPostRA`'s `r = Preempted → Clock …`).
* `HPreA`: the plug-in's statement; `HPreEnvA`: the premises that discharge it, lifted once to the top: the IRQ set
  (`IrqArchA`, `kernelConfig.maxIRQ`, the poll and its `pending`, the accepted line [J]), the platform / budget
  agreements, and the timeout send without a waiting receiver `SendPA` [J] (`hSend`); `HPreA.ofEnv`.

Named premises: those of `afterPreemptA` (module docstring of `P3/Stage3AfterPreemptA`).
-/
import Fl4ProofsA64.P3.Stage3AfterPreemptA
import Fl4ProofsA64.P3.Stage3KEntryFaultA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4SpecA64 Fl4Spec Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

variable (st) in
/-- **`hX` from the record**: the tracked buffer words are in every `Ub` bounding the live frames (`BufOffA.ubA`) and
the J7 `Pt`'s words are off `Ub` (`VrOK.ub`). -/
theorem BufOffXA.ofBufOff {Z : XSetsA} {H : Heap} {OS Pp Tb : Set U64} {Lv : U64 → Nat}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {s : S} (B : BufOffA st Z OS s Bf) : BufOffXA st Z H OS Pp Tb Lv Bf s :=
  fun _ _ fu vr b hv hb => vr.ub b hv (B.ubA fu hb)

variable {AR : A → HwRootA → Prop} {nA : U64} {n : Nat} {Cs : Set U64} {s : S} {a : A} {m : McState}

/-- **The callers' `hPre` from `afterPreemptA`** (module docstring). -/
theorem hPre_ofA {Clock : A → MachineState → Prop} {poll : SMonad Unit (Option Word)} {Rch : S → A → Prop}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa) (K : IrqArchA ar AR (fun _ _ => True))
    (hMax : kernelConfig.maxIRQ = 5375) (hpoll : PollAgreeA ar AR poll) (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes)
    (one : fl4A64Platform.numNodes = 1) (hnd : numDomains = 1) (hn : n = fl4A64Platform.numNodes)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hSend : ∀ (s' : S) (a' : A) (τ : State Unit), Rch s' a' →
      ∀ m', A64RelPS3at st AR ar nA n Cs s' a' τ m m' → PreExitA τ → Clock a' τ.machineState →
      ∀ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64), Z.Cs = Cs →
      SendPA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m' Clock s' a' τ)
    (line : ∀ (s' : S) (a' : A) (r : S × A) (τ : State Unit) (irq : U64) (a'' : A) (τ' : State Unit),
      syscall.mcs_preemption_point st ar s' a' = ok r → A64RelS3 st AR ar nA n Cs r.1 r.2 τ m →
      ar.take_pending_irq r.2 = ok (irq, a'') → irq ≠ syscall.NO_IRQ → (some irq.bv, τ') ∈ (poll τ).1 →
      IrqLineBaseA st r.1 irq) :
    ∀ (s' : S) (a' : A) (τ : State Unit), Rch s' a' → A64RelPS3 st AR ar nA n Cs s' a' τ m → PreExitA τ →
      Clock a' τ.machineState →
      syscall.after_invocation st ar s' a' (.Err .Preempted) ⦃ r =>
        r.1 = false ∧ StepPostA (fun s'' a'' υ => A64RelS3 st AR ar nA n Cs s'' a'' υ m)
          (fl4PreemptionPath (pendingIrqA poll preemptServiceA)) τ r.2 ⦄ := by
  intro s' a' τ hr ⟨m', hg, hRel⟩ hPre clk
  subst hn
  refine WP.spec_mono (afterPreemptA (m := m') hA hPl hnA K hMax hpoll hCs one hnd rfl hag hmb hLimit hmax htu hconv clk
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J => BufOffXA.ofBufOff st J.bufOff)
    (hSend s' a' τ hr m' ⟨hg, hRel⟩ hPre clk) hRel hPre
    (fun r τ2 irq a2 τ3 h1 h2 => line s' a' r τ2 irq a2 τ3 h1 (A64RelS3.grow hg h2))) ?_
  rintro r ⟨e, τ4, mem, R⟩
  exact ⟨e, τ4, mem, A64RelS3.grow hg R⟩

variable (st) in
/-- **The callers' plug-in `hPre`** (the statement of `sendBodyScopeA`'s / `cnodeCopyBodyA`'s / … premise). -/
def HPreA (AR : A → HwRootA → Prop) (ar : machine.Arch A) (hPl : ArchPlat ar) (n : Nat) (Cs : Set U64) (m : McState) (Clock : A → MachineState → Prop)
    (pending : SMonad Unit Unit) (s : S) (a : A) (call : Fl4SpecA64.Syscall) : Prop :=
  ∀ calling blocking donate s' a' τ,
    DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
      (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
      (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
    syscall.handle_invocation st ar s a calling blocking donate false (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Err error.Exc.Preempted, s', a') →
    A64RelPS3 st AR ar hPl.ipa n Cs s' a' τ m ∧ PreExitA τ ∧ Clock a' τ.machineState →
    syscall.after_invocation st ar s' a' (.Err error.Exc.Preempted) ⦃ r =>
      r.1 = false ∧ StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Cs s a τ m) (fl4PreemptionPath pending) τ r.2 ⦄

variable (st) in
/-- [P] **The platform facts the preempted exit shares with the entry** (the entry's `FaultEnvA` and the top's `hag`, `hconv`,
`hnd`), so `HPreEnvA` does not copy them. -/
structure ExitPlatA (ar : machine.Arch A) (Z : XSetsA) : Prop where
  env : FaultEnvA st ar Z
  hag : fl4MinBudget = MIN_BUDGET
  hconv : Fl4TicksToUsLegacyAgree
  hnd : numDomains = 1

variable (st) in
/-- **The premises of `HPreA`, lifted once to the top** (module docstring), without the platform facts of `ExitPlatA`. -/
structure HPreEnvA (AR : A → HwRootA → Prop) (ar : machine.Arch A) (hPl : ArchPlat ar) (n : Nat) (Cs : Set U64) (m : McState) (Clock : A → MachineState → Prop)
    (pending : SMonad Unit Unit) (s : S) (a : A) (call : Fl4SpecA64.Syscall) : Prop where
  /-- [P] the interrupt controller facts shared with the interrupt entry -/
  irq : IrqEnvA ar AR
  hn : n = fl4A64Platform.numNodes
  hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄
  /-- [J] the timeout send without a waiting receiver, at the preempted state a run of this call reaches. -/
  hSend : ∀ calling blocking donate s' a' (τ : State Unit),
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      syscall.handle_invocation st ar s a calling blocking donate false (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
        ok (.Err error.Exc.Preempted, s', a') →
      ∀ m', A64RelPS3at st AR ar hPl.ipa n Cs s' a' τ m m' → PreExitA τ → Clock a' τ.machineState →
      ∀ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64), Z.Cs = Cs →
      SendPA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m' Clock s' a' τ
  /-- [P] the poll, its pending interrupt, and [J] the accepted line. -/
  poll : ∃ poll : SMonad Unit (Option Word), PollAgreeA ar AR poll ∧ pendingIrqA poll preemptServiceA = pending ∧
    ∀ (s' : S) (a' : A) (r : S × A) (τ : State Unit) (irq : U64) (a'' : A) (τ' : State Unit),
      syscall.mcs_preemption_point st ar s' a' = ok r → A64RelS3 st AR ar hPl.ipa n Cs r.1 r.2 τ m →
      ar.take_pending_irq r.2 = ok (irq, a'') → irq ≠ syscall.NO_IRQ → (some irq.bv, τ') ∈ (poll τ).1 →
      IrqLineBaseA st r.1 irq

/-- **`HPreA` from its premises** (module docstring). -/
theorem HPreA.ofEnv {Z : XSetsA} {Clock : A → MachineState → Prop} {pending : SMonad Unit Unit} {call : Fl4SpecA64.Syscall}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (XP : ExitPlatA st ar Z)
    (E : HPreEnvA st AR ar hPl n Z.Cs m Clock pending s a call) :
    HPreA st AR ar hPl n Z.Cs m Clock pending s a call := by
  intro calling blocking donate s' a' τ hd hh h
  obtain ⟨poll, hpoll, hpend, line⟩ := E.poll
  subst hpend
  exact hPre_ofA (Rch := fun s2 a2 => syscall.handle_invocation st ar s a calling blocking donate false
      (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Err error.Exc.Preempted, s2, a2)) hA hPl rfl E.irq.K E.irq.hMax hpoll XP.env.hCs XP.env.h1 XP.hnd E.hn XP.hag
    (fun a' => WP.spec_mono (XP.env.hmb a') fun mb h => h.trans XP.hag.symm) E.hLimit XP.env.hmax XP.env.htu XP.hconv
    (fun s2 a2 τ2 hr2 m' hR hP clk => E.hSend calling blocking donate s2 a2 τ2 hd hr2 m' hR hP clk) line s' a' τ hh h.1 h.2.1 h.2.2

end

end

end Fl4ProofsA64.P3
