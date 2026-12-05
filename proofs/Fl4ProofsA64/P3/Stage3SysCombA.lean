/-
P3 (aarch64, A64-P3 Stage 3, line recvcomb): **ReplyRecv, NBSendRecv and NBSendWait at the kernel-entry top** (the
combined instance of `P3/Stage3SysFrontA`, mirror of `P3/Stage3SysRecvA`).

* `CombScopeA`: the two scope premises of the combined body, **pinned to the reached state**: `first` is a
  `FirstScopeA` at the post-budget state `(sb, τ)`; `second` is the `RecvScopeA` of the receive half at the state the
  first half reached `(s3, σ3)`, guarded by the first half's concrete equations (FL4's `handle_invocation = ok` and the
  spec outcome), never by "every `RecvPreA` state".
* `syscallComb_refinesA`: `kBodyA (.syscall _ rep call)` for `call` ∈ {ReplyRecv, NBSendRecv, NBSendWait} ends in
  `A64RelS3` (`syscallFront_refinesA`, dispatch hole filled by `JSyscallA.combinedBodyScopeA`).
* `kernelEntryComb_recGA`: the end-to-end top, `kernelEntry_recGA` with that `hbody`.

Declared [S] limits: F2 (a first half that performs a real invocation: Untyped / IRQ / Arch / Reply to a faulted
caller) and, with it, first-half `Err Preempted` (F3); a failing CSpace walk of the REPLY / destination register; every
limit of `RecvScopeA` for the second half. No new premise kind: those of `syscallSend_refinesA` and
`syscallRecv_refinesA` ([P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `FaultEnvA`, `FinPlatA`, `ArchSwFA`, the four
preemption-path agreements, `PlainStore`; [J] `SysChargeA`; guarded `hGap` [P]/[S], `hNat` [S4]; [S] `hScope`).
New module.
-/
import Fl4ProofsA64.P3.Stage3FirstScopeA
import Fl4ProofsA64.P3.Stage3SysRecvA
import Fl4ProofsA64.P3.Stage3SysSendA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

/-- The register value a combined call names: the NBSend destination for `NBSendRecv`, else REPLY. -/
def CombCptrA (s : S) (call : Syscall) : U64 :=
  L.mem s (regWA (L.curW s) (if call = .sysNBSendRecv then layout.reg.NBSEND_RECV_DEST else layout.reg.REPLY))

/-- [S] **The combined scope at the reached state** (module docstring). -/
structure CombScopeA (OS N E Rp : Set U64) (rep : Bool) (call : Syscall) (s : S) (a : A) (σ : State Unit) : Prop where
  first : FirstScopeA st OS N E Rp s σ (CombCptrA st s call)
  second : ∀ receiveReply, DispatchCombinedAtA call receiveReply → ∀ (s3 : S) (σ3 : State Unit),
    syscall.handle_invocation st ar s a false false true true (CombCptrA st s call) = ok (.Ok (), s3, a) →
    (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
      (Fl4SpecA64.toBl (CombCptrA st s call).bv)).run σ).1 →
    RecvScopeA st OS N E Rp s3 σ3 true receiveReply

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- **ReplyRecv, NBSendRecv and NBSendWait at the entry** (module docstring). -/
theorem syscallComb_refinesA [PlainStore st] (hM : MaxSpi ar) (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (number : I64) (rep : Bool) (call : Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysReplyRecv ∨ call = .sysNBSendRecv ∨ call = .sysNBSendWait)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      CombScopeA st ar OS N E Rp rep call sb ab τ) :
    kBodyA st ar s a (.syscall number rep call) ⦃ r =>
      StepPostA (fun s' a' τ => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m)
        (kOpA (.syscall number rep call)) σ r ⦄ := by
  refine syscallFront_refinesA (Fin := fun s' a' τ => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m)
    hPl Env number rep call hnum I hCharge ?_ (fun _ _ _ R => R)
  intro Q Rl sb ab τ τPC hpc eb e1 Jr Cn
  have Sc := hScope Q Rl sb ab τ τPC hpc eb e1 Jr Cn
  have key : ∀ rr, DispatchCombinedAtA call rr →
      syscall.dispatch_syscall st ar sb ab (syscallNumberA call) ⦃ r =>
        StepPostA (fun s' a' τ' => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ' m ∧ BodyOKA τ' m)
          (fl4SettleDispatch (maybeHandleInterrupt true)
            (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) τ r ⦄ := fun rr hcc =>
    Jr.combinedBodyScopeA Env.hA hM hPl (A64FrameMasks.of_plain sb) Env.hCs Env.h1 le_rfl hag Env.hmb Env.hmax Env.htu
      hconv rep (maybeHandleInterrupt true) hcc rfl Sc.first (Sc.second rr hcc)
  have h : syscall.dispatch_syscall st ar sb ab (syscallNumberA call) ⦃ r =>
        StepPostA (fun s' a' τ' => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ' m ∧ BodyOKA τ' m)
          (fl4SettleDispatch (maybeHandleInterrupt true)
            (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) τ r ⦄ := by
    rcases hc with rfl | rfl | rfl
    exacts [key _ .replyRecv, key _ .nbsendRecv, key _ .nbsendWait]
  have e : fl4SettleDispatch (maybeHandleInterrupt true)
      (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call) =
      NonDetE.catch (fl4HandleSyscall (Z := Unit) rep call) (fun _ => fl4PreemptionPathIrq) := by
    rw [← preemptionPath_agreeA hlimit hag Env.hmax hconv v2]
    unfold fl4SettleDispatch
    rcases hc with rfl | rfl | rfl <;>
      simp only [fl4DispatchSyscall, fl4HandleSyscall, fl4HandleSyscallWith]
  rw [e] at h
  refine WP.spec_mono h ?_
  rintro r ⟨τ2, mem, R, -⟩
  exact ⟨τ2, mem, R⟩

set_option maxHeartbeats 4000000 in
/-- **ReplyRecv, NBSendRecv and NBSendWait end to end** (module docstring): `kernelEntry_recGA` with `hbody` from
`syscallComb_refinesA`. -/
theorem kernelEntryComb_recGA [PlainStore st] (hM : MaxSpi ar) (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (number : I64) (rep : Bool) (call : Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysReplyRecv ∨ call = .sysNBSendRecv ∨ call = .sysNBSendWait)
    (run : kRuns st s (.syscall number rep call))
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      CombScopeA st ar OS N E Rp rep call sb ab τ)
    (hGap : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m → SchedGapFreeA st m s' a' τ ar tm view)
    (hNat : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    kCodeA st ar s a (.syscall number rep call) ⦃ out =>
      StepPostA (KExitA st ar AR' hPl.ipa m)
        (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_recGA Env.hA hPl arch Env.hCs P s a σ _ run
    (syscallComb_refinesA hM hPl Env hlimit hag hconv v2 number rep call hnum hc I hCharge hScope) hGap hNat

end

end

end Fl4ProofsA64.P3
