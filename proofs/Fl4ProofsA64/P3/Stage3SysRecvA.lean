/-
P3 (aarch64, A64-P3 recvglue): **Recv, NBRecv, Wait and NBWait at the kernel-entry top** (the receive instance of
`P3/Stage3SysFrontA`, mirror of `P3/Stage3SysSendA`).

* `syscallRecv_refinesA`: `kBodyA (.syscall _ rep call)` for `call` ∈ {Recv, NBRecv, Wait, NBWait} ends in `A64RelS3`
  (`syscallFront_refinesA` with `Fin := A64RelS3`, the dispatch hole filled by `JSyscallA.recvBodyScopeA`, whose
  `BodyOKA` is projected away).
* `kernelEntryRecv_recGA`: the end-to-end top, `kernelEntry_recGA` with that `hbody`.

The only scope argument is `hScope`: a `RecvScopeA` (`P3/Stage3RecvScopeA`) at the entry pre-state `(sb, τ)` of the
dispatch, for each `(blocking, canReply)` of the call. It is **pinned to the reached state**, as `SysChargeA` is: guarded
by the equations the front establishes (`fl4SyscallFaultIP` gives `τPC`, FL4's `budget_ok` from the post-write store
returns `true` with `(sb, ab)`, `fl4BudgetOk τPC` returns `(true, τ)`) and by the `JSyscallA` record there; only the ghost
lists `Q`, `Rl` float. (A scope over every related state would be false: E6/N2, E2/E5, handler endpoints, ...) Its declared scope
limits (E1–E6, N1, N2, cap-fault handler endpoint, `ntfnSc = curSc`) are listed in that module.

Named premises: those of `syscallFront_refinesA` / `kernelEntry_recGA` (`SysChargeA` [J], guarded `hGap` [P]/[S],
`hNat` [S4]; [P] `ArchTotal`, `ArchPlat`, `FaultEnvA`, `FinPlatA`, `ArchSwFA`, the four preemption-path agreements) and
the [S] `hScope`. No new kind. New module.
-/
import Fl4ProofsA64.P3.Stage3SysSendA
import Fl4ProofsA64.P3.Stage3RecvScopeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- **Recv, NBRecv, Wait and NBWait at the entry** (module docstring). -/
theorem syscallRecv_refinesA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (number : I64) (rep : Bool) (call : Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      ∀ blocking canReply, DispatchRecvAtA call blocking canReply →
        RecvScopeA st OS N E Rp Z.T sb τ blocking canReply) :
    kBodyA st ar s a (.syscall number rep call) ⦃ r =>
      StepPostA (fun s' a' τ => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m)
        (kOpA (.syscall number rep call)) σ r ⦄ := by
  refine syscallFront_refinesA (Fin := fun s' a' τ => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m)
    hPl Env number rep call hnum I hCharge ?_ (fun _ _ _ R => R)
  intro Q Rl sb ab τ τPC hpc eb e1 Jr Cn
  have h := Jr.recvBodyScopeA Env.hA hPl Env.hCs Env.h1 Env.hmb Env.hmax Env.htu
    (invoke := fl4HandleInvocationR (Z := Unit) rep) (pending := maybeHandleInterrupt true) call hc
    (hScope Q Rl sb ab τ τPC hpc eb e1 Jr Cn)
  rw [recvSettle_eqA (preemptionPath_agreeA hlimit hag Env.hmax hconv v2) rep call hc] at h
  refine WP.spec_mono h ?_
  rintro r ⟨τ2, mem, R, -⟩
  exact ⟨τ2, mem, R⟩

set_option maxHeartbeats 4000000 in
/-- **Recv, NBRecv, Wait and NBWait end to end** (module docstring): `kernelEntry_recGA` with `hbody` from
`syscallRecv_refinesA`. -/
theorem kernelEntryRecv_recGA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (number : I64) (rep : Bool) (call : Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait)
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
      ∀ blocking canReply, DispatchRecvAtA call blocking canReply →
        RecvScopeA st OS N E Rp Z.T sb τ blocking canReply)
    (hGap : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    (hNat : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    kCodeA st ar s a (.syscall number rep call) ⦃ out =>
      StepPostA (KExitA st ar AR' hPl.ipa m)
        (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_recGA Env.hA hPl arch Env.hCs P s a σ _ run
    (syscallRecv_refinesA hPl Env hlimit hag hconv v2 number rep call hnum hc I hCharge hScope) hGap hNat

end

end

end Fl4ProofsA64.P3
