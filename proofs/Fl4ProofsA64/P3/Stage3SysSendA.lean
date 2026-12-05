/-
P3 (aarch64, A64-P3 sysfront): **Send, NBSend and Call at the kernel-entry top** (the instance of `P3/Stage3SysFrontA`).

* `SendScopeA`: the four scope premises of `JSyscallA.sendBodyScopeA` ([J] `hFault`, `hArm`, `hErr`, `hPre`), bundled.
* `preemptionPath_agreeA`: `fl4PreemptionPath (maybeHandleInterrupt true) = fl4PreemptionPathIrq` from the five existing
  [P] agreements (`fl4MaxReleaseTime`, `fl4MinBudget`, `maxTicksToUs`, `Fl4TicksToUsLegacyAgree`, the GICv2 `v2`):
  no opaque `hpend`.
* `syscallSend_refinesA`: `kBodyA (.syscall _ rep call)` for `call` = Send / NBSend / Call ends in `A64RelS3`, the
  relation of `kernelEntry_recGA` (`P3/Stage3SysTopA`).

Named premises: those of `sendBodyScopeA` ([P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `IrqPlatA`, `PlainStore`; [J] the
scope, `hCharge`), and the [P] agreements above. New module.
-/
import Fl4ProofsA64.P3.Stage3SysFrontA
import Fl4ProofsA64.P3.Stage3SysTopA
import Fl4ProofsA64.P3.Stage3ScopeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The scope premises of `JSyscallA.sendBodyScopeA`** (module docstring). -/
structure SendScopeA {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
    (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (n : Nat)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) (hPl : ArchPlat ar) (rep : Bool)
    (pending : SMonad Unit Unit) (call : Fl4SpecA64.Syscall) : Prop where
  hFault : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      blocking = true → ∀ (f : error.Fault) (f' : Fl4SpecA64.Fault), CapFaultCorrA f f' →
      faults.handle_fault st ar s a (L.curW s) f ⦃ r => ∃ τ, ((), τ) ∈ (handleFault (Z := Unit) σ.curThread f' σ).1 ∧
        A64RelS3 st AR ar hPl.ipa n Z.Cs r.1 r.2 τ m ⦄
  hArm : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
        (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
        (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef) (argsU : List U64),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU →
      ∀ (r0 : core.result.Result Unit error.Exc) (s0 : S) (a0 : A),
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (r0, s0, a0) → (∀ x, r0 = .Err x → x = error.Exc.Preempted) →
      ∃ Out, DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m hPl.ipa info.label
        (msgLenA info buf) r1.slot blocking calling donate false buf e Out
  hErr : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
        (e : Aeneas.Std.Array obj.Slot 3#usize) (x : error.Exc) (s' : S) (a' : A),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (.Err x, s', a') → x ≠ error.Exc.Preempted →
      (match x with
        | .Sys e2 => if calling then (do let s2 ← syscall.reply_error st s' (L.curW s) e2
                                         ok (core.result.Result.Ok (), s2, a'))
                     else ok (core.result.Result.Ok (), s', a')
        | _ => ok (core.result.Result.Ok (), s', a') : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ r => r.1 = .Ok () ∧ ∃ τ,
        (.ok (), τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl (L.mem s (regWA (L.curW s) layout.reg.CAP)).bv)).run σ).1 ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs r.2.1 r.2.2 τ m ⦄
  hPre : ∀ calling blocking donate s' a' τ,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      syscall.handle_invocation st ar s a calling blocking donate false (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
        ok (.Err error.Exc.Preempted, s', a') → A64RelPS3 st AR ar hPl.ipa n Z.Cs s' a' τ m ∧ PreExitA τ →
      syscall.after_invocation st ar s' a' (.Err error.Exc.Preempted) ⦃ r =>
        r.1 = false ∧ StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m) (fl4PreemptionPath pending) τ r.2 ⦄

/-- The preemption paths of FL4 and of the spec's entry agree under the platform agreements. -/
theorem preemptionPath_agreeA (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME) (hmin : fl4MinBudget = MIN_BUDGET)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv) (hconv : Fl4TicksToUsLegacyAgree)
    (v2 : config_ARM_GIC_V3 = false) :
    fl4PreemptionPath (Z := Unit) (maybeHandleInterrupt true) = fl4PreemptionPathIrq := by
  have cap : fl4MaxConsumedTicks = maxTicksToUs := by rw [hmax]; rfl
  exact (fl4PreemptionPath_eq_l4v hlimit hmin cap hconv).trans (fl4PreemptionPathIrq_eq_l4v v2).symm

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- **Send, NBSend and Call at the entry** (module docstring). -/
theorem syscallSend_refinesA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hIP : IrqPlatA st ar) (Env : FaultEnvA st ar Z) (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (number : I64) (rep : Bool) (call : Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (σ' : State Unit),
      KEntryChargeA st ar AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock
        s a σ' (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ,
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      SendScopeA st ar AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes sb ab τ m hPl rep (maybeHandleInterrupt true) call) :
    kBodyA st ar s a (.syscall number rep call) ⦃ r =>
      StepPostA (fun s' a' τ => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m)
        (kOpA (.syscall number rep call)) σ r ⦄ := by
  refine syscallFront_refinesA (Fin := fun s' a' τ => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m)
    hPl Env number rep call hnum I hCharge ?_ (fun _ _ _ R => R)
  intro Q Rl sb ab τ Jr Cn
  have Sc := hScope Q Rl sb ab τ Jr Cn
  have h := Jr.sendBodyScopeA (hCnt := Cn) hA hM hPl (A64FrameMasks.of_plain sb) hIP rep
    (pending := maybeHandleInterrupt true) call hc Sc.hFault Sc.hArm Sc.hErr Sc.hPre
  have e : fl4SettleDispatch (maybeHandleInterrupt true)
      (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call) =
      NonDetE.catch (fl4HandleSyscall (Z := Unit) rep call) (fun _ => fl4PreemptionPathIrq) := by
    rw [← preemptionPath_agreeA hlimit hag Env.hmax hconv v2]
    unfold fl4SettleDispatch
    rcases hc with rfl | rfl | rfl <;>
      simp only [fl4DispatchSyscall, fl4HandleSyscall, fl4HandleSyscallWith]
  rw [e] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- **Send, NBSend and Call end to end** (module docstring): `kernelEntry_recGA` with `hbody` from
`syscallSend_refinesA`. -/
theorem kernelEntrySend_recGA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hIP : IrqPlatA st ar) (Env : FaultEnvA st ar Z) (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hSig : ∀ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64),
      FireSigWakeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m)
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (number : I64) (rep : Bool) (call : Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall)
    (run : kRuns st s (.syscall number rep call))
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (σ' : State Unit),
      KEntryChargeA st ar AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock
        s a σ' (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ,
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      SendScopeA st ar AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes sb ab τ m hPl rep (maybeHandleInterrupt true) call)
    (hGap : ∀ s' a' τ, ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 → SchedGapFreeA st m s' a' τ ar tm view)
    (hNat : ∀ τ, ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    kCodeA st ar s a (.syscall number rep call) ⦃ out =>
      StepPostA (KExitA st ar AR' hPl.ipa m)
        (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_recGA hA hPl arch Env.hCs P hSig s a σ _ run
    (syscallSend_refinesA hA hM hPl hIP Env hlimit hag hconv v2 number rep call hnum hc I hCharge hScope) hGap hNat

end

end

end Fl4ProofsA64.P3
