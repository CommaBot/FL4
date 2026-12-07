/-
P4 (DESIGN.md §9), S3b, AArch64: **Rust-level integrity of every syscall entry** (`kernelEntrySyscall_integrityA`), a
dispatch over the Send, Recv, combined and Yield tops. (`kernelEntry_integrityA` is S0's bridge in `AcBridge`.)

Premises beyond the class tops' platform and policy ones:
* `Sc` (`SysScopeA`): the P3 body refinements' scope premises, each asked only for its class;
* `D` (`EntryDebtA`): **everything P4 has not proved yet** (the reply cancel `hRY`, `delSrc`, `RestHooksA`,
  `FinFacts` [S], the VCPU scope [S]). Discharging one of them changes this record, not the theorem.
`ArchInvOk` is not a premise (`ArchInvOk.of_ipa`, [P] `hI`). New module.
-/
import Fl4ProofsA64.P4.AcFinThread
import Fl4ProofsA64.P4.AcFinVsArms
import Fl4ProofsA64.P4.AcEntryRecvS3b
import Fl4ProofsA64.P4.AcEntryYieldS3b
import Fl4ProofsA64.P4.AcVcpuNv

set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3 Fl4AcBase Fl4Spec Fl4SpecA64 Classical

noncomputable section

def IsSendCall (c : Syscall) : Prop := c = .sysSend ∨ c = .sysNBSend ∨ c = .sysCall
def IsRecvCall (c : Syscall) : Prop := c = .sysRecv ∨ c = .sysNBRecv ∨ c = .sysWait ∨ c = .sysNBWait
def IsCombCall (c : Syscall) : Prop := c = .sysReplyRecv ∨ c = .sysNBSendRecv ∨ c = .sysNBSendWait

variable {S : Type} {st : machine.Store S} [LS : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {Lb : Type}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : McState} {Clock : A → MachineState → Prop}

/-- The scope premises of the P3 body refinements, per syscall class. -/
structure SysScopeA (st : machine.Store S) [LS : LawfulStore st] (ar : machine.Arch A) (AR' : A → HwRootA → Prop) (Z : XSetsA)
    (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (hPl : ArchPlat ar) (m : McState)
    (s : S) (a : A) (σ : State Unit) (Clock : A → MachineState → Prop) (call : Syscall) : Prop where
  send : IsSendCall call → ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
    fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
    syscall.budget_ok st ar (LS.wr s (Endp.regA (LS.curW s) layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (LS.mem s (regWA (LS.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
    fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
    JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
    SendScopeA st ar AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      fl4A64Platform.numNodes sb ab τ m Clock hPl false (maybeHandleInterrupt true) call
  recv : IsRecvCall call → ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
    fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
    syscall.budget_ok st ar (LS.wr s (Endp.regA (LS.curW s) layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (LS.mem s (regWA (LS.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
    fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
    JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
    ∀ blocking canReply, DispatchRecvAtA call blocking canReply →
      RecvScopeA st OS N E Rp Z.T sb τ blocking canReply
  comb : IsCombCall call → ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
    fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
    syscall.budget_ok st ar (LS.wr s (Endp.regA (LS.curW s) layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (LS.mem s (regWA (LS.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
    fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
    JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
    CombScopeA st ar OS N E Rp Z.T false call sb ab τ

/-- **What P4 has not proved yet**, at one syscall entry. Fields guarded by a class are not asked of the other calls. -/
structure EntryDebtA (st : machine.Store S) [LS : LawfulStore st] (ar : machine.Arch A) (AR' : A → HwRootA → Prop) (Z : XSetsA)
    (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (hPl : ArchPlat ar) (m : McState)
    (s : S) (a : A) (σ : State Unit) (aag : PASA Lb) (number : I64) (rep : Bool) (call : Syscall) : Prop where
  /-- Stands in for S2f's `hRY` **[J-pending]**: unguarded (every `PasRefined` state), goes away once S2f proves it. -/
  replyCancel : IsSendCall call ∨ IsCombCall call → ∀ (t : ObjRef) (σ : State Unit) r, PasRefined aag σ →
    aag.objAbs t = aag.subject → tcbStates σ t = some (.blockedOnReply r) →
    ∀ y ∈ ((cancelIpc t : SMonad Unit Unit) σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2
  delSrc : IsSendCall call ∨ IsCombCall call → ∀ sl src c, aag.objAbs sl.1 = aag.subject → ∀ s : State Unit,
    PasRefined aag s → capsOfState s src = some c → ∀ x ∈ ((capDeleteOne sl : SMonad Unit Unit) s).1,
    capsOfState x.2 src = some c
  noVM : IsSendCall call ∨ IsCombCall call → AtPostBudgetA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
    hPl.ipa m s a σ (fun _ _ _ _ τ => ∀ x, τ.kheap τ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM)
  hooks : IsSendCall call ∨ IsCombCall call → AtPostBudgetA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
    hPl.ipa m s a σ (fun _ _ _ _ τ => RestHooksA aag τ)
  preempt : IsSendCall call → AtPostBudgetA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ
    (fun _ _ sb _ τ => ∀ (calling blocking donate : Bool) (τ1 : State Unit) (s1 : S) (a1 : A),
      (.error (), τ1) ∈ ((fl4HandleInvocationR (Z := Unit) false calling blocking donate false
        (Fl4SpecA64.toBl (LS.mem sb (regWA (LS.curW sb) layout.reg.CAP)).bv)).run τ).1 →
      A64RelPS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s1 a1 τ1 m →
      ∀ (r : S × A) (τm : State Unit), syscall.mcs_preemption_point st ar s1 a1 = ok r →
        A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs r.1 r.2 τm m → FinFacts τm ∧ NoVirtNext τm)
  finish : ∀ s' a' τp, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
    ((), τp) ∈ (kOpA (.syscall number rep call) σ).1 →
    A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τp m → FinFacts τp

variable {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}

/-- **Every syscall: integrity at the Rust entry** (module docstring). -/
theorem kernelEntrySyscall_integrityA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hIP : IrqPlatA st ar) (Env : FaultEnvA st ar Z) (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (number : I64) (rep : Bool) (call : Syscall) (hnum : number = syscallNumberA call)
    (hrep : IsSendCall call ∨ IsCombCall call → rep = false)
    (run : kRuns st s (.syscall number rep call))
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (Sc : SysScopeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl m s a σ Clock call)
    (hGap : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    (aag : PASA Lb) (hmq : aag.mayEditReadyQueues) (hdom : aag.mayChangeDomains)
    (hgrant : aag.subject ∈ aag.replyGrantLabels) (hsend : aag.maySendIrqs) (hact : aag.mayActivate)
    (hfire : aag.mayFireTimers) (hchunk : ResetChunkBitsP) (hI : fl4A64Platform.s2IpaBits = 40)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (D : EntryDebtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl m s a σ aag number rep call) :
    kCodeA st ar s a (.syscall number rep call) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  have env : IsSendCall call ∨ IsCombCall call → ArmEnv aag := fun h =>
    { mq := hmq, domains := hdom, grant := hgrant, limit := hlimit, minBudget := hag, chunk := hchunk
      arch := ArchInvOk.of_ipa aag hI, finRest := finRest_K'' hmq (D.replyCancel h), archFin := archFinOk_holds_K''
      delSrc := D.delSrc h }
  have cls : IsSendCall call ∨ IsRecvCall call ∨ IsCombCall call ∨ call = .sysYield := by
    cases call <;> simp [IsSendCall, IsRecvCall, IsCombCall]
  rcases cls with hc | hc | hc | rfl
  · have h : IsSendCall call ∨ IsCombCall call := Or.inl hc
    obtain rfl := hrep h
    exact kernelEntrySend_integrityA hA hM hPl hIP Env hlimit hag hconv v2 arch P number call hnum hc run I hCharge
      (Sc.send hc) hGap aag (env h) hact hfire hMax hp hown (D.noVM h) (D.hooks h) hsend (D.preempt hc) D.finish
  · exact kernelEntryRecv_integrityA hPl Env hlimit hag hconv v2 arch P number rep call hnum hc run I hCharge
      (Sc.recv hc) hGap aag hmq hact hfire hMax hp hown D.finish
  · have h : IsSendCall call ∨ IsCombCall call := Or.inr hc
    obtain rfl := hrep h
    exact kernelEntryComb_integrityA hM hPl Env hlimit hag hconv v2 arch P number call hnum hc run I hCharge
      (Sc.comb hc) hGap aag (env h) hact hfire hMax hp hown (D.noVM h) (D.hooks h) D.finish
  · exact kernelEntryYield_integrityA hPl Env hlimit hag hconv v2 hLimit arch P number rep hnum run I hCharge hGap aag
      hmq hact hfire hMax hp hown D.finish

end

end Fl4ProofsA64.P4
