/-
P4 (DESIGN.md §9), S3b, AArch64: **Rust-level integrity of the receive and combined-call entries**
(`kernelEntryRecv_integrityA`: Recv, NBRecv, Wait, NBWait; `kernelEntryComb_integrityA`: ReplyRecv, NBSendRecv,
NBSendWait). The second half of a combined call runs from the first half's record (`RecvPreA`): `IpcCoreA`, not
`IpcInvA`, since a passive server has no scheduling context there.

Premises: those of `syscallRecv_refinesA` / `syscallComb_refinesA`, the policy flags, [P] `hMax`, debug reply off for the
combined calls, `FinFacts` [S]; for the combined calls also `ArmEnv`, `hRest` (`ArmRest`, not yet proved) and
`hNoVM` [S]. New module.
-/
import Fl4ProofsA64.P4.AcEntrySendS3b
import Fl4ProofsA64.P4.AcRecvS3b

set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3 Fl4AcBase Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [LS : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {Lb : Type}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : McState} {Clock : A → MachineState → Prop}

/-- The facts a receive needs, from the record after a combined call's first half. -/
theorem recvFacts_of_pre {n : Nat} {nA : U64}
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m) :
    IpcCoreA σ ∧ VfhSpecA σ ∧ ∃ tc, σ.kheap σ.curThread = some (.tcb tc) ∧
      ∀ u (y : Tcb), σ.kheap u = some (.tcb y) → ipcQueuedThreadState y.tcbState = true → σ.curThread ≠ u := by
  have X := J.toJStage3A
  have core : IpcCoreA σ :=
    { q := AcInvQA.ofEntry X
      qr := AcInvQrA.ofEntry X
      k := FinK.ofEntry X
      al := IpcBufAlignA.ofEntry X
      cn := fun sl c hh hc => by
        obtain ⟨b, hb, hrel⟩ := slotCapRel X hh hc
        exact cnTarget_of_rel X.j.1.st hrel (X.j.1.cv _ hb) }
  have ct : σ.curThread = specPtr (LS.curW s) := J.sr.sch.curThread
  obtain ⟨x, hk, -⟩ := J.ep.tcb _ J.sr.curT
  have hk' : σ.kheap σ.curThread = some (.tcb x) := by rw [ct]; exact hk
  refine ⟨core, vfhSpec_of_entry X, x, hk', fun u y hu hq e => ?_⟩
  rw [e, hu] at hk'
  cases hk'
  rcases J.state hk with h | h <;> rw [h] at hq <;> cases hq

section
variable {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}

/-- **Recv, NBRecv, Wait and NBWait: integrity at the Rust entry** (module docstring). -/
theorem kernelEntryRecv_integrityA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (number : I64) (rep : Bool) (call : Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait)
    (run : kRuns st s (.syscall number rep call))
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (LS.wr s (Endp.regA (LS.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (LS.mem s (regWA (LS.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      ∀ blocking canReply, DispatchRecvAtA call blocking canReply →
        RecvScopeA st OS N E Rp Z.T sb τ blocking canReply)
    (hGap : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    (aag : PASA Lb) (hmq : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hV : ∀ s' a' τp, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τp) ∈ (kOpA (.syscall number rep call) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τp m → FinFacts τp) :
    kCodeA st ar s a (.syscall number rep call) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  have htc : ∃ x, σ.kheap σ.curThread = some (.tcb x) := by
    obtain ⟨x, hk, -⟩ := I.J.ep.tcb _ I.J.sr.curT
    exact ⟨x, by rw [show σ.curThread = specPtr (LS.curW s) from I.J.sr.sch.curThread]; exact hk⟩
  have hbody := syscallRecv_midA hPl Env hlimit hag hconv v2 number rep call hnum hc I hCharge hScope
  refine kernelEntry_integrityA3 Env.hA hPl arch Env.hCs P _ run hbody hGap aag hmq hact hfire hMax
    (fun τp R => ?_) hV
  refine sysRun_integrity hmq hp hown htc R ?_
  intro Q Rl sb ab τ J hpτ hct mem _
  have ownτ : aag.objAbs τ.curThread = aag.subject := by rw [hct]; exact hown
  have I' : IpcInvA τ := IpcInvA.ofEntry J.toJStage3EntryA
  have hv : VfhSpecA τ := vfhSpec_of_entry J.toJStage3A
  unfold NonDetE.catch at mem
  obtain ⟨⟨res, t1⟩, g1, g2⟩ := bind_mem mem
  have run' : ∃ b cr, res = Except.ok () ∧ ((), t1) ∈ ((handleRecv b cr : SMonad Unit Unit) τ).1 := by
    have : ∃ b cr, fl4HandleSyscall (Z := Unit) rep call = NonDetE.liftE (handleRecv b cr) := by
      rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    obtain ⟨b, cr, e⟩ := this
    rw [e] at g1
    obtain ⟨u, s2, g, e2⟩ := liftE_mem g1
    exact ⟨b, cr, (Prod.mk.inj e2).1, by rw [(Prod.mk.inj e2).2]; exact g⟩
  obtain ⟨b, cr, er, hr⟩ := run'
  rw [er] at g2
  have e2 : τp = t1 := (Prod.mk.inj (show ((), τp) = ((), t1) from g2)).2
  rw [e2]
  exact handleRecv_kept hmq hpτ I' hv ownτ b cr hr

/-- **ReplyRecv, NBSendRecv and NBSendWait: integrity at the Rust entry** (module docstring). -/
theorem kernelEntryComb_integrityA [PlainStore st] (hM : MaxSpi ar) (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (number : I64) (call : Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysReplyRecv ∨ call = .sysNBSendRecv ∨ call = .sysNBSendWait)
    (run : kRuns st s (.syscall number false call))
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (LS.wr s (Endp.regA (LS.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (LS.mem s (regWA (LS.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      CombScopeA st ar OS N E Rp Z.T false call sb ab τ)
    (hGap : ∀ s' a' τ, kBodyA st ar s a (.syscall number false call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number false call) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    (aag : PASA Lb) (EnvP : ArmEnv aag) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hNoVM : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (sb : S) (ab : A) (τ : State Unit),
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m →
      ∀ x, τ.kheap τ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM)
    (hRest : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (sb : S) (ab : A) (τ : State Unit),
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m →
      ∀ calling blocking donate first cptr, ArmRest aag τ blocking calling donate first cptr)
    (hV : ∀ s' a' τp, kBodyA st ar s a (.syscall number false call) = ok (s', a') →
      ((), τp) ∈ (kOpA (.syscall number false call) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τp m → FinFacts τp) :
    kCodeA st ar s a (.syscall number false call) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (.syscall number false call) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  have htc : ∃ x, σ.kheap σ.curThread = some (.tcb x) := by
    obtain ⟨x, hk, -⟩ := I.J.ep.tcb _ I.J.sr.curT
    exact ⟨x, by rw [show σ.curThread = specPtr (LS.curW s) from I.J.sr.sch.curThread]; exact hk⟩
  have hbody := syscallComb_midA hM hPl Env hlimit hag hconv v2 number false call hnum hc I hCharge hScope
  refine kernelEntry_integrityA3 Env.hA hPl arch Env.hCs P _ run hbody hGap aag EnvP.mq hact hfire hMax
    (fun τp R => ?_) hV
  refine sysRun_integrity EnvP.mq hp hown htc R ?_
  intro Q Rl sb ab τ J hpτ hct _ mid
  obtain ⟨rr, s3, σ3, -, -, hcw, first, ⟨Q', Rl', stk, P3⟩, second⟩ := mid
  have ownτ : aag.objAbs τ.curThread = aag.subject := by rw [hct]; exact hown
  have htcb := curIdle_of_entry J (hNoVM Q Rl sb ab τ J)
  have K1 := handleInvocation_entry J.toJStage3EntryA EnvP hpτ ownτ htcb false false true true _
    (hRest Q Rl sb ab τ J _ _ _ _ _) _ first
  obtain ⟨core, hv, tc, htc3, hnq⟩ := recvFacts_of_pre P3
  have c3 : σ3.curThread = τ.curThread := by
    rw [show σ3.curThread = specPtr (LS.curW s3) from P3.sr.sch.curThread,
      show τ.curThread = specPtr (LS.curW sb) from J.sr.sch.curThread, hcw]
  have own3 : aag.objAbs σ3.curThread = aag.subject := by rw [c3]; exact ownτ
  have K2 := handleRecv_core EnvP.mq K1.2 core htc3 hnq hv own3 true rr second
  exact ⟨Integrity.trans K1.1 K2.1, K2.2⟩

end

end

end Fl4ProofsA64.P4
