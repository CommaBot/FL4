/-
P4 (DESIGN.md §9), S3b, AArch64: **Rust-level integrity of the Send, NBSend and Call entries**
(`kernelEntrySend_integrityA`): `kCodeA` ends related to a spec outcome `τ` of the entry with
`Integrity aag σ τ ∧ PasRefined aag τ`.

**Not the final top.** Beyond `syscallSend_refinesA`'s premises, the policy flags, [P] `hMax`, debug reply off and
`ArmEnv` (`ArchInvOk`, `ArchFinOk` [W], S2f's hooks, [P] constants), it still carries, all guarded by the syscall-entry
record at the post-budget state:
* `hHooks` (`RestHooksA`, `AcArmWireS3b`): the named hooks of S3b-A's `armRest_of_factsB` (`ArmRest` itself is `armRest_entry`),
  **not yet theorems** (S3b-A2, S2f, line (b)); guarded by the run that reaches the post-budget record (`AtPostBudgetA`);
* the preemption path is proved (`preempt_send_kept`); it takes `maySendIrqs` and [S] `hFm`: `FinFacts` and the S1 scope
  `NoVirtNext` (the next accepted line is not a virtualisation line) at the record between the budget step and the interrupt,
  guarded by the preempted run (`herr`, `R1`). The global `∀ k, NoVirt (irqOracle k)` is gone: the `w1` witness world's oracle
  is the VGIC-maintenance line ("no pending interrupt"), so it does not reach the preempt branch and a witness does not
  exercise this path;
* `hNoVM` [S] (VCPU), run-guarded, and `FinFacts` [S] (the finish half: `Inv0`).
New module.
-/
import Fl4ProofsA64.P4.AcEntryTopS3b
import Fl4ProofsA64.P4.AcDispatchS3b
import Fl4ProofsA64.P4.AcPreemptS3b
import Fl4ProofsA64.P4.AcIrqBridge
import Fl4ProofsA64.P4.AcArmWireS3b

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

theorem TmoCur.ofCore {σ : State Unit} (I : IpcCoreA σ) (hv : VfhSpecA σ) : TmoCur σ := by
  intro tc htc
  refine ⟨(hv σ.curThread tc htc).2, fun ref badge rights hcap' dest q hep => ?_⟩
  have hh : HolderOkA σ (getTcbTimeoutHandlerPtr σ.curThread).1 := Or.inl ⟨tc, htc⟩
  have hc3 : capsOfState σ (getTcbTimeoutHandlerPtr σ.curThread) = some (.endpointCap ref badge rights) := by
    rw [capsOfState_timeout htc, hcap']
  obtain ⟨td, reply, pl, hd, hst⟩ := I.recvHead hh hc3 hep
  obtain ⟨hal', hnw'⟩ := I.buf hd
  exact ⟨reply, td, pl, hd, hst, hal', hnw'⟩

/-- **The preemption path of a preempted send**, from the record at the preempted state and the record at the point
between the budget step and the interrupt (`PreemptMidA`). [S] there: `FinFacts` and non-virtualisation lines. -/
theorem preempt_send_kept {aag : PASA Lb} (hm : aag.mayEditReadyQueues) (hsend : aag.maySendIrqs)
    (hMax : kernelConfig.maxIRQ = 5375) (v2 : config_ARM_GIC_V3 = false) {nA : U64} {n : Nat} {Cs : Set U64}
    {s1 : S} {a1 : A} {τ1 σp : State Unit} (hp : PasRefined aag τ1) (hown : aag.objAbs τ1.curThread = aag.subject)
    (R1 : A64RelPS3 st AR' ar nA n Cs s1 a1 τ1 m)
    (mid : PreemptMidA st ar AR' nA n Cs m s1 a1 τ1 (maybeHandleInterrupt true) σp)
    (hFm : ∀ (r : S × A) (τm : State Unit), syscall.mcs_preemption_point st ar s1 a1 = ok r →
      A64RelS3 st AR' ar nA n Cs r.1 r.2 τm m → FinFacts τm ∧ NoVirtNext τm) : Integrity aag τ1 σp ∧ PasRefined aag σp := by
  obtain ⟨m', -, Z', H', OS', U', Ac', Pp', Tb', Lv', ia', ie', N', E', Rp', Bf', stack', κ', -, J, -⟩ := R1
  have core : IpcCoreA τ1 :=
    { q := AcInvQA.ofEntry J
      qr := AcInvQrA.ofEntry J
      k := FinK.ofEntry J
      al := IpcBufAlignA.ofEntry J
      cn := fun sl c hh hc => by
        obtain ⟨b, hb, hrel⟩ := slotCapRel J hh hc
        exact cnTarget_of_rel J.j.1.st hrel (J.j.1.cv _ hb) }
  have htc : ∃ tc, τ1.kheap τ1.curThread = some (.tcb tc) := by
    obtain ⟨x, hk, -⟩ := J.ep.tcb _ J.sr.curT
    exact ⟨x, by rw [show τ1.curThread = specPtr (LS.curW s1) from J.sr.sch.curThread]; exact hk⟩
  have B : BudP aag τ1 := ⟨hp, hown, htc, TmoCur.ofCore core (vfhSpec_of_entry J)⟩
  obtain ⟨r, τm, seen, Rm, bm, tail⟩ := mid
  obtain ⟨y, hy, hx⟩ := preemptionPath_split _ bm
  have ey : τm = y.2 := (Prod.mk.inj (show ((), τm) = ((), y.2) from hx)).2
  have K1 := preemptBudget_kept hm B hy
  rw [← ey] at K1
  have hF := hFm r τm seen Rm
  obtain ⟨m2, -, Z2, H2, OS2, U2, Ac2, Pp2, Tb2, Lv2, ia2, ie2, N2, E2, Rp2, Bf2, stack2, κ2, -, J2, -⟩ := Rm
  have SI : SigInv aag (sigSet τm) τm :=
    { pas := K1.2, qb := sigSet_queueBlocked hMax J2, inv0 := hF.1, bs := sigSet_boundShape hMax J2, bnd := sigSet_bound τm }
  rw [← fl4MaybeHandleInterrupt_eq_l4v v2] at tail
  have K2 := fl4MaybeHandleInterrupt_sig_true hm hsend τm ⟨⟨SI, sigSet_nodesIn τm⟩, hF.2⟩ _ tail
  exact ⟨Integrity.trans K1.1 K2.1, K2.2.pas⟩

/-- At the syscall-entry record, a current thread not running a VM is `running` or `restart`. -/
theorem curIdle_of_entry {n : Nat} {J5 J7 : JSlotA S}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hnv : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM) :
    ∃ t, σ.kheap σ.curThread = some (.tcb t) ∧ IdleSt t.tcbState := by
  have ct : σ.curThread = specPtr (LS.curW s) := J.sr.sch.curThread
  obtain ⟨x, hk, -⟩ := J.ep.tcb _ J.sr.curT
  have hk' : σ.kheap σ.curThread = some (.tcb x) := by rw [ct]; exact hk
  refine ⟨x, hk', ?_⟩
  have h1 := (J.ep.at_tcb J.sr.curT hk).st
  have nv := hnv x hk'
  rcases J.running with e | e | e <;> rw [e] at h1 <;>
    (rcases hs : x.tcbState with _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> rw [hs] at h1 nv <;>
      simp [tsCode, sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, IdleSt] at h1 nv ⊢)

/-- **Send, NBSend and Call: integrity at the Rust entry** (module docstring). -/
theorem kernelEntrySend_integrityA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hIP : IrqPlatA st ar) (Env : FaultEnvA st ar Z) (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (number : I64) (call : Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall)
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
      SendScopeA st ar AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes sb ab τ m Clock hPl false (maybeHandleInterrupt true) call)
    (hGap : ∀ s' a' τ, kBodyA st ar s a (.syscall number false call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number false call) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    (aag : PASA Lb) (EnvP : ArmEnv aag) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hNoVM : AtPostBudgetA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ
      (fun _ _ _ _ τ => ∀ x, τ.kheap τ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM))
    (hHooks : AtPostBudgetA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ
      (fun _ _ _ _ τ => RestHooksA aag τ))
    (hsend : aag.maySendIrqs)
    (hFm : AtPostBudgetA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ
      (fun _ _ sb _ τ => ∀ (calling blocking donate : Bool) (τ1 : State Unit) (s1 : S) (a1 : A),
        (.error (), τ1) ∈ ((fl4HandleInvocationR (Z := Unit) false calling blocking donate false
          (Fl4SpecA64.toBl (LS.mem sb (regWA (LS.curW sb) layout.reg.CAP)).bv)).run τ).1 →
        A64RelPS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s1 a1 τ1 m →
        ∀ (r : S × A) (τm : State Unit), syscall.mcs_preemption_point st ar s1 a1 = ok r →
          A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs r.1 r.2 τm m → FinFacts τm ∧ NoVirtNext τm))
    (hV : ∀ s' a' τp, kBodyA st ar s a (.syscall number false call) = ok (s', a') →
      ((), τp) ∈ (kOpA (.syscall number false call) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τp m → FinFacts τp) :
    kCodeA st ar s a (.syscall number false call) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (.syscall number false call) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  have htc : ∃ x, σ.kheap σ.curThread = some (.tcb x) := by
    obtain ⟨x, hk, -⟩ := I.J.ep.tcb _ I.J.sr.curT
    exact ⟨x, by rw [show σ.curThread = specPtr (LS.curW s) from I.J.sr.sch.curThread]; exact hk⟩
  have hbody := syscallSend_midA hA hM hPl hIP Env hlimit hag hconv v2 number false call hnum hc I hCharge hScope
  refine kernelEntry_integrityA3 Env.hA hPl arch Env.hCs P _ run hbody hGap aag EnvP.mq hact hfire hMax
    (fun τp R => ?_) hV
  refine sysRun_integrity EnvP.mq hp hown htc R ?_
  intro Q Rl sb ab τ G J hpτ hct _ mid
  have ownτ : aag.objAbs τ.curThread = aag.subject := by rw [hct]; exact hown
  have htcb := curIdle_of_entry J (hNoVM Q Rl sb ab τ G J)
  obtain ⟨calling, blocking, donate, -, hm⟩ := mid
  have inv := handleInvocation_entry J.toJStage3EntryA EnvP hpτ ownτ htcb calling blocking donate false
    (Fl4SpecA64.toBl (LS.mem sb (regWA (LS.curW sb) layout.reg.CAP)).bv) (armRest_entry J.toJStage3EntryA EnvP hpτ ownτ htcb hMax (hHooks Q Rl sb ab τ G J) blocking calling donate false _)
  rcases hm with hok | ⟨τ1, s1, a1, herr, R1, -, -, hcw, mid'⟩
  · exact inv _ hok
  · have K1 := inv _ herr
    have c1 : τ1.curThread = τ.curThread := by
      obtain ⟨m', -, Z', H', OS', U', Ac', Pp', Tb', Lv', ia', ie', N', E', Rp', Bf', stack', κ', -, J1, -⟩ := R1
      rw [show τ1.curThread = specPtr (LS.curW s1) from J1.sr.sch.curThread,
        show τ.curThread = specPtr (LS.curW sb) from J.sr.sch.curThread, hcw]
    have own1 : aag.objAbs τ1.curThread = aag.subject := by rw [c1]; exact ownτ
    have K2 := preempt_send_kept EnvP.mq hsend hMax v2 K1.2 own1 R1 mid' (hFm Q Rl sb ab τ G J calling blocking donate τ1 s1 a1 herr R1 ) 
    exact ⟨Integrity.trans K1.1 K2.1, K2.2⟩

end

end Fl4ProofsA64.P4
