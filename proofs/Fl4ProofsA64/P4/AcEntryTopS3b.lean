/-
P4 (DESIGN.md §9), S3b, AArch64: **the syscall entry's integrity, composed from the run's decomposition.**

* `sysRun_integrity`: along `SysRunA` (the `FAULT_IP` write, the budget gate, the dispatcher run) `Integrity ∧ PasRefined`
  hold from the entry state, given them for the dispatcher run from the post-budget state `τ` (`hD`, guarded by the run
  and the syscall-entry record at `τ`).
* `kernelEntry_integrityA3`: the Rust-level theorem: `kCodeA` of a system call, with the P3 record and the run's
  decomposition from the body (`syscall*_midA`), the finish half from the record (`fl4Finish_of_rel`).

Premises: those of the P3 entry (`ArchSwFA`, `FinPlatA`, `hGap`), the policy flags, [P] `hMax`, `hD` (the dispatcher,
still to be discharged per call class) and [P] `hV` (`numListRegs ≤ 64` at the body's outcomes). New module.
-/
import Fl4ProofsA64.P4.AcEntryFrontS3b
import Fl4ProofsA64.P4.AcFinIpc
import Fl4ProofsA64.P4.AcEntryTwoStageS3b
import Fl4ProofsA64.P4.AcVfhBridgeA
import Fl4ProofsA64.P4.AcIpcInv
import Fl4ProofsA64.P3.Stage3MidA

set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3 Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [LS : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {Lb : Type}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : McState}

instance ctUpdateTimestamp : IsCT (fl4UpdateTimestamp : SMonad Unit Unit) := by
  have : ∀ now, IsCT (NonDet.modify (fl4TimestampState now) : SMonad Unit Unit) := fun _ => ctModify _ fun _ => rfl
  unfold fl4UpdateTimestamp
  infer_instance

instance ctSetThreadStateA (t : ObjRef) (v : ThreadState) : IsCT (setThreadState t v : SMonad Unit Unit) :=
  ⟨fun _ _ hx => by
    obtain ⟨_, hk, -⟩ := setThreadState_out hx
    exact (setThreadState_shape hk hx).2.1⟩

/-- **The run facts that reach the post-budget state** `τ` (at the store `sb`, arch `ab`): the `FAULT_IP` write, the budget
gate returning `true`, `fl4BudgetOk`. The guard of every premise the syscall tops ask at the post-budget record. -/
def PostBudgetA (st : machine.Store S) [LS : LawfulStore st] (ar : machine.Arch A) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (sb : S) (ab : A) (τ : Fl4SpecA64.State Unit) : Prop :=
  ∃ τPC : Fl4SpecA64.State Unit, fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) ∧
    syscall.budget_ok st ar (faultIpWrA st s) a = ok (true, sb, ab) ∧
    fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False)

/-- A property of the post-budget record, **guarded by the run** that reaches it (as `hScope`'s antecedents). -/
def AtPostBudgetA (st : machine.Store S) [LS : LawfulStore st] (ar : machine.Arch A)
    (AR' : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64)
    (m : McState) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (P : (U64 → U64 → List U64) → (U64 → List U64) → S → A → Fl4SpecA64.State Unit → Prop) : Prop :=
  ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (sb : S) (ab : A) (τ : Fl4SpecA64.State Unit),
    PostBudgetA st ar s a σ sb ab τ →
    JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar nA)) sb ab τ m → P Q Rl sb ab τ

/-- **Integrity along a system call's run** (module docstring). -/
theorem sysRun_integrity {aag : PASA Lb} {rep : Bool} {call : Fl4SpecA64.Syscall}
    {Mid : (U64 → U64 → List U64) → (U64 → List U64) → S → A → Fl4SpecA64.State Unit → Fl4SpecA64.State Unit → Prop}
    {σp : Fl4SpecA64.State Unit} (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ)
    (hown : aag.objAbs σ.curThread = aag.subject) (htc : ∃ x, σ.kheap σ.curThread = some (.tcb x))
    (R : SysRunA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m s a σ rep call Mid σp)
    (hD : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (sb : S) (ab : A) (τ : Fl4SpecA64.State Unit),
      PostBudgetA st ar s a σ sb ab τ →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar nA)) sb ab τ m →
      PasRefined aag τ → τ.curThread = σ.curThread →
      ((), σp) ∈ (NonDetE.catch (fl4HandleSyscall (Z := Unit) rep call) (fun _ => fl4PreemptionPathIrq) τ).1 →
      Mid Q Rl sb ab τ σp → Integrity aag τ σp ∧ PasRefined aag σp) :
    Integrity aag σ σp ∧ PasRefined aag σp := by
  obtain ⟨Q, Rl, τPC, τ, b, sb, ab, pc, Jw, ebr, eb, hf, ht⟩ := R
  have mpc : ((), τPC) ∈ ((fl4SyscallFaultIP σ.curThread : SMonad Unit Unit) σ).1 := by
    rw [pc]; exact Set.mem_singleton _
  have K1 : Kept aag σ τPC := faultIP_kept hp hown mpc
  obtain ⟨x, hx⟩ := htc
  have e1 := faultIP_eqA hx
  rw [pc] at e1
  have eτ : τPC = updK σ σ.curThread (.tcb (setReg x faultRegister
      (x.tcbArch.tcbContext.userRegs nextInstructionRegister - 4))) := by
    have := congrArg Prod.fst e1
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 this)).2
  have cPC : τPC.curThread = σ.curThread := by rw [eτ]; rfl
  have htcPC : ∃ y, τPC.kheap τPC.curThread = some (.tcb y) := by
    rw [cPC, eτ]
    exact ⟨_, by rw [updK_kheap, Function.update_self]⟩
  have ownPC : aag.objAbs τPC.curThread = aag.subject := by rw [cPC]; exact hown
  have mb : (b, τ) ∈ ((fl4BudgetOk : SMonad Unit Bool) τPC).1 := by rw [eb]; exact Set.mem_singleton _
  have K2 : Kept aag τPC τ := budgetOk_kept hm K1.2 ownPC htcPC (IpcInvA.ofEntry Jw.toJStage3EntryA)
    (vfhSpec_of_entry Jw.toJStage3A) mb
  have K : Integrity aag σ τ := Integrity.trans K1.1 K2.1
  cases b with
  | false => rw [hf rfl]; exact ⟨K, K2.2⟩
  | true =>
    obtain ⟨J, -, mem, mid⟩ := ht rfl
    have ctb : IsCT (fl4BudgetOk : SMonad Unit Bool) := by
      unfold fl4BudgetOk fl4CheckBudgetRestart
      infer_instance
    have cτ : τ.curThread = σ.curThread := (ctb.ct τPC _ mb).trans cPC
    have D := hD Q Rl sb ab τ ⟨τPC, pc, ebr, eb⟩ J K2.2 cτ mem mid
    exact ⟨Integrity.trans K D.1, D.2⟩

section
variable {Cs : Set U64} {tm : A → Nat → DeadlineViewA} {view : Fl4SpecA64.State Unit → Fl4TimerView}

/-- **The entry, two stages, run-guarded**: `kernelEntry_integrityA2` with the body half asked only at outcomes the body
relates (`P`). -/
theorem kernelEntry_integrityA3 (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR')
    (e : KEventA) (run : kRuns st s e) {Run : Fl4SpecA64.State Unit → Prop}
    (hbody : kBodyA st ar s a e ⦃ r => StepPostA (fun s' a' τ =>
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m ∧ Run τ) (kOpA e) σ r ⦄)
    (hGap : ∀ s' a' τ, kBodyA st ar s a e = ok (s', a') → ((), τ) ∈ (kOpA e σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' →
        SchedGapFreeA st m' s' a' τ ar tm view)
    (aag : PASA Lb) (hmq : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375)
    (hB : ∀ τp, Run τp → Integrity aag σ τp ∧ PasRefined aag τp)
    (hV : ∀ s' a' τp, kBodyA st ar s a e = ok (s', a') → ((), τp) ∈ (kOpA e σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τp m → τp.archState.armGicvcpuNumlistregs ≤ 64) :
    kCodeA st ar s a e ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA e >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  rw [kCodeA_body s a e run]
  refine WP.spec_bind (reachedResultA hbody) ?_
  rintro ⟨s1, a1⟩ ⟨eb, τp, op, R, hrun⟩
  simp only [uncurry_apply_pair]
  refine WP.spec_mono (A64RelS3.finishA hA hPl arch hCs P (hGap s1 a1 τp eb op) R) ?_
  rintro out ⟨τ, hm, k⟩
  have hb := hB τp hrun
  have hf := fl4Finish_of_rel (ar := ar) hMax R hb.2 (hV s1 a1 τp eb op R) hmq hact hfire hm
  exact ⟨τ, mem_bindA.2 ⟨((), τp), op, hm⟩, k, Integrity.trans hb.1 hf.1, hf.2⟩

end

end

end Fl4ProofsA64.P4
