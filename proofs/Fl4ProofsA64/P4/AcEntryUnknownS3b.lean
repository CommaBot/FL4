/-
P4 (DESIGN.md §9), A2, AArch64: **integrity of the unknown-syscall entry at the Rust level**
(`kernelEntryUnknown_integrityA`): `KEventA.unknownSyscall` (a `syscall` entry that traps system calls, or whose number is
beyond the API range and not a debug / `SetTLSBase` / `VMEnter` number), composed from P3's `unknownFront_recA`
(`P3/Stage3KEntryUnknownA`) and `kernelEntry_integrityA`'s pieces of E1 (`faultGate_kept`, `budgetThen_integrity`,
`handleFault_cur`, `finishFault`).

The spec body is `fl4SyscallFaultIP` (the subject's own `FAULT_IP` write, `faultIP_kept`) then the budget gate and
`handleFault` of the current thread (any handler: `handleFault_cur`), then `fl4Finish`.

Premises (named): those of P3's `unknownFront_recA` (the fault entries' `deliver`, [J]), `SysChargeA`; [S] `buf = 0` for a
trapped thread (the l4h trap extension is outside the spec) and the number scope of `kRuns`; the policy flags; [P] `hMax`;
`PasRefined` and the current thread the subject's at the entry state; [P] `hV` (`numListRegs ≤ 64` at the entry state).
No [W]. New module.
-/
import Fl4ProofsA64.P4.AcEntryFaultE1
import Fl4ProofsA64.P3.Stage3KEntryUnknownA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3 Fl4AcBase Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [LS : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {Lb : Type}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}
  {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView} {aag : PASA Lb}

set_option maxHeartbeats 4000000 in
/-- **Unknown syscall: integrity at the Rust entry** (module docstring). -/
theorem kernelEntryUnknown_integrityA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (number : I64) (fnum : U64)
    (run : kRuns st s (.unknownSyscall number fnum))
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (deliver : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (faultIpWrA st s) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m →
      FaultDeliverA st ar AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m
        (.UnknownSyscall fnum) (.unknownSyscallException fnum.bv) sb ab τ)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, kBodyA st ar s a (.unknownSyscall number fnum) = ok (s', a') →
      ((), τ) ∈ (kOpA (.unknownSyscall number fnum) σ).1 → BodyOKA τ m →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ)
    (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hV : σ.archState.armGicvcpuNumlistregs ≤ 64) :
    kCodeA st ar s a (.unknownSyscall number fnum) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (.unknownSyscall number fnum) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  have body := unknownFront_recA (AR' := AR') hPl Env number fnum run I hCharge deliver
  have hB : ∀ τp, ((), τp) ∈ (kOpA (.unknownSyscall number fnum) σ).1 →
      Integrity aag σ τp ∧ PasRefined aag τp := by
    intro τp h
    obtain ⟨τPC0, Q1, R1, pc, cur, ⟨I2⟩⟩ := unknownPrefixA hPl Env I
    simp only [kOpA] at h
    rw [nd_gets_bindSc, nd_bind_oneSc pc] at h
    have K0 := faultIP_kept hp hown (show ((), τPC0) ∈ ((fl4SyscallFaultIP σ.curThread : SMonad Unit Unit) σ).1 by
      rw [pc]; exact Set.mem_singleton _)
    have ownPC : aag.objAbs τPC0.curThread = aag.subject := by rw [cur]; exact hown
    have hCh := hCharge Q1 R1 _ pc I2.J
    obtain ⟨⟨b, s1, a1⟩, eb, τ, bspec, -⟩ := spec_existsA (unkGateA hPl I2 hCh)
    obtain ⟨K, ownτ⟩ := faultGate_kept hPl I2 hm K0.2 ownPC bspec
    have R := budgetThen_integrity (aag := aag) bspec K (fun hbt x hx => ?_) h
    · exact ⟨Integrity.trans K0.1 R.1, R.2⟩
    simp only at hbt
    subst hbt
    have J := (I2.J.budgetOkTrueA I2.hvp I2.P I2.hClock I2.hnd I2.C I2.hC I2.hNow I2.hAr I2.hmb
      (fun s1 a1 σ1 hu e J1 En V CI R Act Cl suf => hCh s1 a1 σ1 hu e J1 En V CI R Act Cl suf) eb bspec).1
    rw [nd_gets_bindSc] at hx
    exact handleFault_cur hm K.2 (IpcInvA.ofEntry J.toJStage3EntryA) (vfhSpec_of_entry J.toJStage3A) ownτ hx
  rw [kCodeA_body s a _ run]
  refine WP.spec_bind (reachedResultA body) ?_
  rintro ⟨s1, a1⟩ ⟨eb, τp, op, R, B⟩
  simp only [uncurry_apply_pair]
  refine WP.spec_mono (finishFault Env.hA hPl arch Env.hCs P R B (hFin s1 a1 τp eb op B) hm hact hfire hMax
    (hB τp op) (((hB τp op).1.hyp 0).1 ▸ hV)) ?_
  rintro out ⟨τ, hmem, k⟩
  exact ⟨τ, mem_bindA.2 ⟨((), τp), op, hmem⟩, k⟩

end

end Fl4ProofsA64.P4
