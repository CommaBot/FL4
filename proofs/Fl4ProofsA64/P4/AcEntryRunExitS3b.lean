/-
P4 (DESIGN.md §9), E2, AArch64: **Rust-level integrity of the guest-run exits** (`kernelEntry_runExit_integrityA`,
`kernelEntry_runVppi_integrityA`): the entry `.guest (.runExit ..)` / `.guest (.runVppi ..)` (a guest exit of an `ARMVCPURun`;
spec body `fl4HandleVcpuRunExit`) composed from P3's `kBody_runExitA` / `kBody_runVppiA` and `kernelEntry_integrityA2`.

* `IpcInvA.ofGuest`: `IpcInvA` at a guest entry (`IpcInvA.ofEntry` with `AcInvCurA` from `CurInvA` and `CnWfA` from the record).
* `runExit_bodyIntegrity`: the body half, `fl4HandleVcpuRunExit_ok'` (S4d/S4f) with `BudP` from the entry facts
  (`BudP.ofInv`: `PasRefined`, the current thread the subject's, `IpcInvA`, `VfhSpecA`), `FinK` from the record, `FreeSt` of the
  current thread from `CurInvA` (`ipcQueuedThreadState = false`), and the [P] constants from `VcpuExitInA`/`FinPlatA`.
* the finish half is `AcEntryTwoStageS3b.fl4Finish_of_rel` (`fl4Finish_sig` at the record); its scoped fact `FinVm` ([S],
  S1/S4: no thread runs a guest at the post-body state) is the **one guarded hypothesis** `hV`, as in every other entry top.

Premises (named): P3's, the policy flags, [P] `hMax`, `PasRefined` and the current thread the subject's at the entry state
(`hp`, `hown`: the P4 entry facts), [S] `hV` (guarded by the run). No [W], no hook. New module.
-/
import Fl4ProofsA64.P4.AcEntryTwoStageS3b
import Fl4ProofsA64.P4.AcVcpuExit2
import Fl4ProofsA64.P4.AcVfhBridgeA
import Fl4ProofsA64.P4.AcVcpuNv
import Fl4ProofsA64.P3.Stage3VcpuExitWireA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3 Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [LS : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {Lb : Type}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : McState}

/-- **`IpcInvA` at a guest entry**: `IpcInvA.ofEntry` needs only `CurInvA` from the entry record. -/
theorem IpcInvA.ofGuest {n : Nat} {J7 : JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) (hc : CurInvA σ) :
    IpcInvA σ :=
  { q := AcInvQA.ofEntry J
    qr := AcInvQrA.ofEntry J
    k := FinK.ofEntry J
    al := IpcBufAlignA.ofEntry J
    cur := by
      obtain ⟨t, hk, hsc, hq⟩ := hc.tcb
      exact ⟨t, _, hk, hsc, hq⟩
    cn := by
      intro sl c hh hcap
      obtain ⟨b, hb, hrel⟩ := slotCapRel J hh hcap
      exact cnTarget_of_rel J.j.1.st hrel (J.j.1.cv _ hb) }

/-- **The body half of a guest-run exit**: `fl4HandleVcpuRunExit e` keeps `Integrity` and `PasRefined` from the entry record of a
guest entry (`VcpuExitInA`), given `PasRefined` and the current thread the subject's. -/
theorem runExit_bodyIntegrity {aag : PASA Lb} {n : Nat} {J7 : JSlotA S} {Clock : A → MachineState → Prop}
    (hmq : aag.mayEditReadyQueues) (hcap : fl4MaxConsumedTicks = maxTicksToUs)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ)
    (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject) (e : RunExit) :
    ∀ τp, ((), τp) ∈ ((fl4HandleVcpuRunExit e : SMonad Unit Unit) σ).1 → Integrity aag σ τp ∧ PasRefined aag τp := by
  intro τp h
  have Iinv : IpcInvA σ := IpcInvA.ofGuest J I.en.curInv
  obtain ⟨tc, hk, -, hq⟩ := I.en.curInv.tcb
  exact fl4HandleVcpuRunExit_ok' hmq I.hLim I.hMin hcap I.hconv e
    (BudP.ofInv hp hown ⟨tc, hk⟩ Iinv (vfhSpec_of_entry J)) hown hk (FreeSt.of_notQueued hq) hp (FinK.ofEntry J) ((), τp) h

section
variable {Cs : Set U64} {tm : A → Nat → DeadlineViewA} {view : Fl4SpecA64.State Unit → Fl4TimerView}
  {Clock : A → MachineState → Prop}

/-- **Rust-level integrity of the `runExit` guest entry.** -/
theorem kernelEntry_runExit_integrityA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR')
    (J : JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (I : VcpuExitInA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ) (hZ : Z.Cs = Cs)
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (hne : stopSpec ≠ .vppi) (w1 w2 w3 : U64)
    (hGap : ∀ s' a' τ, kBodyA st ar s a (kRunExitE stop w1 w2 w3 stopSpec) = ok (s', a') →
      ((), τ) ∈ (kOpA (kRunExitE stop w1 w2 w3 stopSpec) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    (aag : PASA Lb) (hmq : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hV : ∀ s' a' τp, kBodyA st ar s a (kRunExitE stop w1 w2 w3 stopSpec) = ok (s', a') →
      ((), τp) ∈ (kOpA (kRunExitE stop w1 w2 w3 stopSpec) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τp m → τp.archState.armGicvcpuNumlistregs ≤ 64) :
    kCodeA st ar s a (kRunExitE stop w1 w2 w3 stopSpec) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (kRunExitE stop w1 w2 w3 stopSpec) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_integrityA2 hA hPl arch hCs P s a σ (kRunExitE stop w1 w2 w3 stopSpec) (show True from trivial)
    (kBody_runExitA hA hPl hCs P J I hZ hstop hne w1 w2 w3) hGap aag hmq hact hfire hMax
    (runExit_bodyIntegrity hmq ((show fl4MaxConsumedTicks = core.num.U64.MAX.bv from rfl).trans P.hmax.symm) J I hp hown
      ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩) hV

/-- **Rust-level integrity of the `runVppi` guest entry** (the same body with the VPPI exit). -/
theorem kernelEntry_runVppi_integrityA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR')
    (J : JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (I : VcpuExitInA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ) (hZ : Z.Cs = Cs)
    (hClMask : ∀ a' ms (irq : U64) (b : Bool), Clock a' ms → ar.mask_irq a' irq b ⦃ a'' => Clock a'' ms ⦄)
    (irq : U64)
    (hGap : ∀ s' a' τ, kBodyA st ar s a (kRunVppiE irq) = ok (s', a') → ((), τ) ∈ (kOpA (kRunVppiE irq) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    (aag : PASA Lb) (hmq : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hV : ∀ s' a' τp, kBodyA st ar s a (kRunVppiE irq) = ok (s', a') → ((), τp) ∈ (kOpA (kRunVppiE irq) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τp m → τp.archState.armGicvcpuNumlistregs ≤ 64) :
    kCodeA st ar s a (kRunVppiE irq) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (kRunVppiE irq) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_integrityA2 hA hPl arch hCs P s a σ (kRunVppiE irq) (show True from trivial)
    (kBody_runVppiA hA hPl hCs P J I hZ hClMask irq) hGap aag hmq hact hfire hMax
    (runExit_bodyIntegrity hmq ((show fl4MaxConsumedTicks = core.num.U64.MAX.bv from rfl).trans P.hmax.symm) J I hp hown
      ⟨.vppi, irq.bv, 0, 0⟩) hV

end

end

end Fl4ProofsA64.P4
