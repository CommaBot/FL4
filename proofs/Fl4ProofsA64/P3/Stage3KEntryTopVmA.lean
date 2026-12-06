/-
P3 (aarch64, A64 P6 guest-A, E1): **the unified kernel-entry top without [S4] `hNat`**.

* `A64RelS3.finishVmA`: `A64RelS3.finishA` (`P3/Stage3SysTopA`) with `JStage3A.finishVmEA` in place of `finishEA`; the premise
  `hNat` is gone, and the post `KExitA` also covers a guest that resumes (`KExitVmAt`). The VCPU platform facts come from
  `FinPlatA` (`vcpuPlat`, `vcpuKeeps`, `vcpuVmRoot`, all [P]).
* `kernelEntry_recGVmA`: `kernelEntry_recGA` with `finishVmA`: an entry whose `finish` resumes the guest (`ARMVCPU_Run`
  that leaves the caller current in `runningVM`, the VM-exit entries, the interrupt entry) is inside the top.

Named premises: those of `kernelEntry_recGA` except `hNat`. New module.
-/
import Fl4ProofsA64.P3.Stage3SysTopA
import Fl4ProofsA64.P3.Stage3KEntryFinishVmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

section
variable {AR' : A → HwRootA → Prop} {m : McState} {Cs : Set U64} {s : S} {a : A} {σ : State Unit}
  {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}

set_option maxHeartbeats 2000000 in
/-- **`syscall.finish` from a record at some ghost sets, the guest-resume `finish` included** (module docstring). -/
theorem A64RelS3.finishVmA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR')
    (G : ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s a σ m m' → SchedGapFreeA st m' s a σ ar tm view)
    (R : A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s a σ m) :
    syscall.finish st ar s a ⦃ r => StepPostA (KExitA st ar AR' hPl.ipa m) (fl4Finish kLimitA view) σ r ⦄ := by
  obtain ⟨m', hg, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, hZ, J, B⟩ := R
  have G' := G m' ⟨hg, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, hZ, J, B⟩
  have hCs' : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes := fun c hc => hCs c (hZ ▸ hc)
  have hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄ := fun a =>
    WP.spec_mono (G'.ticks a).minBudget fun _ h => h.trans G'.minAgree
  refine WP.spec_mono (JStage3A.finishVmEA hA hPl arch hCs' P.h1 P.vcpuPlat P.vcpuKeeps (P.vcpuVmRoot st) J B.sw
    B.toBodyExitA (JStage3A.fireSigA hA hPl hCs' P.h1 hmb P.hmax P.htu) (G'.toGap Z κ) P.arK P.toUs) ?_
  rintro r ⟨τ, hm, m'', hg2, k⟩
  exact ⟨τ, hm, m'', hg.trans hg2, k⟩

/-- **The unified kernel-entry top for entries whose body changes the ghost sets, without `hNat`** (module docstring). -/
theorem kernelEntry_recGVmA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR')
    (s : S) (a : A) (σ : State Unit) (e : KEventA) (run : kRuns st s e)
    (hbody : kBodyA st ar s a e ⦃ r => StepPostA (fun s' a' τ =>
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m) (kOpA e) σ r ⦄)
    (hGap : ∀ s' a' τ, kBodyA st ar s a e = ok (s', a') → ((), τ) ∈ (kOpA e σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view) :
    kCodeA st ar s a e ⦃ out =>
      StepPostA (KExitA st ar AR' hPl.ipa m) (kOpA e >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_stage3A s a σ e run hbody fun r τ eb op RB =>
    A64RelS3.finishVmA hA hPl arch hCs P (hGap r.1 r.2 τ eb op) RB

end

end

end Fl4ProofsA64.P3
