/-
P4 (DESIGN.md §9), S3b, AArch64: **the two-stage composition of the entry integrity** (Architect option 3, 2026-12-07).

`EntryIntegrity` (`P4/AcBridge`) is split at the exact `kBodyA` / `fl4Finish` boundary of `kernelEntry_recGA`:
* **body** (σ → σp, spec level): `BodyIntegrity aag e σ`: every outcome `σp` of `kOpA e` from `σ` has
  `Integrity aag σ σp ∧ PasRefined aag σp` (the perform arms, the shell; S3b);
* **finish** (σp → τ): the facts at σp come from the record P3 proves after the body (`hbody`'s `A64RelS3`, whose
  `JStage3A` the existing 0-premise bridges (`sigSet_queueBlocked`) are typed over); `fl4Finish_sig` then gives
  `Integrity aag σp τ`.

`kernelEntry_integrityA2` re-runs the composition of `kernelEntry_stage3A` (`kCodeA_body`, `reachedResultA`,
`A64RelS3.finishA`) keeping the intermediate state σp, so both halves attach to the same σp, and joins them by
`Integrity.trans` (`WP.spec_mono`). No premise beyond `kernelEntry_recGA`'s, the policy flags, [P] `hMax`, `BodyIntegrity`
(the body half, the rest of S3b) and `FinFacts`, the scoped [S] facts at σp the finish still carries:
`Inv0` (to be split: yield half retired by S3b, the VCPU half stays [S] until S4); `NotRecvBound` is gone (S1b: `BoundShape`
is derived from the record).
-/
import Fl4ProofsA64.P4.AcBridge
import Fl4ProofsA64.P4.AcIrqBridge

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3 Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [LS : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {Lb : Type}

/-- **The body half**: every outcome of the spec body keeps integrity and `PasRefined` (S3b's shell and arms prove it). -/
def BodyIntegrity (aag : PASA Lb) (e : KEventA) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ τp, ((), τp) ∈ (kOpA e σ).1 → Integrity aag σ τp ∧ PasRefined aag τp

/-- **The scoped facts at the post-body state** the finish still carries (S1's [S] scope): `Inv0` only (S1b retired `NotRecvBound`:
`BoundShape` is derived from the record `J`); stated at the states the body can reach. -/
def FinFacts (τp : Fl4SpecA64.State Unit) : Prop := Inv0 τp

/-- **The finish half**: from `PasRefined` at the post-body state, the P3 record there and the scoped facts, every outcome of
`fl4Finish` keeps integrity. -/
theorem fl4Finish_of_rel {aag : PASA Lb} {AR' : A → HwRootA → Prop} {Cs : Set U64} {nA : U64} {n : Nat} {m : McState}
    {s1 : S} {a1 : A} {τp : Fl4SpecA64.State Unit}
    (hMax : kernelConfig.maxIRQ = 5375)
    (R : A64RelS3 st AR' ar nA n Cs s1 a1 τp m) (hp : PasRefined aag τp) (hF : FinFacts τp)
    (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (limit : Nat) (view : Fl4SpecA64.State Unit → Fl4TimerView) {τ : Fl4SpecA64.State Unit}
    (h : ((), τ) ∈ (fl4Finish limit view τp).1) : Integrity aag τp τ ∧ PasRefined aag τ := by
  obtain ⟨m', -, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, -, J, -⟩ := R
  have hI : SigInv aag (sigSet τp) τp :=
    { pas := hp, qb := sigSet_queueBlocked hMax J, inv0 := hF, bs := sigSet_boundShape hMax J, bnd := sigSet_bound τp }
  exact fl4Finish_sig hm hact hfire limit view τp hI ((), τ) h

section
variable {AR' : A → HwRootA → Prop} {m : McState} {Cs : Set U64} {tm : A → Nat → DeadlineViewA}
  {view : Fl4SpecA64.State Unit → Fl4TimerView}

/-- **Rust-level integrity of the syscall entry, two stages.** `kernelEntry_recGA` with `Integrity aag σ τ ∧ PasRefined aag τ`
at the related spec outcome `τ`: the body half `BodyIntegrity` at the same σp the record `hbody` relates, the finish half
from that record. -/
theorem kernelEntry_integrityA2 (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR')
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (e : KEventA) (run : kRuns st s e)
    (hbody : kBodyA st ar s a e ⦃ r => StepPostA (fun s' a' τ =>
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m) (kOpA e) σ r ⦄)
    (hGap : ∀ s' a' τ, kBodyA st ar s a e = ok (s', a') → ((), τ) ∈ (kOpA e σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' →
        SchedGapFreeA st m' s' a' τ ar tm view)
    (aag : PASA Lb) (hmq : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hB : BodyIntegrity aag e σ)
    (hV : ∀ s' a' τp, kBodyA st ar s a e = ok (s', a') → ((), τp) ∈ (kOpA e σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τp m → FinFacts τp) :
    kCodeA st ar s a e ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA e >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  rw [kCodeA_body s a e run]
  refine WP.spec_bind (reachedResultA hbody) ?_
  rintro ⟨s1, a1⟩ ⟨eb, τp, op, R⟩
  simp only [uncurry_apply_pair]
  refine WP.spec_mono (A64RelS3.finishA hA hPl arch hCs P (hGap s1 a1 τp eb op) R) ?_
  rintro out ⟨τ, hm, k⟩
  have hb := hB τp op
  have hf := fl4Finish_of_rel (ar := ar) hMax R hb.2 (hV s1 a1 τp eb op R) hmq hact hfire kLimitA view hm
  exact ⟨τ, mem_bindA.2 ⟨((), τp), op, hm⟩, k, Integrity.trans hb.1 hf.1, hf.2⟩

end

end

end Fl4ProofsA64.P4
