/-
P4 (DESIGN.md §9), confidentiality **C8 integration: the five new non-VCPU architecture arms** (VSpace flush, page flush, page get-address, SGI signal, SMC) in `handleInvocation_rr8`, `syscallEvent_rr8`, `callKernel_rr8`.

Each is the C7 theorem at `W := Wc8 smcR W` (no copied proof). To add an arm: one line of `c8Pre`, one case of `perf_c8`. The first four need no premise.
**[P] `SmcOne smcR`** (SMC): in the state, the monitor's result is `smcR args`; on two states it gives `SmcAgree` (`ConfArchSmc`).
The arch decoder top (`ConfDecodeArchTop`) retires the arch clause of `DecRel` in `ConfDecRelArch` (`handleInvocation_rr8_arch`).
-/
import Fl4ProofsA64.P4.ConfTopSysC7
import Fl4ProofsA64.P4.ConfArchFlushSgi
import Fl4ProofsA64.P4.ConfArchSmc
import Fl4ProofsA64.P4.ConfDecodeArch2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- In `σ`, every outcome of the monitor call returns `smcR args`. -/
def SmcOne (smcR : EightTuple Word → EightTuple Word) (args : EightTuple Word) (σ : State DetExt) : Prop :=
  ∀ x ∈ ((doMachineOp (doSMC_mop args) : SMonad DetExt (EightTuple Word)) σ).1, x.1 = smcR args

/-- The C8 arms, each with its precondition. -/
def c8Pre (smcR : EightTuple Word → EightTuple Word) : Invocation → Option (State DetExt → Prop)
  | .invokeArchObject (.invokeVSpace _) => some fun _ => True
  | .invokeArchObject (.invokePage (.pageFlush _ _ _ _ _ _)) => some fun _ => True
  | .invokeArchObject (.invokePage (.pageGetAddr _)) => some fun _ => True
  | .invokeArchObject (.invokeSGISignal _) => some fun _ => True
  | .invokeArchObject (.invokeSMCCall (.smcCall args)) => some (SmcOne smcR args)
  | _ => none

theorem noRet_rr {aag : PASA L} {l : L} {m : SMonad DetExt Unit} (h : ReadsRespects aag l (fun _ : State DetExt => True) m) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) : ∀ a ∈ ((archNoReturn m : SMonad DetExt (List Data)) s).1,
      ∀ b ∈ ((archNoReturn m : SMonad DetExt (List Data)) t).1, a.1 = b.1 ∧ ReadsEquiv aag a.2 b.2 ∧ AffectsEquiv aag l a.2 b.2 := fun a ha b hb => by
  obtain ⟨y, hy, h2⟩ := bind_mem ha
  obtain ⟨z, hz, g2⟩ := bind_mem hb
  rw [pure_mem h2, pure_mem g2]
  exact ⟨rfl, (h s t hI hA trivial trivial y hy z hz).2⟩

/-- **Every C8 arm of `performInvocation`.** -/
theorem perf_c8 (aag : PASA L) (l : L) (smcR : EightTuple Word → EightTuple Word) (block call canDonate : Bool) {inv : Invocation} {P : State DetExt → Prop}
    (h : c8Pre smcR inv = some P) : PerfArm aag l P (performInvocation block call canDonate inv) := by
  unfold c8Pre at h
  split at h <;> first | (cases h; done) | (obtain rfl := Option.some.inj h)
  · intro s t hI hA _ _
    exact liftE_rr (noRet_rr (performVspaceInvocation_rr aag l _) hI hA)
  · intro s t hI hA _ _
    exact liftE_rr (fun a ha b hb => performPageFlush_rr aag l _ _ _ _ _ _ s t hI hA trivial trivial a ha b hb)
  · intro s t hI hA _ _
    exact liftE_rr (fun a ha b hb => performPageGetAddress_rr aag l _ s t hI hA trivial trivial a ha b hb)
  · intro s t hI hA _ _
    exact liftE_rr (noRet_rr (performSgiInvocation_rr aag l _) hI hA)
  · intro s t hI hA hs ht
    exact liftE_rr (fun a ha b hb => performSmcInvocation_rr aag l _ hI hA (fun x hx y hy => (hs x hx).trans (ht y hy).symm) ha hb)

/-- `W` with the C8 arms' preconditions. -/
def Wc8 (smcR : EightTuple Word → EightTuple Word) (W : Invocation → State DetExt → Prop) : Invocation → State DetExt → Prop :=
  fun inv => (c8Pre smcR inv).getD (W inv)

/-- `W` covers every invocation that no layer of `handleInvocation_rr8` covers. -/
def Hw8 (aag : PASA L) (l : L) (smcR : EightTuple Word → EightTuple Word) (W : Invocation → State DetExt → Prop) : Prop :=
  ∀ blocking calling canDonate inv, ¬ TopCov4 aag inv → ¬ IsRst inv → ¬ IsArchRt inv → c7Pre aag l inv = none → c8Pre smcR inv = none →
    PerfArm aag l (W inv) (performInvocation blocking calling canDonate inv)

theorem hw7_c8 {aag : PASA L} {l : L} {smcR : EightTuple Word → EightTuple Word} {W : Invocation → State DetExt → Prop} (hW : Hw8 aag l smcR W) :
    Hw7 aag l (Wc8 smcR W) := fun blocking calling canDonate inv h1 h2 h3 h4 => by
  unfold Wc8
  cases h : c8Pre smcR inv with
  | some P => exact perf_c8 aag l smcR blocking calling canDonate h
  | none => exact hW blocking calling canDonate inv h1 h2 h3 h4 h

/-- `handleInvocation_rr8`'s single-state precondition as a `HiQ`. -/
abbrev Q8 (aag : PASA L) (l : L) (K : State DetExt → Prop) (smcR : EightTuple Word → EightTuple Word) (W : Invocation → State DetExt → Prop) : HiQ :=
  Q7 aag l K (Wc8 smcR W)

/-- **`handleInvocation` with the C8 arms.** -/
theorem handleInvocation_rr8 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {W : Invocation → State DetExt → Prop} (hW : Hw8 aag l smcR W) : HInv aag l (Q8 aag l K smcR W) :=
  hInv7 aag l ctx c hcb3 hKe (hw7_c8 hW)

/-- **The `.syscallEvent` arm with the C8 invocation arms.** -/
theorem syscallEvent_rr8 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {W : Invocation → State DetExt → Prop} (hW : Hw8 aag l smcR W) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (call : Syscall) (hC : CbrPre aag l (tsF s))
    (hCT : ∀ u ∈ ((chargeMid (tsF s).consumedTime : SMonad DetExt Unit) (tsF t)).1, PostponePre aag l u.2)
    (hB : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → SysPreQ aag l (Q8 aag l K smcR W) call r.2 r'.2) :
    ERun aag l (handleEvent (.syscallEvent call) : PMonad DetExt Unit) s t :=
  syscallEvent_rr7 aag l ctx c hcb3 hKe (hw7_c8 hW) hI hA call hC hCT hB

/-- **`callKernel` on a system call, with the C8 invocation arms** (`callKernel_rr7` at `W := Wc8 smcR W`). -/
theorem callKernel_rr8 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {W : Invocation → State DetExt → Prop} (hW : Hw8 aag l smcR W) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (call : Syscall) (hC : CbrPre aag l (tsF s))
    (hCT : ∀ u ∈ ((chargeMid (tsF s).consumedTime : SMonad DetExt Unit) (tsF t)).1, PostponePre aag l u.2)
    (hB : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → SysPreQ aag l (Q8 aag l K smcR W) call r.2 r'.2)
    (hP : ∀ s1 t1, (Except.error (), s1) ∈ ((handleEvent (.syscallEvent call) : PMonad DetExt Unit) s).1 →
      (Except.error (), t1) ∈ ((handleEvent (.syscallEvent call) : PMonad DetExt Unit) t).1 → PpPre aag l s1 t1)
    (hAw : ∀ x ∈ (evStage (.syscallEvent call) s).1, AwInv aag l x.2) (hAwT : ∀ y ∈ (evStage (.syscallEvent call) t).1, AwInv aag l y.2)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hChk : ∀ x ∈ (evStage (.syscallEvent call) s).1, ∀ y ∈ (evStage (.syscallEvent call) t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ChkPre aag l u.2 v.2)
    (hArm : ∀ x ∈ (evStage (.syscallEvent call) s).1, ∀ y ∈ (evStage (.syscallEvent call) t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, ArmPreF aag l u'.2 v'.2)
    (hSc : ∀ x ∈ (evStage (.syscallEvent call) s).1, ∀ y ∈ (evStage (.syscallEvent call) t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1, ScPre aag l z.2 z'.2)
    (hAct : ∀ x ∈ (evStage (.syscallEvent call) s).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) x.2).1, ActOne aag z.2)
    (hActT : ∀ y ∈ (evStage (.syscallEvent call) t).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) y.2).1, ActOne aag z.2) :
    ∀ a ∈ ((callKernel (.syscallEvent call) : SMonad DetExt Unit) s).1, ∀ b ∈ ((callKernel (.syscallEvent call) : SMonad DetExt Unit) t).1, KernOut aag l a.2 b.2 :=
  callKernel_rr7 aag l ctx c hcb3 hKe (hw7_c8 hW) hI hA call hC hCT hB hP hAw hAwT hd hcls hChk hArm hSc hAct hActT

end

end Fl4ProofsA64.P4
