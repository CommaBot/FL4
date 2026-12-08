/-
P4 (DESIGN.md §9), confidentiality **C9 integration: the four VCPU invocation arms** (read register, write register, inject IRQ, acknowledge VPPI)
in `handleInvocation_rr9`, `syscallEvent_rr9`, `callKernel_rr9`.

Each is `performVcpuInvocation_rr` (`ConfVcpuArms`) at `W := Wc9 aag W` (no copied proof): the invoked VCPU is readable and is a VCPU object.
`setTCB` stays in `W`. No [J]/[P]/[W]. `handleInvocation_rr9_arch` is `rr9` without `DecRel` (`decRel_of_arch`).
-/
import Fl4ProofsA64.P4.ConfHandleInvC8
import Fl4ProofsA64.P4.ConfDecRelArch
import Fl4ProofsA64.P4.ConfVcpuArms

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- The VCPU arms' precondition: the VCPU is readable and is a VCPU object. -/
def VcPre (aag : PASA L) (vr : ObjRef) (s : State DetExt) : Prop := aag.canRead vr ∧ ∃ g, vcpuAt s vr = some g

/-- The C9 arms, each with its precondition. -/
def c9Pre (aag : PASA L) : Invocation → Option (State DetExt → Prop)
  | .invokeArchObject (.invokeVCPU (.vcpuReadRegister vr _)) => some (VcPre aag vr)
  | .invokeArchObject (.invokeVCPU (.vcpuWriteRegister vr _ _)) => some (VcPre aag vr)
  | .invokeArchObject (.invokeVCPU (.vcpuInjectIRQ vr _ _)) => some (VcPre aag vr)
  | .invokeArchObject (.invokeVCPU (.vcpuAckVPPI vr _)) => some (VcPre aag vr)
  | _ => none

/-- **Every C9 arm of `performInvocation`.** -/
theorem perf_c9 (aag : PASA L) (l : L) (block call canDonate : Bool) {inv : Invocation} {P : State DetExt → Prop}
    (h : c9Pre aag inv = some P) : PerfArm aag l P (performInvocation block call canDonate inv) := by
  unfold c9Pre at h
  split at h <;> first | (cases h; done) | (obtain rfl := Option.some.inj h)
  all_goals
    intro s t hI hA hs ht
    exact liftE_rr (fun a ha b hb => performVcpuInvocation_rr aag l _ _ (by simp) s t hI hA hs ht a ha b hb)

/-- `W` with the C9 arms' preconditions. -/
def Wc9 (aag : PASA L) (W : Invocation → State DetExt → Prop) : Invocation → State DetExt → Prop :=
  fun inv => (c9Pre aag inv).getD (W inv)

/-- `W` covers every invocation that no layer of `handleInvocation_rr9` covers. -/
def Hw9 (aag : PASA L) (l : L) (smcR : EightTuple Word → EightTuple Word) (W : Invocation → State DetExt → Prop) : Prop :=
  ∀ blocking calling canDonate inv, ¬ TopCov4 aag inv → ¬ IsRst inv → ¬ IsArchRt inv → c7Pre aag l inv = none → c8Pre smcR inv = none →
    c9Pre aag inv = none → PerfArm aag l (W inv) (performInvocation blocking calling canDonate inv)

theorem hw8_c9 {aag : PASA L} {l : L} {smcR : EightTuple Word → EightTuple Word} {W : Invocation → State DetExt → Prop} (hW : Hw9 aag l smcR W) :
    Hw8 aag l smcR (Wc9 aag W) := fun blocking calling canDonate inv h1 h2 h3 h4 h5 => by
  unfold Wc9
  cases h : c9Pre aag inv with
  | some P => exact perf_c9 aag l blocking calling canDonate h
  | none => exact hW blocking calling canDonate inv h1 h2 h3 h4 h5 h

/-- `handleInvocation_rr9`'s single-state precondition as a `HiQ`. -/
abbrev Q9 (aag : PASA L) (l : L) (K : State DetExt → Prop) (smcR : EightTuple Word → EightTuple Word) (W : Invocation → State DetExt → Prop) : HiQ :=
  Q8 aag l K smcR (Wc9 aag W)

/-- **`handleInvocation` with the C9 VCPU arms.** -/
theorem handleInvocation_rr9 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {W : Invocation → State DetExt → Prop} (hW : Hw9 aag l smcR W) : HInv aag l (Q9 aag l K smcR W) :=
  handleInvocation_rr8 aag l ctx c hcb3 hKe smcR (hw8_c9 hW)

/-- **The `.syscallEvent` arm with the C9 VCPU invocation arms.** -/
theorem syscallEvent_rr9 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {W : Invocation → State DetExt → Prop} (hW : Hw9 aag l smcR W) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (call : Syscall) (hC : CbrPre aag l (tsF s))
    (hCT : ∀ u ∈ ((chargeMid (tsF s).consumedTime : SMonad DetExt Unit) (tsF t)).1, PostponePre aag l u.2)
    (hB : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → SysPreQ aag l (Q9 aag l K smcR W) call r.2 r'.2) :
    ERun aag l (handleEvent (.syscallEvent call) : PMonad DetExt Unit) s t :=
  syscallEvent_rr7 aag l ctx c hcb3 hKe (hw7_c8 (hw8_c9 hW)) hI hA call hC hCT hB

/-- **`callKernel` on a system call, with the C9 VCPU invocation arms** (`callKernel_rr7` at `W := Wc9 aag W`). -/
theorem callKernel_rr9 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {W : Invocation → State DetExt → Prop} (hW : Hw9 aag l smcR W) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (call : Syscall) (hC : CbrPre aag l (tsF s))
    (hCT : ∀ u ∈ ((chargeMid (tsF s).consumedTime : SMonad DetExt Unit) (tsF t)).1, PostponePre aag l u.2)
    (hB : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → SysPreQ aag l (Q9 aag l K smcR W) call r.2 r'.2)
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
  callKernel_rr7 aag l ctx c hcb3 hKe (hw7_c8 (hw8_c9 hW)) hI hA call hC hCT hB hP hAw hAwT hd hcls hChk hArm hSc hAct hActT


/-- **`handleInvocation_rr9` without `DecRel`.** -/
theorem handleInvocation_rr9_arch (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K)
    (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {W : Invocation → State DetExt → Prop} (hW : Hw9 aag l smcR W)
    (calling blocking canDonate firstPhase : Bool) (cptr : CapRef) {s t : State DetExt} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (R : ArchRd aag s t) (hs : Q9 aag l K smcR W calling blocking canDonate firstPhase cptr s)
    (ht : Q9 aag l K smcR W calling blocking canDonate firstPhase cptr t) :
    ERun aag l (handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s t :=
  handleInvocation_rr8_arch aag l ctx c hcb3 hKe smcR (hw8_c9 hW) calling blocking canDonate firstPhase cptr hI hA R hs ht

end

end Fl4ProofsA64.P4
