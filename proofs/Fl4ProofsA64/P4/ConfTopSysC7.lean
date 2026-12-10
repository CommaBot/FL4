/-
P4 (DESIGN.md §9), confidentiality **C8-A2: the top theorems over `handleInvocation_rr7`**, so the C7 invocation arms are covered at `.syscallEvent` and `callKernel`.

`syscallEvent_rr7` is `syscallEvent_rrQ` at `Q7` / `hInv7`; `callKernel_rr7` is `callKernel_rr` with that event theorem (no copied proof).
Premises beyond `syscallEvent_rr` / `callKernel_rr`: `hcb3` [P] (`3 ≤ resetChunkBits`), `hKe` [P] (an owned endpoint cap names a readable endpoint whose queue satisfies `CbInv`); `Hw7` asks `W` only for the arms no layer covers.
-/
import Fl4ProofsA64.P4.ConfHandleInvC7
import Fl4ProofsA64.P4.ConfTopKernel

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- `handleInvocation_rr7`'s single-state precondition as a `HiQ`. -/
abbrev Q7 (aag : PASA L) (l : L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) : HiQ := fun calling blocking canDonate firstPhase cptr s =>
  HiTopP aag K (TopPre4 aag K (Wrst aag K (Warch aag K (Wc7 aag l W))) blocking calling canDonate) blocking calling canDonate firstPhase cptr s

/-- `W` covers every invocation that no layer of `handleInvocation_rr7` covers. -/
def Hw7 (aag : PASA L) (l : L) (W : Invocation → State DetExt → Prop) : Prop :=
  ∀ blocking calling canDonate inv, ¬ TopCov4 aag inv → ¬ IsRst inv → ¬ IsArchRt inv → c7Pre aag l inv = none → PerfArm aag l (W inv) (performInvocation blocking calling canDonate inv)

theorem hInv7 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    {W : Invocation → State DetExt → Prop} (hW : Hw7 aag l W) : HInv aag l (Q7 aag l K W) :=
  fun calling blocking canDonate firstPhase cptr _ _ hI hA hR hs ht =>
    handleInvocation_rr7 aag l ctx c hcb3 hKe W blocking calling canDonate firstPhase cptr (fun inv => hW blocking calling canDonate inv) hI hA hR hs ht

/-- **The `.syscallEvent` arm with the C7 invocation arms** (all eleven system calls). -/
theorem syscallEvent_rr7 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    {W : Invocation → State DetExt → Prop} (hW : Hw7 aag l W) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (call : Syscall) (hC : CbrPre aag l (tsF s))
    (hCT : ∀ u ∈ ((chargeMid (tsF s).consumedTime : SMonad DetExt Unit) (tsF t)).1, PostponePre aag l u.2)
    (hB : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → SysPreQ aag l (Q7 aag l K W) call r.2 r'.2) :
    ERun aag l (handleEvent (.syscallEvent call) : PMonad DetExt Unit) s t :=
  syscallEvent_rrQ aag l (hInv7 aag l ctx c hcb3 hKe hW) hI hA call hC hCT hB

/-- **`callKernel` on a system call, with the C7 invocation arms**: `callKernel_rr` whose event theorem is `syscallEvent_rr7`; the remaining premises are `callKernel_rr`'s. -/
theorem callKernel_rr7 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    {W : Invocation → State DetExt → Prop} (hW : Hw7 aag l W) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (call : Syscall) (hC : CbrPre aag l (tsF s))
    (hCT : ∀ u ∈ ((chargeMid (tsF s).consumedTime : SMonad DetExt Unit) (tsF t)).1, PostponePre aag l u.2)
    (hB : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → SysPreQ aag l (Q7 aag l K W) call r.2 r'.2)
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
  callKernel_rr aag l (.syscallEvent call) (syscallEvent_rr7 aag l ctx c hcb3 hKe hW hI hA call hC hCT hB) hP hAw hAwT hd hcls hChk hArm hSc hAct hActT

end

end Fl4ProofsA64.P4
