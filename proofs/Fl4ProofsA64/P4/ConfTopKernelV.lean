/-
P4 (DESIGN.md §9), confidentiality **C10: `callKernel` over the scheduler with VCPUs** (`callKernel_rrV`, `callKernel_rr9V`).
`callKernel_rr` / `callKernel_rr9` with `scheduleV_rr` for `schedule_rr`; the only changed premise is `hArm` (`ArmPreFV`, [S]).
What is retired is the **scheduler side's** VCPU-free [S] (`ChIn.sw` / `ChQ.sw`). The event stage is unchanged and keeps its own
single-arm `armCurrentVcpu = none` premises: `ArchRtPre` (`ConfInvUntypedArch`, architecture retype) and `DomSetPre`
(`ConfInvDomSet`, `invokeSetDomain`). So this is not a VCPU-unrestricted `callKernel`. `ArmPreFV` brings its own [S] facts
(`ChQV.v : SchedV`, `VRel`; `ConfSchedVcpu1`). No witness of the premises here. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedSwV2
import Fl4ProofsA64.P4.ConfHandleInvC9

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-- **`callKernel` respects the equivalence, with VCPUs in the scheduler**: `callKernel_rr` with `ArmPreFV` ([S]) for `ArmPreF`. -/
theorem callKernel_rrV (aag : PASA L) (l : L) (ev : Event) {s t : State DetExt} (hE : ERun aag l (handleEvent ev : PMonad DetExt Unit) s t)
    (hP : ∀ s1 t1, (Except.error (), s1) ∈ ((handleEvent ev : PMonad DetExt Unit) s).1 →
      (Except.error (), t1) ∈ ((handleEvent ev : PMonad DetExt Unit) t).1 → PpPre aag l s1 t1)
    (hAw : ∀ x ∈ (evStage ev s).1, AwInv aag l x.2) (hAwT : ∀ y ∈ (evStage ev t).1, AwInv aag l y.2)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hChk : ∀ x ∈ (evStage ev s).1, ∀ y ∈ (evStage ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ChkPre aag l u.2 v.2)
    (hArm : ∀ x ∈ (evStage ev s).1, ∀ y ∈ (evStage ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, ArmPreFV aag l u'.2 v'.2)
    (hSc : ∀ x ∈ (evStage ev s).1, ∀ y ∈ (evStage ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1, ScPre aag l z.2 z'.2)
    (hAct : ∀ x ∈ (evStage ev s).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) x.2).1, ActOne aag z.2)
    (hActT : ∀ y ∈ (evStage ev t).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) y.2).1, ActOne aag z.2) :
    ∀ a ∈ ((callKernel ev : SMonad DetExt Unit) s).1, ∀ b ∈ ((callKernel ev : SMonad DetExt Unit) t).1, KernOut aag l a.2 b.2 := by
  rw [callKernel_eq]
  intro a ha b hb
  obtain ⟨x, hx, ha1⟩ := bind_mem ha
  obtain ⟨y, hy, hb1⟩ := bind_mem hb
  obtain ⟨z, hz, ha2⟩ := bind_mem ha1
  obtain ⟨w, hw, hb2⟩ := bind_mem hb1
  obtain ⟨hI1, hA1⟩ := front_rr aag l ev hE hP hx hy
  obtain ⟨hS, hAf, hc1, hc2, hCt⟩ := scheduleV_rr aag l (awRel_of_reads hI1 hA1 (hAw x hx) (hAwT y hy)) hd hcls
    (hChk x hx y hy) (hArm x hx y hy) (hSc x hx y hy) hz hw
  exact activate_stage aag l hS hAf hCt (hc1.trans hc2.symm) (hAct x hx z hz) (hActT y hy w hw) ha2 hb2

/-- **`callKernel` on a system call, C9 VCPU invocation arms and the scheduler with VCPUs**: `callKernel_rr9` with `ArmPreFV` ([S]) for `ArmPreF`. -/
theorem callKernel_rr9V (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {st : IrqState} {n : Nat} {cv : Option (ObjRef × Bool)} (h64 : n ≤ 2 ^ 64)
    (hc : ∀ w en, cv = some (w, en) → aag.canRead w) {W : Invocation → State DetExt → Prop} (hW : Hw9 aag l smcR st n cv W) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (call : Syscall) (hC : CbrPre aag l (tsF s))
    (hCT : ∀ u ∈ ((chargeMid (tsF s).consumedTime : SMonad DetExt Unit) (tsF t)).1, PostponePre aag l u.2)
    (hB : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → SysPreQ aag l (Q9 aag l K smcR st n cv W) call r.2 r'.2)
    (hP : ∀ s1 t1, (Except.error (), s1) ∈ ((handleEvent (.syscallEvent call) : PMonad DetExt Unit) s).1 →
      (Except.error (), t1) ∈ ((handleEvent (.syscallEvent call) : PMonad DetExt Unit) t).1 → PpPre aag l s1 t1)
    (hAw : ∀ x ∈ (evStage (.syscallEvent call) s).1, AwInv aag l x.2) (hAwT : ∀ y ∈ (evStage (.syscallEvent call) t).1, AwInv aag l y.2)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hChk : ∀ x ∈ (evStage (.syscallEvent call) s).1, ∀ y ∈ (evStage (.syscallEvent call) t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ChkPre aag l u.2 v.2)
    (hArm : ∀ x ∈ (evStage (.syscallEvent call) s).1, ∀ y ∈ (evStage (.syscallEvent call) t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, ArmPreFV aag l u'.2 v'.2)
    (hSc : ∀ x ∈ (evStage (.syscallEvent call) s).1, ∀ y ∈ (evStage (.syscallEvent call) t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1, ScPre aag l z.2 z'.2)
    (hAct : ∀ x ∈ (evStage (.syscallEvent call) s).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) x.2).1, ActOne aag z.2)
    (hActT : ∀ y ∈ (evStage (.syscallEvent call) t).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) y.2).1, ActOne aag z.2) :
    ∀ a ∈ ((callKernel (.syscallEvent call) : SMonad DetExt Unit) s).1, ∀ b ∈ ((callKernel (.syscallEvent call) : SMonad DetExt Unit) t).1, KernOut aag l a.2 b.2 :=
  callKernel_rrV aag l (.syscallEvent call) (syscallEvent_rr9 aag l ctx c hcb3 hKe smcR h64 hc hW hI hA call hC hCT hB)
    hP hAw hAwT hd hcls hChk hArm hSc hAct hActT

end

end Fl4ProofsA64.P4
