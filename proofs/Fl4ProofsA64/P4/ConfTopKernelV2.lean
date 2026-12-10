/-
P4 (DESIGN.md §9), confidentiality **C11 integration (2): `callKernel` over `scheduleV_rr2`** (`callKernel_rrV2`, `callKernel_rr11V`).
`callKernel_rrV` with no `hChk` and no `hArm`: the scheduler asks `hSev : sev_Pre`, on the exits of `evStage` (the event with its preemption
path), **not** on the entry of `handleEvent`. `sev_Pre` holds [S] facts: `dz` (an exhausted domain time has more than one domain), `irs` / `irt`
(the idle thread is not runnable), and `ChQV.v` / `VRel` (`ConfSchedVcpu1`). `AwInv`, `ActOne` and `hSc` stay over their exits.
`callKernel_rr11V` adds `syscallEvent_rr11`: there `DomSetPreV` has `VcpuLink` and the VCPU label fact in place of `armCurrentVcpu = none`.
No witness of the premises here. No [J]/[W]; `hcb3`, `hKe` [P] as in `rr11`.
-/
import Fl4ProofsA64.P4.ConfSchedEntryV
import Fl4ProofsA64.P4.ConfHandleInvC11

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- **`callKernel` respects the equivalence**, the scheduler's premises taken at its entry (`scheduleV_rr2`). -/
theorem callKernel_rrV2 (aag : PASA L) (l : L) (ev : Event) {s t : State DetExt} (hE : ERun aag l (handleEvent ev : PMonad DetExt Unit) s t)
    (hP : ∀ s1 t1, (Except.error (), s1) ∈ ((handleEvent ev : PMonad DetExt Unit) s).1 →
      (Except.error (), t1) ∈ ((handleEvent ev : PMonad DetExt Unit) t).1 → PpPre aag l s1 t1)
    (hAw : ∀ x ∈ (evStage ev s).1, AwInv aag l x.2) (hAwT : ∀ y ∈ (evStage ev t).1, AwInv aag l y.2)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hSev : ∀ x ∈ (evStage ev s).1, ∀ y ∈ (evStage ev t).1, sev_Pre aag l x.2 y.2)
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
  obtain ⟨hS, hAf, hc1, hc2, hCt⟩ := scheduleV_rr2 aag l (awRel_of_reads hI1 hA1 (hAw x hx) (hAwT y hy)) hd hcls
    (hSev x hx y hy) (hSc x hx y hy) hz hw
  exact activate_stage aag l hS hAf hCt (hc1.trans hc2.symm) (hAct x hx z hz) (hActT y hy w hw) ha2 hb2

/-- **`callKernel` on a system call**: all C7, C8, C9 arms, domain set and architecture retype under a current VCPU, and `scheduleV_rr2`. -/
theorem callKernel_rr11V (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {st : IrqState} {n : Nat} {cv : Option (ObjRef × Bool)} (h64 : n ≤ 2 ^ 64)
    (hc : ∀ w en, cv = some (w, en) → aag.canRead w) {W : Invocation → State DetExt → Prop} (hW : Hw9 aag l smcR st n cv W) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (call : Syscall) (hC : CbrPre aag l (tsF s))
    (hCT : ∀ u ∈ ((chargeMid (tsF s).consumedTime : SMonad DetExt Unit) (tsF t)).1, PostponePre aag l u.2)
    (hB : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → SysPreQ aag l (c11h_Q aag l K smcR st n cv W) call r.2 r'.2)
    (hP : ∀ s1 t1, (Except.error (), s1) ∈ ((handleEvent (.syscallEvent call) : PMonad DetExt Unit) s).1 →
      (Except.error (), t1) ∈ ((handleEvent (.syscallEvent call) : PMonad DetExt Unit) t).1 → PpPre aag l s1 t1)
    (hAw : ∀ x ∈ (evStage (.syscallEvent call) s).1, AwInv aag l x.2) (hAwT : ∀ y ∈ (evStage (.syscallEvent call) t).1, AwInv aag l y.2)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hSev : ∀ x ∈ (evStage (.syscallEvent call) s).1, ∀ y ∈ (evStage (.syscallEvent call) t).1, sev_Pre aag l x.2 y.2)
    (hSc : ∀ x ∈ (evStage (.syscallEvent call) s).1, ∀ y ∈ (evStage (.syscallEvent call) t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1, ScPre aag l z.2 z'.2)
    (hAct : ∀ x ∈ (evStage (.syscallEvent call) s).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) x.2).1, ActOne aag z.2)
    (hActT : ∀ y ∈ (evStage (.syscallEvent call) t).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) y.2).1, ActOne aag z.2) :
    ∀ a ∈ ((callKernel (.syscallEvent call) : SMonad DetExt Unit) s).1, ∀ b ∈ ((callKernel (.syscallEvent call) : SMonad DetExt Unit) t).1, KernOut aag l a.2 b.2 :=
  callKernel_rrV2 aag l (.syscallEvent call) (syscallEvent_rr11 aag l ctx c hcb3 hKe smcR h64 hc hW hI hA call hC hCT hB)
    hP hAw hAwT hd hcls hSev hSc hAct hActT

end

end Fl4ProofsA64.P4
