/-
P4 (DESIGN.md §9), S2c, AArch64: **`invokeDomain` keeps `Integrity` and `PasRefined`** (row c8′;
l4v `Tcb_AC`: `invoke_domain_pas_refined` / `invoke_domain_respects`, where l4v has `authorised_inv = False`).

FL4's boot gives the initial thread a `Domain` cap (`P1/BootW1.lean:145`), so the arm is not vacuous here.
* `invokeDomainSet thread domain`: `thread` is owned by the subject (a `ThreadCap` in a subject slot plus
  `PolicyWf.1`, discharged at the S3b entry layer) and **`aag.subject ∈ aag.domainAbs domain`** (policy premise: a
  subject may only move its own threads into domains the policy lets it occupy; it keeps `PasRefined.domMap`).
  The queue edits and `rescheduleRequired` use `aag.mayEditReadyQueues` (S0 flag `hmq`).
* `archPrepareSetDomain` flushes the thread's VCPU (`vcpuFlushIfCurrent`) and releases its FPU (`fpuRelease`, proved in
  `AcTcbFpu`).  The VCPU flush is the S4 VCPU line's result and enters as the interface hypothesis `hFlush`
  (`PIV aag (vcpuFlushIfCurrent t)` for an owned `t`).
* `invokeDomainScheduleSetStart` / `invokeDomainScheduleConfigure` only touch domain-schedule fields; the former
  ends with `rescheduleRequired` (`hmq`).
-/
import Fl4ProofsA64.P4.AcTcbFpu

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- `thread_set` with a policy-sub update (the domain may change into a domain the TCB's label occupies). -/
theorem PIV.threadSet_sub {f : Tcb → Tcb} {t : ObjRef} (hown : aag.objAbs t = aag.subject)
    (hf : ∀ x, TcbPolSub aag t x (f x)) : PIV aag (Fl4SpecA64.threadSet f t : SMonad Z Unit) := by
  intro s hs y hy
  obtain ⟨x, hk, rfl⟩ := threadSet_memT hy
  exact ⟨Integrity.of_ownedUpd s t _ hown, hs.of_tcbPol hk (hf x)⟩

theorem threadSetDomain_piv {t : ObjRef} (hown : aag.objAbs t = aag.subject) {d : Domain}
    (hd : aag.subject ∈ aag.domainAbs d) : PIV aag (threadSetDomain t d : SMonad Z Unit) := by
  unfold threadSetDomain
  refine PIV.threadSet_sub hown fun x => ?_
  exact ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr (by rw [hown]; exact hd)⟩

theorem setDomain_piv (hmq : aag.mayEditReadyQueues) {t : ObjRef} (hown : aag.objAbs t = aag.subject) {d : Domain}
    (hd : aag.subject ∈ aag.domainAbs d) : PIV aag (setDomain t d : SMonad Z Unit) := by
  unfold setDomain
  refine PIV.bind (PIV.gets _) fun cur => ?_
  refine PIV.bind (tcbSchedAction_piv hmq _ t) fun _ => ?_
  refine PIV.bind (threadSetDomain_piv hown hd) fun _ => ?_
  refine PIV.bind (PIV.gets _) fun sched => ?_
  refine PIV.bind (PIV.when _ fun _ => tcbSchedAction_piv hmq _ t) fun _ => ?_
  exact PIV.when _ fun _ => rescheduleRequired_piv hmq

theorem archPrepareSetDomain_piv {t : ObjRef} (hown : aag.objAbs t = aag.subject) (d : Domain)
    (hFlush : PIV aag (vcpuFlushIfCurrent t : SMonad Z Unit)) : PIV aag (archPrepareSetDomain t d : SMonad Z Unit) := by
  unfold archPrepareSetDomain
  refine PIV.bind (PIV.gets _) fun cur => ?_
  exact PIV.when _ fun _ => PIV.bind hFlush fun _ => fpuRelease_piv hown

theorem invokeSetDomain_piv (hmq : aag.mayEditReadyQueues) {t : ObjRef} (hown : aag.objAbs t = aag.subject) {d : Domain}
    (hd : aag.subject ∈ aag.domainAbs d) (hFlush : PIV aag (vcpuFlushIfCurrent t : SMonad Z Unit)) :
    PIV aag (invokeSetDomain t d : SMonad Z Unit) := by
  unfold invokeSetDomain
  exact PIV.bind (archPrepareSetDomain_piv hown d hFlush) fun _ => setDomain_piv hmq hown hd

theorem domainScheduleConfigure_piv (i : Nat) (d : Domain) (n : DomainDuration) :
    PIV aag (domainScheduleConfigure i d n : SMonad Z Unit) := by
  unfold domainScheduleConfigure
  exact PIV.modify _ fun s _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩

theorem domainSetStart_piv (hmq : aag.mayEditReadyQueues) (i : Nat) :
    PIV aag (domainSetStart i : SMonad Z Unit) := by
  unfold domainSetStart
  refine PIV.bind (PIV.modify _ fun s _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩) fun _ => ?_
  refine PIV.bind (PIV.modify _ fun s _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩) fun _ => ?_
  refine PIV.bind (PIV.gets _) fun _ => ?_
  refine PIV.bind (PIV.modify _ fun s _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩) fun _ => ?_
  exact rescheduleRequired_piv hmq

/-- **`invokeDomain` keeps `Integrity ∧ PasRefined`.**  The `invokeDomainSet` premises (`hown`, `hd`) and the VCPU
flush interface `hFlush` are only needed for that arm. -/
theorem invokeDomain_piv (hmq : aag.mayEditReadyQueues) (di : DomainInvocation)
    (hSet : ∀ t d, di = .invokeDomainSet t d →
      aag.objAbs t = aag.subject ∧ aag.subject ∈ aag.domainAbs d ∧ PIV aag (vcpuFlushIfCurrent t : SMonad Z Unit)) :
    PIV aag (invokeDomain di : SMonad Z Unit) := by
  unfold invokeDomain
  cases di with
  | invokeDomainSet t d =>
    obtain ⟨h1, h2, h3⟩ := hSet t d rfl
    exact invokeSetDomain_piv hmq h1 h2 h3
  | invokeDomainScheduleSetStart i => exact domainSetStart_piv hmq i
  | invokeDomainScheduleConfigure i d n => exact domainScheduleConfigure_piv i d n

end

end Fl4ProofsA64.P4
