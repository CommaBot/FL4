/-
P4 (DESIGN.md §9), S4d, AArch64: **`fl4VcpuCheck` of a thread of the subject** and **`ARMVCPURun`**: `Integrity`, `PasRefined`
and `FinK`. See `AcVcpuRun` for `setTcb`. The guest check of the subject's own thread needs no scope on running guests: a thread in
`runningVM` is unqueued (`FreeSt`), its run ends through `fl4CompleteRun_fin`, and its bound notification's signal is
consumed with the `receive` edge the binding gives.

Premise (named): the caller of `ARMVCPURun` is not blocked on a queue when the run starts (`FreeSt`; it is `Restart` /
`Running` during the invocation), so that entering `runningVM` keeps `FinK`.
-/
import Fl4ProofsA64.P4.AcVcpuRun
import Fl4ProofsA64.P4.AcFinInvIpc

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

theorem freeSt_runningVM : FreeSt (.ext .runningVM) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> intro e <;> cases e

/-- A thread of the subject enters `runningVM`. -/
theorem setThreadStateRunVM_fin {σ : State Unit} {t : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (ht : aag.objAbs t = aag.subject) (h : x ∈ ((setThreadState t (.ext .runningVM) : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold setThreadState at h
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem h
  obtain ⟨tc, hk, e⟩ := threadSet_memF h1
  cases e
  obtain ⟨I1, P1⟩ := ownedWrite_fin (new := .tcb { tc with tcbState := .ext .runningVM }) hp ht hk
    ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, fun _ h => by simp [tcbStToAuth] at h,
      fun _ _ _ h => by simp at h⟩
  have fr : Frame (updHeap σ t (.tcb { tc with tcbState := .ext .runningVM })) x.2 := by
    unfold setThreadStateAct at g
    obtain ⟨z1, hz1, g1⟩ := bind_mem g
    have e1 := (show z1 = (_, _) from hz1)
    subst e1
    obtain ⟨z2, hz2, g2⟩ := bind_mem g1
    have e2 := (show z2 = (_, _) from hz2)
    subst e2
    obtain ⟨z3, hz3, g3⟩ := bind_mem g2
    have e3 := (show z3 = (_, _) from hz3)
    subst e3
    rcases when_mem g3 with g | g
    · unfold setSchedulerAction at g
      have e : x = ((), _) := g
      subst e
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩
    · subst g
      exact Frame.refl _
  exact ⟨Integrity.trans I1 (Integrity.of_frame fr), P1.of_frameU fr⟩

/-- **`fl4VcpuCheck`** of a thread of the subject (module docstring). -/
theorem VK.check {t : ObjRef} (ht : aag.objAbs t = aag.subject) : VK aag (fl4VcpuCheck t : SMonad Unit Unit) := by
  intro σ hp hk x hx
  unfold fl4VcpuCheck getThreadState at hx
  obtain ⟨y, hy, g⟩ := bind_mem hx
  obtain ⟨tc, hkt, e⟩ := threadGet_memF hy
  subst e
  dsimp only at g
  by_cases hst : tc.tcbState = .ext .runningVM
  swap
  · unfold NonDet.when at g
    rw [if_neg hst] at g
    have e : x = ((), σ) := pure_mem g
    subst e
    exact ⟨Integrity.refl _ _, hp, hk⟩
  unfold NonDet.when at g
  rw [if_pos hst] at g
  have hf : FreeSt tc.tcbState := by rw [hst]; exact freeSt_runningVM
  unfold getRunVcpu at g
  obtain ⟨y2, hy2, g2⟩ := bind_mem g
  obtain ⟨tc2, hkt2, e2⟩ := threadGet_memF hy2
  subst e2
  rw [hkt] at hkt2
  cases hkt2
  dsimp only at g2
  cases hr : tc.tcbExt.tcbRunVcpu with
  | none =>
    rw [hr] at g2
    obtain ⟨⟨u3, s3⟩, h3, g3⟩ := bind_mem g2
    obtain ⟨I3, P3⟩ := asUser_owned hp ht h3
    obtain ⟨o3, c3⟩ := FKV.asUser t _ σ _ h3
    have K3 := hk.keep o3 c3
    obtain ⟨tc3, hk3, es3, -⟩ := o3.tcb t tc hkt
    obtain ⟨I4, P4⟩ := setThreadStateRunning_fin P3 ht g3
    exact ⟨Integrity.trans I3 I4, P4,
      (setThreadState_K K3 (Unqueued.of_free K3 hk3 (by rw [es3]; exact hf)) g3).1⟩
  | some vc =>
    rw [hr] at g2
    unfold getTcbObjRef at g2
    obtain ⟨y4, hy4, g4⟩ := bind_mem g2
    obtain ⟨tc4, hkt4, e4⟩ := threadGet_memF hy4
    subst e4
    rw [hkt] at hkt4
    cases hkt4
    dsimp only at g4
    cases hb : tc.tcbBoundNotification with
    | none =>
      rw [hb] at g4
      have e : x = ((), σ) := pure_mem g4
      subst e
      exact ⟨Integrity.refl _ _, hp, hk⟩
    | some n =>
      rw [hb] at g4
      obtain ⟨⟨ntfn, s5⟩, h5, g5⟩ := bind_mem g4
      obtain ⟨hkn, es5⟩ := getNotification_mem h5
      dsimp only at hkn es5 g5
      subst es5
      cases ho : ntfn.ntfnObj with
      | activeNtfn badge =>
        rw [ho] at g5
        dsimp only at g5
        obtain ⟨⟨u6, s6⟩, h6, g6⟩ := bind_mem g5
        obtain ⟨old, hkold, e6⟩ := setNotification_mem h6
        rw [hkn] at hkold
        cases hkold
        cases e6
        have hpol : (aag.subject, Auth.receive, aag.objAbs n) ∈ aag.policy := by
          have := hp.objs t .receive n (.bound t n .receive ⟨tc, by simp [tcbOf, hkt], hb⟩ (Or.inl rfl))
          rwa [ht] at this
        have I6 := Integrity.of_ntfnUpd (aag := aag) _ n ntfn { ntfn with ntfnObj := .idleNtfn } .receive hkn
          (by simp) hpol
        have P6 := hp.of_ntfnUpd hkn (n' := { ntfn with ntfnObj := .idleNtfn }) rfl
        have K6 := hk.setNtfn hkn (y' := { ntfn with ntfnObj := .idleNtfn }) (fun _ q e => by cases e)
          (fun hn => by
            obtain ⟨y, hy, -, h2⟩ := hk.ofNtfn hn
            rw [hkn] at hy
            cases hy
            exact h2)
        have hne : t ≠ n := by
          rintro rfl
          rw [hkt] at hkn
          cases hkn
        obtain ⟨I7, P7, K7⟩ := VKs.completeRun ht (by rw [upd_ne hne]; exact hkt) hf _ _ _ _ P6 K6 x g6
        exact ⟨Integrity.trans I6 I7, P7, K7⟩
      | idleNtfn =>
        rw [ho] at g5
        rw [pure_mem g5]
        exact ⟨Integrity.refl _ _, hp, hk⟩
      | waitingNtfn q =>
        rw [ho] at g5
        rw [pure_mem g5]
        exact ⟨Integrity.refl _ _, hp, hk⟩

/-- **`ARMVCPURun`**: the caller `ct` (the subject's current thread) and the VCPU `vc` are the subject's, and `ct` is not
blocked on a queue (`hf`; module docstring). -/
theorem perform_vcpu_run {vc ct frame : ObjRef} (offset inMask outMask : Word) (vg : Word × List Word)
    (hv : aag.objAbs vc = aag.subject) (hc : aag.objAbs ct = aag.subject) {σ : State Unit} {tc : Tcb}
    (hk : σ.kheap ct = some (.tcb tc)) (hf : FreeSt tc.tcbState) :
    VKs aag (fl4PerformVcpuInv (.run vc ct frame offset inMask outMask vg) : SMonad Unit (List Data)) σ := by
  intro hp hK x hx
  unfold fl4PerformVcpuInv at hx
  obtain ⟨⟨u1, s1⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨I1, P1, K1⟩ := VK.flush hv σ hp hK _ h1
  obtain ⟨o1, -⟩ := FKV.fl4VcpuFlush vc σ _ h1
  obtain ⟨tc1, hk1, es1, -⟩ := o1.tcb ct tc hk
  obtain ⟨⟨u2, s2⟩, h2, g2⟩ := bind_mem g1
  obtain ⟨I2, P2, K2⟩ := (VK.of (fl4WriteStateFromFrame_ok hv inMask vg)
    (KP.ofFKV (FKV.fl4WriteStateFromFrame vc frame inMask vg))) s1 P1 K1 _ h2
  obtain ⟨o2, -⟩ := FKV.fl4WriteStateFromFrame vc frame inMask vg s1 _ h2
  obtain ⟨tc2, hk2, es2, -⟩ := o2.tcb ct tc1 hk1
  obtain ⟨⟨u3, s3⟩, h3, g3⟩ := bind_mem g2
  obtain ⟨I3, P3⟩ := OK.runLinkVcpu hv hc offset outMask s2 P2 _ h3
  obtain ⟨o3, c3⟩ := FKV.fl4VcpuExtUpdate vc _ s2 _ h3
  have K3 := K2.keep o3 c3
  obtain ⟨tc3, hk3, es3, -⟩ := o3.tcb ct tc2 hk2
  obtain ⟨⟨u4, s4⟩, h4, g4⟩ := bind_mem g3
  obtain ⟨I4, P4⟩ := OK.setRunVcpuSome hc hv s3 P3 _ h4
  obtain ⟨o4, c4⟩ := FKV.setRunVcpu ct (some vc) s3 _ h4
  have K4 := K3.keep o4 c4
  obtain ⟨tc4, hk4, es4, -⟩ := o4.tcb ct tc3 hk3
  obtain ⟨⟨u5, s5⟩, h5, g5⟩ := bind_mem g4
  obtain ⟨I5, P5⟩ := setThreadStateRunVM_fin P4 hc h5
  have hf4 : FreeSt tc4.tcbState := by rw [es4, es3, es2, es1]; exact hf
  obtain ⟨K5, -, -⟩ := setThreadState_K K4 (Unqueued.of_free K4 hk4 hf4) h5
  obtain ⟨⟨u6, s6⟩, h6, g6⟩ := bind_mem g5
  obtain ⟨I6, P6, K6⟩ := VK.check hc s5 P5 K5 _ h6
  have e7 : x = ([], s6) := pure_mem g6
  subst e7
  exact ⟨Integrity.trans I1 (Integrity.trans I2 (Integrity.trans I3 (Integrity.trans I4 (Integrity.trans I5 I6)))),
    P6, K6⟩

end

end Fl4ProofsA64.P4
