/-
P4 (DESIGN.md §9), S4f (`hCR`), AArch64: **`VKs.exit2`: a guest exit of an `ARMVCPURun` without the premise `hCR`**.

`AcVcpuExit.VKs.exit` took `hCR` (the end of the run keeps `B`) for an arbitrary `s3`, which says `BudP s5` from `PasRefined s3`
and cannot hold (`BudP` has heap facts). Here the budget facts are *carried* from the entry state: `BudP σ` (the current
thread's valid timeout handler and the aligned receivers waiting at it) and `FreeSt` of the current thread give `BudP s5`,
because the prefix (`updateTimeStamp`, the vTimer mask) and `fl4CompleteRun` are `EK` steps (`AcVcpuCRRun`).
The proof is `VKs.exit`'s with `hCR` replaced by `BudP.ofEK`.
-/
import Fl4ProofsA64.P4.AcVcpuCRRun
import Fl4ProofsA64.P4.AcVcpuExit
import Fl4ProofsA64.P4.AcVcpuBudget

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- The vTimer-mask block of a guest exit keeps what the budget check reads. -/
theorem vppiBlk_EKm (ct : ObjRef) (e : RunExit) : EKm ct (NonDet.when (e.stop = .vppi) (do
    let vcOpt ← getRunVcpu ct
    match vcOpt with
    | some vc => NonDet.when (e.w1 = 27) do
        let v ← getVcpu vc
        let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
        setVcpu vc { v with vcpuVppiMasked := mk }
    | none => pure ()
    doMachineOp (maskInterrupt true (ucast irqLen e.w1))) : SMonad Unit Unit) := by
  refine EKm.when ?_
  unfold getRunVcpu threadGet
  refine EKm.bind (EKm.bind (EKm.getsTheTcb _) fun _ => EKm.pure _) fun vo => ?_
  rcases vo with _ | vc
  · exact (EKm.bind (EKm.pure ()) fun _ => EKm.doMachineOp (maskInterrupt true (ucast irqLen e.w1)) :
      EKm ct ((Pure.pure () : SMonad Unit Unit) >>= fun _ => doMachineOp (maskInterrupt true (ucast irqLen e.w1))))
  · exact (EKm.bind (EKm.when (EKm.bind (EKm.getVcpu _) fun v => EKm.setVcpu _ _)) fun _ =>
      EKm.doMachineOp (maskInterrupt true (ucast irqLen e.w1)) :
      EKm ct ((NonDet.when (e.w1 = 27) (do
        let v ← getVcpu vc
        let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
        setVcpu vc { v with vcpuVppiMasked := mk }) : SMonad Unit Unit) >>= fun _ =>
        doMachineOp (maskInterrupt true (ucast irqLen e.w1))))

theorem VKs.exit2 (e : RunExit) {σ : State Unit} (hB0 : BudP aag σ)
    (hcb : ∀ s5 : State Unit, BudP aag s5 → PasRefined aag s5 → ∀ x ∈ ((checkBudget : SMonad Unit Bool) s5).1,
      Integrity aag s5 x.2 ∧ PasRefined aag x.2)
    (hct : aag.objAbs σ.curThread = aag.subject) {tc : Tcb} (hk : σ.kheap σ.curThread = some (.tcb tc))
    (hf : FreeSt tc.tcbState) :
    PasRefined aag σ → FinK σ → ∀ x ∈ ((fl4HandleVcpuRunExit e : SMonad Unit Unit) σ).1,
      Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  intro hp hK x hx
  unfold fl4HandleVcpuRunExit at hx
  obtain ⟨⟨u1, s1⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨I1, P1, K1⟩ := VK.updateTimeStamp σ hp hK _ h1
  obtain ⟨hc1, hk1⟩ := updateTimeStamp_ck σ _ h1
  obtain ⟨⟨ct, s2⟩, h2, g2⟩ := bind_mem g1
  have e2 : (ct, s2) = (s1.curThread, s1) := h2
  obtain ⟨hct', hs2⟩ := Prod.mk.inj e2
  subst hs2
  have hctσ : aag.objAbs ct = aag.subject := by rw [hct', hc1]; exact hct
  have E1 : EK ct σ s2 := EKm.ck (fun σ' x hx => updateTimeStamp_ck σ' x hx) σ _ h1
  have hkt : s2.kheap ct = some (.tcb tc) := by rw [hk1, hct', hc1]; exact hk
  obtain ⟨⟨u3, s3⟩, h3, g3⟩ := bind_mem g2
  have E3 : EK ct s2 s3 := vppiBlk_EKm ct e s2 _ h3
  have W : Integrity aag s2 s3 ∧ PasRefined aag s3 ∧ FinK s3 ∧ (∃ tc', s3.kheap ct = some (.tcb tc') ∧
      tc'.tcbState = tc.tcbState) ∧ s3.curThread = s2.curThread := by
    unfold NonDet.when at h3
    by_cases hv : e.stop = RunStop.vppi
    · rw [if_pos hv] at h3
      unfold getRunVcpu at h3
      obtain ⟨y, hy, g⟩ := bind_mem h3
      obtain ⟨tc', hkt', e'⟩ := threadGet_memF hy
      subst e'
      rw [hkt] at hkt'
      cases hkt'
      dsimp only at g
      cases hr : tc.tcbExt.tcbRunVcpu with
      | none =>
        rw [hr] at g
        obtain ⟨I, P, K⟩ := VK.mask true _ s2 P1 K1 _ g
        obtain ⟨o, -⟩ := (FKV.doMachineOp (maskInterrupt true (ucast irqLen e.w1))) s2 _ g
        obtain ⟨tc3, hk3, es3, -⟩ := o.tcb ct tc hkt
        exact ⟨I, P, K, ⟨tc3, hk3, es3⟩, ((CK.doMachineOp (maskInterrupt true (ucast irqLen e.w1))) s2 _ g).1⟩
      | some vc =>
        rw [hr] at g
        have hvc : aag.objAbs vc = aag.subject := P1.run_vcpu_owned hctσ hkt hr
        obtain ⟨⟨u4, s4⟩, h4, g4⟩ := bind_mem g
        have U : Integrity aag s2 s4 ∧ PasRefined aag s4 ∧ FinK s4 ∧ (∃ tc', s4.kheap ct = some (.tcb tc') ∧
            tc'.tcbState = tc.tcbState) ∧ s4.curThread = s2.curThread := by
          by_cases hw : e.w1 = 27
          · rw [if_pos hw] at h4
            obtain ⟨I, P⟩ := OK.vppiMask hvc true s2 P1 _ h4
            have fk : FKV (Fl4SpecA64.vcpuUpdate vc (fun v => { v with vcpuVppiMasked :=
                (Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true) }) : SMonad Unit Unit) :=
              FKV.vcpuUpdate _ _
            obtain ⟨o, c⟩ := fk s2 _ h4
            obtain ⟨tc3, hk3, es3, -⟩ := o.tcb ct tc hkt
            exact ⟨I, P, K1.keep o c, ⟨tc3, hk3, es3⟩, vcpuUpdate_curThread h4⟩
          · rw [if_neg hw] at h4
            have e4 : (u4, s4) = ((), s2) := pure_mem h4
            obtain ⟨-, rfl⟩ := Prod.mk.inj e4
            exact ⟨Integrity.refl _ _, P1, K1, ⟨tc, hkt, rfl⟩, rfl⟩
        obtain ⟨IU, PU, KU, ⟨tcU, hkU, esU⟩, cU⟩ := U
        obtain ⟨I, P, K⟩ := VK.mask true _ s4 PU KU _ g4
        obtain ⟨o, -⟩ := (FKV.doMachineOp (maskInterrupt true (ucast irqLen e.w1))) s4 _ g4
        obtain ⟨tc3, hk3, es3, -⟩ := o.tcb ct tcU hkU
        exact ⟨Integrity.trans IU I, P, K, ⟨tc3, hk3, by rw [es3, esU]⟩,
          (((CK.doMachineOp (maskInterrupt true (ucast irqLen e.w1))) s4 _ g4).1).trans cU⟩
    · rw [if_neg hv] at h3
      have e3 : (u3, s3) = ((), s2) := pure_mem h3
      obtain ⟨-, rfl⟩ := Prod.mk.inj e3
      exact ⟨Integrity.refl _ _, P1, K1, ⟨tc, hkt, rfl⟩, rfl⟩
  obtain ⟨I3, P3, K3, ⟨tc3, hk3, es3⟩, c3⟩ := W
  obtain ⟨⟨u5, s5⟩, h5, g5⟩ := bind_mem g3
  obtain ⟨I5, P5, K5⟩ := VKs.completeRun hctσ hk3 (by rw [es3]; exact hf) e.stop e.w1 e.w2 e.w3 P3 K3 _ h5
  have E5 : EK ct s3 s5 := EKm.fl4CompleteRun (ct := ct) e.stop e.w1 e.w2 e.w3 s3 _ h5
  obtain ⟨⟨u6, s6⟩, h6, g6⟩ := bind_mem g5
  have hc3 : s3.curThread = ct := by rw [c3]; exact hct'.symm
  have h5' : ((), s5) ∈ ((fl4CompleteRun s3.curThread e.stop e.w1 e.w2 e.w3 : SMonad Unit Unit) s3).1 := by
    rw [hc3]; exact h5
  have hcc : ct = σ.curThread := hct'.trans hc1
  have Eall : EK σ.curThread σ s5 := hcc ▸ E1.trans (E3.trans E5)
  have hB : BudP aag s5 := BudP.ofEK hB0 Eall P5 (fun tc' h' => by
    rw [hk] at h'; cases KernelObject.tcb.inj (Option.some.inj h'); exact hf)
  obtain ⟨I6, P6⟩ := hcb s5 hB P5 _ h6
  have e7 : x = ((), s6) := pure_mem g6
  subst e7
  exact ⟨Integrity.trans I1 (Integrity.trans I3 (Integrity.trans I5 I6)), P6⟩


/-- **`fl4HandleVcpuRunExit`** without `hCR`: the corollary of `AcVcpuBudget.fl4HandleVcpuRunExit_ok` whose premise is the
entry fact `BudP σ` (from `BudP.ofInv`: `PasRefined`, the current thread the subject's TCB, `IpcInvA`, `VfhSpecA`) instead of
the unprovable `hCR`. -/
theorem fl4HandleVcpuRunExit_ok' (hm : aag.mayEditReadyQueues) (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hmin : fl4MinBudget = MIN_BUDGET) (hcap : fl4MaxConsumedTicks = maxTicksToUs)
    (hconv : Fl4TicksToUsLegacyAgree) (e : RunExit) {σ : State Unit} (hB0 : BudP aag σ)
    (hct : aag.objAbs σ.curThread = aag.subject) {tc : Tcb} (hk : σ.kheap σ.curThread = some (.tcb tc))
    (hf : FreeSt tc.tcbState) :
    PasRefined aag σ → FinK σ → ∀ x ∈ ((fl4HandleVcpuRunExit e : SMonad Unit Unit) σ).1,
      Integrity aag σ x.2 ∧ PasRefined aag x.2 :=
  VKs.exit2 e hB0 (fun s5 hB _ => checkBudget_iv hm hlimit hmin hcap hconv s5 hB) hct hk hf

end

end Fl4ProofsA64.P4
