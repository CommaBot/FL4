/-
P4 (DESIGN.md §9), AcVcpuFinish ①, AArch64: **`fl4VcpuCheck` of a `runningVM` thread outside the subjects**
(`fl4VcpuCheck_vmInt`): without a run VCPU the thread resumes (one `tcbVcpuComplete`); with one, an active bound notification
is consumed (`ntfnActivateConsume`) and the run completes (`fl4CompleteRun_vmInt`). No `Inv0`.
Premises: those of `fl4CompleteRun_vmInt` (`FlushViewOk` is E2's lemma), the bound-notification symmetry `hbd` and the run
VCPU's existence `hrvk`. New module.
-/
import Fl4ProofsA64.P4.AcVcpuFinish4

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

theorem fl4VcpuCheck_vmInt {σ : State Unit} {ct : ObjRef} {t : Tcb} (hm : aag.mayEditReadyQueues)
    (hact : aag.mayActivate) (hnsub : aag.objAbs ct ≠ aag.subject) (hp : PasRefined aag σ)
    (hk : σ.kheap ct = some (.tcb t)) (hW : FrameNoWrapA σ) (hn : σ.archState.armGicvcpuNumlistregs ≤ 2 ^ 64)
    (hbd : ∀ n y, t.tcbBoundNotification = some n → σ.kheap n = some (.notification y) → y.ntfnBoundTcb = some ct)
    (FV : ∀ vc, FlushViewOk vc) {x : Unit × State Unit} (hx : x ∈ ((fl4VcpuCheck ct : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have done : ∀ y : Unit × State Unit, y = ((), σ) → Integrity aag σ y.2 ∧ PasRefined aag y.2 := fun y e => by
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩
  unfold fl4VcpuCheck getThreadState at hx
  obtain ⟨⟨st, s0⟩, h0, g⟩ := bind_mem hx
  obtain ⟨tc, hk0, e0⟩ := threadGet_memF h0
  have htc : tc = t := by rw [hk] at hk0; simpa using hk0.symm
  rw [htc] at e0
  obtain ⟨es, ess⟩ := Prod.mk.inj e0
  rw [es, ess] at g
  unfold NonDet.when at g
  split at g
  swap
  · exact done x g
  rename_i hst
  unfold getRunVcpu at g
  obtain ⟨⟨vo, s1⟩, h1, g1⟩ := bind_mem g
  obtain ⟨tc1, hk1, e1⟩ := threadGet_memF h1
  have htc1 : tc1 = t := by rw [hk] at hk1; simpa using hk1.symm
  rw [htc1] at e1
  obtain ⟨ev, es1⟩ := Prod.mk.inj e1
  rw [ev, es1] at g1
  cases hr : t.tcbExt.tcbRunVcpu with
  | none =>
    rw [hr] at g1
    dsimp only at g1
    obtain ⟨⟨u, s2⟩, h2, h3⟩ := bind_mem g1
    have T2 := (TailForm.base hk).asUser ((URO.getRegister _).bind fun _ => URO.setRegister _ _ (by decide)) h2
    obtain ⟨regs, A, hw, e⟩ := T2.setThreadState _ h3
    let t' : Tcb := { t with tcbArch := setRegs t.tcbArch regs, tcbState := .running,
                             tcbExt := { t.tcbExt with tcbRunVcpu := none } }
    have e' : x.2 = { updHeap σ ct (.tcb t') with schedulerAction := A } := by rw [e, hr] <;> rfl
    have hI : Integrity aag σ (updHeap σ ct (.tcb t')) :=
      Integrity.of_finObj hk (by simp) (by simp) (fun _ => rfl)
        (Relation.ReflTransGen.single (.tcbVcpuComplete t regs hst hact hw))
    have hP : PasRefined aag (updHeap σ ct (.tcb t')) := by
      refine hp.of_shrink hk (new := .tcb t') ?_
      refine ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, rfl, ?_, ?_⟩
      · intro y hy; simp [tcbStToAuth, t'] at hy
      · intro ep r pl h; cases h
    rw [e']
    exact ⟨hI.trans (Integrity.of_frameQ ⟨rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩ hm),
      hP.of_frameQ ⟨rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩⟩
  | some vc =>
    rw [hr] at g1
    dsimp only at g1
    unfold getTcbObjRef at g1
    obtain ⟨⟨no, s2⟩, h2, g2⟩ := bind_mem g1
    obtain ⟨tc2, hk2, e2⟩ := threadGet_memF h2
    have htc2 : tc2 = t := by rw [hk] at hk2; simpa using hk2.symm
    rw [htc2] at e2
    obtain ⟨en, es2⟩ := Prod.mk.inj e2
    rw [en, es2] at g2
    cases hb : t.tcbBoundNotification with
    | none =>
      rw [hb] at g2
      exact done x g2
    | some n =>
      rw [hb] at g2
      dsimp only at g2
      obtain ⟨⟨y, s3⟩, h3, g3⟩ := bind_mem g2
      obtain ⟨hkn, es3⟩ := getNotification_mem h3
      dsimp only at hkn es3 g3
      rw [es3] at g3
      cases ho : y.ntfnObj with
      | idleNtfn => rw [ho] at g3; exact done x g3
      | waitingNtfn q => rw [ho] at g3; exact done x g3
      | activeNtfn badge =>
        rw [ho] at g3
        obtain ⟨⟨u, s4⟩, h4, g4⟩ := bind_mem g3
        obtain ⟨old, -, e4⟩ := setNotification_mem h4
        have es4 : s4 = updHeap σ n (.notification { y with ntfnObj := .idleNtfn }) := (Prod.mk.inj e4).2
        have hrecv : (aag.objAbs ct, .receive, aag.objAbs n) ∈ aag.policy :=
          hp.objs ct .receive n (.bound ct n .receive ⟨t, by unfold tcbOf; rw [hk], hb⟩ (Or.inl rfl))
        have I1 : Integrity aag σ s4 := by
          rw [es4]
          exact Integrity.of_finObj hkn (by simp) (by simp) (fun _ => rfl)
            (Relation.ReflTransGen.single (.ntfnActivateConsume y badge ct (hbd n y hb hkn) hrecv ho hact))
        have P1 : PasRefined aag s4 := by rw [es4]; exact hp.of_shrink hkn (new := .notification _) (Or.inl rfl)
        have ne : ∀ q o, (∀ z, o ≠ KernelObject.notification z) → σ.kheap q = some o → s4.kheap q = some o := by
          intro q o hno h
          rw [es4]
          have hq : q ≠ n := by
            intro e; rw [e, hkn] at h; exact hno _ (Option.some.inj h).symm
          simpa [updHeap, Function.update_of_ne hq] using h
        have hW1 : FrameNoWrapA s4 := by
          intro sl p R sz dev md hh hc
          have cs : capsOfState s4 sl = capsOfState σ sl ∧ HolderOkA σ sl.1 := by
            have hne : sl.1 ≠ n := by
              intro e
              rw [es4] at hh
              rcases hh with ⟨t0, h0⟩ | ⟨a, b, h0, -⟩ <;> simp [updHeap, e] at h0
            have ek : s4.kheap sl.1 = σ.kheap sl.1 := by rw [es4]; simp [updHeap, Function.update_of_ne hne]
            refine ⟨by simp only [capsOfState, ek], ?_⟩
            unfold HolderOkA at hh ⊢
            rwa [ek] at hh
          exact hW sl p R sz dev md cs.2 (cs.1 ▸ hc)
        have R := fl4CompleteRun_vmInt hm hact hnsub P1 (ne ct _ (fun _ e => by cases e) hk) hst hr
          hW1 (by rw [es4]; exact hn) (FV vc) _ _ _ _ g4
        exact ⟨I1.trans R.1, R.2⟩

end

end Fl4ProofsA64.P4
