/-
P4 (DESIGN.md §9), S4d, AArch64: **a guest exit of an `ARMVCPURun`** (`fl4HandleVcpuRunExit`): the time stamp, the vTimer's
VPPI mask and the masked interrupt, the end of the current thread's run (`fl4CompleteRun_fin`: the run caller is the
subject's current thread), and the budget check.

Premises (named): the current thread of the exit state is the subject's and in `runningVM` or at least not blocked on a
queue (`FreeSt`; a guest exit happens in the run caller's context); `hcb`, the budget check (`checkBudget`) keeps
`Integrity`, `PasRefined` and `FinK` [J-pending: the S3 scheduling line; the sufficient-refill case needs no state change].
-/
import Fl4ProofsA64.P4.AcVcpuCheck

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- `m` keeps the current thread and the objects. -/
def CK {α : Type} (m : SMonad Unit α) : Prop :=
  ∀ σ, ∀ x ∈ (m σ).1, x.2.curThread = σ.curThread ∧ x.2.kheap = σ.kheap

theorem CK.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : CK m) (h2 : ∀ a, CK (f a)) :
    CK (m >>= f) := by
  intro σ x hx
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  obtain ⟨c1, k1⟩ := h1 σ y hy
  obtain ⟨c2, k2⟩ := h2 y.1 y.2 x hx'
  exact ⟨c2.trans c1, k2.trans k1⟩

theorem CK.pure {α : Type} (a : α) : CK (Pure.pure a : SMonad Unit α) := by
  intro σ x hx
  have e : x = (a, σ) := hx
  rw [e]
  exact ⟨rfl, rfl⟩

theorem CK.gets {α : Type} (f : State Unit → α) : CK (NonDet.gets f : SMonad Unit α) := by
  intro σ x hx
  have e : x = (f σ, σ) := hx
  rw [e]
  exact ⟨rfl, rfl⟩

theorem CK.modify (f : State Unit → State Unit) (h : ∀ s, (f s).curThread = s.curThread ∧ (f s).kheap = s.kheap) :
    CK (NonDet.modify f : SMonad Unit Unit) := by
  intro σ x hx
  have e : x = ((), f σ) := hx
  rw [e]
  exact h σ

theorem CK.when {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : CK m) : CK (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact h
  · exact CK.pure _

theorem CK.ite {α : Type} {c : Prop} [Decidable c] {a b : SMonad Unit α} (h1 : CK a) (h2 : CK b) :
    CK (if c then a else b) := by split <;> assumption

theorem CK.doMachineOp {α : Type} (m : NonDet MachineState α) : CK (doMachineOp m : SMonad Unit α) := by
  intro σ x hx
  obtain ⟨ms', e, -⟩ := doMachineOp_mem hx
  rw [e]
  exact ⟨rfl, rfl⟩

theorem updateTimeStamp_ck : CK (updateTimeStamp : SMonad Unit Unit) := by
  unfold updateTimeStamp
  refine CK.bind (CK.gets _) fun _ => CK.bind (CK.doMachineOp _) fun _ => CK.bind (CK.pure _) fun _ =>
    CK.bind (CK.modify _ fun _ => ⟨rfl, rfl⟩) fun _ => CK.bind (CK.modify _ fun _ => ⟨rfl, rfl⟩) fun _ =>
    CK.bind (CK.gets _) fun _ => CK.when (CK.ite (CK.modify _ fun _ => ⟨rfl, rfl⟩) (CK.modify _ fun _ => ⟨rfl, rfl⟩))

theorem VK.updateTimeStamp : VK aag (updateTimeStamp : SMonad Unit Unit) :=
  fun σ hp hk x hx => by
    obtain ⟨I, P⟩ := updateTimeStamp_piv σ hp x hx
    exact ⟨I, P, KP.ofFKV (FKV.ofKH fun s y hy => (updateTimeStamp_ck s y hy).2) σ hk x hx⟩

/-- **The vTimer's VPPI mask** of the subject's VCPU. -/
theorem OK.vppiMask {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) (b : Bool) :
    OK (Z := Unit) aag (Fl4SpecA64.vcpuUpdate vc (fun v => { v with vcpuVppiMasked :=
      (Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer b) })) :=
  OK.vcpuUpdate hv fun v => ⟨rfl, rfl⟩

theorem maskInterrupt_mkp (b : Bool) (irq : Irq) : MKp (maskInterrupt b irq) := by
  unfold maskInterrupt
  exact MKp.modify _ fun _ => ⟨rfl, rfl, rfl, rfl⟩

theorem VK.mask (b : Bool) (irq : Irq) : VK aag (doMachineOp (maskInterrupt b irq) : SMonad Unit Unit) :=
  VK.of (OK.ofPIV (PIV.doMachineOp (maskInterrupt_mkp b irq))) (KP.ofFKV (FKV.doMachineOp _))

theorem vcpuUpdate_curThread {vr : ObjRef} {f : Vcpu → Vcpu} {s : State Unit} {x : Unit × State Unit}
    (h : x ∈ ((Fl4SpecA64.vcpuUpdate vr f : SMonad Unit Unit) s).1) : x.2.curThread = s.curThread := by
  unfold Fl4SpecA64.vcpuUpdate at h
  obtain ⟨⟨v, s1⟩, hy, h1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getVcpu_mem hy
  dsimp only at hk es h1
  subst es
  unfold setVcpu at h1
  obtain ⟨_, _, e⟩ := setObject_memC h1
  rw [e]

/-- **`fl4HandleVcpuRunExit`** (module docstring): `hct` the exit state's current thread is the subject's, `hf` it is not
blocked on a queue, `hcb` the budget check. -/
theorem VKs.exit (e : RunExit) {σ : State Unit} {B : State Unit → Prop}
    (hCR : ∀ s3 s5 : State Unit, PasRefined aag s3 → aag.objAbs s3.curThread = aag.subject →
      ((), s5) ∈ ((fl4CompleteRun s3.curThread e.stop e.w1 e.w2 e.w3 : SMonad Unit Unit) s3).1 → B s5)
    (hcb : ∀ s5 : State Unit, B s5 → PasRefined aag s5 → ∀ x ∈ ((checkBudget : SMonad Unit Bool) s5).1,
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
  have hkt : s2.kheap ct = some (.tcb tc) := by rw [hk1, hct', hc1]; exact hk
  obtain ⟨⟨u3, s3⟩, h3, g3⟩ := bind_mem g2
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
  obtain ⟨⟨u6, s6⟩, h6, g6⟩ := bind_mem g5
  have hc3 : s3.curThread = ct := by rw [c3]; exact hct'.symm
  have h5' : ((), s5) ∈ ((fl4CompleteRun s3.curThread e.stop e.w1 e.w2 e.w3 : SMonad Unit Unit) s3).1 := by
    rw [hc3]; exact h5
  have hB : B s5 := hCR s3 s5 P3 (by rw [hc3]; exact hctσ) h5'
  obtain ⟨I6, P6⟩ := hcb s5 hB P5 _ h6
  have e7 : x = ((), s6) := pure_mem g6
  subst e7
  exact ⟨Integrity.trans I1 (Integrity.trans I3 (Integrity.trans I5 I6)), P6⟩

end

end Fl4ProofsA64.P4
