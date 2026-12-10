/-
P4 (DESIGN.md §9), S4d, AArch64: **the VCPU ↔ TCB links** of `ARMVCPUSetTCB` and `ARMVCPURun`
(`fl4VcpuSetTcbPre`, `fl4AssociateVcpuTcb`, `fl4CancelRun`): `VK` (`Integrity`, `PasRefined`, `FinK`) of each step, from the
VCPU and the thread being the subject's. The new links are `control` edges between two objects of the subject
(`PasRefined.of_grow`, `PolicyWf`'s reflexivity). The VCPU and run VCPU a thread already has are the subject's by the
`hrefTcb` / `runTcb` edges. The run caller of the subject's VCPU is in `runningVM`, which no queue or link refers to
(`FreeSt`). No premises beyond ownership.
-/
import Fl4ProofsA64.P4.AcVcpuInv

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-! ## `VK` at one state -/

/-- `VK` of `m` from the state `σ`. -/
def VKs (aag : PASA L) {α : Type} (m : SMonad Unit α) (σ : State Unit) : Prop :=
  PasRefined aag σ → FinK σ → ∀ x ∈ (m σ).1, Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ FinK x.2

theorem VKs.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} {σ : State Unit} (h1 : VKs aag m σ)
    (h2 : ∀ y ∈ (m σ).1, PasRefined aag y.2 → FinK y.2 → VKs aag (f y.1) y.2) : VKs aag (m >>= f) σ := by
  intro hp hk x hx
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  obtain ⟨I1, P1, K1⟩ := h1 hp hk y hy
  obtain ⟨I2, P2, K2⟩ := h2 y hy P1 K1 P1 K1 x hx'
  exact ⟨Integrity.trans I1 I2, P2, K2⟩

theorem VKs.of {α : Type} {m : SMonad Unit α} (h : VK aag m) (σ : State Unit) : VKs aag m σ := h σ

theorem VKs.pure {α : Type} (a : α) (σ : State Unit) : VKs aag (Pure.pure a : SMonad Unit α) σ := VK.pure a σ

theorem VKs.ite {α : Type} {c : Prop} [Decidable c] {a b : SMonad Unit α} {σ : State Unit} (h1 : c → VKs aag a σ)
    (h2 : ¬ c → VKs aag b σ) : VKs aag (if c then a else b) σ := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

/-! ## Reading and writing a thread's arch part -/

theorem archThreadGet_memV {α : Type} {σ : State Unit} {f : ArchTcb → α} {t : ObjRef} {y : α × State Unit}
    (h : y ∈ ((archThreadGet f t : SMonad Unit α) σ).1) :
    ∃ tc, σ.kheap t = some (.tcb tc) ∧ y = (f tc.tcbArch, σ) := by
  unfold archThreadGet at h
  obtain ⟨⟨tc, s⟩, hz, h1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getsTheTcb_mem hz
  dsimp only at hk es h1
  subst es
  exact ⟨tc, hk, pure_mem h1⟩

theorem archThreadSet_memV {σ : State Unit} {f : ArchTcb → ArchTcb} {t : ObjRef} {x : Unit × State Unit}
    (h : x ∈ ((archThreadSet f t : SMonad Unit Unit) σ).1) :
    ∃ tc, σ.kheap t = some (.tcb tc) ∧ x = ((), updHeap σ t (.tcb { tc with tcbArch := f tc.tcbArch })) := by
  unfold archThreadSet at h
  obtain ⟨⟨tc, s⟩, hz, h1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getsTheTcb_mem hz
  dsimp only at hk es h1
  subst es
  obtain ⟨_, _, e⟩ := setObject_memC h1
  exact ⟨tc, hk, e⟩

/-- The VCPU a thread of the subject is bound to is the subject's. -/
theorem PasRefined.tcb_vcpu_owned {σ : State Unit} (hp : PasRefined aag σ) {t vc : ObjRef} {tc : Tcb}
    (ht : aag.objAbs t = aag.subject) (hk : σ.kheap t = some (.tcb tc)) (hr : tc.tcbArch.tcbVcpu = some vc) :
    aag.objAbs vc = aag.subject := by
  have := hp.objs _ _ _ (.hrefTcb t vc ⟨tc, by simp [tcbOf, hk], hr⟩)
  rw [ht] at this
  exact (hp.wf.1 _ this).symm

/-- The thread a VCPU of the subject is bound to is the subject's. -/
theorem PasRefined.vcpu_tcb_owned' {σ : State Unit} (hp : PasRefined aag σ) {vc t : ObjRef} {v : Vcpu}
    (hv : aag.objAbs vc = aag.subject) (hk : σ.kheap vc = some (.archObj (.vcpu v))) (hr : v.vcpuTcb = some t) :
    aag.objAbs t = aag.subject :=
  hp.vcpu_tcb_owned hv hk hr

/-! ## The link writes -/

theorem OK.setArchVcpu {t vc : ObjRef} (ht : aag.objAbs t = aag.subject) (hv : aag.objAbs vc = aag.subject) :
    OK (Z := Unit) aag (archThreadSet (fun atcb => { atcb with tcbVcpu := some vc }) t) := by
  intro σ hp x hx
  obtain ⟨tc, hk, e⟩ := archThreadSet_memV hx
  subst e
  refine ⟨Integrity.of_ownedUpd σ t _ ht, hp.of_grow hk ?_⟩
  exact ⟨rfl, Or.inl rfl, Or.inr (Or.inr ⟨vc, rfl, by rw [ht, hv]; exact hp.wf.2.1 _⟩), Or.inl rfl, rfl, rfl,
    fun _ h => h, fun _ _ _ h => h⟩

theorem OK.setVcpuTcb {vc t : ObjRef} (hv : aag.objAbs vc = aag.subject) (ht : aag.objAbs t = aag.subject) :
    OK (Z := Unit) aag (Fl4SpecA64.vcpuUpdate vc (fun v => { v with vcpuTcb := some t })) := by
  intro σ hp x hx
  unfold Fl4SpecA64.vcpuUpdate at hx
  obtain ⟨⟨v, s⟩, hy, h1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getVcpu_mem hy
  dsimp only at hk es h1
  subst es
  unfold setVcpu at h1
  obtain ⟨_, _, e⟩ := setObject_memC h1
  subst e
  refine ⟨Integrity.of_ownedUpd s vc _ hv, hp.of_grow hk ?_⟩
  exact ⟨Or.inr (Or.inr ⟨t, rfl, by rw [hv, ht]; exact hp.wf.2.1 _⟩), Or.inl rfl⟩

/-- A run link of the VCPU to the caller `ct`, with the window offset and out-mask. -/
theorem OK.runLinkVcpu {vc ct : ObjRef} (hv : aag.objAbs vc = aag.subject) (hc : aag.objAbs ct = aag.subject)
    (o m : Word) :
    OK (Z := Unit) aag (fl4VcpuExtUpdate vc fun e => { e with runCaller := some ct, runOffset := o, runOutMask := m }) := by
  intro σ hp x hx
  unfold fl4VcpuExtUpdate at hx
  obtain ⟨⟨v, s⟩, hy, h1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getVcpu_mem hy
  dsimp only at hk es h1
  subst es
  unfold setVcpu at h1
  obtain ⟨_, _, e⟩ := setObject_memC h1
  subst e
  refine ⟨Integrity.of_ownedUpd s vc _ hv, hp.of_grow hk ?_⟩
  exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨ct, rfl, by rw [hv, hc]; exact hp.wf.2.1 _⟩)⟩

theorem OK.setRunVcpuSome {ct vc : ObjRef} (ht : aag.objAbs ct = aag.subject) (hv : aag.objAbs vc = aag.subject) :
    OK (Z := Unit) aag (setRunVcpu ct (some vc)) := by
  intro σ hp x hx
  unfold setRunVcpu at hx
  obtain ⟨tc, hk, e⟩ := threadSet_memF hx
  subst e
  refine ⟨Integrity.of_ownedUpd σ ct _ ht, hp.of_grow hk ?_⟩
  exact ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inr (Or.inr ⟨vc, rfl, by rw [ht, hv]; exact hp.wf.2.1 _⟩), rfl, rfl,
    fun _ h => h, fun _ _ _ h => h⟩

/-! ## `FKV` and `VK` of the run steps -/

theorem FKV.fl4VcpuExtUpdate (vc : ObjRef) (f : ExtVcpu → ExtVcpu) :
    FKV (Fl4SpecA64.fl4VcpuExtUpdate vc f : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fl4VcpuExtUpdate
  kvsteps

theorem FKV.fl4CancelRun (t : ObjRef) : FKV (Fl4SpecA64.fl4CancelRun t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fl4CancelRun Fl4SpecA64.getRunVcpu threadGet
  refine FKV.bind (FKV.bind (FKV.getsTheTcb _) fun _ => FKV.pure _) fun o => ?_
  cases o with
  | none => exact FKV.pure _
  | some vc => exact FKV.bind (FKV.fl4VcpuExtUpdate _ _) fun _ => FKV.setRunVcpu _ _

theorem FKV.fl4DissociateVcpuTcb (vr t : ObjRef) :
    FKV (Fl4SpecA64.fl4DissociateVcpuTcb vr t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fl4DissociateVcpuTcb
  exact FKV.bind (FKV.dissociateVcpuTcb _ _) fun _ => FKV.fl4VcpuExtUpdate _ _

theorem OK.cancelRun {t : ObjRef} (ht : aag.objAbs t = aag.subject) : OK (Z := Unit) aag (fl4CancelRun t) := by
  intro σ hp x hx
  unfold fl4CancelRun getRunVcpu at hx
  obtain ⟨y, hy, g⟩ := bind_mem hx
  obtain ⟨tc, hk, e⟩ := threadGet_memF hy
  subst e
  dsimp only at g
  cases hr : tc.tcbExt.tcbRunVcpu with
  | none =>
    rw [hr] at g
    have e : x = ((), σ) := g
    subst e
    exact ⟨Integrity.refl _ _, hp⟩
  | some vc =>
    rw [hr] at g
    have hv := hp.run_vcpu_owned ht hk hr
    obtain ⟨⟨u1, s1⟩, h1, g1⟩ := bind_mem g
    obtain ⟨I1, P1⟩ := fl4VcpuExtUpdate_fin hp hv h1
    obtain ⟨I2, P2⟩ := setRunVcpuNone_fin P1 ht g1
    exact ⟨Integrity.trans I1 I2, P2⟩

theorem VK.cancelRun {t : ObjRef} (ht : aag.objAbs t = aag.subject) : VK aag (fl4CancelRun t : SMonad Unit Unit) :=
  VK.of (OK.cancelRun ht) (KP.ofFKV (FKV.fl4CancelRun t))

theorem VK.endRun {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) : VK aag (fl4VcpuEndRun vc : SMonad Unit Unit) :=
  fun σ hp hk x hx => ⟨(fl4VcpuEndRun_fin hv hp hk.frame hx).1, (fl4VcpuEndRun_fin hv hp hk.frame hx).2,
    fl4VcpuEndRun_K vc σ hk x hx⟩

/-- The end of the run of a thread of the subject in `runningVM`. -/
theorem VKs.completeRun {ct : ObjRef} (ht : aag.objAbs ct = aag.subject) {σ : State Unit} {tc : Tcb}
    (hk : σ.kheap ct = some (.tcb tc)) (hf : FreeSt tc.tcbState) (stop : RunStop) (w1 w2 w3 : Word) :
    VKs aag (fl4CompleteRun ct stop w1 w2 w3 : SMonad Unit Unit) σ :=
  fun hp hK x hx => ⟨(fl4CompleteRun_fin ht stop w1 w2 w3 hp hK.frame hx).1, (fl4CompleteRun_fin ht stop w1 w2 w3 hp hK.frame hx).2,
    fl4CompleteRun_K hK hk hf hx⟩

theorem VK.dissociate {vr t : ObjRef} (hv : aag.objAbs vr = aag.subject) (ht : aag.objAbs t = aag.subject) :
    VK aag (fl4DissociateVcpuTcb vr t : SMonad Unit Unit) := by
  refine VK.of ?_ (KP.ofFKV (FKV.fl4DissociateVcpuTcb vr t))
  intro σ hp x hx
  unfold fl4DissociateVcpuTcb at hx
  obtain ⟨⟨u1, s1⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨I1, P1⟩ := dissociateVcpuTcb_fin hp hv ht h1
  obtain ⟨I2, P2⟩ := OK.vcpuUpdate (f := fun v => { v with vcpuExt := { v.vcpuExt with ownerCpu := 0 } }) hv
    (fun v => ⟨rfl, rfl⟩) s1 P1 x g1
  exact ⟨Integrity.trans I1 I2, P2⟩

end

end Fl4ProofsA64.P4
