/-
P4 (DESIGN.md §9), S4d, AArch64: **`ARMVCPUSetTCB` and `ARMVCPURun`** (`fl4PerformVcpuInv (.setTcb ..)`, `(.run ..)`) and the
**guest check `fl4VcpuCheck`** of the subject's current thread: `Integrity`, `PasRefined` and `FinK`.

* `setTcb`: the end of the runs of the VCPU and of the target (`fl4VcpuSetTcbPre`), the dissociation of what each was bound
  to, and the new association (`PasRefined.of_grow`).
* `run`: the VCPU's registers are written from the caller's window (a read), the VCPU and the caller are linked (`runCaller`,
  `tcbRunVcpu`: the `runVcpu` / `runTcb` `control` edges between two objects of the subject), and the caller enters
  `runningVM`. The caller is the subject's current thread, so `fl4VcpuCheck` (a bound-notification signal ends the run at
  once) is the subject's own.
* `fl4VcpuCheck` of a thread of the subject: no scope on running guests (the guest check is the thread's own: `fl4CompleteRun_fin`,
  its own registers, its bound notification's `receive` edge).

Premise (named, `[S]` entry layer): the caller's thread state is not blocked on a queue (`FreeSt`; it is `Restart`/`Running`
during the invocation) so that entering `runningVM` keeps `FinK` (no queue or link refers to a thread in `runningVM`).
-/
import Fl4ProofsA64.P4.AcVcpuLink

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-! ## The tail of `fl4VcpuSetTcbPre` -/

theorem VKs.runTail {t : ObjRef} (ht : aag.objAbs t = aag.subject) (σ : State Unit) :
    VKs aag (do
      let rv ← getRunVcpu t
      NonDet.when (rv ≠ none) (do
        let st ← getThreadState t
        if st = .ext .runningVM then fl4CompleteRun t .interrupt 0 0 0 else fl4CancelRun t) : SMonad Unit Unit) σ := by
  intro hp hk x hx
  unfold getRunVcpu at hx
  obtain ⟨y, hy, g⟩ := bind_mem hx
  obtain ⟨tc, hkt, e⟩ := threadGet_memF hy
  subst e
  dsimp only at g
  rcases when_mem g with g' | g'
  · unfold getThreadState at g'
    obtain ⟨y2, hy2, g2⟩ := bind_mem g'
    obtain ⟨tc2, hkt2, e2⟩ := threadGet_memF hy2
    subst e2
    dsimp only at g2
    rw [hkt] at hkt2
    cases hkt2
    by_cases hst : tc.tcbState = .ext .runningVM
    · rw [if_pos hst] at g2
      have hf : FreeSt tc.tcbState := by
        rw [hst]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> intro e <;> cases e
      exact VKs.completeRun ht hkt hf _ _ _ _ hp hk x g2
    · rw [if_neg hst] at g2
      exact VK.cancelRun ht σ hp hk x g2
  · subst g'
    exact ⟨Integrity.refl _ _, hp, hk⟩

theorem VK.ofSame {α : Type} {m : SMonad Unit α} (h : ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ) : VK aag m := by
  intro σ hp hk x hx
  rw [h σ x hx]
  exact ⟨Integrity.refl _ _, hp, hk⟩

theorem VK.archGet {α : Type} (f : ArchTcb → α) (t : ObjRef) : VK aag (archThreadGet f t : SMonad Unit α) :=
  VK.ofSame fun σ x hx => by
    obtain ⟨tc, -, e⟩ := archThreadGet_memV hx
    rw [e]

/-- **`fl4VcpuSetTcbPre`**: the run of the VCPU ends, the target's VCPU's run ends, the target's own run ends. -/
theorem VK.setTcbPre {vc t : ObjRef} (hv : aag.objAbs vc = aag.subject) (ht : aag.objAbs t = aag.subject) :
    VK aag (fl4VcpuSetTcbPre vc t : SMonad Unit Unit) := by
  intro σ
  unfold fl4VcpuSetTcbPre
  refine VKs.bind (VKs.of (VK.endRun hv) σ) fun y1 hy1 P1 K1 => ?_
  refine VKs.bind (VKs.of (VK.archGet _ _) y1.2) fun y2 hy2 P2 K2 => ?_
  obtain ⟨tc, hk, e2⟩ := archThreadGet_memV hy2
  subst e2
  dsimp only
  cases hv' : tc.tcbArch.tcbVcpu with
  | none => exact VKs.runTail ht _
  | some old =>
    have hold : aag.objAbs old = aag.subject := P1.tcb_vcpu_owned ht hk hv'
    refine VKs.bind (VKs.of (VK.endRun hold) _) fun y3 hy3 P3 K3 => ?_
    exact VKs.runTail ht _

theorem VKs.setLinks {vc t : ObjRef} (hv : aag.objAbs vc = aag.subject) (ht : aag.objAbs t = aag.subject)
    (σ : State Unit) :
    VKs aag (do
      archThreadSet (fun atcb => { atcb with tcbVcpu := some vc }) t
      Fl4SpecA64.vcpuUpdate vc (fun v => { v with vcpuTcb := some t }) : SMonad Unit Unit) σ :=
  (VK.bind (VK.of (OK.setArchVcpu ht hv) (KP.ofFKV (FKV.archThreadSet _ _))) fun _ =>
    VK.of (OK.setVcpuTcb hv ht) (KP.ofFKV (FKV.vcpuUpdate _ _))) σ

/-- **`fl4AssociateVcpuTcb`**. -/
theorem VK.associate {vc t : ObjRef} (hv : aag.objAbs vc = aag.subject) (ht : aag.objAbs t = aag.subject) :
    VK aag (fl4AssociateVcpuTcb vc t : SMonad Unit Unit) := by
  intro σ
  unfold fl4AssociateVcpuTcb
  have tail : ∀ s : State Unit, VKs aag (do
      let v ← getVcpu vc
      match v.vcpuTcb with
      | some p => fl4DissociateVcpuTcb vc p
      | none => Pure.pure ()
      archThreadSet (fun atcb => { atcb with tcbVcpu := some vc }) t
      Fl4SpecA64.vcpuUpdate vc (fun v => { v with vcpuTcb := some t }) : SMonad Unit Unit) s := by
    intro s hp hk x hx
    obtain ⟨⟨v, s1⟩, hy, g⟩ := bind_mem hx
    obtain ⟨hkv, es⟩ := getVcpu_mem hy
    dsimp only at hkv es g
    subst es
    cases hr : v.vcpuTcb with
    | none =>
      rw [hr] at g
      dsimp only at g
      exact VKs.setLinks hv ht _ hp hk x g
    | some p =>
      rw [hr] at g
      dsimp only at g
      have hpo : aag.objAbs p = aag.subject := hp.vcpu_tcb_owned hv hkv hr
      obtain ⟨y2, hy2, g2⟩ := bind_mem g
      obtain ⟨I1, P1, K1⟩ := VK.dissociate hv hpo _ hp hk y2 hy2
      obtain ⟨I2, P2, K2⟩ := VKs.setLinks hv ht _ P1 K1 x g2
      exact ⟨Integrity.trans I1 I2, P2, K2⟩
  refine VKs.bind (VKs.of (VK.archGet _ _) σ) fun y1 hy1 P1 K1 => ?_
  obtain ⟨tc, hk, e1⟩ := archThreadGet_memV hy1
  subst e1
  dsimp only
  cases hv' : tc.tcbArch.tcbVcpu with
  | none => exact tail _
  | some p =>
    have hpo : aag.objAbs p = aag.subject := P1.tcb_vcpu_owned ht hk hv'
    refine VKs.bind (VKs.of (VK.dissociate hpo ht) _) fun y2 hy2 P2 K2 => ?_
    exact tail _

/-- **`ARMVCPUSetTCB`**. -/
theorem perform_vcpu_setTcb {vc t : ObjRef} (hv : aag.objAbs vc = aag.subject) (ht : aag.objAbs t = aag.subject) :
    VK aag (fl4PerformVcpuInv (.setTcb vc t) : SMonad Unit (List Data)) := by
  unfold fl4PerformVcpuInv
  exact VK.bind (VK.setTcbPre hv ht) fun _ => VK.bind (VK.associate hv ht) fun _ => VK.pure _

end

end Fl4ProofsA64.P4
