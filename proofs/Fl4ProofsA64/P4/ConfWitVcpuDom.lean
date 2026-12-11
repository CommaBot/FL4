/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, `ConfWitVcpuDom`**: anti-vacuity witnesses of the V3a invariants `VcpuDom`, `VcpuLink`, `VTimerIdle` (`ConfVcpuDom`).
The runs `lA o`: TCB `1` and VCPU `6` linked to each other, VCPU `6` current and active (the `VcpuIn` hypothesis of `VcpuDom` is non-empty), refined by two `PasRefined.of_grow`;
`lN o`: the same heap with no current VCPU and the virtual timer masked. The runs differ only in the hidden notification `3`. `vcpuFlush` runs from `lA` to a state without current VCPU. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitVcpuSwitchTop
import Fl4ProofsA64.P4.ConfVcpuDom
import Fl4ProofsA64.P4.AcVcpuGrow

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

def tLk : Tcb := { tLo with tcbArch := { tLo.tcbArch with tcbVcpu := some 6 } }
def vLk : Vcpu := { wvcV with vcpuTcb := some 1 }
def lB (o : Notification) : State DetExt := updK (updK (wvcS o) 1 (.tcb tLk)) 6 (.archObj (.vcpu vLk))
def lA (o : Notification) : State DetExt := hA (lB o)
def lN (o : Notification) : State DetExt := { lA o with archState := { (lA o).archState with armCurrentVcpu := none } }

def B0 : State DetExt := updK (updK (u0 maxTime) 1 (.tcb tLk)) 6 (.archObj (.vcpu vLk))

theorem lB_swap (o : Notification) : lB o = tmF (updK B0 3 (.notification o)) := by
  have hk : (lB o).kheap = (tmF (updK B0 3 (.notification o))).kheap := by
    funext p
    simp only [lB, wvcS, sT, tmF, u0, B0, updK_kheap, Function.update_apply]
    split_ifs <;> simp_all
  exact congrArg (fun k => ({ tmF (u0 maxTime) with kheap := k } : State DetExt)) hk

theorem lB_k (o : Notification) : (lB o).kheap 1 = some (.tcb tLk) ∧ (lB o).kheap 3 = some (.notification o) ∧ (lB o).kheap 6 = some (.archObj (.vcpu vLk)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [lB, updK_kheap]
    rw [Function.update_of_ne (by decide : (1 : ObjRef) ≠ 6), Function.update_self]
  · simp only [lB, updK_kheap]
    rw [Function.update_of_ne (by decide : (3 : ObjRef) ≠ 6), Function.update_of_ne (by decide : (3 : ObjRef) ≠ 1)]
    exact wvc_k3 o
  · simp only [lB, updK_kheap]
    rw [Function.update_self]

theorem lB_other (o : Notification) (t : ObjRef) (h1 : t ≠ 1) (h6 : t ≠ 6) : (lB o).kheap t = (wvcS o).kheap t := by
  simp only [lB, updK_kheap]
  rw [Function.update_of_ne h6, Function.update_of_ne h1]

theorem lB_tcb {o : Notification} {t : ObjRef} {tc : Tcb} (h : (lB o).kheap t = some (.tcb tc)) : t = 1 ∧ tc = tLk := by
  by_cases h1 : t = 1
  · subst h1; rw [(lB_k o).1] at h; exact ⟨rfl, (KernelObject.tcb.inj (Option.some.inj h)).symm⟩
  · exfalso
    by_cases h6 : t = 6
    · subst h6; rw [(lB_k o).2.2] at h; cases h
    rw [lB_other o t h1 h6] at h
    by_cases h3 : t = 3
    · subst h3; rw [wvc_k3] at h; cases h
    have a1 : ¬ t = 1#64 := h1
    have a3 : ¬ t = 3#64 := h3
    have a6 : ¬ t = 6#64 := h6
    by_cases h7 : t = 7
    · have a7 : t = 7#64 := h7
      simp [wvcS, sT, tmF, u0, Function.update_apply, a1, a3, a6, a7] at h
    · have a7 : ¬ t = 7#64 := h7
      simp [wvcS, sT, tmF, u0, Function.update_apply, a1, a3, a6, a7] at h

theorem lB_vcpu {o : Notification} {t : ObjRef} {g : Vcpu} (h : (lB o).kheap t = some (.archObj (.vcpu g))) : t = 6 ∧ g = vLk := by
  by_cases h6 : t = 6
  · subst h6; rw [(lB_k o).2.2] at h; exact ⟨rfl, (ArchKernelObj.vcpu.inj (KernelObject.archObj.inj (Option.some.inj h))).symm⟩
  · exfalso
    by_cases h1 : t = 1
    · subst h1; rw [(lB_k o).1] at h; cases h
    rw [lB_other o t h1 h6] at h
    by_cases h3 : t = 3
    · subst h3; rw [wvc_k3] at h; cases h
    have a1 : ¬ t = 1#64 := h1
    have a3 : ¬ t = 3#64 := h3
    have a6 : ¬ t = 6#64 := h6
    by_cases h7 : t = 7
    · have a7 : t = 7#64 := h7
      simp [wvcS, sT, tmF, u0, Function.update_apply, a1, a3, a6, a7] at h
    · have a7 : ¬ t = 7#64 := h7
      simp [wvcS, sT, tmF, u0, Function.update_apply, a1, a3, a6, a7] at h

theorem lB_link (o : Notification) {σ : State DetExt} (hk : σ.kheap = (lB o).kheap) : VcpuLink σ := by
  refine ⟨fun t tcb v e1 e2 => ?_, fun v g t e1 e2 => ?_⟩
  · rw [hk] at e1; obtain ⟨rfl, rfl⟩ := lB_tcb e1
    obtain rfl : 6 = v := Option.some.inj e2
    exact ⟨vLk, by unfold vcpuAt; rw [hk, (lB_k o).2.2], rfl⟩
  · have e : (lB o).kheap v = some (.archObj (.vcpu g)) := by
      unfold vcpuAt at e1; rw [hk] at e1
      split at e1
      · rename_i x h; obtain rfl := Option.some.inj e1; exact h
      · cases e1
    obtain ⟨rfl, rfl⟩ := lB_vcpu e
    obtain rfl : (1 : ObjRef) = t := Option.some.inj e2
    exact ⟨tLk, by rw [hk]; exact (lB_k o).1, rfl⟩

theorem lo1 : wAagS.objAbs 1 = ExL.lo := by
  show (if (1 : ObjRef) = 3 ∨ (1 : ObjRef) = 8 ∨ (1 : ObjRef) = idleThreadPtr ∨ (1 : ObjRef) = idleScPtr then ExL.hi else ExL.lo) = ExL.lo
  exact if_neg (by decide)

theorem lB_ref (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (lB o) := by
  have m : ∀ a b : ObjRef, wAagS.objAbs a = wAagS.objAbs b → (wAagS.objAbs a, Auth.control, wAagS.objAbs b) ∈ wAagS.policy := fun a b h => h
  have r1 := PasRefined.of_grow (p := 1) (old := .tcb tLo) (new := .tcb tLk) (wvc_refined o ho) (by simp [wvcS, sT, tmF, u0, updK_kheap, Function.update_apply])
    ⟨rfl, Or.inl rfl, Or.inr (Or.inr ⟨6, rfl, m _ _ (by rw [lo1, wvc_lo])⟩), Or.inl rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  exact PasRefined.of_grow (p := 6) (old := .archObj (.vcpu wvcV)) (new := .archObj (.vcpu vLk)) r1 (by simp [Function.update_apply]; exact wvc_k6 o)
    ⟨Or.inr (Or.inr ⟨1, rfl, m _ _ (by rw [wvc_lo, lo1])⟩), Or.inl rfl⟩

theorem lA_ref (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (lA o) :=
  PasRefined.of_noEdgeHeap (lB_ref o ho) (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl

theorem lA_pn (o : Notification) (ho : o.ntfnSc = none) : Pn o (lA o) := ⟨lA_ref o ho, (lB_k o).2.1, vLk, (lB_k o).2.2, rfl⟩

theorem lA_at (o : Notification) : vcpuAt (lA o) 6 = some vLk := by
  unfold vcpuAt; rw [show (lA o).kheap 6 = _ from (lB_k o).2.2]

theorem lA_dom (o : Notification) : VcpuDom (lA o) := fun vr a e => by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨vLk, 1, tLk, lA_at o, rfl, (lB_k o).1, rfl⟩

theorem lN_idle (o : Notification) : VcpuDom (lN o) ∧ VcpuLink (lN o) ∧ VTimerIdle (lN o) :=
  ⟨VcpuDom.ofNone rfl, lB_link o rfl, fun _ => rfl⟩

/-- The linked runs: both satisfy the three invariants, and they are related and different. -/
def DW (B : Notification → State DetExt) (o o' : Notification) : Prop :=
  PolicyWfNI wAagS ∧ PasRefined wAagS (B o) ∧ PasRefined wAagS (B o') ∧ B o ≠ B o' ∧ ReadsEquiv wAagS (B o) (B o') ∧ AffectsEquiv wAagS ExL.lo (B o) (B o') ∧
    (∀ s, s = B o ∨ s = B o' → VcpuDom s ∧ VcpuLink s ∧ VTimerIdle s)

theorem lA_pair (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (lA o) (lA o') ∧ AffectsEquiv wAagS ExL.lo (lA o) (lA o') ∧ lA o ≠ lA o' := by
  have R := ((ReadsEquiv.refl wAagS B0).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3).tmF
  have A := ((AffectsEquiv.refl wAagS ExL.lo B0).write_unobs (NonArch.notification o) (NonArch.notification o')
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this))).tmF
  refine ⟨?_, ?_, fun h => hne ?_⟩
  · unfold lA; rw [lB_swap, lB_swap]; exact { R with states := fun d hd => StatesEquivFor.hA (R.states d hd) rfl }
  · unfold lA; rw [lB_swap, lB_swap]; exact fun hc => StatesEquivFor.hA (A hc) rfl
  · have e := (lB_k o).2.1.symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (lB_k o').2.1)
    cases e; rfl

theorem lA_witness {o o' : Notification} (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') : DW lA o o' := by
  have P := lA_pair o o' hne
  refine ⟨wAagS_wfNI, lA_ref o ho, lA_ref o' ho', P.2.2, P.1, P.2.1, fun s hs => ?_⟩
  rcases hs with rfl | rfl <;> exact ⟨lA_dom _, lB_link _ rfl, fun h => absurd rfl (h 6)⟩

/-- `vcpuFlush` from the active linked run reaches a state without current VCPU, where `VcpuDom` holds. -/
theorem lA_flush (o : Notification) (ho : o.ntfnSc = none) :
    ∃ x ∈ ((vcpuFlush : SMonad DetExt Unit) (lA o)).1, VcpuDom x.2 ∧ Pn o x.2 :=
  let ⟨x, hx, hp⟩ := ex_flush (lA_pn o ho) ⟨rfl, rfl, _, lA_at o⟩
  ⟨x, hx, VcpuDom.flush hx, hp⟩

end

end Fl4ProofsA64.P4
