/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V3b: `VcpuDom` across the scheduler's switch and the VCPU association operations**.
`VKeep`: a step that keeps the current domain and VCPU and only rewrites TCBs in place (same domain, same VCPU word). It keeps `VcpuDom`.
`archSwitchToThread` keeps `VcpuDom` when the TCB's VCPU is linked into the current domain. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuDom
import Fl4ProofsA64.P4.ConfSchedArchFull
import Fl4ProofsA64.P4.ConfSchedArchSw
import Fl4ProofsA64.P4.ConfSchedArchFpu
import Fl4ProofsA64.P4.AcVcpuFlush

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

def VKeep (σ σ' : State DetExt) : Prop :=
  σ'.curDomain = σ.curDomain ∧ σ'.archState.armCurrentVcpu = σ.archState.armCurrentVcpu ∧
  ∀ p, σ'.kheap p = σ.kheap p ∨ ∃ t t', σ.kheap p = some (.tcb t) ∧ σ'.kheap p = some (.tcb t') ∧
    t'.tcbDomain = t.tcbDomain ∧ t'.tcbArch.tcbVcpu = t.tcbArch.tcbVcpu

theorem VKeep.mach (σ : State DetExt) (ms : MachineState) : VKeep σ { σ with machineState := ms } := ⟨rfl, rfl, fun _ => Or.inl rfl⟩

theorem VKeep.vat {σ σ' : State DetExt} (h : VKeep σ σ') (x : ObjRef) : vcpuAt σ' x = vcpuAt σ x := by
  rcases h.2.2 x with e | ⟨t, t', h1, h2, _⟩
  · simp [vcpuAt, e]
  · simp [vcpuAt, h1, h2]

theorem VKeep.dom {σ σ' : State DetExt} (h : VKeep σ σ') (hD : VcpuDom σ) : VcpuDom σ' := fun vr a e => by
  rw [h.2.1] at e
  obtain ⟨g, t, tcb, h1, h2, h3, h4⟩ := hD vr a e
  rcases h.2.2 t with e1 | ⟨t0, t1, a1, a2, a3, _⟩
  · exact ⟨g, t, tcb, by rw [h.vat]; exact h1, h2, by rw [e1]; exact h3, by rw [h.1]; exact h4⟩
  · obtain rfl : tcb = t0 := KernelObject.tcb.inj (Option.some.inj (h3.symm.trans a1))
    exact ⟨g, t, t1, by rw [h.vat]; exact h1, h2, a2, by rw [h.1, a3]; exact h4⟩

theorem fpuKh_keep (σ : State DetExt) (p : ObjRef) :
    fpuKh σ p = σ.kheap p ∨ ∃ t t', σ.kheap p = some (.tcb t) ∧ fpuKh σ p = some (.tcb t') ∧
      t'.tcbDomain = t.tcbDomain ∧ t'.tcbArch.tcbVcpu = t.tcbArch.tcbVcpu := by
  unfold fpuKh
  generalize σ.archState.armCurrentFpuOwner = o
  rcases o with _ | a
  · exact Or.inl rfl
  · dsimp only
    by_cases ht : ∃ tcb, σ.kheap a = some (.tcb tcb)
    · obtain ⟨tcb, hk⟩ := ht
      by_cases e : p = a
      · subst e
        exact Or.inr ⟨tcb, fpuTcb σ.machineState.fpuState tcb, hk, by simp [hk], rfl, rfl⟩
      · exact Or.inl (by simp [hk, Function.update_of_ne e])
    · refine Or.inl ?_
      rcases hk : σ.kheap a with _ | ko
      · simp [hk]
      · cases ko <;> first | (simp [hk]; done) | exact absurd ⟨_, hk⟩ ht

theorem fpuPost_keep {σ : State DetExt} {a : ObjRef} {tcb : Tcb} {mr : MachineStateRest} (hk : σ.kheap a = some (.tcb tcb)) :
    VKeep σ (fpuPost σ a tcb mr) := by
  refine ⟨rfl, rfl, fun p => ?_⟩
  by_cases c : σ.archState.armCurrentFpuOwner ≠ some a
  · by_cases e : p = a
    · subst e
      exact Or.inr ⟨tcb, curFpuT true tcb, hk, by simp [fpuPost, c], rfl, rfl⟩
    · rcases fpuKh_keep σ p with h | ⟨t, t', h1, h2, h3, h4⟩
      · exact Or.inl (by simp [fpuPost, c, Function.update_of_ne e, h])
      · exact Or.inr ⟨t, t', h1, by simp [fpuPost, c, Function.update_of_ne e, h2], h3, h4⟩
  · exact Or.inl (by simp [fpuPost, c])

theorem VKeep.swR {σ σ' : State DetExt} (h : SwR σ σ') : VKeep σ σ' := by
  obtain ⟨a, mr, _, hv, _, _, rfl⟩ := h
  exact ⟨rfl, hv, fun _ => Or.inl rfl⟩

theorem lazy_keep {σ : State DetExt} {a : ObjRef} {x : Unit × State DetExt} (h : x ∈ ((lazyFpuRestore a : SMonad DetExt Unit) σ).1) : VKeep σ x.2 := by
  have h0 := h
  unfold lazyFpuRestore at h0
  obtain ⟨y1, hy1, h1⟩ := bind_mem h0
  obtain ⟨tcb, hk, e1⟩ := threadGet_memZ hy1
  by_cases hf : TcbFlag.fpuDisabled ∈ tcb.tcbFlags
  · rw [e1, if_pos hf] at h1
    obtain ⟨ms, es, _⟩ := doMachineOp_mem h1
    rw [es]; exact VKeep.mach σ ms
  · obtain ⟨mr, e⟩ := lazyFpuOn_eval hk hf h
    rw [e]; exact fpuPost_keep hk

/-- `archSwitchToThread t` keeps `VcpuDom` when `t` is a TCB of the current domain and `VcpuLink` holds. -/
theorem VcpuDom.archSwitch {σ : State DetExt} {t : ObjRef} {tcb : Tcb} (hk : σ.kheap t = some (.tcb tcb)) (hd : tcb.tcbDomain = σ.curDomain)
    (hL : VcpuLink σ) (hD : VcpuDom σ) {x : Unit × State DetExt} (h : x ∈ ((archSwitchToThread t : SMonad DetExt Unit) σ).1) : VcpuDom x.2 := by
  unfold archSwitchToThread at h
  obtain ⟨⟨t1, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hg, hs⟩ := getsThe_mem' hy1
  simp only at hg hs
  have ht1 : t1 = tcb := by
    have : getTcb t σ = some tcb := by simp [getTcb, readObject, hk]
    rw [this] at hg
    exact (Option.some.inj hg).symm
  rw [hs, ht1] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have d2 : VcpuDom y2.2 := VcpuDom.switch hD (fun new e => by
    obtain ⟨g, a1, a2⟩ := hL.1 t tcb new hk e
    exact ⟨g, t, tcb, a1, a2, hk, hd⟩) hy2
  exact (lazy_keep h3).dom ((VKeep.swR (setVmRoot_sw t y2.2 y3 hy3)).dom d2)

theorem VKeep.off (σ : State DetExt) (mr : MachineStateRest) : VKeep σ (fpuOff σ mr) :=
  ⟨rfl, rfl, fun p => fpuKh_keep σ p⟩

theorem VcpuDom.flushIfCur {σ : State DetExt} (t : ObjRef) {x : Unit × State DetExt} (hD : VcpuDom σ)
    (h : x ∈ ((vcpuFlushIfCurrent t : SMonad DetExt Unit) σ).1) : VcpuDom x.2 := by
  unfold vcpuFlushIfCurrent at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain rfl : y1 = (σ.archState.armCurrentVcpu, σ) := hy1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨_, _, rfl⟩ := archThreadGet_mem hy2
  unfold NonDet.when at h2
  split at h2
  · exact VcpuDom.flush h2
  · obtain rfl : x = ((), σ) := h2; exact hD

theorem VcpuDom.setDomain {σ : State DetExt} (t : ObjRef) (d : Domain) {x : Unit × State DetExt} (hD : VcpuDom σ)
    (h : x ∈ ((archPrepareSetDomain t d : SMonad DetExt Unit) σ).1) : VcpuDom x.2 := by
  unfold archPrepareSetDomain at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain rfl : y1 = (σ.curDomain, σ) := hy1
  unfold NonDet.when at h1
  by_cases e : σ.curDomain ≠ d
  · rw [if_pos e] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have d2 := VcpuDom.flushIfCur t hD hy2
    unfold fpuRelease at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    obtain rfl : y3 = (y2.2.archState.armCurrentFpuOwner, y2.2) := hy3
    unfold NonDet.when at h3
    split at h3
    · obtain ⟨mr, rfl⟩ := switchLocalFpuOwner_none_eval h3
      exact (VKeep.off _ mr).dom d2
    · obtain rfl : x = ((), y2.2) := h3; exact d2
  · rw [if_neg e] at h1; obtain rfl : x = ((), σ) := h1; exact hD

end

end Fl4ProofsA64.P4
