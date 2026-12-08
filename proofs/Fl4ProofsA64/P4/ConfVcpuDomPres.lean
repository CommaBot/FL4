/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V3b: `VcpuDom` across the scheduler's switch and the VCPU association operations**.
`VKeep`: a step that keeps the current domain and VCPU and only rewrites TCBs in place (same domain, same VCPU word). It keeps `VcpuDom`.
`archSwitchToThread` keeps `VcpuDom` when the TCB's VCPU is linked into the current domain. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuDom
import Fl4ProofsA64.P4.ConfSchedArchFull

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

end

end Fl4ProofsA64.P4
