/-
PILOT (not for merge): a concrete state for `vmCheckF_pending_not_integrity` — thread `1` runs a guest on VCPU `2`
with a pending exit, both labelled `1` while the subject is `0` (`aag0`). `PasRefined` of this state is not checked.
-/
import Fl4Proofs.P4.PilotVmCheck
import Fl4Proofs.P4.AcNeg

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec

noncomputable section

def pilotTcb : Tcb := { (default : Tcb) with tcbState := .runningVM, tcbIpcframe := .nullCap }

def pilotVcpu : VcpuState :=
  { VcpuState.blank with tcb := some 1, exit := { VcpuState.blank.exit with pending := true } }

def pilotSt : State Unit :=
  { σ1 with kheap := fun p => if p = 1 then some (.tcb pilotTcb) else
      if p = 2 then some (.archObj (.vcpu pilotVcpu)) else none }

theorem pilot_violation : (∃ y, y ∈ (vmCheckF (Z := Unit) 1 pilotSt).1) ∧
    ∀ y ∈ (vmCheckF (Z := Unit) 1 pilotSt).1, ¬ Integrity aag0 pilotSt y.2 := by
  have h12 : (2 : ObjRef) ≠ 1 := by decide
  have ht : pilotSt.kheap 1 = some (.tcb pilotTcb) := by simp [pilotSt]
  have hv : vcpuAt pilotSt 2 = some pilotVcpu := by simp [vcpuAt, pilotSt, h12]
  have hb : tcbVcpuOf pilotSt 1 = some 2 := by
    have ex : ∃ v st, Fl4Spec.vcpuAt pilotSt v = some st ∧ st.tcb = some 1 :=
      ⟨2, pilotVcpu, by simp [Fl4Spec.vcpuAt, pilotSt, h12], rfl⟩
    unfold tcbVcpuOf
    rw [dif_pos ex]
    congr 1
    obtain ⟨st, h, -⟩ := Classical.choose_spec ex
    generalize Classical.choose ex = q at h ⊢
    by_cases h2 : q = 2
    · exact h2
    by_cases h1 : q = 1
    · have k : pilotSt.kheap q = some (.tcb pilotTcb) := by rw [h1]; exact ht
      unfold Fl4Spec.vcpuAt at h
      rw [k] at h
      cases h
    have k : pilotSt.kheap q = none := by
      show (if q = 1 then _ else if q = 2 then _ else none) = none
      rw [if_neg h1, if_neg h2]
    unfold Fl4Spec.vcpuAt at h
    rw [k] at h
    cases h
  have live : Live 1 2 pilotSt := ⟨⟨pilotTcb, ht, rfl⟩, pilotVcpu, by simp [pilotSt, h12]⟩
  refine ⟨vmCheckF_runs live ht rfl hb hv rfl, vmCheckF_pending_not_integrity aag0 1 pilotTcb pilotSt ht rfl hb hv rfl ?_⟩
  show aag0.objAbs 2 ≠ aag0.subject
  simp [aag0]

end

end Fl4Proofs.P4
