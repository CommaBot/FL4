/-
P3x (aarch64, W10-S5 V2, stage S4 facts): **the read-prefix facts of the entry theorem**: the register reads and the
fault-IP write of the entry keep the retype gate (`epk_Gate`) and the current thread.

* `epf_gate_asUser`: `asUser t f` keeps `epk_Gate` and `curThread` when `f` leaves the first message register alone.
* `epf_getMessageInfo`, `epf_getCapReg`, `epf_faultIP`: the instances of it the entry uses.

Named premises: none (the gate is S5's `epw_witSA_mr0` form). New module.
-/
import Fl4ProofsA64.P3.ExtPresKrnA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

theorem epf_getTcb_mem {t : ObjRef} {σ : State Unit} {z : Tcb × State Unit}
    (h : z ∈ (NonDet.getsThe (getTcb (Z := Unit) t) σ).1) : getTcb (Z := Unit) t σ = some z.1 ∧ z.2 = σ := by
  change z ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 at h
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at h; exact absurd h (Set.notMem_empty _)
  | some a =>
    rw [hg] at h
    have e : z = (a, σ) := h
    rw [e]; exact ⟨rfl, rfl⟩

theorem epf_gate_asUser {t : ObjRef} {α : Type} (f : UserMonad α)
    (hf : ∀ uc a uc', (a, uc') ∈ (f uc).1 →
      uc'.userRegs (msgRegisters.getD 0 .x0) = uc.userRegs (msgRegisters.getD 0 .x0))
    {σ : State Unit} (hG : epk_Gate σ) {y : α × State Unit} (hy : y ∈ (asUser (Z := Unit) t f σ).1) :
    epk_Gate y.2 ∧ y.2.curThread = σ.curThread := by
  unfold asUser at hy
  obtain ⟨⟨tcb0, s1⟩, hy1, hy⟩ := hy
  obtain ⟨hg, e1⟩ := epf_getTcb_mem hy1
  simp only [] at hg e1
  obtain ⟨⟨uc, s2⟩, hy2, hy⟩ := hy
  have e2 : (uc, s2) = (archTcbContextGet tcb0.tcbArch, s1) := hy2
  injection e2 with e21 e22
  obtain ⟨⟨⟨a, uc'⟩, s3⟩, hy3, hy⟩ := hy
  obtain ⟨hx, e3⟩ : (a, uc') ∈ (f uc).1 ∧ s3 = s2 := hy3
  obtain ⟨⟨tcb1, s4⟩, hy4, hy⟩ := hy
  have e4 : (tcb1, s4) = ({ tcb0 with tcbArch := archTcbContextSet uc' tcb0.tcbArch }, s3) := hy4
  injection e4 with e41 e42
  obtain ⟨⟨u, s5⟩, hy5, hy⟩ := hy
  obtain ⟨ko, hko, e5⟩ := setObject_memA hy5
  have e6 : y = (a, s5) := hy
  have hs : s4 = σ := by rw [e42, e3, e22, e1]
  subst e6 e21 e41
  simp only [] at e5
  rw [e5, hs]
  refine ⟨?_, rfl⟩
  intro tcb' h'
  have hk := getTcb_kheapA hg
  by_cases ht : σ.curThread = t
  · have h2 : (Function.update σ.kheap t (some (.tcb { tcb0 with tcbArch := archTcbContextSet uc' tcb0.tcbArch })))
        σ.curThread = some (.tcb tcb') := h'
    rw [ht, Function.update_self] at h2
    have h3 := KernelObject.tcb.inj (Option.some.inj h2)
    subst h3
    have h0 := hG tcb0 (by rw [ht]; exact hk)
    have := hf _ _ _ hx
    simp only [archTcbContextGet] at this
    show dataToNat (uc'.userRegs (msgRegisters.getD 0 .x0)) ∉ _
    rw [this]
    exact h0
  · have h2 : (Function.update σ.kheap t (some (.tcb { tcb0 with tcbArch := archTcbContextSet uc' tcb0.tcbArch })))
        σ.curThread = some (.tcb tcb') := h'
    rw [Function.update_of_ne ht] at h2
    exact hG tcb' h2

theorem epf_getMessageInfo (t : ObjRef) {σ : State Unit} (hG : epk_Gate σ) {y : MessageInfo × State Unit}
    (hy : y ∈ (getMessageInfo (Z := Unit) t σ).1) : epk_Gate y.2 ∧ y.2.curThread = σ.curThread := by
  unfold getMessageInfo at hy
  obtain ⟨z, hz, hy⟩ := hy
  have e : y = (dataToMessageInfo z.1, z.2) := hy
  rw [e]
  exact epf_gate_asUser (getRegister msg_info_register)
    (fun uc a uc' h => by
      have : (a, uc') = (uc.userRegs msg_info_register, uc) := h
      injection this with _ h2; rw [h2]) hG hz

theorem epf_getCapReg (r : Register) {σ : State Unit} (hG : epk_Gate σ) {y : CapRef × State Unit}
    (hy : y ∈ (getCapReg (Z := Unit) r σ).1) : epk_Gate y.2 := by
  unfold getCapReg at hy
  obtain ⟨z, hz, hy⟩ := hy
  have e1 : z = (σ.curThread, σ) := hz
  subst e1
  obtain ⟨w, hw, hy⟩ := hy
  have e : y = (dataToCptr w.1, w.2) := hy
  rw [e]
  exact (epf_gate_asUser (getRegister r)
    (fun uc a uc' h => by
      have : (a, uc') = (uc.userRegs r, uc) := h
      injection this with _ h2; rw [h2]) hG hw).1

theorem epf_faultIP (t : ObjRef) {σ : State Unit} (hG : epk_Gate σ) {y : Unit × State Unit}
    (hy : y ∈ (fl4SyscallFaultIP (Z := Unit) t σ).1) : epk_Gate y.2 := by
  unfold fl4SyscallFaultIP at hy
  refine (epf_gate_asUser _ ?_ hG hy).1
  intro uc a uc' h
  obtain ⟨⟨n, uc1⟩, h1, h2⟩ := h
  have e1 : (n, uc1) = (uc.userRegs nextInstructionRegister, uc) := h1
  injection e1 with _ e12
  have e2 : (a, uc') = ((), ⟨uc1.userFpuState, Function.update uc1.userRegs faultRegister (n - 4)⟩) := h2
  injection e2 with _ e22
  rw [e22, e12]
  simp only [Function.update_of_ne (show msgRegisters.getD 0 .x0 ≠ faultRegister by decide)]

end

end Fl4ProofsA64.P3.Sched
