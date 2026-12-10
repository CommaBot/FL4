/-
P4 (DESIGN.md §9), S2b, AArch64: **FL4's `vcpu::init` after a VCPU retype** keeps `Integrity` and `PasRefined`
(`fl4InvokeUntypedA64`'s second half; no l4v counterpart).

`vcpu::init` rewrites registers of an owned VCPU: its TCB link is kept and its run-caller cleared, so it asks for no
edge the old VCPU did not (`VcSub`). Premise: each initialised VCPU has the subject's label.
-/
import Fl4ProofsA64.P4.AcUtBase
import Fl4ProofsA64.P4.AcUtRetype

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem fl4VcpuRegSet_tcb (i : Nat) (w : Word) (v : Vcpu) : (fl4VcpuRegSet i w v).vcpuTcb = v.vcpuTcb := by
  unfold fl4VcpuRegSet; split_ifs <;> rfl

theorem fl4VcpuRegSet_rc (i : Nat) (w : Word) (v : Vcpu) :
    (fl4VcpuRegSet i w v).vcpuExt.runCaller = v.vcpuExt.runCaller := by
  unfold fl4VcpuRegSet; split_ifs <;> rfl

theorem syncVgicStatus_keep (v : Vcpu) (lrs : Nat) (g : Bool) :
    (syncVgicStatus v lrs g).vcpuTcb = v.vcpuTcb ∧ (syncVgicStatus v lrs g).vcpuExt.runCaller = v.vcpuExt.runCaller := by
  unfold syncVgicStatus
  simp only [fl4VcpuRegSet_tcb, fl4VcpuRegSet_rc, and_self]

theorem fl4VcpuInit_keep (v : Vcpu) :
    (fl4VcpuInit v).vcpuTcb = v.vcpuTcb ∧ (fl4VcpuInit v).vcpuExt.runCaller = none := by
  unfold fl4VcpuInit
  simp only [(syncVgicStatus_keep _ _ _).1, (syncVgicStatus_keep _ _ _).2, fl4VcpuRegSet_tcb, fl4VcpuRegSet_rc,
    and_self]

theorem getVcpu_mem {σ : State Z} {v : ObjRef} {y : Vcpu × State Z} (h : y ∈ ((getVcpu v : SMonad Z Vcpu) σ).1) :
    σ.kheap v = some (.archObj (.vcpu y.1)) ∧ y.2 = σ := by
  unfold getVcpu NonDet.getsMap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (vcpusOf σ, σ) := hy1
  subst e1
  have hv : vcpusOf σ v = some y.1 ∧ y.2 = σ := by
    cases hh : vcpusOf σ v with
    | none => simp [hh, NonDet.assertOpt, NonDet.fail] at h1
    | some vc => simp [hh, NonDet.assertOpt, NonDet.pure] at h1; rw [h1]; exact ⟨rfl, rfl⟩
  refine ⟨?_, hv.2⟩
  have hh := hv.1
  unfold vcpusOf optMap aobjsOf aobjOf vcpuOf at hh
  unfold optMap at hh
  cases hk : σ.kheap v with
  | none => rw [hk] at hh; simp at hh
  | some ko' =>
    rw [hk] at hh
    cases ko' with
    | archObj ao =>
      cases ao with
      | vcpu vv => simp at hh; subst hh; rfl
      | _ => simp at hh
    | _ => simp at hh

/-- One iteration of `fl4InvokeUntypedA64`'s `vcpu::init` loop. -/
def vcpuInit1 (v : ObjRef) : SMonad Z Unit := do
  let vcpu ← getVcpu v
  setVcpu v (fl4VcpuInit vcpu)

theorem vcpuInit1_step {σ : State Z} {v : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hv : aag.objAbs v = aag.subject) (h : x ∈ ((vcpuInit1 v : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold vcpuInit1 at h
  obtain ⟨⟨vc, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hk1, e1⟩ := getVcpu_mem hy1
  simp only at hk1 e1
  have e1' := e1.symm
  subst e1'
  unfold setVcpu at h1
  obtain ⟨old, hold, rfl⟩ := setObject_memC h1
  have hch : ∀ q, (updHeap σ v (.archObj (.vcpu (fl4VcpuInit vc)))).kheap q ≠ σ.kheap q → q = v := by
    intro q hq
    by_contra hqv
    exact hq (by simp [Function.update_of_ne hqv])
  refine ⟨Integrity.of_ownedChange (fun q hq => ?_) (fun _ h => absurd rfl h) rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ h => by rcases h with h | h <;> exact absurd rfl h), ?_⟩
  · rw [hch q hq]; exact hv
  · refine PasRefined.of_noEdgeHeap hp (fun q hq => Or.inr ?_) (fun q t hq ht => ?_) rfl rfl rfl
    · have := hch q hq
      subst this
      exact ⟨vc, fl4VcpuInit vc, hk1, by simp, (fl4VcpuInit_keep vc).1, (fl4VcpuInit_keep vc).2⟩
    · have := hch q hq
      subst this
      simp at ht

/-- The `vcpu::init` loop. -/
theorem vcpuInitLoop_step : ∀ (l : List ObjRef) {σ : State Z} {x : Unit × State Z}, PasRefined aag σ →
    (∀ v ∈ l, aag.objAbs v = aag.subject) →
    x ∈ ((NonDet.mapMx (fun v => (vcpuInit1 v : SMonad Z Unit)) l : SMonad Z Unit) σ).1 →
    Integrity aag σ x.2 ∧ PasRefined aag x.2
  | [], σ, x, hp, _, h => by
    have : x = ((), σ) := h
    subst this
    exact ⟨Integrity.refl _ _, hp⟩
  | v :: vs, σ, x, hp, hl, h => by
    obtain ⟨y, hy, h1⟩ := bind_mem (m := vcpuInit1 v) (f := fun _ => NonDet.mapMx (fun v => (vcpuInit1 v : SMonad Z Unit)) vs) h
    obtain ⟨I1, P1⟩ := vcpuInit1_step hp (hl v (List.mem_cons_self ..)) hy
    obtain ⟨I2, P2⟩ := vcpuInitLoop_step vs P1 (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h1
    exact ⟨Integrity.trans I1 I2, P2⟩

end

end Fl4ProofsA64.P4
