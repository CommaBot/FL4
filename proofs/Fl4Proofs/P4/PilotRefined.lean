/-
x86_64 P4 S0 prep, item (c) (on the pilot branch, not for merge): **the `vmCheckF` violation holds at a `PasRefined`
state.** `aag1` is `aag0` with every label in every domain (`aag0.domainAbs = ∅` refines no state with a thread) and
`mayActivate`. `pilotStR` is `pilotSt` with the CDT, the IRQ nodes and the ASID table fixed (`σ1` leaves them arbitrary).
-/
import Fl4Proofs.P4.PilotWit

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec

noncomputable section

def aag1 : PASX Nat := { aag0 with domainAbs := fun _ => Set.univ, mayActivate := True }

theorem aag1_policyWf : aag1.PolicyWf := by
  obtain ⟨c1, c2, c3, _, c5, c6, c7, c8, c9, c10, _, _, c13, c14, c15, c16⟩ := aag0_policyWf
  exact ⟨c1, c2, c3, fun h => absurd h id, c5, c6, c7, c8, c9, c10, fun h => absurd h id, fun h => absurd h id,
    c13, c14, c15, c16⟩

def pilotStR : State Unit :=
  { pilotSt with
    cdt := fun _ => none
    interruptIrqNode := fun _ => 0
    archState := { pilotSt.archState with x64AsidTable := fun _ => none } }

theorem pilotStR_heap {p : ObjRef} {ko : KernelObject} (h : pilotStR.kheap p = some ko) :
    (p = 1 ∧ ko = .tcb pilotTcb) ∨ (p = 2 ∧ ko = .archObj (.vcpu pilotVcpu)) := by
  change (if p = 1 then some (.tcb pilotTcb) else if p = 2 then some (.archObj (.vcpu pilotVcpu)) else none) = some ko at h
  by_cases h1 : p = 1
  · rw [if_pos h1] at h; exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  rw [if_neg h1] at h
  by_cases h2 : p = 2
  · rw [if_pos h2] at h; exact Or.inr ⟨h2, (Option.some.inj h).symm⟩
  rw [if_neg h2] at h; cases h

theorem pilotStR_caps {p : CslotPtr} {c : Cap} (h : capsOfState pilotStR p = some c) : c = .nullCap := by
  unfold capsOfState at h
  split at h
  · rename_i ko hk
    rcases pilotStR_heap hk with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · change tcbCnodeMap pilotTcb p.2 = some c at h
      unfold tcbCnodeMap at h
      simp only [Function.update_apply] at h
      split_ifs at h <;> exact (Option.some.inj h).symm
    · simp [capOf] at h
  · cases h

theorem pilotStR_tcb {p : ObjRef} {t : Tcb} (h : tcbOf pilotStR p = some t) : p = 1 ∧ t = pilotTcb := by
  have := kheap_of_tcbOf h
  rcases pilotStR_heap this with ⟨a, b⟩ | ⟨-, b⟩
  · exact ⟨a, by injection b⟩
  · cases b

theorem pilotStR_vcpu {v : ObjRef} {st : VcpuState} (h : vcpuAt pilotStR v = some st) : v = 2 ∧ st = pilotVcpu := by
  unfold vcpuAt at h
  split at h
  · rename_i w hk
    rcases pilotStR_heap hk with ⟨-, b⟩ | ⟨a, b⟩
    · cases b
    · injection b with b; injection b with b
      exact ⟨a, by rw [← Option.some.inj h, b]⟩
  · cases h

theorem pilotStR_refined : PasRefined aag1 pilotStR where
  wf := aag1_policyWf
  irqMap _ := by show aag0.objAbs 0 = 0; simp [aag0]
  domMap _ _ _ := Set.mem_univ _
  objs x a y h := by
    show aag1.objAbs x = aag1.objAbs y
    cases h with
    | caps _ cap _ _ h1 h2 _ =>
      rw [pilotStR_caps h1] at h2; simp [objRefsAc, objRefs] at h2
    | untyped _ cap _ h1 h2 =>
      rw [pilotStR_caps h1] at h2; simp [untypedRange] at h2
    | threadSt _ _ st _ h1 h2 =>
      obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 h1
      obtain ⟨-, rfl⟩ := pilotStR_tcb ht
      subst e; simp [pilotTcb, tcbStToAuth] at h2
    | bound _ _ _ h1 _ =>
      obtain ⟨t, ht, e⟩ := h1
      obtain ⟨-, rfl⟩ := pilotStR_tcb ht
      cases e
    | cdt _ _ h1 => cases h1
    | cdtDel _ _ h1 => cases h1
    | hrefTcb _ _ h1 =>
      obtain ⟨st, hv, ht⟩ := h1
      obtain ⟨rfl, rfl⟩ := pilotStR_vcpu hv
      obtain rfl : (1 : ObjRef) = x := Option.some.inj ht
      show aag0.objAbs 1 = aag0.objAbs 2
      simp [aag0]
    | hrefVcpu _ _ h1 =>
      obtain ⟨st, hv, ht⟩ := h1
      obtain ⟨rfl, rfl⟩ := pilotStR_vcpu hv
      obtain rfl : (1 : ObjRef) = y := Option.some.inj ht
      show aag0.objAbs 2 = aag0.objAbs 1
      simp [aag0]
    | scTcb _ _ h1 =>
      obtain ⟨s, n, hk, _⟩ := h1
      rcases pilotStR_heap hk with ⟨-, b⟩ | ⟨-, b⟩ <;> cases b
    | tcbSc _ _ h1 =>
      obtain ⟨t, ht, e⟩ := h1
      obtain ⟨-, rfl⟩ := pilotStR_tcb ht
      cases e
    | ntfnSc _ _ h1 =>
      obtain ⟨s, hk, _⟩ := h1
      rcases pilotStR_heap hk with ⟨-, b⟩ | ⟨-, b⟩ <;> cases b
    | replyCapTcb _ _ _ _ h1 =>
      obtain ⟨_, hc, _⟩ := h1
      cases pilotStR_caps hc
    | scReply _ _ h1 =>
      obtain ⟨s, n, hk, _⟩ := h1
      rcases pilotStR_heap hk with ⟨-, b⟩ | ⟨-, b⟩ <;> cases b
    | replyTcb _ _ h1 =>
      obtain ⟨s, hk, _⟩ := h1
      rcases pilotStR_heap hk with ⟨-, b⟩ | ⟨-, b⟩ <;> cases b
    | scYieldFrom _ _ h1 =>
      obtain ⟨s, n, hk, _⟩ := h1
      rcases pilotStR_heap hk with ⟨-, b⟩ | ⟨-, b⟩ <;> cases b
  asids l a l' h := by
    cases h with
    | asid _ _ _ h1 _ => cases pilotStR_caps h1
    | pool _ _ h1 _ => cases h1
  irqs l a l' h := by
    cases h with
    | controlled _ cap _ h1 h2 => rw [pilotStR_caps h1] at h2; simp [capIrqsControlled] at h2
  replyCapLabel _ _ _ h := by cases pilotStR_caps h
  recvReplyLabel t x ep r pl h hs := by
    rcases pilotStR_heap h with ⟨-, b⟩ | ⟨-, b⟩
    · injection b with b; subst b; cases hs
    · cases b
  replyGrantLabel _ _ _ h _ := by cases pilotStR_caps h
  io l a l' h := by
    cases h with
    | port _ _ _ _ _ h1 _ _ => cases pilotStR_caps h1

/-- **The violation at a refined state**: `vmCheckF 1` has an outcome from `pilotStR`, and no outcome is
`Integrity`-related to it, although `pilotStR` is `PasRefined` for `aag1`. -/
theorem pilot_violation_refined : PasRefined aag1 pilotStR ∧ (∃ y, y ∈ (vmCheckF (Z := Unit) 1 pilotStR).1) ∧
    ∀ y ∈ (vmCheckF (Z := Unit) 1 pilotStR).1, ¬ Integrity aag1 pilotStR y.2 := by
  have h12 : (2 : ObjRef) ≠ 1 := by decide
  have ht : pilotStR.kheap 1 = some (.tcb pilotTcb) := by simp [pilotStR, pilotSt]
  have hk2 : pilotStR.kheap 2 = some (.archObj (.vcpu pilotVcpu)) := by simp [pilotStR, pilotSt, h12]
  have hv : vcpuAt pilotStR 2 = some pilotVcpu := by unfold vcpuAt; rw [hk2]
  have hb : tcbVcpuOf pilotStR 1 = some 2 := by
    have ex : ∃ v st, Fl4Spec.vcpuAt pilotStR v = some st ∧ st.tcb = some 1 :=
      ⟨2, pilotVcpu, by unfold Fl4Spec.vcpuAt; rw [hk2], rfl⟩
    unfold tcbVcpuOf
    change (if h : ∃ v st, Fl4Spec.vcpuAt pilotStR v = some st ∧ st.tcb = some 1 then some (Classical.choose h)
      else none) = some 2
    rw [dif_pos ex]
    congr 1
    obtain ⟨st, h, -⟩ := Classical.choose_spec ex
    generalize Classical.choose ex = q at h ⊢
    unfold Fl4Spec.vcpuAt at h
    split at h
    · rename_i w hk
      rcases pilotStR_heap hk with ⟨-, b⟩ | ⟨a, -⟩
      · cases b
      · exact a
    · cases h
  have live : Live 1 2 pilotStR := ⟨⟨pilotTcb, ht, rfl⟩, pilotVcpu, hk2⟩
  refine ⟨pilotStR_refined, vmCheckF_runs live ht rfl hb hv rfl,
    vmCheckF_pending_not_integrity aag1 1 pilotTcb pilotStR ht rfl hb hv rfl ?_⟩
  show aag0.objAbs 2 ≠ aag0.subject
  simp [aag0]

end

end Fl4Proofs.P4
