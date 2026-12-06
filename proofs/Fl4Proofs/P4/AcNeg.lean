/-
P4 (DESIGN.md §9), S0, x86_64 (twin of `Fl4ProofsA64/P4/AcNeg`): **`integrity` is not trivially true.** Two negative examples, each an unauthorised
mutation that `IntegritySubjects` rejects, as general theorems and then at a concrete state:
* a scheduling-context mutation (`scBudget` of a context whose label is not a subject): no atomic rule changes the
  budget (`scCharge` touches refills / consumed time only, `scReturn` the links);
* a TCB mutation (`tcbPriority` of a thread whose label is not a subject): no atomic rule changes the priority.
The concrete instance (`aag0`, `σ1`, `σ2`) also exhibits a satisfiable policy: `aag0.PolicyWf` is proved, and
`Integrity aag0 σ1 σ1` (`Integrity.refl`) holds, so neither side of the definition is empty.
No premises.
-/
import Fl4Proofs.P4.AcTrans

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type}

/-- A step property for scheduling contexts: forward existence and the budget. -/
def ScStep (ko ko' : Option KernelObject) : Prop :=
  ∀ sc n, ko = some (.schedContext sc n) →
    ∃ sc' n', ko' = some (.schedContext sc' n') ∧ sc'.scBudget = sc.scBudget

theorem ScStep.refl (ko : Option KernelObject) : ScStep ko ko := fun sc n h => ⟨sc, n, h, rfl⟩

theorem ScStep.trans {a b c : Option KernelObject} (h1 : ScStep a b) (h2 : ScStep b c) : ScStep a c := by
  intro sc n h
  obtain ⟨sc1, n1, h1', e1⟩ := h1 sc n h
  obtain ⟨sc2, n2, h2', e2⟩ := h2 sc1 n1 h1'
  exact ⟨sc2, n2, h2', e2.trans e1⟩

theorem atomic_scStep {aag : PASX L} {activate : Prop} {subjects : Set L} {l : L} {ko ko' : Option KernelObject}
    (h : IntegrityAtomic aag activate subjects l ko ko') (hl : l ∉ subjects) : ScStep ko ko' := by
  have vac : ∀ {k : KernelObject}, (∀ sc n, k ≠ .schedContext sc n) → ∀ k', ScStep (some k) k' :=
    fun hk _ sc n h => absurd (Option.some.inj h) (hk sc n)
  cases h <;> first
    | exact absurd ‹l ∈ subjects› hl
    | (intro sc0 n0 h
       simp only [Option.some.injEq, KernelObject.schedContext.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       exact ⟨_, _, rfl, rfl⟩)
    | exact vac (by simp) _

theorem scStep_closure {aag : PASX L} {activate : Prop} {subjects : Set L} {l : L} {ko ko' : Option KernelObject}
    (h : IntegrityObj (IntegrityAtomic aag activate subjects l) ko ko') (hl : l ∉ subjects) : ScStep ko ko' := by
  induction h with
  | refl => exact ScStep.refl _
  | tail _ step ih => exact ih.trans (atomic_scStep step hl)

/-- **Negative example 1 (general)**: changing the budget of a scheduling context whose label is not a subject
violates `IntegritySubjects`. -/
theorem not_integrity_scBudget {aag : PASX L} {ioAbs : IoPort → L} {subjects : Set L} {activate : Prop} {σ σ' : State Z}
    {p : ObjRef} {sc sc' : SchedContext} {n n' : Nat}
    (hl : aag.objAbs p ∉ subjects) (h0 : σ.kheap p = some (.schedContext sc n))
    (h1 : σ'.kheap p = some (.schedContext sc' n')) (hb : sc'.scBudget ≠ sc.scBudget) :
    ¬ IntegritySubjects aag ioAbs subjects activate σ σ' := by
  intro h
  obtain ⟨sc2, n2, h2, e⟩ := scStep_closure (h.obj p) hl sc n h0
  rw [h1] at h2
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact hb e

/-- The priority step property for TCBs, with `TcbStep`'s forward existence. -/
def PrioStep (ko ko' : Option KernelObject) : Prop :=
  ∀ t, ko = some (.tcb t) → ∃ t', ko' = some (.tcb t') ∧ t'.tcbPriority = t.tcbPriority

theorem PrioStep.refl (ko : Option KernelObject) : PrioStep ko ko := fun t h => ⟨t, h, rfl⟩

theorem PrioStep.trans {a b c : Option KernelObject} (h1 : PrioStep a b) (h2 : PrioStep b c) : PrioStep a c := by
  intro t h
  obtain ⟨t1, h1', e1⟩ := h1 t h
  obtain ⟨t2, h2', e2⟩ := h2 t1 h1'
  exact ⟨t2, h2', e2.trans e1⟩

theorem atomic_prioStep {aag : PASX L} {activate : Prop} {subjects : Set L} {l : L} {ko ko' : Option KernelObject}
    (h : IntegrityAtomic aag activate subjects l ko ko') (hl : l ∉ subjects) : PrioStep ko ko' := by
  have vac : ∀ {k : KernelObject}, (∀ t, k ≠ .tcb t) → ∀ k', PrioStep (some k) k' :=
    fun hk _ t h => absurd (Option.some.inj h) (hk t)
  cases h <;> first
    | exact absurd ‹l ∈ subjects› hl
    | (intro t0 h
       simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
       subst h
       exact ⟨_, rfl, rfl⟩)
    | exact vac (by simp) _

theorem prioStep_closure {aag : PASX L} {activate : Prop} {subjects : Set L} {l : L} {ko ko' : Option KernelObject}
    (h : IntegrityObj (IntegrityAtomic aag activate subjects l) ko ko') (hl : l ∉ subjects) : PrioStep ko ko' := by
  induction h with
  | refl => exact PrioStep.refl _
  | tail _ step ih => exact ih.trans (atomic_prioStep step hl)

/-- **Negative example 2 (general)**: changing the priority of a TCB whose label is not a subject violates
`IntegritySubjects`. -/
theorem not_integrity_tcbPriority {aag : PASX L} {ioAbs : IoPort → L} {subjects : Set L} {activate : Prop} {σ σ' : State Z}
    {p : ObjRef} {t t' : Tcb} (hl : aag.objAbs p ∉ subjects) (h0 : σ.kheap p = some (.tcb t))
    (h1 : σ'.kheap p = some (.tcb t')) (hb : t'.tcbPriority ≠ t.tcbPriority) :
    ¬ IntegritySubjects aag ioAbs subjects activate σ σ' := by
  intro h
  obtain ⟨t2, h2, e⟩ := prioStep_closure (h.obj p) hl t h0
  rw [h1] at h2
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at h2
  subst h2
  exact hb e

/-! ### A concrete instance -/

/-- The I/O port map of the concrete instance: every port belongs to label 0. -/
def ioAbs0 : IoPort → Nat := fun _ => 0

/-- Labels `Nat`: object 1 (the TCB) and 2 (the scheduling context) belong to label 1, everything else to label 0,
the subject. The policy is reflexive only: nobody has any authority over anybody else. -/
def aag0 : PASX Nat where
  objAbs p := if p = 1 ∨ p = 2 then 1 else 0
  asidAbs _ := 0
  irqAbs _ := 0
  policy := {x | x.1 = x.2.2}
  subject := 0
  mayActivate := False
  mayEditReadyQueues := False
  maySendIrqs := False
  domainAbs _ := ∅

theorem aag0_policyWf : aag0.PolicyWf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a' h; exact h
  · intro a; rfl
  · intro s r ep h1 h2 ; exact ⟨h1.trans h2.symm, h2.trans h1.symm⟩
  · intro h; exact absurd h id
  · intro s ep h; exact h
  · intro s r ep h1 h2; exact h2.trans h1.symm
  · intro s r h; exact h.symm
  · intro l1 l2 l3 h1 h2; exact h1.trans h2
  · intro s r ep h1 h2 _; exact ⟨h1.trans h2.symm, h2.trans h1.symm⟩

def tcb1 : Tcb := defaultTcb 0

def tcb1' : Tcb := { tcb1 with tcbPriority := 1 }

def sc2 : SchedContext := defaultSchedContext

def sc2' : SchedContext := { sc2 with scBudget := sc2.scBudget + 1 }

/-- The state with a TCB at 1 and a scheduling context at 2 (the rest of the state is arbitrary). -/
noncomputable def σ1 : State Unit :=
  { Classical.choice (inferInstance : Nonempty (State Unit)) with
    kheap := fun p => if p = 1 then some (.tcb tcb1)
      else if p = 2 then some (.schedContext sc2 7) else none }

/-- `σ1` with the priority of the TCB changed. -/
noncomputable def σ2 : State Unit :=
  { σ1 with kheap := Function.update σ1.kheap 1 (some (.tcb tcb1')) }

/-- `σ1` with the budget of the scheduling context changed. -/
noncomputable def σ3 : State Unit :=
  { σ1 with kheap := Function.update σ1.kheap 2 (some (.schedContext sc2' 7)) }

theorem aag0_not_subject_1 : aag0.objAbs 1 ∉ ({aag0.subject} : Set Nat) := by
  simp [aag0]

theorem aag0_not_subject_2 : aag0.objAbs 2 ∉ ({aag0.subject} : Set Nat) := by
  simp [aag0]

/-- **Concrete negative example 1**: an unauthorised TCB mutation is rejected. -/
theorem σ2_not_integrity : ¬ Integrity aag0 ioAbs0 σ1 σ2 := by
  refine not_integrity_tcbPriority (p := 1) (t := tcb1) (t' := tcb1')
    aag0_not_subject_1 (by simp [σ1]) (by simp [σ2, Function.update]) ?_
  simp [tcb1', tcb1, defaultTcb, defaultPriority]

/-- **Concrete negative example 2**: an unauthorised scheduling-context mutation is rejected. -/
theorem σ3_not_integrity : ¬ Integrity aag0 ioAbs0 σ1 σ3 := by
  refine not_integrity_scBudget (p := 2) (sc := sc2) (sc' := sc2') (n := 7) (n' := 7)
    aag0_not_subject_2 (by simp [σ1]) (by simp [σ3, Function.update]) ?_
  simp [sc2']


/-- **Negative example 3 (general, x86)**: changing the machine fields of a VCPU whose label is not a subject violates
`IntegritySubjects` (`IntegrityHyp`; the VCPU atomic step is unconstrained, the hyp clause is what rejects it). -/
theorem not_integrity_vcpuFields {aag : PASX L} {ioAbs : IoPort → L} {subjects : Set L} {activate : Prop}
    {σ σ' : State Z} {p : ObjRef} {v v' : VcpuState} (hl : aag.objAbs p ∉ subjects)
    (h0 : σ.kheap p = some (.archObj (.vcpu v))) (h1 : σ'.kheap p = some (.archObj (.vcpu v')))
    (hb : v'.fields ≠ v.fields) : ¬ IntegritySubjects aag ioAbs subjects activate σ σ' := by
  intro h
  obtain ⟨v2, h2, e, -⟩ := h.hyp p hl v (by simp [vcpuAt, h0])
  have h3 : vcpuAt σ' p = some v' := by simp [vcpuAt, h1]
  rw [h3] at h2
  obtain rfl := Option.some.inj h2
  exact hb e

/-- The VCPU of the third example, and the same VCPU with other machine fields. -/
def vcpuB : VcpuState := VcpuState.blank

def vcpuB' : VcpuState := { fields := fun _ => 1, tcb := VcpuState.blank.tcb, exit := VcpuState.blank.exit,
  ioDenied := VcpuState.blank.ioDenied }

/-- `σ1` with a VCPU at 1 (the label-1 object slot of `aag0`), and the same VCPU with other fields. -/
noncomputable def σ4 : State Unit :=
  { σ1 with kheap := Function.update σ1.kheap 1 (some (.archObj (.vcpu vcpuB))) }

noncomputable def σ5 : State Unit :=
  { σ1 with kheap := Function.update σ1.kheap 1 (some (.archObj (.vcpu vcpuB'))) }

/-- **Concrete negative example 3**: an unauthorised VCPU field change is rejected. -/
theorem σ5_not_integrity : ¬ Integrity aag0 ioAbs0 σ4 σ5 := by
  refine not_integrity_vcpuFields (p := 1) (v := vcpuB) (v' := vcpuB')
    aag0_not_subject_1 (by simp [σ4]) (by simp [σ5]) ?_
  intro h
  have := congrFun h (VField.gpr 0)
  simp [vcpuB, vcpuB', VcpuState.blank] at this

/-- The relation is not empty: the unchanged state is related to itself. -/
theorem σ1_integrity : Integrity aag0 ioAbs0 σ1 σ1 := Integrity.refl _ _ _

end

end Fl4Proofs.P4
