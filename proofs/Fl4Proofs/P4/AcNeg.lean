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

variable {L Z : Type} [HasIoAbs L]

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
theorem not_integrity_scBudget {aag : PASX L} {subjects : Set L} {activate : Prop} {σ σ' : State Z}
    {p : ObjRef} {sc sc' : SchedContext} {n n' : Nat}
    (hl : aag.objAbs p ∉ subjects) (h0 : σ.kheap p = some (.schedContext sc n))
    (h1 : σ'.kheap p = some (.schedContext sc' n')) (hb : sc'.scBudget ≠ sc.scBudget) :
    ¬ IntegritySubjects aag subjects activate σ σ' := by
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
theorem not_integrity_tcbPriority {aag : PASX L} {subjects : Set L} {activate : Prop} {σ σ' : State Z}
    {p : ObjRef} {t t' : Tcb} (hl : aag.objAbs p ∉ subjects) (h0 : σ.kheap p = some (.tcb t))
    (h1 : σ'.kheap p = some (.tcb t')) (hb : t'.tcbPriority ≠ t.tcbPriority) :
    ¬ IntegritySubjects aag subjects activate σ σ' := by
  intro h
  obtain ⟨t2, h2, e⟩ := prioStep_closure (h.obj p) hl t h0
  rw [h1] at h2
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at h2
  subst h2
  exact hb e

/-! ### Reply-stack links of scheduling contexts and Reply objects -/

/-- What a chain of atomic steps does to the reply-stack links outside the subjects: a scheduling context's reply stack
changes only if a subject may reply to its label or its label has `schedBind` over another label (`scReturn`,
`scPushReply`); a Reply object's scheduling context changes only to `none` or to a subject-owned context
(`replyLink`, `replyScUnlink`, `replyDrop`). -/
def LinkStep (aag : PASX L) (subjects : Set L) (l : L) (ko ko' : Option KernelObject) : Prop :=
  (∀ sc n, ko = some (.schedContext sc n) → ∃ sc' n', ko' = some (.schedContext sc' n') ∧
    (sc'.scReplies ≠ sc.scReplies → (∃ s ∈ subjects, (s, .reply, l) ∈ aag.policy) ∨
      ∃ y, (l, .schedBind, y) ∈ aag.policy ∧ (y ∈ subjects ∨ aag.hasAuthToLabel subjects .reply y))) ∧
  (∀ r, ko = some (.reply r) → ∃ r', ko' = some (.reply r') ∧
    (r'.replySc ≠ r.replySc → r'.replySc = none ∨ ∃ sc, r'.replySc = some sc ∧
      ∃ s ∈ subjects, (aag.objAbs sc, .schedBind, s) ∈ aag.policy))

theorem LinkStep.refl (aag : PASX L) (subjects : Set L) (l : L) (ko : Option KernelObject) :
    LinkStep aag subjects l ko ko :=
  ⟨fun sc n h => ⟨sc, n, h, fun e => absurd rfl e⟩, fun r h => ⟨r, h, fun e => absurd rfl e⟩⟩

theorem LinkStep.trans {aag : PASX L} {subjects : Set L} {l : L} {a b c : Option KernelObject}
    (h1 : LinkStep aag subjects l a b) (h2 : LinkStep aag subjects l b c) : LinkStep aag subjects l a c := by
  refine ⟨fun sc n h => ?_, fun r h => ?_⟩
  · obtain ⟨s1, n1, e1, d1⟩ := h1.1 sc n h
    obtain ⟨s2, n2, e2, d2⟩ := h2.1 s1 n1 e1
    refine ⟨s2, n2, e2, fun hne => ?_⟩
    by_cases hb : s1.scReplies = sc.scReplies
    · exact d2 fun e => hne (e.trans hb)
    · exact d1 hb
  · obtain ⟨r1, e1, d1⟩ := h1.2 r h
    obtain ⟨r2, e2, d2⟩ := h2.2 r1 e1
    refine ⟨r2, e2, fun hne => ?_⟩
    by_cases hb : r2.replySc = r1.replySc
    · rw [hb]; exact d1 fun e => hne (hb.trans e)
    · exact d2 hb

theorem atomic_linkStep {aag : PASX L} {activate : Prop} {subjects : Set L} {l : L} {ko ko' : Option KernelObject}
    (h : IntegrityAtomic aag activate subjects l ko ko') (hl : l ∉ subjects) : LinkStep aag subjects l ko ko' := by
  have repSame : ∀ {r r' : Reply}, r'.replySc = r.replySc → LinkStep aag subjects l (some (.reply r)) (some (.reply r')) :=
    fun hs => ⟨fun sc n h => by simp at h, fun r0 h => by
      simp only [Option.some.injEq, KernelObject.reply.injEq] at h
      subst h; exact ⟨_, rfl, fun e => absurd hs e⟩⟩
  have vac : ∀ {k : KernelObject}, (∀ sc n, k ≠ .schedContext sc n) → (∀ r, k ≠ .reply r) →
      ∀ k', LinkStep aag subjects l (some k) k' := fun hk hk' _ =>
    ⟨fun sc n h => absurd (Option.some.inj h) (hk sc n), fun r h => absurd (Option.some.inj h) (hk' r)⟩
  have scSame : ∀ {sc : SchedContext} {n : Nat} {sc' : SchedContext}, sc'.scReplies = sc.scReplies →
      LinkStep aag subjects l (some (.schedContext sc n)) (some (.schedContext sc' n)) := fun hs =>
    ⟨fun sc0 n0 h => by
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, rfl, fun e => absurd hs e⟩, fun r h => by simp at h⟩
  cases h with
  | lrefl _ _ hs => exact absurd hs hl
  | scCharge sc n _ _ _ _ => exact scSame rfl
  | scLink sc n _ _ _ _ => exact scSame rfl
  | scNtfnDonate sc n _ _ _ _ _ _ _ _ => exact scSame rfl
  | scReturn sc n t rs y hr =>
    exact ⟨fun sc0 n0 h => by
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, rfl, fun _ => Or.inl hr⟩, fun r h => by simp at h⟩
  | scSubjectBound sc n t' y' rs s hs hp hy =>
    refine ⟨fun sc0 n0 h => ?_, fun r0 h => by simp at h⟩
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, rfl, fun _ => Or.inr ⟨s, hp, Or.inl hs⟩⟩
  | scUnbindNtfn sc n nt s _ _ _ => exact scSame rfl
  | scYieldClear sc n _ _ => exact scSame rfl
  | replyCancelRecv r _ _ _ _ _ _ _ => exact repSame rfl
  | replyUnlinkRecvVia r _ _ _ _ _ _ _ => exact repSame rfl
  | replyLinkVia r _ _ _ _ _ _ => exact repSame rfl
  | replySetSc r sc sc' s hs h1 h2 h3 =>
    refine ⟨fun sc n h => by simp at h, fun r0 h => ?_⟩
    simp only [Option.some.injEq, KernelObject.reply.injEq] at h
    subst h
    refine ⟨_, rfl, fun _ => ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inr ⟨sc, h3, s, hs, h1⟩
    · exact Or.inl h3
  | scPushReply sc n t r tl hr hs hro hto =>
    refine ⟨fun sc0 n0 h => ?_, fun r0 h => by simp at h⟩
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, _, rfl, fun _ => ?_⟩
    exact Or.inr ⟨tl, hs, Or.inr hr⟩
  | replyLink r t sc' ep s hs h1 h2 h3 h4 =>
    refine ⟨fun sc n h => by simp at h, fun r0 h => ?_⟩
    simp only [Option.some.injEq, KernelObject.reply.injEq] at h
    subst h
    refine ⟨_, rfl, fun hne => ?_⟩
    rcases h4 with h4 | ⟨sc, h4, h5⟩
    · exact absurd h4 hne
    · exact Or.inr ⟨sc, h4, h5⟩
  | replyUnlinkRecv r _ _ _ _ _ =>
    exact ⟨fun sc n h => by simp at h, fun r0 h => by
      simp only [Option.some.injEq, KernelObject.reply.injEq] at h
      subst h; exact ⟨_, rfl, fun e => absurd rfl e⟩⟩
  | replyScUnlink r sc _ _ =>
    exact ⟨fun sc n h => by simp at h, fun r0 h => by
      simp only [Option.some.injEq, KernelObject.reply.injEq] at h
      subst h; exact ⟨_, rfl, fun _ => Or.inl rfl⟩⟩
  | replyDrop r t _ _ =>
    exact ⟨fun sc n h => by simp at h, fun r0 h => by
      simp only [Option.some.injEq, KernelObject.reply.injEq] at h
      subst h; exact ⟨_, rfl, fun _ => Or.inl rfl⟩⟩
  | replyDropKeep r t _ _ =>
    exact ⟨fun sc n h => by simp at h, fun r0 h => by
      simp only [Option.some.injEq, KernelObject.reply.injEq] at h
      subst h; exact ⟨_, rfl, fun e => absurd rfl e⟩⟩
  | _ => exact vac (by simp) (by simp) _

theorem linkStep_closure {aag : PASX L} {activate : Prop} {subjects : Set L} {l : L} {ko ko' : Option KernelObject}
    (h : IntegrityObj (IntegrityAtomic aag activate subjects l) ko ko') (hl : l ∉ subjects) :
    LinkStep aag subjects l ko ko' := by
  induction h with
  | refl => exact LinkStep.refl _ _ _ _
  | tail _ step ih => exact ih.trans (atomic_linkStep step hl)

/-- **Negative example 3 (general)**: the reply stack of a scheduling context whose label is not a subject cannot be
changed by an unauthorised `scPushReply` / `scReturn`: no subject may reply to its label, and every label it has
`schedBind` over (a context bound across labels included) is neither a subject nor one a subject may reply to. -/
theorem not_integrity_scReplies {aag : PASX L} {subjects : Set L} {activate : Prop} {σ σ' : State Z}
    {p : ObjRef} {sc sc' : SchedContext} {n n' : Nat}
    (hl : aag.objAbs p ∉ subjects) (h0 : σ.kheap p = some (.schedContext sc n))
    (h1 : σ'.kheap p = some (.schedContext sc' n')) (hb : sc'.scReplies ≠ sc.scReplies)
    (hr : ¬ ∃ s ∈ subjects, (s, .reply, aag.objAbs p) ∈ aag.policy)
    (hs : ∀ y, (aag.objAbs p, .schedBind, y) ∈ aag.policy → y ∉ subjects ∧ ¬ aag.hasAuthToLabel subjects .reply y) :
    ¬ IntegritySubjects aag subjects activate σ σ' := by
  intro h
  obtain ⟨sc2, n2, h2, e⟩ := (linkStep_closure (h.obj p) hl).1 sc n h0
  rw [h1] at h2
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact (e hb).elim hr fun ⟨y, hy, h⟩ => h.elim (hs y hy).1 (hs y hy).2

/-- **Negative example 4 (general)**: a Reply object whose label is not a subject cannot be linked to a context the
subjects do not own. -/
theorem not_integrity_replySc {aag : PASX L} {subjects : Set L} {activate : Prop} {σ σ' : State Z}
    {p : ObjRef} {r r' : Reply} (hl : aag.objAbs p ∉ subjects) (h0 : σ.kheap p = some (.reply r))
    (h1 : σ'.kheap p = some (.reply r')) (hb : r'.replySc ≠ r.replySc) (hn : r'.replySc ≠ none)
    (hs : ∀ sc, r'.replySc = some sc → ∀ s ∈ subjects, (aag.objAbs sc, .schedBind, s) ∉ aag.policy) :
    ¬ IntegritySubjects aag subjects activate σ σ' := by
  intro h
  obtain ⟨r2, h2, e⟩ := (linkStep_closure (h.obj p) hl).2 r h0
  rw [h1] at h2
  simp only [Option.some.injEq, KernelObject.reply.injEq] at h2
  subst h2
  rcases e hb with e | ⟨sc, e, e'⟩
  · exact hn e
  · obtain ⟨s, hs', hp⟩ := e'
    exact hs sc e s hs' hp

/-! ### A concrete instance -/

/-- The I/O port map of the concrete instance: every port belongs to label 0. -/
instance : HasIoAbs Nat := ⟨fun _ => 0⟩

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
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs _ := ∅
  replyGrantLabels := ∅

theorem aag0_policyWf : aag0.PolicyWf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a' h; exact h
  · intro a; rfl
  · intro s r ep h1 h2 ; exact ⟨h1.trans h2.symm, h2.trans h1.symm⟩
  · intro h; exact absurd h id
  · intro s ep h; exact h
  · intro s r ep h1 h2; exact h2.trans h1.symm
  · intro s r h; exact h.symm
  · intro l1 l2 l3 h1 h2; exact h1.trans h2
  · intro s r ep h1 h2 _; exact ⟨h1.trans h2.symm, h2.trans h1.symm⟩
  · intro t ntfn sc h1 h2; exact h2.symm.trans h1.symm
  · intro h; exact absurd h id
  · intro h; exact absurd h id
  · intro s t ep sc h1 h2 h3; exact (h3.trans h1).trans h2.symm
  · intro t c sc h1 h2; exact h2.trans h1
  · intro s n h; exact h.symm
  · intro s t ep h1 h2 h3; exact absurd h3 (by simp [aag0])

/-- **Negative example (S0 delta 3, G15)**: a caller `0` of endpoint `1` whose receiver `1` may hold a Grant reply cap,
without the link `(0, control, 1)`, is not a well-formed policy. -/
def aagG : PASX Nat where
  objAbs p := if p = 1 then 1 else 0
  asidAbs _ := 0
  irqAbs _ := 0
  policy := {x | x.1 = x.2.2 ∨ x = (0, .call, 1) ∨ x = (1, .receive, 1)}
  subject := 0
  mayActivate := False
  mayEditReadyQueues := False
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs _ := ∅
  replyGrantLabels := {1}

theorem aagG_not_wf : ¬ aagG.PolicyWf := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩ := h
  have := (hG 0 1 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) rfl).1
  simp [aagG] at this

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
theorem σ2_not_integrity : ¬ Integrity aag0 σ1 σ2 := by
  refine not_integrity_tcbPriority (p := 1) (t := tcb1) (t' := tcb1')
    aag0_not_subject_1 (by simp [σ1]) (by simp [σ2, Function.update]) ?_
  simp [tcb1', tcb1, defaultTcb, defaultPriority]

/-- **Concrete negative example 2**: an unauthorised scheduling-context mutation is rejected. -/
theorem σ3_not_integrity : ¬ Integrity aag0 σ1 σ3 := by
  refine not_integrity_scBudget (p := 2) (sc := sc2) (sc' := sc2') (n := 7) (n' := 7)
    aag0_not_subject_2 (by simp [σ1]) (by simp [σ3, Function.update]) ?_
  simp [sc2']


/-- **Negative example 3 (general, x86)**: the only change `IntegritySubjects` allows to a VCPU whose label is not a
subject is the report of a pending exit, at activation (`IntegrityHyp`; the VCPU atomic step is unconstrained, the hyp
clause is what rejects the rest). -/
theorem not_integrity_vcpu {aag : PASX L} {subjects : Set L} {activate : Prop} {σ σ' : State Z} {p : ObjRef}
    {v v' : VcpuState} (hl : aag.objAbs p ∉ subjects) (h0 : σ.kheap p = some (.archObj (.vcpu v)))
    (h1 : σ'.kheap p = some (.archObj (.vcpu v'))) (hne : v' ≠ v)
    (hr : activate → v.exit.pending = true → v' ≠ v.reported) : ¬ IntegritySubjects aag subjects activate σ σ' := by
  intro h
  have e : vcpuAt σ' p = some v' := by simp [vcpuAt, h1]
  rcases h.hyp p hl v (by simp [vcpuAt, h0]) with h2 | ⟨a, hp, h2⟩ <;> rw [e] at h2
  · exact hne (Option.some.inj h2)
  · exact hr a hp (Option.some.inj h2)

/-- The machine fields never change. -/
theorem not_integrity_vcpuFields {aag : PASX L} {subjects : Set L} {activate : Prop}
    {σ σ' : State Z} {p : ObjRef} {v v' : VcpuState} (hl : aag.objAbs p ∉ subjects)
    (h0 : σ.kheap p = some (.archObj (.vcpu v))) (h1 : σ'.kheap p = some (.archObj (.vcpu v')))
    (hb : v'.fields ≠ v.fields) : ¬ IntegritySubjects aag subjects activate σ σ' :=
  not_integrity_vcpu hl h0 h1 (fun e => hb (e ▸ rfl)) fun _ _ e => hb (e ▸ rfl)

/-- The binding `tcb` never changes, activation or not. -/
theorem not_integrity_vcpuTcb {aag : PASX L} {subjects : Set L} {activate : Prop}
    {σ σ' : State Z} {p : ObjRef} {v v' : VcpuState} (hl : aag.objAbs p ∉ subjects)
    (h0 : σ.kheap p = some (.archObj (.vcpu v))) (h1 : σ'.kheap p = some (.archObj (.vcpu v')))
    (hb : v'.tcb ≠ v.tcb) : ¬ IntegritySubjects aag subjects activate σ σ' :=
  not_integrity_vcpu hl h0 h1 (fun e => hb (e ▸ rfl)) fun _ _ e => hb (e ▸ rfl)

/-- Without `activate` the exit record, too, is fixed. -/
theorem not_integrity_vcpuExit_noActivate {aag : PASX L} {subjects : Set L}
    {σ σ' : State Z} {p : ObjRef} {v v' : VcpuState} (hl : aag.objAbs p ∉ subjects)
    (h0 : σ.kheap p = some (.archObj (.vcpu v))) (h1 : σ'.kheap p = some (.archObj (.vcpu v')))
    (hb : v'.exit ≠ v.exit) : ¬ IntegritySubjects aag subjects False σ σ' :=
  not_integrity_vcpu hl h0 h1 (fun e => hb (e ▸ rfl)) fun a => a.elim

/-- The completion clause admits the report: at activation, marking a pending exit reported satisfies `IntegrityHyp`. -/
theorem integrityHyp_report {aag : PASX L} {subjects : Set L} {σ σ' : State Z} {p : ObjRef} {v : VcpuState}
    (h0 : vcpuAt σ p = some v) (hp : v.exit.pending = true) (h1 : vcpuAt σ' p = some v.reported) :
    IntegrityHyp aag subjects True p σ σ' := fun _ w hw => by
  obtain rfl : v = w := Option.some.inj (h0.symm.trans hw)
  exact Or.inr ⟨trivial, hp, h1⟩

/-- The VCPU of the third example, and the same VCPU with other machine fields. -/
def vcpuB : VcpuState := VcpuState.blank

def vcpuB' : VcpuState := { vcpuB with fields := fun _ => 1 }

/-- `σ1` with a VCPU at 1 (the label-1 object slot of `aag0`), and the same VCPU with other fields. -/
noncomputable def σ4 : State Unit :=
  { σ1 with kheap := Function.update σ1.kheap 1 (some (.archObj (.vcpu vcpuB))) }

noncomputable def σ5 : State Unit :=
  { σ1 with kheap := Function.update σ1.kheap 1 (some (.archObj (.vcpu vcpuB'))) }

/-- **Concrete negative example 3**: an unauthorised VCPU field change is rejected. -/
theorem σ5_not_integrity : ¬ Integrity aag0 σ4 σ5 := by
  refine not_integrity_vcpuFields (p := 1) (v := vcpuB) (v' := vcpuB')
    aag0_not_subject_1 (by simp [σ4]) (by simp [σ5]) ?_
  intro h
  have := congrFun h (VField.gpr 0)
  simp [vcpuB, vcpuB', VcpuState.blank] at this

def sc2p : SchedContext := { sc2 with scTcb := some 1, scReplies := [3] }

/-- `σ1` with an unauthorised `scPushReply` on the bystander context: bound to the TCB at 1, reply 3 pushed. -/
noncomputable def σ6 : State Unit :=
  { σ1 with kheap := Function.update σ1.kheap 2 (some (.schedContext sc2p 7)) }

/-- **Concrete negative example 4**: an unauthorised `scPushReply` on a bystander context is rejected. -/
theorem σ6_not_integrity : ¬ Integrity aag0 σ1 σ6 := by
  refine not_integrity_scReplies (p := 2) (sc := sc2) (sc' := sc2p) (n := 7) (n' := 7) aag0_not_subject_2
    (by simp [σ1]) (by simp [σ6, Function.update]) (by simp [sc2p, sc2, defaultSchedContext]) ?_ ?_
  · rintro ⟨s, hs, h⟩; simp [aag0] at hs h; omega
  · intro y h
    simp [aag0] at h
    subst h
    refine ⟨by simp [aag0], ?_⟩
    rintro ⟨s, hs, h⟩
    simp [aag0] at hs h
    omega

/-! ### Every constructor is inert on an unconnected bystander (the negative example of each) -/

/-- An object no thread, context or queue link names: an inactive, unbound thread; an unlinked Reply object,
notification, context; any endpoint. -/
def Inert : Option KernelObject → Prop
  | some (.tcb t) => t.tcbState = .inactive ∧ t.tcbSchedContext = none ∧ t.tcbYieldTo = none ∧
      t.tcbBoundNotification = none
  | some (.schedContext sc _) => sc.scNtfn = none
  | some (.reply r) => r.replyTcb = none ∧ r.replySc = none
  | some (.notification x) => x.ntfnSc = none
  | some (.endpoint _) => True
  | _ => False

/-- The authority-relevant part of an object is unchanged. -/
def Frozen (ko ko' : Option KernelObject) : Prop :=
  match ko with
  | some (.tcb t) => ∃ t', ko' = some (.tcb t') ∧ t'.tcbState = t.tcbState ∧ t'.tcbSchedContext = t.tcbSchedContext ∧
      t'.tcbYieldTo = t.tcbYieldTo ∧ t'.tcbBoundNotification = t.tcbBoundNotification ∧ t'.tcbFault = t.tcbFault ∧
      t'.tcbArch.tcbContext.userRegs = t.tcbArch.tcbContext.userRegs
  | _ => ko' = ko

/-- In `aag0` (reflexive policy, no flags) no atomic step changes a bystander's inert object. -/
theorem aag0_inert {ko ko' : Option KernelObject} (h : IntegrityAtomic aag0 False {0} 1 ko ko') (hi : Inert ko) :
    Frozen ko ko' := by
  have bad : ∀ s : Nat, s ∈ ({0} : Set Nat) → s = 1 → False := fun s hs e => by simp at hs; omega
  have lab : ∀ a, aag0.hasAuthToLabel {0} a 1 → False := fun a ⟨s, hs, h⟩ => bad s hs h
  cases h
  case lrefl h => exact absurd rfl (fun e => bad 1 h e)
  case tcbFpu t a' h1 => exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, h1⟩
  all_goals
    exfalso
    simp [Inert, aag0, Fl4AcBase.PAS.hasAuthTo, Fl4AcBase.PAS.hasAuthToLabel, directSend, directCall, directReply,
      indirectSend, StopAuth, receiveBlockedOn, sendBlockedOn, epRecvBlocked, awaitingReply, callBlocked,
      allowedCallBlocked, blockedOn] at *
  all_goals first
    | (obtain ⟨sc, -, ⟨h1, h2⟩, h3⟩ := ‹∃ sc, _›; exact h2 (h3 h1))
    | omega
    | (simp_all; done)
    | (simp_all; omega)
    | (split_ifs at * <;> first | omega | (simp_all; done) | (simp_all; omega))

theorem aag0_inert_closure {ko ko' : Option KernelObject}
    (h : IntegrityObj (IntegrityAtomic aag0 False {0} 1) ko ko') (hi : Inert ko) : Frozen ko ko' ∧ Inert ko' := by
  have keep : ∀ a b : Option KernelObject, Inert a → Frozen a b → Inert b := by
    intro a b ha hf
    unfold Frozen at hf
    split at hf
    · obtain ⟨t', rfl, a1, a2, a3, a4, -⟩ := hf
      simp only [Inert] at ha ⊢
      exact ⟨a1.trans ha.1, a2.trans ha.2.1, a3.trans ha.2.2.1, a4.trans ha.2.2.2⟩
    · rw [hf]; exact ha
  have trans : ∀ a b c : Option KernelObject, Frozen a b → Frozen b c → Frozen a c := by
    intro a b c h1 h2
    unfold Frozen at h1 ⊢
    split at h1
    · obtain ⟨t', rfl, a1, a2, a3, a4, a5, a6⟩ := h1
      obtain ⟨t'', e, b1, b2, b3, b4, b5, b6⟩ := h2
      exact ⟨t'', e, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩
    · rename_i hn
      subst h1
      unfold Frozen at h2
      split at h2
      · exact absurd rfl (hn _)
      · exact h2
  induction h with
  | refl =>
    refine ⟨?_, hi⟩
    unfold Frozen
    split
    · exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rfl
  | tail _ step ih =>
    have f := aag0_inert step ih.2
    exact ⟨trans _ _ _ ih.1 f, keep _ _ ih.2 f⟩

/-- `σ1` with the bystander TCB at 1 handed the scheduling context at 2 (the `tcbSc` write). -/
noncomputable def σsc : State Unit :=
  { σ1 with kheap := Function.update σ1.kheap 1 (some (.tcb { tcb1 with tcbSchedContext := some 2 })) }

/-- **Concrete negative example (S0 delta 4b)**: a subject with no scheduling-context authority cannot set a
bystander thread's `tcbSchedContext`: neither disjunct of `tcbSc`'s guard holds in `aag0`. -/
theorem σsc_not_integrity : ¬ Integrity aag0 σ1 σsc := by
  intro h
  have hi : Inert (σ1.kheap 1) := by simp [σ1, Inert, tcb1, defaultTcb]
  have hf := (aag0_inert_closure (by simpa [aag0] using h.obj 1) hi).1
  have e : σsc.kheap 1 = some (.tcb { tcb1 with tcbSchedContext := some 2 }) := by simp [σsc, Function.update]
  have e1 : σ1.kheap 1 = some (.tcb tcb1) := by simp [σ1]
  rw [e1] at hf
  obtain ⟨t', ht, -, hsc, -⟩ := hf
  have h2 := ht.symm.trans e
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at h2
  subst h2
  simp [tcb1, defaultTcb] at hsc

/-- **Concrete negative example (S0 delta 4c)**: a bystander outside every context's bind set is still rejected: in `aag0`
no context label has `schedBind` both to a subject and to the bystander's label, so neither `tcbScReclaim` nor
`tcbCompleteYieldTo` fires on it. -/
theorem aag0_no_double_schedBind : ¬ ∃ sl : Nat, (∃ s ∈ ({0} : Set Nat), (sl, Auth.schedBind, s) ∈ aag0.policy) ∧
    (sl, Auth.schedBind, 1) ∈ aag0.policy := by
  rintro ⟨sl, ⟨s, hs, h1⟩, h2⟩
  simp only [Set.mem_singleton_iff] at hs
  subst hs
  simp [aag0] at h1 h2
  omega

/-- The relation is not empty: the unchanged state is related to itself. -/
theorem σ1_integrity : Integrity aag0 σ1 σ1 := Integrity.refl _ _

/-! ### Ending a guest run (delta 6 / 7 guards) -/

/-- A bystander thread running a guest (or just back), its registers outside the report's set as in `R`. -/
def VmQ (R : UserRegs) : Option KernelObject → Prop
  | some (.tcb t) => (t.tcbState = .runningVM ∨ t.tcbState = .running) ∧ t.tcbSchedContext = none ∧
      t.tcbYieldTo = none ∧ t.tcbBoundNotification = none ∧ RegsKeep vcpuCompleteRegs R t.tcbArch.tcbContext.userRegs
  | _ => False

local macro "close_nat" : tactic => `(tactic| all_goals first
  | omega
  | (split_ifs at * <;> first | omega | (simp_all; done) | (simp_all; omega)))

theorem vmQ_step (R : UserRegs) (a b : Option KernelObject) (h : IntegrityAtomic aag0 True {0} 1 a b) (q : VmQ R a) :
    VmQ R b := by
  cases h
  case lrefl h => simp at h
  case tcbFpu t a' h1 => simpa [VmQ, h1] using q
  case tcbVcpuComplete t regs hs _ hr =>
    exact ⟨Or.inr rfl, q.2.1, q.2.2.1, q.2.2.2.1, fun r hr' => (hr r hr').trans (q.2.2.2.2 r hr')⟩
  case tcbSc t sc' h =>
    rcases h with h | ⟨sc, -, h1, h2⟩
    · simp_all [aag0, Fl4AcBase.PAS.hasAuthTo, Fl4AcBase.PAS.hasAuthToLabel, directSend, directCall, directReply,
        indirectSend, StopAuth, receiveBlockedOn, sendBlockedOn, epRecvBlocked, awaitingReply, callBlocked,
        allowedCallBlocked, blockedOn]
    · exfalso; simp [aag0] at h1 h2; exact h1.2 (h2 h1.1)
  all_goals
    exfalso
    obtain ⟨hst, -, hy, hbn, -⟩ := q <;> rcases hst with hst | hst <;>
      simp_all [aag0, Fl4AcBase.PAS.hasAuthTo, Fl4AcBase.PAS.hasAuthToLabel, directSend, directCall, directReply,
        indirectSend, StopAuth, receiveBlockedOn, sendBlockedOn, epRecvBlocked, awaitingReply, callBlocked,
        allowedCallBlocked, blockedOn]
    close_nat

/-- **Ending a bystander's guest run writes no register outside `vcpuCompleteRegs`.** -/
theorem not_integrity_vcpuRegs {σ σ' : State Unit} {p : ObjRef} {t t' : Tcb} {r : Register}
    (hp : aag0.objAbs p = 1) (h0 : σ.kheap p = some (.tcb t)) (h1 : σ'.kheap p = some (.tcb t'))
    (hs : t.tcbState = .runningVM) (hsc : t.tcbSchedContext = none) (hy : t.tcbYieldTo = none)
    (hb : t.tcbBoundNotification = none) (hr : r ∉ vcpuCompleteRegs)
    (hne : t'.tcbArch.tcbContext.userRegs r ≠ t.tcbArch.tcbContext.userRegs r) :
    ¬ IntegritySubjects aag0 {0} True σ σ' := by
  intro h
  have key : ∀ a b, IntegrityObj (IntegrityAtomic aag0 True {0} 1) a b →
      VmQ t.tcbArch.tcbContext.userRegs a → VmQ t.tcbArch.tcbContext.userRegs b := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ step ih => exact vmQ_step _ _ _ step ih
  have ho := h.obj p
  rw [hp, h0, h1] at ho
  exact hne ((key _ _ ho ⟨Or.inl hs, hsc, hy, hb, fun _ _ => rfl⟩).2.2.2.2 r hr)

end

end Fl4Proofs.P4
