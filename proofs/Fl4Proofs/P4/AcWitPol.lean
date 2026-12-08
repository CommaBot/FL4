/-
P4 (DESIGN.md §9), X2 W9, x86: **the witness policy.** Two labels: every object belongs to the bystander label `true`; the subject
`false` owns nothing and has, over the bystander, only `notify` (what the interrupt and timer flags require). It is well formed
(`witAag_wf`), refines **every** state (`witAag_refined`: all objects, ASIDs, IRQs and I/O ports carry the bystander label), and the
subject does not control the bystander (`witAag_nontrivial`). No premise. Port of the A64 `AcWitness` policy, plus the x86 `io` clause.
-/
import Fl4Proofs.P4.AcIrqTop

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

instance : HasIoAbs Bool := ⟨fun _ => true⟩

/-- The witness policy (module docstring). -/
def witPol : Set (Bool × Auth × Bool) :=
  {p | (p.1 = true ∧ (p.2.2 = true ∨ p.2.1 = .control)) ∨ (p.1 = false ∧ p.2.2 = false) ∨
    (p.1 = false ∧ p.2.1 = .notify ∧ p.2.2 = true)}

def witAag : PASX Bool :=
  { objAbs := fun _ => true, asidAbs := fun _ => true, irqAbs := fun _ => true, policy := witPol, subject := false,
    mayActivate := True, mayEditReadyQueues := True, maySendIrqs := True, mayFireTimers := True, mayChangeDomains := False,
    domainAbs := fun _ => {true}, replyGrantLabels := Set.univ }

/-- Every authority but `control` and `notify` stays within a label. -/
theorem witPol_same {l l' : Bool} {a : Auth} (h : (l, a, l') ∈ witPol) (hc : a ≠ .control) (hn : a ≠ .notify) :
    l = l' := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨-, h2, -⟩
  · exact h1.trans h2.symm
  · exact absurd h2 hc
  · exact h1.trans h2.symm
  · exact absurd h2 hn

theorem witPol_refl {a : Auth} (l : Bool) : (l, a, l) ∈ witPol := by
  cases l
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, Or.inl rfl⟩

theorem witPol_notify (l : Bool) : (false, Auth.notify, l) ∈ witPol := by
  cases l
  · exact witPol_refl _
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

theorem witAag_wf : witAag.PolicyWf := by
  have same : ∀ {l l' : Bool} {a : Auth}, (l, a, l') ∈ witAag.policy → a ≠ .control → a ≠ .notify → l = l' :=
    fun h => witPol_same h
  refine ⟨fun a' h => ?_, fun a => witPol_refl _, fun s r ep hg hr => ?_, fun _ _ n _ => witPol_notify n,
    fun s ep h => ?_, fun s r ep hc hr => ?_, fun s r h => ?_, fun l1 l2 l3 h1 h2 => ?_, fun s r ep hc hr _ => ?_,
    fun t n sc hr hs => ?_, fun _ l n _ => witPol_notify n, fun h => absurd h id,
    fun s t ep sc h1 h2 h3 => ?_, fun t c sc h1 h2 => ?_, fun s n h => ?_,
    fun s t ep h1 h2 _ => ?_⟩
  · rcases h with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2, -⟩
    · cases h1
    · exact h2.symm
    · cases h2
  · obtain rfl := same hg (by decide) (by decide)
    obtain rfl := same hr (by decide) (by decide)
    exact ⟨witPol_refl _, witPol_refl _⟩
  · obtain rfl := same h (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same hc (by decide) (by decide)
    obtain rfl := same hr (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h1 (by decide) (by decide)
    obtain rfl := same h2 (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same hc (by decide) (by decide)
    obtain rfl := same hr (by decide) (by decide)
    exact ⟨witPol_refl _, witPol_refl _⟩
  · obtain rfl := same hr (by decide) (by decide)
    obtain rfl := same hs (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h1 (by decide) (by decide)
    obtain rfl := same h2 (by decide) (by decide)
    obtain rfl := same h3 (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h1 (by decide) (by decide)
    obtain rfl := same h2 (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h1 (by decide) (by decide)
    obtain rfl := same h2 (by decide) (by decide)
    exact ⟨witPol_refl _, fun _ => witPol_refl _⟩

theorem witAag_nontrivial : (witAag.subject, Auth.control, true) ∉ witAag.policy := by
  rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩) <;> cases h

theorem witAag_refined (σ : State Unit) : PasRefined witAag σ where
  wf := witAag_wf
  irqMap := fun _ => rfl
  domMap := fun _ _ _ => rfl
  replyCapLabel := fun _ _ _ _ => rfl
  replyGrantLabel := fun _ _ _ _ _ => Set.mem_univ _
  recvReplyLabel := fun _ _ _ _ _ _ _ => rfl
  objs := fun _ _ _ _ => witPol_refl true
  asids := fun _ _ _ h => by cases h <;> exact witPol_refl true
  irqs := fun _ _ _ h => by cases h <;> exact witPol_refl true
  io := fun _ _ _ h => by cases h <;> exact witPol_refl true

end

end Fl4Proofs.P4
