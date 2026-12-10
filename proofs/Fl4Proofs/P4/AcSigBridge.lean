/-
P4 (DESIGN.md §9), S2f, x86 gate: **`SigInv` and `NodesIn` of the interrupt entry from the x86 P3 relations, with no new `[J]`.**

`sigSet σ`: the notifications the interrupt entry can signal (named by an in-range IRQ node's cap, or bound to a thread). The A64 twin
(`sigSet_queueBlocked`) went through the entry record; on x86 the queue fact is already a P3 invariant: `SInv.NtfnQB` (`P3/SpecInvNtfnQ`, `ntfnQB_iff`:
every thread of a waiting notification's queue is blocked on it), carried in `BridgeQ` (`AcInvBridgeXQ`). So `NtfnQueueBlockedA` is **not** restricted to
`sigSet`: it holds for every notification. `BoundShape` is `BridgeQ.boundBack` (`JAtZ.ntfnBoundBack`), `bnd` is by definition of `sigSet`, `NodesIn` by the
IRQ-node clause.
-/
import Fl4Proofs.P4.AcInvBridgeXQ
import Fl4Proofs.P4.AcIrqTop

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ : State Unit}

/-- The notifications the interrupt entry can signal. -/
def sigSet (σ : State Unit) : Set ObjRef :=
  {n | (∃ irq : Irq, ¬ irq > maxIRQ ∧ ∃ b r, capsOfState σ (σ.interruptIrqNode irq, []) = some (.notificationCap n b r)) ∨
    ∃ t tc, σ.kheap t = some (.tcb tc) ∧ tc.tcbBoundNotification = some n}

theorem sigSet_nodesIn (σ : State Unit) : NodesIn (sigSet σ) σ := by
  intro irq hi cap hc hn
  cases cap <;> simp [isNtfnCap] at hn
  exact Or.inl ⟨irq, hi, _, _, hc⟩

/-- **`SigInv` and `NodesIn` of the interrupt entry**: from `PasRefined` and the x86 P3 queue / back-link facts (`BridgeQ`). -/
theorem sigInv_of_bridgeQ (hp : PasRefined aag σ) (X : BridgeQ σ) : SigInv aag (sigSet σ) σ ∧ NodesIn (sigSet σ) σ :=
  ⟨{ pas := hp
     qb := fun n x q _ hy hq t ht => (Fl4Proofs.P3.SInv.ntfnQB_iff σ).1 X.nq n x q t hy hq ht
     bs := fun n _ x t tc hy hb hk => by
       obtain ⟨x', hk', hb'⟩ := X.boundBack n x t hy hb
       rw [hk] at hk'
       cases hk'
       exact hb'
     bnd := fun t tc n hk hb => Or.inr ⟨t, tc, hk, hb⟩ }, sigSet_nodesIn σ⟩

end

end Fl4Proofs.P4
