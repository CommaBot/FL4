/-
P3 (AArch64): the IPC views across one MCS scheduler step.

**`mcsStepFramesA`**: a step with the frame bundle `MFrA` (FL4 writes in the scheduler words and
SC footprint; the spec changes only TCB SC links and SC objects), the same user memory and the
same `scReplies` / `scYieldFrom` of every SC, keeps the notification and endpoint relations, the
reply stack, `McpRelA`, `YieldRelA` and `StEqA`. It is the common frame of the `sched.restart`
tail (sporadic unblock, resume or postpone, possible switch).

No named premise.
-/
import Fl4ProofsA64.P3.TcbRestartViewsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Fl4Spec Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- **The IPC views across one MCS step** (module docstring). -/
theorem mcsStepFramesA {s s' : S} {σ σ' : State Unit} {stack : U64 → List U64}
    (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (H : SchedSRN st Z m κ s σ) (F : MFrA (st := st) Z m s s' σ σ')
    (hmem : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hsc : ∀ q y n, σ.kheap q = some (.schedContext y n) →
      ∃ y', σ'.kheap q = some (.schedContext y' n) ∧ y'.scReplies = y.scReplies ∧
        y'.scYieldFrom = y.scYieldFrom)
    (RN : NtfnStateRel N Z.T (L.mem s) σ) (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ) :
    NtfnStateRel N Z.T (L.mem s') σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
      ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack ∧ McpRelA Z.T m (L.mem s') σ' ∧
      YieldRelA Z.T Z.C m (L.mem s') σ' ∧ StEqA Z.T (L.mem s') σ' := by
  have PE := hP.e
  have fn : Notif.FootEq N Z.T (L.mem s) (L.mem s') := fun b ha hb =>
    F.wr.mem_eq ha (notifFootOffMWrA H P.notification hb)
  have KN : Notif.KView σ σ' := by
    refine ⟨fun p x hx => F.keep.obj p _ hx (by intro _ _ e; cases e) (by intro _ e; cases e), ?_⟩
    intro p x hx
    obtain ⟨y, hy, o, rfl⟩ := F.keep.tcb p x hx
    exact ⟨_, hy, rfl, rfl, rfl⟩
  have RN' := RN.frame hP.n fn KN
  obtain ⟨FE, VIEW⟩ := epFrameOfMcsA H P F hmem
  have HE' := HE.frame PE FE VIEW
  have HS' := mcsReplyFrameA H P PE HE HS F (fun p x n h =>
    let ⟨y, hy, e, _⟩ := hsc p x n h
    ⟨y, hy, e⟩)
  have off : ∀ u ∈ Z.T, ∀ K : U64, (K = 3328#u64 ∨ K = 3440#u64 ∨ K = 3472#u64) →
      L.mem s' (wa u K) = L.mem s (wa u K) := by
    intro u hu K hK
    refine F.wr.mem_eq (field_aligned (H.core.tcbs u hu) ?_ ?_) (yieldTcbNotMWrA H hu hK)
    · rcases hK with rfl | rfl | rfl <;> simp
    · rcases hK with rfl | rfl | rfl <;> simp
  have htcb : ∀ u ∈ Z.T, ∀ x, σ.kheap (specPtr u) = some (.tcb x) →
      ∃ x', σ'.kheap (specPtr u) = some (.tcb x') ∧ x'.tcbMcpriority = x.tcbMcpriority ∧
        x'.tcbYieldTo = x.tcbYieldTo ∧ x'.tcbFlags = x.tcbFlags := by
    intro u _ x hx
    obtain ⟨y, hy, o, rfl⟩ := F.keep.tcb _ x hx
    exact ⟨_, hy, rfl, rfl, rfl⟩
  have offF : ∀ u ∈ Z.T, L.mem s' (flagsA u) = L.mem s (flagsA u) := fun u hu =>
    F.wr.mem_eq (field_aligned (H.core.tcbs u hu) (K := 3456#u64) (by decide) (by decide)) (yieldFlagsNotMWrA H hu)
  obtain ⟨M', Y'⟩ := yieldFrameA M Y
    (fun u hu => ⟨off u hu 3440#u64 (Or.inr (Or.inl rfl)), offF u hu⟩)
    (fun u hu => off u hu 3472#u64 (Or.inr (Or.inr rfl))) htcb (fun c hc => by
      obtain ⟨y, n, hy, -⟩ := H.scr.sc c hc
      obtain ⟨y', hy', -, e⟩ := hsc _ y n hy
      exact ⟨y, n, y', hy, hy', e⟩)
  exact ⟨RN', HE', HS', M', Y', fun u hu y hy => (HE'.at_tcb hu hy).st⟩

end
end
end Fl4ProofsA64.P3.Endp
