/-
P3 (AArch64): Frame the reply stack through the refill check and switch.
-/
import Fl4ProofsA64.P3.IpcScEndpointRefillA
import Fl4ProofsA64.P3.IpcScPopA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

set_option maxHeartbeats 25000 in
theorem sendPushSwitchA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {d : U64} (hd : d ∈ Z.T) (hon : L.mem s (affA d) = L.cpu s)
    {x : Tcb} (hk : σ.kheap (specPtr d) = some (.tcb x)) (hrun : runnable x.tcbState = true)
    (hnq : specPtr d ∉ σ.releaseQueue) :
    (do
      let s1 ← endpoint.unblock_sporadic st s d
      sched.possible_switch_to st s1 d) ⦃ s' => ∃ σ',
      specSendTailA (specPtr d) σ = ({((), σ')}, False) ∧
      EpStateRel Z.T E R Bf (L.mem s') σ' ∧ IpcSchedRelA st Z m κ s' σ' ∧
      ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack ⦄ := by
  rw [endpoint_unblock_sporadic_eqA]
  refine WP.spec_bind (unblock_sporadic_SRA H hd true (fun h => (hnq h).elim)) ?_
  rintro s1 ⟨σ1, hA, H1, F1⟩
  obtain ⟨hon1, hst1, _, hTcb⟩ := F1.switch_pre H hd hon (popStateWords HE)
  have hRun1 : ∀ y, σ1.kheap (specPtr d) = some (.tcb y) → runnable y.tcbState = true := by
    intro y hy
    have eq := KernelObject.tcb.inj (Option.some.inj ((hTcb y hy).symm.trans hk))
    exact eq.symm ▸ hrun
  obtain ⟨y, hy, hSC⟩ := H.sch.tcb d hd
  have hSCx : x.tcbSchedContext = optScA m (L.mem s (scA d)) :=
    (congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj (hk.symm.trans hy)))).trans hSC
  have keep := condUnblockReplyListsA true (o := x.tcbSchedContext) (σ' := σ1)
    (fun p hp => by obtain ⟨z, n, hz, _⟩ := H.inv.back (specPtr d) x p hk hp; exact ⟨z, n, hz⟩)
    (by rw [hSCx, hA]; exact Set.mem_singleton _)
  refine WP.spec_mono (possible_switch_to_refinesA H1 d hd hon1 hRun1 hst1) ?_
  rintro s' ⟨σ', Q', hS, hh, w, H'⟩
  have F := (F1.mfr H.toSchedSRN).trans (MFrA.of_sw hh w) rfl rfl
  have hsMem : σ'.machineState.underlyingMemory = σ1.machineState.underlyingMemory :=
    switchKeepsUserMemory (specPtr d) σ1 σ' () (by rw [hS]; exact Set.mem_singleton _)
  obtain ⟨foot, view⟩ := epFrameOfMcsA H.toSchedSRN P F (hsMem.trans keep.mem)
  have heq : specSendTailA (specPtr d) σ = ({((), σ')}, False) := by
    rw [specSendTailA_eq]
    unfold specRestartTail getTcbObjRef
    rw [nd_bind_one (threadGet_eqSc _ hk), hSCx, nd_bind_one hA, hS]
  refine ⟨σ', heq, HE.frame PE foot view, ⟨Q', Z.R, H'⟩,
    mcsReplyFrameA H.toSchedSRN P PE HE HS F ?_⟩
  intro p z n hz
  obtain ⟨z', hz', eq⟩ := keep.sc p z n hz
  exact ⟨z', (congrFun hh p).trans hz', eq⟩


end
end Fl4ProofsA64.P3.Endp
