/-
P3 (AArch64): the reply's refill test keeps the endpoint relation and the
reply stack, and writes only the MCS words.

[S] The local-SC and release-queue premises are those of
`replyUnblock_refinesA`. The post carries the relational frames and the
footprint that the following IPC transfer needs.
-/
import Fl4ProofsA64.P3.ReplyRemoveAllFootA
import Fl4ProofsA64.P3.IpcScEndpointRefillA
import Fl4ProofsA64.P3.IpcScReplyTransferA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The reply's refill test on the receiver's SC. -/
theorem replyUnblockFrameA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {t r : U64} (ht : t ∈ Z.T) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hon : L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.cpu s)
    (hrq : specPtr t ∈ σ.releaseQueue → ∀ y n,
      σ.kheap (scNameA m (L.mem s (scA t))) = some (.schedContext y n) →
      refillReady σ.curTime (refillHd y) = false) :
    replyUnblockProgramA st s t ⦃ s' => ∃ σ',
      (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
        ifSporadicCurScTestRefillUnblockCheck) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
      ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack ∧
      ReplyIsolatedA (L.mem s') Z.C stack r ∧ MFrA (st := st) Z m s s' σ σ' ∧
      σ'.curThread = σ.curThread ∧ σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory ∧
      (∀ q y n, σ.kheap q = some (.schedContext y n) →
        ∃ y', σ'.kheap q = some (.schedContext y' n) ∧ y'.scReplies = y.scReplies) ⦄ := by
  refine WP.spec_mono (replyUnblock_refinesA H ht hon hrq) ?_
  rintro s' ⟨σ', eq, H', F⟩
  have hA : ifSporadicCurScTestRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ = ({((), σ')}, False) := by
    rw [nd_bind_oneSc (getTcbObjRef_eq _ hk)] at eq
    exact eq
  have hres : ((), σ') ∈ (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ).1 := by
    rw [hA]
    exact Set.mem_singleton _
  have preserve := condUnblockReplyListsA false (fun p hp => by
    obtain ⟨y, n, hy, _⟩ := H.inv.back (specPtr t) x p hk hp
    exact ⟨y, n, hy⟩) hres
  have fm := F.mfr H.toSchedSRN
  obtain ⟨FE, VIEW⟩ := epFrameOfMcsA H.toSchedSRN P fm preserve.mem
  have links := mcsReplyLinksA H.toSchedSRN P PE fm r hr
  refine ⟨σ', eq, H', HE.frame PE FE VIEW, mcsReplyFrameA H.toSchedSRN P PE HE HS fm preserve.sc,
    ⟨hi.1, links.1.trans hi.2.1, links.2.trans hi.2.2⟩, fm, F.cur, preserve.mem, ?_⟩
  intro q y n hq
  obtain ⟨y', hy', e⟩ := preserve.sc q y n hq
  exact ⟨y', hy', e⟩

end Store
end
end Fl4ProofsA64.P3.Endp
