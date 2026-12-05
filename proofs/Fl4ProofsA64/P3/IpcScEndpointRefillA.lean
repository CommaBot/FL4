/-
P3 (AArch64): the sporadic checks in the endpoint paths preserve
the scheduling contexts' reply lists.
-/
import Fl4ProofsA64.P3.IpcScEndpointFrameA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4Spec Fl4SpecA64 Sched
noncomputable section

/-- Preservation of the reply lists and sizes of the SC objects across a spec step. -/
structure ScReplyListsKeepA (σ σ' : State Unit) : Prop where
  idle : σ'.idleThread = σ.idleThread
  mem : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory
  sc : ∀ q x n, σ.kheap q = some (.schedContext x n) →
    ∃ y, σ'.kheap q = some (.schedContext y n) ∧ y.scReplies = x.scReplies

theorem ScReplyListsKeepA.refl (σ : State Unit) : ScReplyListsKeepA σ σ :=
  ⟨rfl, rfl, fun _ x _ h => ⟨x, h, rfl⟩⟩

private theorem refillLoopReplyListsA {σ σ' : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n))
    (h : ((), σ') ∈ (refillHeadOverlappingLoop (Z := Unit) p σ).1) :
    ScReplyListsKeepA σ σ' := by
  obtain ⟨y, hpost, _, _, he, _⟩ := merge_loop_resultA hk h
  refine ⟨by rw [hpost]; rfl, by rw [hpost]; rfl, ?_⟩
  intro q z k hq
  by_cases e : q = p
  · subst q
    rw [hk] at hq
    cases hq
    have he' := congrArg SchedContext.scReplies he
    exact ⟨y, hpost.symm ▸ updKSc_same _ _ _, he'⟩
  · refine ⟨z, ?_, rfl⟩
    rw [hpost, updKSc_kheap, Function.update_of_ne e]
    exact hq

private theorem refillReadyNoneA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (hn : x.scRefills = []) :
    getScRefillReady (Z := Unit) p σ = (∅, True) := by
  have headNone : readRefillHead (Z := Unit) p σ = none := by
    show Option.bind (readSchedContext p σ) (fun sc => Option.bind (Lookup.oassert (sc.scRefills ≠ []) σ)
      (fun _ => Lookup.oreturn (refillHd sc) σ)) = _
    rw [readSchedContext_eqA hk]
    change (Lookup.oassert (x.scRefills ≠ []) σ).bind (fun _ => Lookup.oreturn (refillHd x) σ) = _
    rw [hn]
    rfl
  have readyNone : readScRefillReady (Z := Unit) p σ = none := by
    show Option.bind (readRefillHead p σ) (fun h => Option.bind (Lookup.asks
      (fun s : State Unit => s.curTime) σ) (fun ct => Lookup.oreturn (refillReady ct h) σ)) = _
    rw [headNone]
    rfl
  unfold getScRefillReady NonDet.getsThe
  rw [readyNone]
  rfl

private theorem unblockReplyListsA {σ σ' : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n))
    (h : ((), σ') ∈ (refillUnblockCheck (Z := Unit) p σ).1) :
    ScReplyListsKeepA σ σ' := by
  unfold refillUnblockCheck at h
  rw [nd_bind_oneSc (isRoundRobin_eqA hk)] at h
  by_cases hn : x.scRefills = []
  · rw [nd_bind_applySc, refillReadyNoneA hk hn] at h
    obtain ⟨_, hm, _⟩ := h
    exact hm.elim
  rw [nd_bind_oneSc (getScRefillReady_eqA hk hn), NonDet.when] at h
  split at h
  · rw [nd_gets_bindSc, nd_bind_oneSc (updateRefillHd_eqA hk _)] at h
    let y := { x with scRefills := { the x.scRefills.head? with rTime := σ.curTime } :: x.scRefills.tail }
    let pre := { updKSc σ p (.schedContext y n) with reprogramTimer := true }
    have hh : pre.kheap p = some (.schedContext y n) := updKSc_same _ _ _
    have hm : ((), σ') ∈ (refillHeadOverlappingLoop (Z := Unit) p pre).1 := by
      rw [nd_bind_oneSc (show (NonDet.modify (fun t : State Unit => { t with reprogramTimer := true }))
        (updKSc σ p (.schedContext y n)) = ({((), pre)}, False) from rfl)] at h
      exact h
    have hkeep := refillLoopReplyListsA hh hm
    refine ⟨hkeep.idle, hkeep.mem, ?_⟩
    intro q z k hq
    by_cases e : q = p
    · subst q
      rw [hk] at hq
      cases hq
      exact hkeep.sc p y n hh
    have hq' : pre.kheap q = some (.schedContext z k) := by
      change (updKSc σ p (.schedContext y n)).kheap q = _
      rw [updKSc_kheap, Function.update_of_ne e]
      exact hq
    exact hkeep.sc q z k hq'
  · have eq : σ' = σ := congrArg Prod.snd (Set.mem_singleton_iff.mp h)
    subst σ'
    exact .refl σ

theorem condUnblockReplyListsA {σ σ' : State Unit} {o : Option ObjRef} (asst : Bool)
    (hp : ∀ p, o = some p → ∃ x n, σ.kheap p = some (.schedContext x n))
    (h : ((), σ') ∈ (ifCondRefillUnblockCheck (Z := Unit) o (some false) (some asst) σ).1) :
    ScReplyListsKeepA σ σ' := by
  cases o with
  | none =>
    have eq : σ' = σ := congrArg Prod.snd (Set.mem_singleton_iff.mp h)
    subst σ'
    exact .refl σ
  | some p =>
    obtain ⟨x, n, hk⟩ := hp p rfl
    simp only [ifCondRefillUnblockCheck, NonDet.maybeM] at h
    rw [nd_bind_oneSc (getSchedContext_eqA hk), nd_gets_bindSc, nd_pure_bindSc] at h
    unfold NonDet.when at h
    split at h
    · split at h
      · exact unblockReplyListsA hk h
      · have eq : σ' = σ := congrArg Prod.snd (Set.mem_singleton_iff.mp h)
        subst σ'
        exact .refl σ
    · have eq : σ' = σ := congrArg Prod.snd (Set.mem_singleton_iff.mp h)
      subst σ'
      exact .refl σ

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The sender's sporadic check, preserving its TCB and the reply stack. -/
theorem endpointPushSporadicA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf)
    (PE : EPlaced Z.T E R Bf) (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {f r : U64} (hf : f ∈ Z.T) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    {x : Tcb} (hk : σ.kheap (specPtr f) = some (.tcb x)) (hnr : runnable x.tcbState = false) :
    endpoint.unblock_sporadic st s f ⦃ s' => ∃ σ',
      ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
      ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack ∧
      ReplyIsolatedA (L.mem s') Z.C stack r ∧
      (L.mem s' (core.num.U64.wrapping_add f 3664#u64) = L.mem s (core.num.U64.wrapping_add f 3664#u64)) ∧
      (∀ q o, σ.kheap q = some o → (∀ y n, o ≠ .schedContext y n) → σ'.kheap q = some o) ∧
      σ'.schedulerAction = σ.schedulerAction ∧ σ'.idleThread = σ.idleThread ⦄ := by
  obtain ⟨x', hk', hSC⟩ := H.sch.tcb f hf
  have hSCeq := congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj (hk.symm.trans hk')))
  have hsct := hSCeq.trans hSC
  rw [endpoint_unblock_sporadic_eqA]
  refine WP.spec_mono (unblock_sporadic_SRA H hf true (fun h => absurd h (H.notQueued hk hnr).2)) ?_
  rintro s' ⟨σ', eq, H', F⟩
  have hA : ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ = ({((), σ')}, False) := by
    rw [hsct]
    exact eq
  have hres : ((), σ') ∈ (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ).1 := by
    rw [hA]
    exact Set.mem_singleton _
  have preserve := condUnblockReplyListsA true (fun p hp => by
    obtain ⟨y, n, hy, _⟩ := H.inv.back (specPtr f) x p hk hp
    exact ⟨y, n, hy⟩) hres
  have fm := F.mfr H.toSchedSRN
  obtain ⟨FE, VIEW⟩ := epFrameOfMcsA H.toSchedSRN P fm preserve.mem
  have links := mcsReplyLinksA H.toSchedSRN P PE fm r hr
  have vcpu := fm.wr.mem_eq (field_aligned (K := 3664#u64) (PE.tcb f hf) (by decide) (by decide))
    (vcpuWordOffMcsA H.toSchedSRN hf)
  exact ⟨σ', hA, H', HE.frame PE FE VIEW, mcsReplyFrameA H.toSchedSRN P PE HE HS fm preserve.sc,
    ⟨hi.1, links.1.trans hi.2.1, links.2.trans hi.2.2⟩, vcpu, F.obj, F.act, preserve.idle⟩


end
end Fl4ProofsA64.P3.Endp
