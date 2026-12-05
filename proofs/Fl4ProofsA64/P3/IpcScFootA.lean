/-
P3 (aarch64, A64-P3 Stage-3 integration, D8/T1 step 2): **the producer of `SchedFootEA`** from the MCS scheduler
(`schedOpsEA_of_sched`'s footprint twin). The write set is `MWrA Z m σ s`; the producers already hold these
footprints (`schedule_tcb_refinesA`, `restart_tail_localA`, `reschedule_required_refinesA`,
`unblock_sporadic_blockedA`, `switch_to_runA`) and `schedOpsEA_of_sched` drops them. No named premise.
-/
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.SchedFootA
import Fl4ProofsA64.P3.SchedFootNA
import Fl4ProofsA64.P3.SpecFrameSchedA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem schedFootEA_of_sched {Z : XSetsA} {m : McState} {κ : U64 → U64} {E R : Set U64} {Bf : Set (U64 × Word)}
    :
    SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) := by
  constructor
  · intro σ σ1 s s1 b hz hk h
    exact mwr_back rfl rfl hz hk h
  · intro σ σ' o h
    exact ((SPresInst.pres (m := Fl4SpecA64.ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) o)) σ ((), σ')
      (by rw [h]; exact Set.mem_singleton _)).2.1
  · rintro s σ t hRel ⟨Q, R', H⟩ _
    refine WP.spec_mono (schedule_tcb_refinesA H t (fun _ ht _ hx => (hRel.at_tcb ht hx).st)) ?_
    rintro s' ⟨hw, -⟩
    exact hw.mono fun b hb => hb ▸ swAction (Z := { Z with Q := Q, R := R' }) H
  · rintro s σ t x hRel ⟨Q, R', H⟩ ht hk hr _ hon hq
    refine WP.spec_mono (restart_tail_localA H ht hk hr hon (fun _ ht' _ hx => (hRel.at_tcb ht' hx).st) hq.2) ?_
    rintro s' ⟨σ', Q', -, -, F⟩
    exact F.wr
  · rintro s σ hRel ⟨Q, R', H⟩
    refine WP.spec_mono (reschedule_required_refinesA H (fun _ ht _ hx => (hRel.at_tcb ht hx).st)) ?_
    rintro s' ⟨σ', Q', -, -, -, hw, -⟩
    exact hw.mono fun _ e => Or.inr e
  · rintro s σ t x hRel ⟨Q, R', H⟩ ht hk hr _
    refine WP.spec_mono (unblock_sporadic_blockedA H ht hk hr) ?_
    rintro s' ⟨σ', -, -, F⟩
    exact F.wr
  · rintro s σ t x hRel ⟨Q, R', H⟩ ht hk hr _ hon _
    refine WP.spec_mono (switch_to_runA H ht hk hr hon (fun _ ht' _ hx => (hRel.at_tcb ht' hx).st)) ?_
    rintro s' ⟨σ', Q', -, -, F⟩
    exact F.wr


end

end

end Fl4ProofsA64.P3.Endp

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The notification scheduler footprints from the MCS scheduler (`schedOpsA_of_sched`'s footprint twin). -/
theorem schedFootNA_of_sched {Z : XSetsA} {m : McState} {κ : U64 → U64} {N : Set U64}
    (hP : Notif.NPlaced Z.T N) (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hN : ∀ n ∈ N, Z.th n = some (.other 64)) :
    Notif.SchedFootNA st ar N Z.T (IpcSchedRelA st Z m κ) (DonLocalA (st := st) Z.C)
      (fun σ s => MWrA (st := st) Z m σ s) := by
  constructor
  · intro σ σ1 s s1 b hz hk h
    exact mwr_back rfl rfl hz hk h
  · rintro s σ t hRel ⟨Q, R', H⟩ _
    refine WP.spec_mono (schedule_tcb_refinesA H t (fun _ ht _ hx => (hRel.at_tcb ht hx).st)) ?_
    rintro s' ⟨hw, -⟩
    exact hw.mono fun b hb => hb ▸ swAction (Z := { Z with Q := Q, R := R' }) H
  · rintro s a σ t n x hRel ⟨Q, R, H⟩ ht hn hk hrun hq hon hd
    have hr : ∀ y, σ.kheap (specPtr t) = some (.tcb y) → runnable y.tcbState = true := by
      intro y hy
      rw [hk] at hy
      cases hy
      rw [hrun]
      rfl
    refine WP.spec_mono (wake_tail_frameA H a (hmb a) ht hon (notifScWord hn hRel H.inv hc)
      (fun _ ht' _ hx => (hRel.at_tcb ht' hx).st) hq.1 hq.2 hr hd) ?_
    rintro r ⟨_, σ', Q', R', hs, H', F⟩
    exact F.wr
  · rintro s a σ t n hRel ⟨Q, R, H⟩ ht hn hq hr hon hd
    refine WP.spec_mono (recv_tail_frameA H a (hmb a) ht hon (notifScWord hn hRel H.inv hc)
      (fun _ ht' _ hx => (hRel.at_tcb ht' hx).st) hq.1 hq.2 hr hd) ?_
    rintro r ⟨_, σ', R', hs, H', F⟩
    exact F.wr
  · rintro s a σ t n hRel ⟨Q, R, H⟩ ht hn hq hr hon hd
    refine WP.spec_mono (completeTailFromSched H a hP hc (hmb a) hRel ht hn (hN n hn) hq hr hon hd) ?_
    rintro r ⟨_, σ', R', hs, H', F⟩
    exact F.wr
  · rintro s σ0 σ t n hRel ⟨Q, R, H⟩ ht hn _ hb _
    obtain ⟨_, y, _, hy, _, hnr⟩ := hb.2.2.2.2.2
    have hrun : ∀ z, σ.kheap (specPtr t) = some (.tcb z) → runnable z.tcbState = false := by
      intro z hz
      rw [hy] at hz
      cases hz
      exact hnr
    refine WP.spec_mono (maybe_return_frameA H (fun _ ht' _ hx => (hRel.at_tcb ht' hx).st) ht
      (notifScWord hn hRel H.inv hc) hrun) ?_
    rintro s' ⟨σ', Q', hs, H', hw, hk, _⟩
    exact hw
  · rintro s σ t x hRel ⟨Q, R, H⟩ ht hk hr _ hon hq
    have hrun : ∀ z, σ.kheap (specPtr t) = some (.tcb z) → runnable z.tcbState = true := by
      intro z hz
      rw [hk] at hz
      cases hz
      rw [hr]
      rfl
    refine WP.spec_mono (restart_tail_frameA H ht hon hrun (fun _ ht' _ hx => (hRel.at_tcb ht' hx).st) hq.2) ?_
    rintro s' ⟨σ', Q', hs, H', F⟩
    exact F.wr
  · rintro s σ hRel ⟨Q, R, H⟩
    refine WP.spec_mono (reschedule_required_refinesA H (fun _ ht _ hx => (hRel.at_tcb ht hx).st)) ?_
    rintro s' ⟨σ', Q', hs, hk, _, hw, H'⟩
    exact hw.mono fun _ e => Or.inr e

end

end

end Fl4ProofsA64.P3.Endp
