/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the concrete domain-schedule words across the schedule's non-advancing
steps**. `NdOKA` is kept by any scheduler frame (`MFrA`) whose spec step keeps the domain position, start and table
(`DomKeepA`, from the `QInst` instances below, moved here from `P3/Stage3SchedTailQA`). The advancing step is
`next_domain_refinesA` (`P3/ScDomainA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.Stage3SchedWrA
import Fl4ProofsA64.P3.SpecFrameSchedA
open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Classical Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

instance (eop : DetExtMonad Unit) : QInst (doExtendedOp (Z := Unit) eop) :=
  ⟨by
    unfold doExtendedOp
    exact PresR.bind PresR.get fun _ => PresR.bind (PresR.selectF _) fun _ => QPresA.modify_fix _ (fun _ => rfl) fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

instance : QInst (fl4ChooseThread (Z := Unit)) := ⟨by unfold fl4ChooseThread; qpres⟩
instance (t : ObjRef) : QInst (fl4SwitchToThread (Z := Unit) t) := ⟨by unfold fl4SwitchToThread; qpres⟩
instance (p : CslotPtr) : QInst (getCap (Z := Unit) p) := ⟨by unfold getCap; qpres⟩
instance (q : List ObjRef) : QInst (fl4ReleaseDeadline (Z := Unit) q) := ⟨by unfold fl4ReleaseDeadline; qpres⟩
instance (timer : State Unit → Fl4TimerView) : QInst (fl4SetNextInterrupt (Z := Unit) timer) :=
  ⟨by unfold fl4SetNextInterrupt; qpres⟩
instance : QInst (tcbReleaseDequeue (Z := Unit)) := ⟨by unfold tcbReleaseDequeue; qpres⟩
instance : QInst (awaken (Z := Unit)) := ⟨by unfold awaken; qpres⟩
instance : QInst (checkDomainTime (Z := Unit)) := ⟨by unfold checkDomainTime; qpres⟩

instance (p : Option ObjRef) : QInst (ifConstantBandwidthRefillUnblockCheck (Z := Unit) p) :=
  ⟨by unfold ifConstantBandwidthRefillUnblockCheck; qpres⟩
instance : QInst (fl4CommitTime (Z := Unit)) := ⟨by unfold fl4CommitTime; qpres⟩
instance : QInst (fl4SwitchSchedContext (Z := Unit)) := ⟨by unfold fl4SwitchSchedContext; qpres⟩
instance (timer : State Unit → Fl4TimerView) : QInst (fl4ScAndTimer (Z := Unit) timer) :=
  ⟨by unfold fl4ScAndTimer; qpres⟩

/-- A spec step with a `QInst` instance keeps the domain schedule. -/
theorem domKeep_ofQA {α : Type} (m : SMonad Unit α) [h : QInst m] {σ τ : State Unit} {x : α}
    (e : m σ = ({(x, τ)}, False)) : DomKeepA σ τ :=
  (h.pres σ (x, τ) (by rw [e]; exact Set.mem_singleton _)).dom

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A scheduler-step word is off the domain-schedule words. -/
theorem stepW_domA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {b : U64} (h : SchedStepWA (st := st) Z m σ s b) : ¬ DomW (L.ksb s) b := by
  intro hd
  have hksz : ksSizeA = 788736 := rfl
  unfold DomW at hd
  rcases stepW_casesA H h with h | h | ⟨t, ht, t1, t2, -⟩
  · obtain ⟨c, hc, x, n, hx, ha⟩ := h
    have := (H.scp.out c hc x n hx _ ha).2
    omega
  · unfold SKsA at h; omega
  · have := H.tcb_ks ht
    omega

/-- (record edit #8b-B1) `NdOKA` across a scheduler frame whose spec step keeps the domain schedule; the scheduler
relation is taken at the pre state. -/
theorem NdOKA.keepF {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ σ' : State Unit}
    (N : NdOKA (st := st) s σ) (D : DomKeepA σ σ') (H : SchedSRN st Z m κ s σ)
    (F : MFrA (st := st) Z m s s' σ σ') : NdOKA (st := st) s' σ' :=
  N.keepS H D F.wr.1 F.wr.2.1 fun b hb hd => F.wr.2.2 b hb fun h => stepW_domA H (Or.inl h) hd

end

end Fl4ProofsA64.P3.Sched
