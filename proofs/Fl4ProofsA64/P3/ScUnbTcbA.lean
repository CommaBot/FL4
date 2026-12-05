/-
P3 (AArch64): SC unbinding after queue removal. Mirrors x86
`ScUnbind.InvBut.unbound` and reuses A64 `SchedSRA.unbindA`.
The spec-only state replacement in the proof is on a TCB in neither queue.
It lets the state-free relation reuse the existing unbind lemma during the
brief interval in which this TCB can still have an unreleased SC.
No named premises.
-/
import Fl4ProofsA64.P3.ScRelRmA
import Fl4ProofsA64.P3.ScPopDonA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section Spec
open Fl4SpecA64

private def tcbStateSt (σ : State Unit) (p : ObjRef) (x : Tcb) (ts : ThreadState) : State Unit :=
  updKSc σ p (.tcb { x with tcbState := ts })

private theorem tcbStateSt_step {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (ts : ThreadState) : SStepA σ (tcbStateSt σ p x ts) := by
  let σ' := tcbStateSt σ p x ts
  have hhere : σ'.kheap p = some (.tcb { x with tcbState := ts }) := by simp [σ', tcbStateSt]
  have hfar : ∀ q, q ≠ p → σ'.kheap q = σ.kheap q := fun q hq => by simp [σ', tcbStateSt, hq]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, fun q y n hq => ?_, fun q y hq => ?_,
    fun q y n hq => ?_, fun q y hq => ?_, fun q y hq => ?_⟩
  · exact hfar _ (fun e => by rw [e, hk] at hq; cases hq)
  · by_cases e : q = p
    · subst q
      rw [hk] at hq
      cases hq
      exact ⟨_, hhere, rfl, rfl, rfl⟩
    · exact ⟨y, (hfar _ e).trans hq, rfl, rfl, rfl⟩
  · exact (hfar q (fun e => by rw [e, hhere] at hq; cases hq)).symm
  · by_cases e : q = p
    · exact ⟨x, e.symm ▸ hk⟩
    · exact ⟨y, (hfar _ e).symm.trans hq⟩
  · have hq' := hfar q (fun e => by rw [e, hhere] at hq; cases hq)
    exact ⟨y, hq'.symm.trans hq, rfl⟩

private theorem tcbStateSt_run {σ : State Unit} {p : ObjRef} {x : Tcb} (ts : ThreadState) (h : RunQA σ)
    (hnq : ∀ d q, p ∉ σ.readyQueues d q) (hnr : p ∉ σ.releaseQueue) : RunQA (tcbStateSt σ p x ts) := by
  have keep : ∀ q, q ≠ p → (tcbStateSt σ p x ts).kheap q = σ.kheap q := by
    intro q hq
    simp [tcbStateSt, hq]
  refine ⟨fun d q u hu => ?_, fun u hu => ?_⟩
  · rw [keep u (fun e => hnq d q (e ▸ hu))]
    exact h.1 d q u hu
  · rw [keep u (fun e => hnr (e ▸ hu))]
    exact h.2 u hu

private theorem tcbStateSt_rdEx {σ : State Unit} {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x))
    (ts : ThreadState) (h : RdExA σ p) : RdExA (tcbStateSt σ p x ts) p := by
  intro u y hn hy hc
  have h0 : σ.kheap u = some (.tcb y) := by simpa [tcbStateSt, hn] using hy
  exact (h u y hn h0 hc).step (tcbStateSt_step hk ts) h0

end Spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A spec-only step on the parts of an object outside the scheduler relation. -/
private theorem SchedSRN.specStep {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ σ' : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (hS : SStepA σ σ') (hRun : RunQA σ') :
    SchedSRN st Z m κ s σ' := by
  have hkc : ∀ c ∈ Z.C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c) := by
    intro c hc
    obtain ⟨y, n, hk, -⟩ := H.scr.sc c hc
    exact hS.sc _ _ _ hk
  have hScr := H.scr.frame (s' := s) (fun _ _ _ => rfl) hkc
  refine H.rebuildG (Q' := Z.Q) (R' := Z.R) rfl rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) hScr (H.scp.of_kheap hkc) (fun t _ x hk => ?_) (fun t ht => ?_)
    H.rest.scMem ⟨hS.fix.curThread, hS.fix.curSc, hS.fix.idleThread, hS.fix.curTime, hS.fix.consumedTime, rfl,
      hS.fix.curDomain, hS.fix.domainTime⟩
    (hS.fix.reprogramTimer.trans H.rest.repr) (hS.act.trans H.sch.act) (fun u hu => H.actOn u (hS.act.symm ▸ hu))
    (H.inv.step hS) H.core (fun p hp => by rw [hS.rq]; exact H.rest.rq p hp)
    (fun d p hd => by rw [hS.rq]; exact H.rest.rqDom d p hd) (hS.rel.trans H.rest.rel) hRun (fun _ _ => rfl)
  · obtain ⟨y, hy, -, hd, hp⟩ := hS.tcb _ x hk
    exact ⟨y, hy, hd, hp⟩
  · obtain ⟨x, hx, hsc⟩ := H.sch.tcb t ht
    obtain ⟨y, hy, e, -⟩ := hS.tcb _ x hx
    exact ⟨y, hy, e.trans hsc⟩

set_option maxHeartbeats 1400000 in
/-- Clear both links after queue removal, restoring the released-or-queued condition.
This is the counterpart of x86 `InvBut.unbound` and the link writes in `unbind_tcb_refines`. -/
theorem SchedSRB.unbindRemovedA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {sc t : U64} (H : SchedSRB st Z m κ s σ (specPtr t))
    (hsc : sc ∈ Z.C) (ht : t ∈ Z.T) (hsc0 : sc ≠ 0#u64) (hts : L.mem s (scA t) = sc)
    (hnq : ∀ d p, specPtr t ∉ σ.readyQueues d p) (hnr : specPtr t ∉ σ.releaseQueue)
    {xs : Fl4SpecA64.SchedContext} {ns : Nat} {xt : Fl4SpecA64.Tcb}
    (hks : σ.kheap (scNameA m sc) = some (.schedContext xs ns)) (hkt : σ.kheap (specPtr t) = some (.tcb xt)) :
    let s' := L.wr (L.wr s (scA t) 0#u64) (scTcbA sc) 0#u64
    let σ' := unbStA σ (scNameA m sc) (specPtr t) xs ns xt
    SchedSRA st Z m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' := by
  let tptr := specPtr t
  let scptr := scNameA m sc
  let xt0 := { xt with tcbState := Fl4SpecA64.ThreadState.inactive }
  let σ0 := tcbStateSt σ tptr xt .inactive
  let s' := L.wr (L.wr s (scA t) 0#u64) (scTcbA sc) 0#u64
  let σ1 := unbStA σ0 scptr tptr xs ns xt0
  have hne : scptr ≠ tptr := by
    intro e
    change scNameA m sc = specPtr t at e
    rw [e, hkt] at hks
    cases hks
  have hk0 : σ0.kheap tptr = some (.tcb xt0) := by simp [σ0, tcbStateSt, xt0]
  have hks0 : σ0.kheap scptr = some (.schedContext xs ns) := by
    unfold σ0 tcbStateSt
    rw [updKSc_kheap, Function.update_of_ne hne]
    exact hks
  have hS0 := tcbStateSt_step hkt .inactive
  have hRd0 := tcbStateSt_rdEx hkt .inactive H.rdEx
  have Hr0 : SchedSRA st Z m κ s σ0 := ⟨H.toSchedSRN.specStep hS0 (tcbStateSt_run _ H.run hnq hnr), by
    intro u y hy hc
    by_cases e : u = tptr
    · subst u
      rw [hk0] at hy
      cases hy
      exfalso
      rcases hc with h | ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h⟩ <;>
        simp [xt0, Fl4SpecA64.runnable] at h
    · exact hRd0 u y e hy hc⟩
  obtain ⟨hw, H1⟩ := Hr0.unbindA hsc ht hsc0 hts hnr hks0 hk0
  have hk1 : σ1.kheap tptr = some (.tcb { xt0 with tcbSchedContext := none }) := by
    change (unbStA σ0 scptr tptr xs ns xt0).kheap tptr = _
    rw [unbStA_kheap hne, if_pos rfl]
  let σ2 := tcbStateSt σ1 tptr { xt0 with tcbSchedContext := none } xt.tcbState
  have hk2 : σ2.kheap tptr = some (.tcb { xt with tcbSchedContext := none }) := by
    simp [σ2, tcbStateSt, xt0]
  have hS2 := tcbStateSt_step hk1 xt.tcbState
  have H2 : SchedSRB st Z m κ s' σ2 tptr :=
    ⟨H1.toSchedSRN.specStep hS2 (tcbStateSt_run _ H1.run hnq hnr), tcbStateSt_rdEx hk1 _ (H1.toB tptr).rdEx⟩
  have hr2 : RelIfBoundSc σ2 tptr := by
    intro x p y n hx hscp
    rw [hk2] at hx
    cases hx
    cases hscp
  have he : σ2 = unbStA σ scptr tptr xs ns xt := by
    have hkEq : Function.update σ1.kheap tptr (some (.tcb { xt with tcbSchedContext := none })) =
        (unbStA σ scptr tptr xs ns xt).kheap := by
      funext p
      by_cases hp : p = tptr
      · subst p
        rw [Function.update_self, unbStA_kheap hne, if_pos rfl]
      · rw [Function.update_of_ne hp]
        change (unbStA σ0 scptr tptr xs ns xt0).kheap p = _
        rw [unbStA_kheap hne, unbStA_kheap hne, if_neg hp, if_neg hp]
        by_cases hnp : p = scptr
        · simp only [if_pos hnp]
        · simp only [if_neg hnp]
          unfold σ0 tcbStateSt
          rw [updKSc_kheap, Function.update_of_ne hp]
    change { σ with kheap := Function.update σ1.kheap tptr (some (.tcb { xt with tcbSchedContext := none })) } =
      { σ with kheap := (unbStA σ scptr tptr xs ns xt).kheap }
    rw [hkEq]
  have F := SKeepA.unb hne hks hkt
  exact ⟨he ▸ H2.toA hr2, ⟨hw.mono fun b hb => H.toSchedSRN.mwr_two hsc ht hb, F.1, F.2⟩⟩

end

end

end Fl4ProofsA64.P3.Sched
