/-
P3 (AArch64, A64-P3 Stage 3, line chg): **the spec finaliser's body frame for endpoint / notification / reply caps, with
`ChKA`**. The `DelStepA` of these three kinds needs the whole-operation `ChKA` of `cancel_all_ipc`,
`cancel_all_signals`, `reply_remove` and `cancel_ipc` (`Stage3ChCancelA`, `Stage3ChReplyA`), which import the frames of
`Stage3DelFinIpcA` / `Stage3DelFinReplyA`; so the three `finBodySpec_*` theorems live here, after them. The side
conditions of the endpoint and notification kinds gain the blocked-waiter facts (`EpQBlkA`, `NtfnBlockedA`) that the
`ChKA` proofs read from the state relation.

No named premise.
-/
import Fl4ProofsA64.P3.Stage3ChCancelA
import Fl4ProofsA64.P3.Stage3ChReplyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Classical

noncomputable section

/-- The endpoint finaliser's side condition: no member of the cap's endpoint queue is the current thread. -/
def EpPrA (σ : State Unit) (c : capability.Cap) : Prop :=
  CurScA σ ∧ ∀ r b rs, absCapA c = .endpointCap r b rs → EpQNeA r σ ∧ EpQBlkA r σ

/-- The notification finaliser's side condition. -/
def NtfnPrA (σ : State Unit) (c : capability.Cap) : Prop :=
  CurScA σ ∧ ∀ r b rs, absCapA c = .notificationCap r b rs → NtfnQNeA r σ ∧
    ∀ y q, σ.kheap r = some (.notification y) → y.ntfnObj = .waitingNtfn q → ∀ t ∈ q, NtfnBlockedA σ t

theorem finBodySpec_epA {ct : ObjRef} {m : McState} : FinBodySpecCA fl4FinaliseCap .endpoint ct m EpPrA := by
  intro c ac d σ x σ' _ hP hk hac hmem
  have ea : ∃ r b rs, ac = .endpointCap r b rs := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, _, (show absCapA _ = ac from hac).symm⟩
  obtain ⟨r, b, rs, rfl⟩ := ea
  obtain ⟨hne, hblk⟩ := hP.2 r b rs (by
    rcases hac.eq_or_pt with e | ⟨_, _, _, e⟩
    · exact e.symm
    · cases e)
  change (x, σ') ∈ (NonDet.liftM (fun _ => (Cap.nullCap, Cap.nullCap))
    (NonDet.when (d = true) (cancelAllIpc (Z := Unit) r)) σ).1 at hmem
  obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 hmem
  have e3 : σ' = σ2 := (Prod.mk.inj h3).2
  subst e3
  unfold NonDet.when at h2
  split at h2
  · exact DelStepA.ofCancel hP.1 (PreO.refl σ) (cancelAllIpc_bodyA h2 hne) (cancelAllIpc_chA h2 hP.1 hne hblk)
  · have e : σ' = σ := (Prod.mk.inj h2).2
    rw [e]; exact (dlA_refl σ).step

theorem finBodySpec_ntfnA {ct : ObjRef} {m : McState} :
    FinBodySpecCA fl4FinaliseCap .notification ct m NtfnPrA := by
  intro c ac d σ x σ' _ hP hk hac hmem
  have ea : ∃ r b rs, ac = .notificationCap r b rs := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, _, (show absCapA _ = ac from hac).symm⟩
  obtain ⟨r, b, rs, rfl⟩ := ea
  obtain ⟨hne, hblk⟩ := hP.2 r b rs (by
    rcases hac.eq_or_pt with e | ⟨_, _, _, e⟩
    · exact e.symm
    · cases e)
  change (x, σ') ∈ (NonDet.liftM (fun _ => (Cap.nullCap, Cap.nullCap))
    (NonDet.when (d = true) (do
      schedContextMaybeUnbindNtfn (Z := Unit) r
      unbindMaybeNotification r
      cancelAllSignals r)) σ).1 at hmem
  obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 hmem
  have e3 : σ' = σ2 := (Prod.mk.inj h3).2
  subst e3
  unfold NonDet.when at h2
  split at h2
  · obtain ⟨a1, ha1, h2⟩ := mem_bindA.1 h2
    obtain ⟨a2, ha2, h2⟩ := mem_bindA.1 h2
    have k1 : DSkA σ a1.2 := schedContextMaybeUnbindNtfn_skA _ σ a1 ha1
    have k2 : DSkA a1.2 a2.2 := unbindMaybeNotification_skA _ a1.2 a2 ha2
    have hne2 : NtfnQNeA r a2.2 :=
      hne.unbinds (mem_bindA.2 ⟨a1, ha1, ha2⟩) (k2.cur.trans k1.cur)
    have kk : DSkA σ a2.2 := PreO.trans (R := DSkA) k1 k2
    have hcs : CurScA a2.2 := by
      obtain ⟨y, j, hy⟩ := hP.1
      obtain ⟨y2, h2', -⟩ := kk.sc y j hy
      exact ⟨y2, j, by rw [kk.csc]; exact h2'⟩
    have nk : NKeepA r σ a2.2 := unbinds_nkA r σ _ (mem_bindA.2 ⟨a1, ha1, ha2⟩)
    exact DelStepA.ofCancel hP.1 kk (cancelAllSignals_bodyA h2 hne2)
      (ChKA.trans kk.ch (cancelAllSignals_chA h2 hcs hne2 (ntfnBlk_nkeepA nk hblk)))
  · have e : σ' = σ := (Prod.mk.inj h2).2
    rw [e]; exact (dlA_refl σ).step

theorem finBodySpec_replyA {ct : ObjRef} {m : McState} :
    FinBodySpecA fl4FinaliseCap .reply ct m (fun σ => CurScA σ ∧ RlsRunA σ ∧ SActA σ) := by
  intro c ac d σ x σ' _ hP hk hac hmem
  have ea : ∃ r b, ac = .replyCap r b := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, (show absCapA _ = ac from hac).symm⟩
  obtain ⟨r, b, rfl⟩ := ea
  change (x, σ') ∈ (NonDet.liftM (fun _ => (Cap.nullCap, Cap.nullCap))
    (NonDet.when (d = true) (do
      let tptr ← getReplyTcb (Z := Unit) r
      match tptr with
      | none => return ()
      | some tp => do
        let state ← getThreadState tp
        match state with
        | .blockedOnReply r => replyRemove tp r
        | _ => cancelIpc tp)) σ).1 at hmem
  obtain ⟨⟨u, σ2⟩, h2, h3⟩ := mem_bindA.1 hmem
  have e3 : σ' = σ2 := (Prod.mk.inj h3).2
  subst e3
  suffices key : RvA σ σ' ∧ ChKA σ σ' from RvA.step hP.1 key.1 key.2
  unfold NonDet.when at h2
  split at h2
  · obtain ⟨a1, ha1, h2⟩ := mem_bindA.1 h2
    have g : PresR (@Eq (State Unit)) (getReplyTcb (Z := Unit) r) := by
      unfold getReplyTcb
      dsimp only [NonDet.liftM]
      refine PresR.bind (getReply_eqPresR _) (fun _ => ?_)
      eqpres
    have e1 : σ = a1.2 := g σ a1 ha1
    rw [← e1] at h2
    obtain ⟨o, s1⟩ := a1
    cases o with
    | none =>
      have e : σ' = σ := (Prod.mk.inj h2).2
      rw [e]; exact ⟨PreO.refl σ, ChKA.refl σ⟩
    | some tp =>
      obtain ⟨a2, ha2, h2⟩ := mem_bindA.1 h2
      have e2 : σ = a2.2 := threadGet_eqPres _ _ σ a2 ha2
      rw [← e2] at h2
      have hst : ∃ y, σ.kheap tp = some (.tcb y) ∧ a2.1 = y.tcbState := by
        unfold getThreadState threadGet at ha2
        obtain ⟨z, hz, ha3⟩ := mem_bindA.1 ha2
        change z ∈ (NonDet.assertOpt (getTcb (Z := Unit) tp σ) σ).1 at hz
        cases hg : getTcb (Z := Unit) tp σ with
        | none => rw [hg] at hz; exact absurd hz (Set.notMem_empty _)
        | some y =>
          rw [hg] at hz
          obtain rfl : z = (y, σ) := hz
          refine ⟨y, ?_, (Prod.mk.inj ha3).1⟩
          unfold getTcb readObject at hg
          cases hkh : σ.kheap tp with
          | none => rw [hkh] at hg; cases hg
          | some ko => rw [hkh] at hg; cases ko <;> simp at hg; rw [hg]
      obtain ⟨y, hy, es⟩ := hst
      obtain ⟨st, s2⟩ := a2
      dsimp only at es h2
      cases st with
      | blockedOnReply r' =>
        refine ⟨replyRemove_rvA tp r' σ _ h2 (fun hm => ?_) (fun ec => ?_), replyRemove_chA h2⟩
        rotate_left
        · obtain ⟨z, hz, hc⟩ := hP.2.2.f2
          rw [← ec, hy] at hz
          obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
          rw [← es] at hc
          rcases hc with h | h | h | h <;> cases h
        obtain ⟨z, hz, hr⟩ := hP.2.1 tp hm
        rw [hy] at hz
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
        rw [← es] at hr; cases hr
      | _ => exact ⟨cancelIpc_rvA tp σ _ h2, cancelIpc_chA h2⟩
  · have e : σ' = σ := (Prod.mk.inj h2).2
    rw [e]; exact ⟨PreO.refl σ, ChKA.refl σ⟩

end

end Fl4ProofsA64.P3.Sched
