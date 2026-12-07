/-
P4 (DESIGN.md §9), S2f, AArch64: **the final scheduling-context-cap arm** of `fl4FinaliseCap` at `FinK''`: the five
unbindings (`schedContextUnbindAllTcbs`, `…Ntfn`, `…Reply`, `…YieldFrom`, `schedContextSetInactive`) of a context the
subject holds a `control` cap to (so it owns it, `PolicyWf`). The notification back link and the yield link come from
`Links` at the intermediate states; the yielder's write is `completeYieldTo_fin` (S0 delta 4c's `tcbCompleteYieldTo`,
authority `(sc, schedBind, t)` from delta 5's `scYieldFrom` edge). No premise beyond `aag.mayEditReadyQueues`.
-/
import Fl4ProofsA64.P4.AcFinScArm
import Fl4ProofsA64.P4.AcFinYield
import Fl4ProofsA64.P4.AcFinKpp

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- **`schedContextUnbindYieldFrom`** of a context of the subject whose yielder links back (`Links.yl`). -/
theorem schedContextUnbindYieldFrom_fin (hm : aag.mayEditReadyQueues) {σ : State Unit} {sc : ObjRef}
    {x : Unit × State Unit} (hp : PasRefined aag σ) (hown : aag.objAbs sc = aag.subject)
    (hyl : ∀ y k t, σ.kheap sc = some (.schedContext y k) → y.scYieldFrom = some t →
      ∃ tc, σ.kheap t = some (.tcb tc) ∧ tc.tcbYieldTo = some sc)
    (h : x ∈ ((schedContextUnbindYieldFrom sc : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold schedContextUnbindYieldFrom at h
  obtain ⟨⟨s', σ1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨n, hk, e⟩ := getSchedContext_mem h1
  have e1 : σ1 = σ := e
  dsimp only at h2
  rw [e1] at h2
  cases ho : s'.scYieldFrom with
  | none =>
    rw [ho] at h2
    have e2 : x = ((), σ) := h2
    rw [e2]; exact ⟨Integrity.refl _ _, hp⟩
  | some t =>
    rw [ho] at h2
    obtain ⟨tc, htc, hty⟩ := hyl s' n t hk ho
    have hbs : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy := by rw [hown]; exact hp.wf.2.1 _
    have hbt : (aag.objAbs sc, Auth.schedBind, aag.objAbs t) ∈ aag.policy :=
      hp.objs _ _ _ (.scYieldFrom sc t ⟨s', n, hk, ho⟩)
    exact completeYieldTo_fin hm hp hbs hbt (Or.inl hown)
      (fun tc' h' => by rw [htc] at h'; cases h'; exact hty) h2

/-- **The final scheduling-context-cap arm** at `FinK''`. -/
theorem schedContextArm_finK'' (hm : aag.mayEditReadyQueues) (sc : ObjRef) (n : Nat) :
    FinalArm aag FinK'' (.schedContextCap sc n) := by
  intro σ slot hp hk hh hc ho _ x hx
  have K' := finaliseCap_K'' hk hh hc (fun _ e => by cases e) hx
  have hedge : (aag.subject, Auth.control, aag.objAbs sc) ∈ aag.policy := by
    have := hp.objs _ _ _ (.caps slot _ sc .control hc (by simp [objRefsAc, objRefs]) (by simp [capAuthConferred]))
    rwa [ho] at this
  have hown : aag.objAbs sc = aag.subject := (hp.wf.1 _ hedge).symm
  have hne : sc ≠ idleScPtr := hk.links.noIdleSc sc n ⟨slot, hh, hc⟩
  have wh : ∀ (m : SMonad Unit Unit) (s : State Unit) (y : Unit × State Unit),
      y ∈ ((NonDet.when true m : SMonad Unit Unit) s).1 → y ∈ (m s).1 := fun m s y h => by
    unfold NonDet.when at h; rwa [if_pos rfl] at h
  have hx' : x ∈ ((finaliseCap (.schedContextCap sc n) true : SMonad Unit (Cap × Cap)) σ).1 := hx
  unfold finaliseCap at hx'
  obtain ⟨⟨u1, s1⟩, w1, g1⟩ := bind_mem hx'
  obtain ⟨⟨u2, s2⟩, w2, g2⟩ := bind_mem g1
  obtain ⟨⟨u3, s3⟩, w3, g3⟩ := bind_mem g2
  obtain ⟨⟨u4, s4⟩, w4, g4⟩ := bind_mem g3
  obtain ⟨⟨u5, s5⟩, w5, g5⟩ := bind_mem g4
  have e := pure_mem g5
  subst e
  have w1' := wh _ _ _ w1
  have w2' := wh _ _ _ w2
  have w3' := wh _ _ _ w3
  have w4' := wh _ _ _ w4
  have w5' := wh _ _ _ w5
  suffices hIP : Integrity aag σ s5 ∧ PasRefined aag s5 from
    ⟨hIP.1, hIP.2, K', Or.inl rfl, CapPolicyOk.nullCap _ _, CleanupOk.null⟩
  have L1 : Links s1 := hk.links.of_KL (KL.ofKB (KB.schedContextUnbindAllTcbs schedKeepB sc)) w1'
  have L2 : Links s2 := L1.unbindNtfn hne w2'
  have L3 : Links s3 := L2.of_KL (KL.ofKB (KB.schedContextUnbindReply sc)) w3'
  obtain ⟨I1, P1⟩ := schedContextUnbindAllTcbs_fin hm hp hown w1'
  obtain ⟨I2, P2⟩ := schedContextUnbindNtfn_fin P1 hown
    (fun y k n' hy hn => L1.scNtfn sc y k n' hy hne hn) w2'
  obtain ⟨I3, P3, -⟩ := schedContextUnbindReply_pik hp.wf hown s2 P2 _ w3'
  obtain ⟨I4, P4⟩ := schedContextUnbindYieldFrom_fin hm P3 hown
    (fun y k t hy hs => L3.yl.yFwd sc y k t hy hs) w4'
  obtain ⟨I5, P5⟩ := schedContextSetInactive_fin P4 hown w5'
  exact ⟨Integrity.trans I1 (Integrity.trans I2 (Integrity.trans I3 (Integrity.trans I4 I5))), P5⟩

end

end Fl4ProofsA64.P4
