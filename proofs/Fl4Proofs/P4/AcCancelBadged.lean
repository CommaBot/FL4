/-
P4 (DESIGN.md §9), S2f, x86: **CNode CancelBadgedSends** (the badge-filtered twin of S2f's `cancelAllIpc`), and
the ownership of the slot that Revoke / Delete / CancelBadgedSends name (`decodeCnodeDest`).

A badged removal dequeues a sender, for which it is S2f's `removeAndRestartEpQueuedThread` (no Reply object to unlink),
so `restartEpWaiter_fin` / `restartEpWaiter_K` apply. The endpoint stays a send queue or idle throughout.
No [J]/[P]/[W] premises, no hooks.
-/
import Fl4Proofs.P4.AcFinIpc
import Fl4Proofs.P4.AcFinInvIpc
import Fl4Proofs.P4.AcFinInvSched
import Fl4Proofs.P4.AcFinSched
import Fl4Proofs.P4.AcTcbBase
import Fl4Proofs.P4.AcTcbNtfn

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ σp : State Unit} {t0 : ObjRef}

/-- A scheduler / queue / refill step leaves non-scheduling-context objects alone. -/
theorem FrameC.keep_obj {σ σ' : State Unit} (f : FrameC σ σ') {q : ObjRef} {ko : KernelObject} (h : σ.kheap q = some ko)
    (hn : ∀ s n, ko ≠ .schedContext s n) : σ'.kheap q = some ko := by
  rcases f.kheap q with e | ⟨sc, n, sc', a, _, _⟩
  · rw [e]; exact h
  · rw [h] at a; cases a; exact absurd rfl (hn sc n)

/-- The endpoint at `p` is not a receive queue. -/
def NotRecvEp (σ : State Unit) (p : ObjRef) : Prop :=
  ∀ y, σ.kheap p = some (.endpoint y) → ∀ q, y ≠ .recvEP q

theorem tcbEpDequeue_send {t p : ObjRef} (hn : NotRecvEp σ p) {x : Unit × State Unit}
    (h : x ∈ ((tcbEpDequeue t p : SMonad Unit Unit) σ).1) :
    ∃ q ep', σ.kheap p = some (.endpoint (.sendEP q)) ∧ t ∈ q ∧ x.2 = updHeap σ p (.endpoint ep') ∧
      ∀ q', ep' ≠ .recvEP q' := by
  unfold tcbEpDequeue at h
  obtain ⟨⟨ep, s0⟩, hg, d1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getEndpoint_mem hg
  dsimp only at hk es d1
  subst es
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨hmem, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at hmem d5
  obtain ⟨old, _, e1⟩ := setEndpoint_mem d5
  cases e1
  cases ep with
  | idleEP => simp [Endpoint.epQueue] at hmem
  | recvEP q => exact absurd rfl (hn _ hk q)
  | sendEP q =>
    refine ⟨q, _, hk, hmem, rfl, fun q' e => ?_⟩
    simp only [Endpoint.epQueue] at e
    split at e
    · cases e
    · simp [updateEpQueue] at e

theorem restartThreadIfNoFault_ep {t p : ObjRef} {y : Endpoint} (hk : σ.kheap p = some (.endpoint y))
    {x : Unit × State Unit} (h : x ∈ ((restartThreadIfNoFault t : SMonad Unit Unit) σ).1) :
    x.2.kheap p = some (.endpoint y) := by
  have sts : ∀ (st : ThreadState) (s : State Unit) (z : Unit × State Unit), s.kheap p = some (.endpoint y) →
      z ∈ ((setThreadState t st : SMonad Unit Unit) s).1 → z.2.kheap p = some (.endpoint y) := by
    intro st s z hs hz
    unfold setThreadState at hz
    obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem hz
    obtain ⟨tc, htc, e⟩ := threadSet_memT h1
    have h1' : s1.kheap p = some (.endpoint y) := by
      have e' : s1 = _ := (Prod.mk.inj e).2
      rw [e']
      have hne : p ≠ t := by
        rintro rfl
        rw [hs] at htc
        cases htc
      simpa [updHeap, Function.update_of_ne hne] using hs
    exact ((inferInstance : IsFC (setThreadStateAct (Z := Unit) t)).fc _ _ h2).keep_obj h1' (fun _ _ e => by cases e)
  unfold restartThreadIfNoFault at h
  obtain ⟨⟨f, s0⟩, hf, g⟩ := bind_mem h
  obtain ⟨_, -, e⟩ := threadGet_memT hf
  have es : s0 = σ := (Prod.mk.inj e).2
  rw [es] at g
  split at g
  · obtain ⟨⟨u1, s1⟩, h1, g1⟩ := bind_mem g
    have k1 := sts _ _ _ hk h1
    obtain ⟨⟨o, s2⟩, h2, g2⟩ := bind_mem g1
    unfold getTcbObjRef at h2
    obtain ⟨_, -, e2⟩ := threadGet_memT h2
    have es2 : s2 = s1 := (Prod.mk.inj e2).2
    rw [es2] at g2
    obtain ⟨⟨u3, s3⟩, h3, h4⟩ := bind_mem g2
    have k3 := ((inferInstance : IsFC (ifCondRefillUnblockCheck (Z := Unit) o (some false) (some true))).fc
      _ _ h3).keep_obj k1 (fun _ _ e => by cases e)
    exact ((inferInstance : IsFC (possibleSwitchTo (Z := Unit) t)).fc _ _ h4).keep_obj k3 (fun _ _ e => by cases e)
  · exact sts _ _ _ hk g

/-- One badged removal. -/
theorem removeBadged_step (hm : aag.mayEditReadyQueues) {t p : ObjRef} {badge : Badge} (hp : PasRefined aag σ)
    (ha : (aag.subject, Auth.reset, aag.objAbs p) ∈ aag.policy) (hK : FinK σ) (hnm : NamedEp σ p)
    (hn : NotRecvEp σ p) {x : Unit × State Unit}
    (h : x ∈ ((removeAndRestartBadgedThread t p badge : SMonad Unit Unit) σ).1) :
    (Integrity aag σ x.2 ∧ PasRefined aag x.2) ∧ FinK x.2 ∧ NamedEp x.2 p ∧ NotRecvEp x.2 p := by
  unfold removeAndRestartBadgedThread at h
  obtain ⟨⟨st, s0⟩, hst, g⟩ := bind_mem h
  unfold getThreadState at hst
  obtain ⟨tc, htc, e⟩ := threadGet_memT hst
  have es : s0 = σ := (Prod.mk.inj e).2
  have est : st = tc.tcbState := (Prod.mk.inj e).1
  rw [es] at g
  unfold NonDet.when at g
  split at g
  swap
  · have ex : x = ((), σ) := g
    rw [ex]
    exact ⟨⟨Integrity.refl _ _, hp⟩, hK, hnm, hn⟩
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem g
  obtain ⟨q, ep', hk, hmem, hs1, hnr⟩ := tcbEpDequeue_send hn h1
  dsimp only at hs1
  obtain ⟨y0, hy0, hq0⟩ := hK.ofEp hnm
  rw [hk] at hy0
  cases hy0
  obtain ⟨tc', htc', hts⟩ := hq0 t hmem
  rw [htc] at htc'
  cases htc'
  obtain ⟨d, hd⟩ := hts
  have hne : t ≠ p := by
    rintro rfl
    rw [hk] at htc
    cases htc
  have htc1 : s1.kheap t = some (.tcb tc) := by
    rw [hs1]
    simpa [updHeap, Function.update_of_ne hne] using htc
  have hep : x ∈ ((removeAndRestartEpQueuedThread t p : SMonad Unit Unit) σ).1 := by
    unfold removeAndRestartEpQueuedThread
    refine ⟨(u1, s1), h1, ?_⟩
    refine ⟨(tc.tcbState, s1), ?_, ?_⟩
    · have g1 : getTcb t s1 = some tc := getTcb_eq.mpr htc1
      refine ⟨(tc, s1), ?_, rfl⟩
      unfold NonDet.getsThe
      simp [g1, NonDet.assertOpt, NonDet.pure]
    · have hr : isBlockedOnReceive tc.tcbState = False := by
        rw [hd]
        exact eq_false (fun ⟨_, _, _, e⟩ => by cases e)
      refine ⟨(none, s1), ?_, ⟨((), s1), rfl, h2⟩⟩
      simp only [hr, if_false]
      rfl
  have R := restartEpWaiter_fin (finSched_of_mayEdit hm) (replyCancelStep aag) hp ha
    (fun y hy u hu => by
      rw [hk] at hy
      cases hy
      obtain ⟨w, hw, hs⟩ := hq0 u hu
      obtain ⟨d', hd'⟩ := hs
      exact ⟨w.tcbState, by simp [tcbStates, tcbOf, hw], by rw [hd']; rfl⟩) hep
  have K := restartEpWaiter_K schedKeepK hK hnm hep
  refine ⟨⟨R.1, R.2.1⟩, K.1, hnm.mono K.2, fun y hy q' e => ?_⟩
  have k1 : s1.kheap p = some (.endpoint ep') := by rw [hs1]; simp [updHeap]
  rw [restartThreadIfNoFault_ep k1 h2] at hy
  cases hy
  exact hnr q' e

/-- **`cancelBadgedSends`** of an endpoint the subject may `reset`. -/
theorem cancelBadgedSends_step (hm : aag.mayEditReadyQueues) {p : ObjRef} {badge : Badge} (hp : PasRefined aag σ)
    (ha : (aag.subject, Auth.reset, aag.objAbs p) ∈ aag.policy) (hK : FinK σ) (hnm : NamedEp σ p)
    {x : Unit × State Unit} (h : x ∈ ((cancelBadgedSends p badge : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold cancelBadgedSends at h
  obtain ⟨⟨ep, s0⟩, hg, h1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getEndpoint_mem hg
  dsimp only at hk es h1
  subst es
  cases ep with
  | idleEP =>
    have e : x = ((), s0) := h1
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩
  | recvEP q =>
    have e : x = ((), s0) := h1
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩
  | sendEP q =>
    have loop : ∀ (l : List ObjRef) (s : State Unit) (y : Unit × State Unit), PasRefined aag s → FinK s →
        NamedEp s p → NotRecvEp s p →
        y ∈ ((NonDet.mapMx (fun t => removeAndRestartBadgedThread t p badge) l : SMonad Unit Unit) s).1 →
        Integrity aag s y.2 ∧ PasRefined aag y.2 := by
      intro l
      induction l with
      | nil =>
        intro s y hps _ _ _ hy
        have e : y = ((), s) := hy
        rw [e]; exact ⟨Integrity.refl _ _, hps⟩
      | cons a rest ih =>
        intro s y hps hks hns hnr hy
        obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem (show y ∈ ((removeAndRestartBadgedThread a p badge >>= fun _ =>
          NonDet.mapMx (fun t => removeAndRestartBadgedThread t p badge) rest : SMonad Unit Unit) s).1 from hy)
        obtain ⟨⟨I1, P1⟩, K1, N1, R1⟩ := removeBadged_step hm hps ha hks hns hnr h1
        obtain ⟨I2, P2⟩ := ih s1 y P1 K1 N1 R1 h2
        exact ⟨Integrity.trans I1 I2, P2⟩
    obtain ⟨⟨u, s1⟩, h2, h3⟩ := bind_mem h1
    have hnr : NotRecvEp s0 p := fun y hy q' e => by
      rw [hk] at hy
      cases hy
      cases e
    obtain ⟨I1, P1⟩ := loop _ _ _ hp hK hnm hnr h2
    obtain ⟨I2, P2, -, -⟩ := (finSched_of_mayEdit (Z := Unit) hm).resched _ P1 x h3
    exact ⟨Integrity.trans I1 I2, P2⟩

end

end Fl4Proofs.P4
