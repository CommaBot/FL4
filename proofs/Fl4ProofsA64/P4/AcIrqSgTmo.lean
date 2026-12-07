/-
P4 (DESIGN.md §9), S1/S2f, AArch64: **`fl4HandleTimeout` is an `SgKeep` step** (`P4/AcIrqSgOp`, `P4/AcIrqSgPrim`). The fault is
written to the sender `c`; the send then either blocks `c` on the handler endpoint (`SgKeep c c`), or hands the fault message to the
receiver `dest` at the head of the queue (`SgKeep c dest`; `dest` is blocked on receive, so not on a notification). The message
transfer is a fault message (`fl4DoFaultTransfer`), whose buffer facts come from the receiver's TCB at the start (`TmoHyp`).
No [J]/[P]/[W]/[S] premises.
-/
import Fl4ProofsA64.P4.AcIrqSgPrim
import Fl4ProofsA64.P4.AcIpcTmoOwn
import Fl4ProofsA64.P4.AcFinInvIpc
import Fl4ProofsA64.P4.AcCsMon

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {a b : ObjRef}

/-- The endpoint dequeue leaves every non-endpoint object alone. -/
theorem tcbEpDequeue_keep {t p : ObjRef} {σ : State Unit} {x : Unit × State Unit}
    (h : x ∈ ((tcbEpDequeue t p : SMonad Unit Unit) σ).1) {q : ObjRef} {ko : KernelObject}
    (hn : ∀ e, ko ≠ .endpoint e) (hk : σ.kheap q = some ko) : x.2.kheap q = some ko := by
  unfold tcbEpDequeue at h
  obtain ⟨⟨ep, s0⟩, hg, d1⟩ := bind_mem h
  obtain ⟨hk0, es⟩ := getEndpoint_mem hg
  dsimp only at hk0 es d1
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
  obtain ⟨old, hold, e6⟩ := setEndpoint_mem d5
  have hq : q ≠ p := by
    rintro rfl
    rw [hold] at hk
    exact hn _ (Option.some.inj hk).symm
  subst e6
  show (updHeap _ _ _).kheap q = _
  rw [updHeap_ne hq]
  exact hk

/-- A fault message's transfer: the receiver's registers only. -/
theorem SgKeep.of_xfer {recv : ObjRef} {B : Set ObjRef} {σ σ' : State Z} (x : XferA recv B σ σ') :
    SgKeep a b σ σ' := by
  rcases x.heap with h | ⟨t, regs, hk, h⟩
  · refine ⟨fun p y => ?_, capsOfState_of_kheap h, x.irqNode, x.arch, fun t x' hx => ⟨x', ?_, rfl, fun _ _ => rfl⟩,
      fun t x' hx => ⟨x', ?_, rfl⟩⟩
    · rw [h]
    · rw [h]; exact hx
    · rwa [h] at hx
  · exact SgKeep.of_upd_tcb hk h x.irqNode x.arch rfl rfl (Or.inr (Or.inr rfl))

/-- The transfer of a fault message to a receiver with an aligned buffer and a non-wrapping frame cap. -/
theorem xferG_sg {L : Type} (aag : PASA L) {c dest ref : ObjRef} {badge : Badge} {g : Bool} {s1 : State Z} {tcf td : Tcb}
    (hc : s1.kheap c = some (.tcb tcf)) (hf : tcf.tcbFault ≠ none) (hd : s1.kheap dest = some (.tcb td))
    (hal : td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)
    {x : Unit × State Z} (h : x ∈ ((xferG fl4DoFaultTransfer c (some ref) badge g dest : SMonad Z Unit) s1).1) :
    SgKeep a b s1 x.2 := by
  unfold xferG at h
  obtain ⟨⟨rbuf, a1⟩, b1, c1⟩ := bind_mem h
  obtain ⟨ea, hbuf⟩ := lookupIpcBuffer_recv' (aag := aag) b1 hd hal hnw
  simp only at ea hbuf
  rw [ea] at c1
  obtain ⟨⟨fault, a2⟩, b2, c2⟩ := bind_mem c1
  obtain ⟨t', ht', e'⟩ := threadGet_memT b2
  rw [hc] at ht'
  cases ht'
  have ef : fault = tcf.tcbFault := (Prod.mk.inj e').1
  have ea2 : a2 = s1 := (Prod.mk.inj e').2
  rw [ea2] at c2
  cases fault with
  | none => exact absurd ef.symm hf
  | some f =>
    obtain ⟨σ1, F, X⟩ := fl4DoFaultTransfer_xfer (B := Set.univ)
      (fun bb hb => ⟨(hbuf bb hb).1, fun _ _ => Set.mem_univ _⟩) c2
    exact (SgKeep.of_frameC F).trans (SgKeep.of_xfer X)

theorem SgOp.maybeM {f : ObjRef → SMonad Z Unit} (hf : ∀ r, SgOp a b (f r)) (o : Option ObjRef) :
    SgOp a b (NonDet.maybeM f o) := by
  cases o with
  | none => exact SgOp.pure ()
  | some r => exact hf r

/-- What a send does after the transfer is an `SgKeep` step between the sender and the receiver. -/
theorem sendTail_sg (call cg cgr donate : Bool) (thread dest : ObjRef) (reply : Option ObjRef) :
    SgOp thread dest (sendTail call cg cgr donate thread dest reply : SMonad Z Unit) := by
  have rest : SgOp thread dest (do
      setThreadState dest .running
      let destSc ← getTcbObjRef Tcb.tcbSchedContext dest
      ifSporadicCurScTestRefillUnblockCheck destSc
      possibleSwitchTo dest : SMonad Z Unit) :=
    SgOp.bind (sgOp_setThreadState _ _ (Or.inr rfl)) fun _ => SgOp.bind SgOp.of_fc fun _ =>
      SgOp.bind SgOp.of_fc fun _ => SgOp.of_fc
  unfold sendTail
  refine SgOp.bind (SgOp.maybeM (fun r => sgOp_replyUnlinkTcb _ _ (Or.inr rfl)) _) fun _ =>
    SgOp.bind SgOp.of_fc fun _ => SgOp.bind SgOp.of_ro fun _ => ?_
  dsimp only
  split
  · split
    · exact SgOp.bind (sgOp_replyPush _ _ _ _ (Or.inl rfl)) fun _ => rest
    · exact SgOp.bind (sgOp_setThreadState _ _ (Or.inl rfl)) fun _ => rest
  · exact SgOp.bind (SgOp.when (SgOp.bind SgOp.of_fc fun _ => sgOp_schedContextDonate _ _)) fun _ => rest

/-- **The fault send** `sendG fl4DoFaultTransfer` of a thread with a fault, on an endpoint with a waiting receiver. -/
theorem sendG_sg {L : Type} (aag : PASA L) {c ref : ObjRef} {badge : Badge} {cg cgr : Bool} {s : State Unit} {tcf : Tcb}
    (hc : s.kheap c = some (.tcb tcf)) (hf : tcf.tcbFault ≠ none)
    (hnr : ∀ ep r pl, tcf.tcbState ≠ .blockedOnReceive ep r pl)
    (hw : ∀ dest q, s.kheap ref = some (.endpoint (.recvEP (dest :: q))) → ∃ reply td pl,
      s.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ref reply pl ∧
      td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
      (∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
        p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64))
    {x : Unit × State Unit}
    (h : x ∈ ((sendG fl4DoFaultTransfer true false badge cg cgr false c ref : SMonad Unit Unit) s).1) :
    ∃ b, SgKeep c b s x.2 ∧ (b = c ∨ ∃ td ep r pl, s.kheap b = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ep r pl) := by
  unfold sendG at h
  obtain ⟨⟨e0, s0⟩, g1, g2⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint g1
  simp only at hk es
  rw [es] at g2
  cases e0 with
  | idleEP => exact ⟨c, sgOp_sendIpcBlocked (a := c) (b := c) c ref badge _ _ _ (Or.inl rfl) s x g2, Or.inl rfl⟩
  | sendEP q => exact ⟨c, sgOp_sendIpcBlocked (a := c) (b := c) c ref badge _ _ _ (Or.inl rfl) s x g2, Or.inl rfl⟩
  | recvEP l =>
    cases l with
    | nil => simp [NonDet.fail] at g2
    | cons dest q =>
      obtain ⟨reply, td, pl, hd, hst, hal, hnw⟩ := hw dest q hk
      have hcd : c ≠ dest := by
        intro e
        rw [← e, hc] at hd
        cases hd
        exact hnr _ _ _ hst
      dsimp only at g2
      obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem g2
      have k1 := sgOp_tcbEpDequeue (a := c) (b := dest) dest ref s _ h1
      have hc1 := tcbEpDequeue_keep h1 (fun _ e => by cases e) hc
      have hd1 := tcbEpDequeue_keep h1 (fun _ e => by cases e) hd
      obtain ⟨⟨rs, s2⟩, h3, h4⟩ := bind_mem h2
      obtain ⟨t3, ht3, e3⟩ := threadGet_memT h3
      rw [hd1] at ht3
      cases ht3
      have ers : rs = .blockedOnReceive ref reply pl := (Prod.mk.inj e3).1.trans hst
      have es2 : s2 = s1 := (Prod.mk.inj e3).2
      rw [ers, es2] at h4
      dsimp only at h4
      have h6 : x ∈ ((xferG fl4DoFaultTransfer c (some ref) badge cg dest >>= fun _ =>
          sendTail false cg cgr false c dest reply : SMonad Unit Unit) s1).1 := by
        first
          | exact h4
          | (obtain ⟨⟨rp, s3⟩, h5, h6⟩ := bind_mem h4
             have e5 : (rp, s3) = (reply, s1) := pure_mem h5
             rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at h6
             exact h6)
      obtain ⟨⟨u2, sT⟩, h7, h8⟩ := bind_mem h6
      have k2 : SgKeep c dest s1 sT := xferG_sg aag hc1 hf hd1 hal hnw h7
      have k3 := sendTail_sg false cg cgr false c dest reply sT x h8
      exact ⟨dest, (k1.trans k2).trans k3, Or.inr ⟨td, ref, reply, pl, hd, hst⟩⟩

/-- **`fl4HandleTimeout`** of a thread that is not blocked on a notification: an `SgKeep` step from the thread to `b`, neither blocked
on a notification at the start. -/
theorem fl4HandleTimeout_sg {L : Type} (aag : PASA L) {σ : State Unit} {c : ObjRef} {ex : Fault} {tc : Tcb}
    (H : TmoHyp c tc σ) (hfree : ∀ n, tc.tcbState ≠ .blockedOnNotification n) {x : Unit × State Unit}
    (h : x ∈ ((fl4HandleTimeout c ex : SMonad Unit Unit) σ).1) : ∃ b, SgKeep c b σ x.2 ∧ SgFree c b σ := by
  have htc := H.thr
  have hcs0 : capsOfState σ (getTcbTimeoutHandlerPtr c) = some tc.tcbTimeoutHandler := capsOfState_timeout htc
  unfold fl4HandleTimeout at h
  obtain ⟨⟨valid, s1⟩, h1, h2⟩ := bind_mem h
  have hv1 : valid = isEpCap tc.tcbTimeoutHandler ∧ s1 = σ := by
    unfold isValidTimeoutHandler at h1
    obtain ⟨⟨sl, s0⟩, g1, g2⟩ := bind_mem h1
    have e1 : (sl, s0) = (getTcbTimeoutHandlerPtr c, σ) := pure_mem g1
    rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at g2
    obtain ⟨⟨cp, s00⟩, g3, g4⟩ := bind_mem g2
    have g := getCap_memC g3
    have e4 : (valid, s1) = (isEpCap cp, s00) := pure_mem g4
    have ecp : cp = tc.tcbTimeoutHandler := Option.some.inj (g.1.symm.trans hcs0)
    exact ⟨(Prod.mk.inj e4).1.trans (by rw [ecp]), (Prod.mk.inj e4).2.trans g.2⟩
  obtain ⟨ev, e1⟩ := hv1
  rw [e1] at h2
  obtain ⟨⟨u, s2⟩, a1, a2⟩ := bind_mem h2
  have av := assert_memS a1
  have hvalid : isEpCap tc.tcbTimeoutHandler = true := by rw [← ev]; exact av.1
  have es2 : s2 = σ := (Prod.mk.inj av.2).2
  rw [es2] at a2
  obtain ⟨⟨slot, s3⟩, a3, a4⟩ := bind_mem a2
  have e3 : (slot, s3) = (getTcbTimeoutHandlerPtr c, σ) := pure_mem a3
  rw [(Prod.mk.inj e3).1, (Prod.mk.inj e3).2] at a4
  obtain ⟨⟨cp, s4⟩, a5, a6⟩ := bind_mem a4
  have g5 := getCap_memC a5
  have es4 : s4 = σ := g5.2
  have ecp : cp = tc.tcbTimeoutHandler := Option.some.inj (g5.1.symm.trans hcs0)
  rw [es4] at a6
  obtain ⟨⟨hb, s5⟩, a7, a8⟩ := bind_mem a6
  rw [ecp] at a7
  unfold fl4SendFaultIpc at a7
  cases hth : tc.tcbTimeoutHandler with
  | endpointCap ref badge rights =>
    rw [hth] at a7
    dsimp only at a7
    obtain ⟨⟨u1, s6⟩, b1, b2⟩ := bind_mem a7
    obtain ⟨t6, ht6, ex6⟩ := threadSet_memT b1
    rw [htc] at ht6
    cases ht6
    have es5 : s6 = updHeap σ c (.tcb { tc with tcbFault := some ex }) := (Prod.mk.inj ex6).2
    have h5t : s6.kheap c = some (.tcb { tc with tcbFault := some ex }) := by rw [es5, updHeap_eq]
    obtain ⟨⟨u2, s7⟩, c1, c2⟩ := bind_mem b2
    rw [fl4SendIpc_eqG] at c1
    obtain ⟨b', k1, hb'⟩ := sendG_sg aag h5t (by simp) (fun ep r pl => H.notRecv ep r pl)
      (fun dest q hep => by
        have hep' : s6.kheap ref = some (.endpoint (.recvEP (dest :: q))) := hep
        have hne : ref ≠ c := by
          intro e'
          rw [e', h5t] at hep'
          cases hep'
        rw [es5, updHeap_ne hne] at hep'
        obtain ⟨reply, td, pl, hd, hst, hal, hnw⟩ := H.waiting ref badge rights hth dest q hep'
        have hnd : dest ≠ c := by
          intro e'
          rw [e', htc] at hd
          cases hd
          exact H.notRecv _ _ _ hst
        exact ⟨reply, td, pl, by rw [es5, updHeap_ne hnd]; exact hd, hst, hal, hnw⟩) c1
    have k0 : SgKeep c b' σ s6 := by
      rw [es5]
      exact SgKeep.of_upd_tcb htc rfl rfl rfl rfl rfl (Or.inl rfl)
    have e7 : (hb, s5) = (true, s7) := pure_mem c2
    have e8 : x.2 = s7 := by
      rw [(Prod.mk.inj (pure_mem a8)).2]
      exact (Prod.mk.inj e7).2
    refine ⟨b', by rw [e8]; exact k0.trans k1, ?_⟩
    intro t tc' n ht hk hn
    rcases ht with ht | ht
    · subst ht; rw [htc] at hk; cases hk; exact hfree n hn
    · subst ht
      rcases hb' with e | ⟨td, ep, r, pl, hd, hst⟩
      · rw [e, htc] at hk; cases hk; exact hfree n hn
      · have hne : t ≠ c := by
          intro e'
          rw [e', h5t] at hd
          cases hd
          exact H.notRecv _ _ _ hst
        rw [es5, updHeap_ne hne] at hd
        rw [hd] at hk
        cases hk
        rw [hst] at hn
        cases hn
  | _ =>
    rw [hth] at hvalid
    simp [isEpCap] at hvalid

end

end Fl4ProofsA64.P4
