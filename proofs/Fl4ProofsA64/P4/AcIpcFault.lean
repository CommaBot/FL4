/-
P4 (DESIGN.md §9), S3a, AArch64: **fault sends**: `sendIpc` (l4v's, which `handleFault` uses) on every endpoint state
without grant, and `handleFault` with its double-fault fall-back (l4v `handle_fault_integrity_autarch`,
`handle_fault_pas_refined`).

`SendDisp` lists the hypotheses per endpoint state, on the state the send starts from (for `handleFault`: after the
fault is recorded in the thread). Not covered: a handler cap with grant. No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcReply

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ0 σ σ' : State Z} {p : ObjRef} {B : Set ObjRef}

/-- **`sendIpc`** (l4v's, what `handleFault` calls) to a waiting receiver, without grant. -/
theorem sendIpc_recv_noGrant (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {block call cgr donate : Bool}
    {badge : Badge} {thread ep dest : ObjRef} {q : List ObjRef} {reply : Option ObjRef} {tc td : Tcb} {pl}
    (hep : σ.kheap ep = some (.endpoint (.recvEP (dest :: q))))
    (hd : σ.kheap dest = some (.tcb td)) (hst : td.tcbState = .blockedOnReceive ep reply pl)
    (H : SendHyp aag call false cgr donate thread ep dest reply tc td σ)
    (hal : td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)
    {x : Unit × State Z}
    (h : x ∈ ((sendIpc block call badge false cgr donate thread ep : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have k0 : SendK aag σ dest (recvB aag dest σ) σ := SendK.start hp hd
  unfold sendIpc at h
  obtain ⟨⟨e0, s0⟩, g1, g2⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint g1
  simp only at hk es
  rw [es] at g2
  rw [hep] at hk
  have ee : e0 = .recvEP (dest :: q) := by injection hk with a; injection a with b; exact b.symm
  rw [ee] at g2
  cases block <;> dsimp only at g2
  all_goals
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem g2
  obtain ⟨k1, keep1⟩ := k0.epDequeue hm H.send h1
  have hd1 : s1.kheap dest = some (.tcb td) := keep1 dest _ (fun _ e => by cases e) hd
  obtain ⟨⟨rs, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨t3, ht3, e3⟩ := threadGet_mem h3
  rw [hd1] at ht3
  cases ht3
  have ers : rs = .blockedOnReceive ep reply pl := (Prod.mk.inj e3).1.trans hst
  have es2 : s2 = s1 := (Prod.mk.inj e3).2
  rw [ers, es2] at h4
  dsimp only at h4
  have h6 : x ∈ ((doIpcTransfer thread (some ep) badge false dest >>= fun _ =>
      sendTail call false cgr donate thread dest reply : SMonad Z Unit) s1).1 := by
    first
      | exact h4
      | (obtain ⟨⟨rp, s3⟩, h5, h6⟩ := bind_mem h4
         have e5 : (rp, s3) = (reply, s1) := pure_mem h5
         rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at h6
         exact h6)
  obtain ⟨⟨u2, sT⟩, h7, h8⟩ := bind_mem h6
  have xf : ∃ σ1, FrameC s1 σ1 ∧ XferA dest (recvB aag dest σ) σ1 sT := by
    refine ipcXfer_noGrant (thread := thread) (ep := some ep) (badge := badge) (y := (u2, sT)) hd hd1 k1.pas hal hnw
      (fun s d buf => doFaultTransfer badge s d buf) (fun B s buf y hb hy => doFaultTransfer_xfer hb hy) ?_
    unfold doIpcTransfer at h7
    exact h7
  exact sendArm hm hd hst H k1 keep1 xf h8

/-- Hypotheses of a send without grant by the subject's `thread` on `ep`, whatever the endpoint's state. -/
structure SendDisp (aag : PASA L) (call cgr donate : Bool) (badge : Badge) (thread ep : ObjRef) (tc : Tcb)
    (σ : State Z) : Prop where
  own : aag.objAbs thread = aag.subject
  send : (aag.subject, .syncSend, aag.objAbs ep) ∈ aag.policy
  blockEdges : ∀ x ∈ tcbStToAuth (.blockedOnSend ep
      { senderBadge := badge, senderCanGrant := false, senderCanGrantReply := cgr, senderIsCall := call }),
    (aag.objAbs thread, x.2, aag.objAbs x.1) ∈ aag.policy
  waiting : ∀ dest q, σ.kheap ep = some (.endpoint (.recvEP (dest :: q))) → ∃ reply td pl,
    σ.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ep reply pl ∧
    SendHyp aag call false cgr donate thread ep dest reply tc td σ ∧
    td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
    (∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)

theorem sendIpc_noGrant (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {block call cgr donate : Bool}
    {badge : Badge} {thread ep : ObjRef} {tc : Tcb} (H : SendDisp aag call cgr donate badge thread ep tc σ)
    {x : Unit × State Z}
    (h : x ∈ ((sendIpc block call badge false cgr donate thread ep : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have h0 := h
  unfold sendIpc at h
  obtain ⟨⟨e0, s0⟩, g1, g2⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint g1
  simp only at hk es
  rw [es] at g2
  have blocked : x ∈ ((sendIpcBlocked thread ep badge false cgr call : SMonad Z Unit) σ).1 →
      Integrity aag σ x.2 ∧ PasRefined aag x.2 := fun hb =>
    sendIpcBlocked_iv hm thread ep badge false cgr call H.own ⟨aag.subject, rfl, H.send⟩ H.blockEdges σ hp x hb
  have idle : x ∈ ((pure () : SMonad Z Unit) σ).1 → Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
    intro hb
    rw [(Prod.mk.inj (pure_mem hb)).2]
    exact ⟨Integrity.refl _ _, hp⟩
  cases e0 with
  | idleEP =>
    cases block
    · exact idle g2
    · exact blocked g2
  | sendEP q =>
    cases block
    · exact idle g2
    · exact blocked g2
  | recvEP q =>
    cases q with
    | nil => cases block <;> exact absurd g2 (by simp [NonDet.fail])
    | cons dest q =>
      obtain ⟨reply, td, pl, hd, hst, HS, hal, hnw⟩ := H.waiting dest q hk
      exact sendIpc_recv_noGrant hm hp hk hd hst HS hal hnw h0

/-- **`handleFault`** of the subject's current thread, for a handler cap without grant, or none. -/
theorem handleFault_noGrant (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {thread : ObjRef} {ex : Fault}
    {tc : Tcb} (hown : aag.objAbs thread = aag.subject) (htc : σ.kheap thread = some (.tcb tc))
    (hcap : ∀ (c : Cap) (y : Cap × State Z), y ∈ ((getCap (getTcbFaultHandlerPtr thread) : SMonad Z Cap) σ).1 →
      y.1 = c → ∀ ref badge rights, c = .endpointCap ref badge rights → Rights.allowGrant ∉ rights ∧
        SendDisp aag false (decide (Rights.allowGrantReply ∈ rights)) (decide (tc.tcbSchedContext ≠ none))
          (capEpBadge c) thread (capEpPtr c) { tc with tcbFault := some ex }
          (updHeap σ thread (.tcb { tc with tcbFault := some ex })))
    {x : Unit × State Z} (h : x ∈ ((handleFault thread ex : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold handleFault at h
  obtain ⟨⟨slot, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : (slot, s1) = (getTcbFaultHandlerPtr thread, σ) := pure_mem h1
  rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at h2
  obtain ⟨⟨c, s2⟩, h3, h4⟩ := bind_mem h2
  have e3 : s2 = σ := (inferInstance : IsRO (getCap (Z := Z) (getTcbFaultHandlerPtr thread))).ro σ _ h3
  have C := hcap c (c, s2) h3 rfl
  rw [e3] at h4
  obtain ⟨⟨scOpt, s3⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨t5, ht5, e5⟩ := threadGet_mem h5
  rw [htc] at ht5
  cases ht5
  have esc : scOpt = tc.tcbSchedContext := (Prod.mk.inj e5).1
  have es3 : s3 = σ := (Prod.mk.inj e5).2
  rw [es3, esc] at h6
  obtain ⟨⟨has, s4⟩, h7, h8⟩ := bind_mem h6
  have k0 : SendK aag σ thread ∅ σ := SendK.start hp htc
  have done : ∀ s : State Z, Integrity aag σ s → PasRefined aag s → ∀ y : Unit × State Z,
      y ∈ ((NonDet.unless true (handleNoFault thread) >>= fun _ => pure () : SMonad Z Unit) s).1 →
      Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
    intro s hi hps y hy
    obtain ⟨⟨u, s5⟩, a1, a2⟩ := bind_mem hy
    have e5 : s5 = s := by
      unfold NonDet.unless at a1
      simp at a1
      exact (Prod.mk.inj (pure_mem a1)).2
    rw [(Prod.mk.inj (pure_mem a2)).2, e5]
    exact ⟨hi, hps⟩
  unfold sendFaultIpc at h7
  cases c with
  | nullCap =>
    have e7 : (has, s4) = (false, σ) := pure_mem h7
    rw [(Prod.mk.inj e7).1, (Prod.mk.inj e7).2] at h8
    obtain ⟨⟨u, s5⟩, a1, a2⟩ := bind_mem h8
    have a1' : (u, s5) ∈ ((setThreadState thread .inactive : SMonad Z Unit) σ).1 := by
      unfold NonDet.unless at a1
      simpa [handleNoFault] using a1
    obtain ⟨t6, ht6, k6, f6⟩ := k0.setState hm (st := .inactive) rfl a1' (fun e => absurd rfl e)
    rw [htc] at ht6
    cases ht6
    have h6t := f6.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
    rw [(Prod.mk.inj (pure_mem a2)).2]
    exact ⟨k6.close_own hm hown htc h6t (fun _ => rfl), k6.pas⟩
  | endpointCap ref badge rights =>
    dsimp only at h7
    obtain ⟨hng, HD⟩ := C ref badge rights rfl
    obtain ⟨⟨u1, s5⟩, a1, a2⟩ := bind_mem h7
    obtain ⟨t6, ht6, ex6⟩ := threadSet_mem a1
    rw [htc] at ht6
    cases ht6
    have es5 : s5 = updHeap σ thread (.tcb { tc with tcbFault := some ex }) := (Prod.mk.inj ex6).2
    have k5 : SendK aag σ thread ∅ s5 := by
      rw [es5]
      refine k0.write hm htc trivial trivial (fun _ => rfl) rfl ?_ (fun _ => ⟨_, rfl⟩) (fun hq => absurd rfl hq)
      exact PasRefined.of_tcbLink (p := thread) (t := tc) (t' := { tc with tcbFault := some ex }) hp htc rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (fun sc h => Or.inl h) (fun y hy => Or.inl hy) (fun _ _ _ _ => Or.inl rfl)
    have h5t : s5.kheap thread = some (.tcb { tc with tcbFault := some ex }) := by rw [es5, updHeap_eq]
    have i5 : Integrity aag σ s5 := k5.close_own hm hown htc h5t (fun _ => rfl)
    obtain ⟨⟨u2, s6⟩, a3, a4⟩ := bind_mem a2
    have hg : decide (Rights.allowGrant ∈ rights) = false := decide_eq_false hng
    rw [hg] at a3
    rw [← es5] at HD
    have R := sendIpc_noGrant hm k5.pas HD a3
    have e7 : (has, s4) = (true, s6) := pure_mem a4
    rw [(Prod.mk.inj e7).1, (Prod.mk.inj e7).2] at h8
    exact done s6 (Integrity.trans i5 R.1) R.2 x h8
  | _ => exact absurd h7 (by simp [NonDet.fail])

end

end Fl4ProofsA64.P4
