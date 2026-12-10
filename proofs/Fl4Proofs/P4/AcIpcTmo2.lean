/-
P4 (DESIGN.md §9), S3a-β2, AArch64: **the delivery of a timeout fault to a handler that is already waiting.**

`sendG FT true false badge cg cgr false c ref` with the endpoint `ref` holding a receive queue `dest :: q'`, by the
caller `c` (not the subject) of a replied-to thread: the receiver `dest` is dequeued (`epVia`), the fault message is written
into its registers and buffer, its reserved Reply object is unlinked (`replyUnlinkRecvVia`) and linked to `c`
(`replyLinkVia`) or `c` is made inactive, and `dest` is made running (`tcbSendVia`, one composite step from its TCB at the
start of the delivery). `c` and `dest` are the two deferred threads of `SendK2`.

No [J]/[P]/[W] premises.
-/
import Fl4Proofs.P4.AcIpcSend2
import Fl4Proofs.P4.AcIpcSendG

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}
variable {σ0 σb s6 : State Z}

/-- **The delivery**: the receiver ends running (registers from the transfer), the caller inactive or blocked on the
receiver's Reply object. -/
theorem sendWaiting {FT : Badge → ObjRef → ObjRef → Option ObjRef → SMonad Z Unit} (hFT : FaultXfer FT)
    (hm : aag.mayEditReadyQueues) {c dest ref : ObjRef} {B : Set ObjRef} {tcf td : Tcb} {q' : List ObjRef}
    {reply : Option ObjRef} {pl} {badge : Badge} {cg cgr : Bool}
    (k : SendK2 aag σ0 σb c dest (B ∪ recvB aag dest σb) s6)
    (hc6 : s6.kheap c = some (.tcb tcf)) (hfault : tcf.tcbFault ≠ none)
    (hep6 : s6.kheap ref = some (.endpoint (.recvEP (dest :: q'))))
    (hdb : σb.kheap dest = some (.tcb td)) (hd6 : s6.kheap dest = some (.tcb td))
    (hst : td.tcbState = .blockedOnReceive ref reply pl)
    (hal : td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ dev p R mt sz md, td.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) →
      (vmReadOnly ⊆ R → dev = false) ∧ p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)
    (hrep : aag.hasAuthToLabel {aag.subject} .reply (aag.objAbs c))
    (hres : (aag.objAbs c, .reset, aag.objAbs ref) ∈ aag.policy)
    (hsendE : (aag.objAbs c, .syncSend, aag.objAbs ref) ∈ aag.policy)
    (hcallE : (cg = true ∨ cgr = true) → (aag.objAbs c, .call, aag.objAbs ref) ∈ aag.policy)
    {x : Unit × State Z}
    (h : x ∈ ((sendG FT true false badge cg cgr false c ref : SMonad Z Unit) s6).1) :
    ∃ regs st', SendK2 aag σ0 σb c dest (B ∪ recvB aag dest σb) x.2 ∧
      (st' = .inactive ∨ ∃ r', reply = some r' ∧ st' = .blockedOnReply r') ∧
      x.2.kheap c = some (.tcb { tcf with tcbState := st' }) ∧
      x.2.kheap dest = some (.tcb { td with tcbArch := setRegs td.tcbArch regs, tcbState := .running }) := by
  have hrecvD : (aag.objAbs dest, .receive, aag.objAbs ref) ∈ aag.policy :=
    k.pas.objs _ _ _ (.threadSt dest ref td.tcbState .receive (by unfold tcbStates tcbOf; rw [hd6]; rfl)
      (by rw [hst]; exact Or.inl rfl))
  have hsubB : recvB aag dest σb ⊆ B ∪ recvB aag dest σb := fun a ha => Or.inr ha
  have hcd : c ≠ dest := k.ne
  unfold sendG at h
  obtain ⟨⟨e0, s0⟩, g1, g2⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint g1
  simp only at hk es
  rw [es] at g2
  rw [hep6] at hk
  have ee : e0 = .recvEP (dest :: q') := by injection hk with a; injection a with b; exact b.symm
  rw [ee] at g2
  dsimp only at g2
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem g2
  obtain ⟨k1, keep1⟩ := k.epDequeueVia hm hrep hres h1
  have hc1 : s1.kheap c = some (.tcb tcf) := keep1 c _ (fun _ e => by cases e) hc6
  have hd1 : s1.kheap dest = some (.tcb td) := keep1 dest _ (fun _ e => by cases e) hd6
  obtain ⟨⟨rs, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨t3, ht3, e3⟩ := threadGet_memT h3
  rw [hd1] at ht3
  cases ht3
  have ers : rs = .blockedOnReceive ref reply pl := (Prod.mk.inj e3).1.trans hst
  have es2 : s2 = s1 := (Prod.mk.inj e3).2
  rw [ers, es2] at h4
  dsimp only at h4
  have h6 : x ∈ ((xferG FT c (some ref) badge cg dest >>= fun _ =>
      sendTail false cg cgr false c dest reply : SMonad Z Unit) s1).1 := by
    first
      | exact h4
      | (obtain ⟨⟨rp, s3⟩, h5, h6⟩ := bind_mem h4
         have e5 : (rp, s3) = (reply, s1) := pure_mem h5
         rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at h6
         exact h6)
  obtain ⟨⟨u2, sT⟩, h7, h8⟩ := bind_mem h6
  have xf : ∃ σ1, FrameC s1 σ1 ∧ XferA dest (recvB aag dest σb) σ1 sT := by
    unfold xferG at h7
    obtain ⟨⟨rbuf, a1⟩, b1, c1⟩ := bind_mem h7
    obtain ⟨ea, hbuf⟩ := lookupIpcBuffer_recv k1.pas b1 hd1 hal (fun p R sz dev md mt => hnw dev p R mt sz md)
    simp only at ea hbuf
    rw [ea] at c1
    have hauth : authIpcBuffers s1 dest = authIpcBuffers σb dest := by
      unfold authIpcBuffers tcbOf
      rw [hd1, hdb]
    have hB : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ recvB aag dest σb := by
      intro b hb
      obtain ⟨w, sub, wr⟩ := hbuf b hb
      exact ⟨w, fun a ha => ⟨hauth ▸ sub ha, wr a ha⟩⟩
    obtain ⟨⟨fault, a2⟩, b2, c2⟩ := bind_mem c1
    obtain ⟨t', ht', e'⟩ := threadGet_memT b2
    rw [hc1] at ht'
    cases ht'
    have ef : fault = tcf.tcbFault := (Prod.mk.inj e').1
    have ea2 : a2 = s1 := (Prod.mk.inj e').2
    rw [ea2] at c2
    cases fault with
    | none => exact absurd ef.symm hfault
    | some f => exact hFT hB c2
  obtain ⟨σ1, f1, X⟩ := xf
  have kT : SendK2 aag σ0 σb c dest (B ∪ recvB aag dest σb) sT := ((k1.fc hm f1).xferQ hm hsubB X)
  have hd2 : σ1.kheap dest = some (.tcb td) := f1.keep_obj hd1 (fun _ _ e => by cases e)
  have hc2 : σ1.kheap c = some (.tcb tcf) := f1.keep_obj hc1 (fun _ _ e => by cases e)
  obtain ⟨regs, hdT⟩ : ∃ regs, sT.kheap dest = some (.tcb { td with tcbArch := setRegs td.tcbArch regs }) := by
    rcases X.heap with e | ⟨t, regs, ht, e⟩
    · exact ⟨td.tcbArch.tcbContext.userRegs, by rw [e]; exact hd2⟩
    · rw [hd2] at ht
      cases ht
      exact ⟨regs, by rw [e, Function.update_self]⟩
  have hcT : sT.kheap c = some (.tcb tcf) := by
    rcases X.heap with e | ⟨t, regs, ht, e⟩
    · rw [e]; exact hc2
    · rw [e, Function.update_of_ne hcd]; exact hc2
  -- the receiver's TCB after the transfer
  set td' : Tcb := { td with tcbArch := setRegs td.tcbArch regs } with htd'
  -- unlink the reserved Reply object
  unfold sendTail at h8
  obtain ⟨⟨u3, s3⟩, i1, i2⟩ := bind_mem h8
  have unl : SendK2 aag σ0 σb c dest (B ∪ recvB aag dest σb) s3 ∧ s3.kheap c = some (.tcb tcf) ∧
      (∃ st1, s3.kheap dest = some (.tcb { td' with tcbState := st1 })) ∧
      (∀ r', reply = some r' → ∃ ro, s3.kheap r' = some (.reply ro) ∧ ro.replyTcb = none) := by
    cases hrep' : reply with
    | none =>
      rw [hrep'] at i1
      have e : s3 = sT := (Prod.mk.inj (i1 : (u3, s3) = ((), sT))).2
      rw [e]
      exact ⟨kT, hcT, ⟨td'.tcbState, hdT⟩, fun r' h => absurd h (by simp)⟩
    | some r' =>
      rw [hrep'] at i1
      change (u3, s3) ∈ ((replyUnlinkTcb dest r' : SMonad Z Unit) sT).1 at i1
      unfold replyUnlinkTcb at i1
      obtain ⟨⟨ro, t1⟩, j1, j2⟩ := bind_mem i1
      obtain ⟨hr, e1⟩ := getSimpleKo_reply j1
      simp only at hr e1
      rw [e1] at j2
      obtain ⟨⟨u4, t2⟩, j3, j4⟩ := bind_mem j2
      have ha := assert_memS j3
      have e3 : t2 = sT := (Prod.mk.inj ha.2).2
      rw [e3] at j4
      obtain ⟨⟨ts, t3⟩, j5, j6⟩ := bind_mem j4
      have e5 : t3 = sT := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbState dest)).ro sT _ j5
      rw [e5] at j6
      obtain ⟨⟨u5, t4⟩, j7, j8⟩ := bind_mem j6
      have e7 : t4 = sT := (Prod.mk.inj (assert_memS j7).2).2
      rw [e7] at j8
      obtain ⟨⟨u6, t5⟩, j9, j10⟩ := bind_mem j8
      obtain ⟨ro', hr', k5, e9⟩ := kT.reply hm replyTcbUpdate j9 (fun _ _ t ht => by cases ht)
        (fun y hy => by
          rw [hr] at hy
          cases hy
          exact IntegrityAtomic.replyUnlinkRecvVia ro dest ref (aag.objAbs c) hrep (Or.inl hsendE) ha.1 hrecvD)
      rw [hr] at hr'
      cases hr'
      have e9' : t5 = updHeap sT r' (.reply { ro with replyTcb := none }) := e9
      obtain ⟨td2, htd2, k6, hd6', keep6⟩ := k5.setState hm (r := dest) (Or.inr rfl) (st := .inactive) rfl j10
      have hrd : r' ≠ dest := by
        intro e'
        rw [e'] at hr
        rw [hr] at hdT
        cases hdT
      have hrc : c ≠ r' := by
        intro e'
        rw [← e'] at hr
        rw [hr] at hcT
        cases hcT
      have htd2' : t5.kheap dest = some (.tcb td') := by rw [e9', updHeap_ne (Ne.symm hrd)]; exact hdT
      rw [htd2'] at htd2
      cases htd2
      refine ⟨k6, ?_, ⟨.inactive, hd6'⟩, fun r'' h => ?_⟩
      · exact keep6 c _ (fun _ _ e => by cases e) hcd (by rw [e9', updHeap_ne hrc]; exact hcT)
      · have : r'' = r' := (Option.some.inj h).symm
        subst this
        exact ⟨{ ro with replyTcb := none }, keep6 r'' _ (fun _ _ e => by cases e) hrd (by rw [e9', updHeap_eq]), rfl⟩
  obtain ⟨k3, hc3, ⟨st1, hd3⟩, hrr⟩ := unl
  -- the tail: the receiver runs
  have fin : ∀ (s4 : State Z) (stc : ThreadState) (st2 : ThreadState),
      SendK2 aag σ0 σb c dest (B ∪ recvB aag dest σb) s4 →
      s4.kheap c = some (.tcb { tcf with tcbState := stc }) →
      s4.kheap dest = some (.tcb { td' with tcbState := st2 }) →
      (stc = .inactive ∨ ∃ r', reply = some r' ∧ stc = .blockedOnReply r') → ∀ (y : Unit × State Z),
      y ∈ ((setThreadState dest .running >>= fun _ => getTcbObjRef Tcb.tcbSchedContext dest >>= fun destSc =>
        ifSporadicCurScTestRefillUnblockCheck destSc >>= fun _ => possibleSwitchTo dest : SMonad Z Unit) s4).1 →
      ∃ regs st', SendK2 aag σ0 σb c dest (B ∪ recvB aag dest σb) y.2 ∧
        (st' = .inactive ∨ ∃ r', reply = some r' ∧ st' = .blockedOnReply r') ∧
        y.2.kheap c = some (.tcb { tcf with tcbState := st' }) ∧
        y.2.kheap dest = some (.tcb { td with tcbArch := setRegs td.tcbArch regs, tcbState := .running }) := by
    intro s4 stc st2 k4 hc4 hd4 hstc y hy
    obtain ⟨⟨u7, s5⟩, a1, a2⟩ := bind_mem hy
    obtain ⟨t6, ht6, k5, hd5, keep5⟩ := k4.setState hm (r := dest) (Or.inr rfl) (st := .running) rfl a1
    rw [hd4] at ht6
    cases ht6
    obtain ⟨⟨destSc, s6'⟩, a3, a4⟩ := bind_mem a2
    have es6 : s6' = s5 := (inferInstance : IsRO (getTcbObjRef (Z := Z) Tcb.tcbSchedContext dest)).ro s5 _ a3
    rw [es6] at a4
    obtain ⟨⟨u8, s7⟩, a5, a6⟩ := bind_mem a4
    have f7 := (inferInstance : IsFC (ifSporadicCurScTestRefillUnblockCheck (Z := Z) destSc)).fc _ _ a5
    have f8 := (inferInstance : IsFC (possibleSwitchTo (Z := Z) dest)).fc _ _ a6
    refine ⟨regs, stc, (k5.fc hm f7).fc hm f8, hstc, ?_, ?_⟩
    · have hc5 : s5.kheap c = some (.tcb { tcf with tcbState := stc }) :=
        keep5 c _ (fun _ _ e => by cases e) hcd hc4
      exact f8.keep_obj (f7.keep_obj hc5 (fun _ _ e => by cases e)) (fun _ _ e => by cases e)
    · exact f8.keep_obj (f7.keep_obj hd5 (fun _ _ e => by cases e)) (fun _ _ e => by cases e)
  obtain ⟨⟨scOpt, s4⟩, i3, i4⟩ := bind_mem i2
  obtain ⟨t4, ht4, e4⟩ := getTcbObjRef_mem i3
  rw [hd3] at ht4
  cases ht4
  have es4 : s4 = s3 := (Prod.mk.inj e4).2
  rw [es4] at i4
  obtain ⟨⟨fault, s5⟩, i5, i6⟩ := bind_mem i4
  obtain ⟨t5, ht5, e5⟩ := threadGet_memT i5
  rw [hc3] at ht5
  cases ht5
  have efault : fault = tcf.tcbFault := (Prod.mk.inj e5).1
  have es5 : s5 = s3 := (Prod.mk.inj e5).2
  rw [es5] at i6
  simp only [letFun] at i6
  have hcond : ((false : Bool) = true ∨ fault ≠ none) := Or.inr (by rw [efault]; exact hfault)
  rw [if_pos hcond] at i6
  by_cases hpush : ((cg = true ∨ cgr = true) ∧ reply ≠ none)
  · rw [if_pos hpush] at i6
    obtain ⟨hgr, hrn⟩ := hpush
    obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 hrn
    obtain ⟨ro, hro, hrnone⟩ := hrr r' hr'
    rw [hr'] at i6
    obtain ⟨⟨u9, s7⟩, a1, a2⟩ := bind_mem i6
    have a1' : (u9, s7) ∈ ((Fl4Spec.replyPush c dest r' false : SMonad Z Unit) s3).1 := a1
    unfold Fl4Spec.replyPush at a1'
    obtain ⟨⟨scc, p1⟩, b1, b2⟩ := bind_mem a1'
    obtain ⟨tcx, htcx, e1⟩ := getTcbObjRef_mem b1
    rw [hc3] at htcx
    cases htcx
    have ep1 : p1 = s3 := (Prod.mk.inj e1).2
    rw [ep1] at b2
    obtain ⟨⟨scp, p2⟩, b3, b4⟩ := bind_mem b2
    obtain ⟨tdx, htdx, e2⟩ := getTcbObjRef_mem b3
    rw [hd3] at htdx
    cases htdx
    have ep2 : p2 = s3 := (Prod.mk.inj e2).2
    rw [ep2] at b4
    obtain ⟨⟨u10, p3⟩, b5, b6⟩ := bind_mem b4
    have hlabR : aag.objAbs r' = aag.objAbs dest :=
      (kT.pas.recvReplyLabel dest td' ref r' pl hdT (by show td.tcbState = _; rw [hst, hr'])).symm
    have hcall : (aag.objAbs c, .call, aag.objAbs ref) ∈ aag.policy := hcallE hgr
    have hrecvL : (aag.objAbs r', .receive, aag.objAbs ref) ∈ aag.policy := by rw [hlabR]; exact hrecvD
    obtain ⟨ro1, hro1, k4, e3⟩ := k3.reply hm replyTcbUpdate b5
      (fun ro h t ht => Or.inr (by
        have : c = t := Option.some.inj ht
        subst this
        rw [← k3.caps]
        exact ReplyLinkOk.of_edges k3.pas hcall hrecvL))
      (fun y hy => by
        rw [hro] at hy
        cases hy
        exact IntegrityAtomic.replyLinkVia ro c ref hrep hcall hrecvL hrnone)
    have hrc : c ≠ r' := by
      intro e'
      rw [← e', hc3] at hro
      cases hro
    have hrd : dest ≠ r' := by
      intro e'
      rw [← e', hd3] at hro
      cases hro
    have e3' : p3 = updHeap s3 r' (.reply { ro with replyTcb := some c }) := by
      rw [hro] at hro1
      cases hro1
      exact e3
    have hc3' : p3.kheap c = some (.tcb tcf) := by rw [e3', updHeap_ne hrc]; exact hc3
    have hd3' : p3.kheap dest = some (.tcb { td' with tcbState := st1 }) := by rw [e3', updHeap_ne hrd]; exact hd3
    obtain ⟨⟨u11, p4⟩, b7, b8⟩ := bind_mem b6
    obtain ⟨t5', ht5', k5, hc5, keep5⟩ := k4.setState hm (r := c) (Or.inl rfl) (st := .blockedOnReply r') rfl b7
    rw [hc3'] at ht5'
    cases ht5'
    have hd5 : p4.kheap dest = some (.tcb { td' with tcbState := st1 }) :=
      keep5 dest _ (fun _ _ e => by cases e) (Ne.symm hcd) hd3'
    rcases when_memS b8 with ⟨⟨_, _, hd⟩, _⟩ | ⟨_, b8'⟩
    · exact absurd hd (by decide)
    · have e8 : s7 = p4 := (Prod.mk.inj b8').2
      rw [e8] at a2
      exact fin p4 (.blockedOnReply r') st1 k5 hc5 hd5 (Or.inr ⟨r', hr', rfl⟩) x a2
  · rw [if_neg hpush] at i6
    obtain ⟨⟨u9, s7⟩, a1, a2⟩ := bind_mem i6
    obtain ⟨t5', ht5', k5, hc5, keep5⟩ := k3.setState hm (r := c) (Or.inl rfl) (st := .inactive) rfl a1
    rw [hc3] at ht5'
    cases ht5'
    have hd5 : s7.kheap dest = some (.tcb { td' with tcbState := st1 }) :=
      keep5 dest _ (fun _ _ e => by cases e) (Ne.symm hcd) hd3
    exact fin s7 .inactive st1 k5 hc5 hd5 (Or.inl rfl) x a2

/-- **`handleTimeout` of a caller that is not the subject, β2**: its timeout handler endpoint has a waiting receiver.
`c` is deferred against the entry state `σ0` (`SendK … c B σ`; `tc` is its entry TCB, blocked on a reply; `t` its TCB at `σ`
after the reply phase), the receiver against `σ`. `hW` is what the entry state gives of the receiver (heap facts, the thread
state and IPC-buffer authority at the entry state). The result is `Integrity` and `PasRefined` from the entry state. -/
theorem fl4HandleTimeout_waiting (hm : aag.mayEditReadyQueues) {σ0 σ : State Z} {c : ObjRef} {B : Set ObjRef}
    (k : SendK aag σ0 c B σ) {tc t : Tcb} (htc0 : σ0.kheap c = some (.tcb tc)) (ht : σ.kheap c = some (.tcb t))
    {regs : UserRegs} {stX : ThreadState} {osc : Option ObjRef}
    (hsb : ScBack aag (aag.objAbs c) tc.tcbSchedContext osc)
    (hrel : t = { tc with tcbArch := setRegs tc.tcbArch regs, tcbState := stX, tcbFault := none, tcbSchedContext := osc })
    (hawait : awaitingReply tc.tcbState)
    (hB : B = {a | a ∈ authIpcBuffers σ0 c ∧ (aag.objAbs c, .write, aag.objAbs a) ∈ aag.policy})
    {ex : Fault} {ref : ObjRef} {badge : Badge} {rights : CapRights}
    (hcap : t.tcbTimeoutHandler = .endpointCap ref badge rights) (hw : Rights.allowWrite ∈ rights)
    (edge : ∀ a, a ∈ capRightsToAuth rights true → (aag.objAbs c, a, aag.objAbs ref) ∈ aag.policy)
    (hrep : aag.hasAuthToLabel {aag.subject} .reply (aag.objAbs c))
    {dest : ObjRef} {q' : List ObjRef} (hep : σ.kheap ref = some (.endpoint (.recvEP (dest :: q'))))
    (hW : ∃ reply td pl, σ.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ref reply pl ∧
      td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
      (∀ dev p R mt sz md, td.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) →
        (vmReadOnly ⊆ R → dev = false) ∧ p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64) ∧
      (∃ a, tcbStates σ0 dest = some a ∧ canReceiveIpc a) ∧
      (∀ a, a ∈ authIpcBuffers σ dest → a ∈ authIpcBuffers σ0 dest) ∧ c ≠ dest)
    {x : Unit × State Z} (h : x ∈ ((handleTimeout c ex : SMonad Z Unit) σ).1) :
    Integrity aag σ0 x.2 ∧ PasRefined aag x.2 := by
  subst hrel
  obtain ⟨reply, td, pl, hdb, hst, hal, hnw, ⟨a0, hs0, hrc0⟩, hauth, hcd⟩ := hW
  have hcs : capsOfState σ (getTcbTimeoutHandlerPtr c) = some (.endpointCap ref badge rights) := by
    rw [capsOfState_timeout ht, hcap]
  have hres : (aag.objAbs c, .reset, aag.objAbs ref) ∈ aag.policy := edge _ (Or.inl rfl)
  have hsendE : (aag.objAbs c, .syncSend, aag.objAbs ref) ∈ aag.policy :=
    edge _ (Or.inr (Or.inr (Or.inl ⟨rfl, hw, rfl⟩)))
  have hcallG : Rights.allowGrant ∈ rights → (aag.objAbs c, .call, aag.objAbs ref) ∈ aag.policy := fun g =>
    edge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))
  have hcallR : Rights.allowGrantReply ∈ rights → (aag.objAbs c, .call, aag.objAbs ref) ∈ aag.policy := fun g =>
    edge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, g, hw⟩)))))))
  unfold handleTimeout at h
  obtain ⟨⟨valid, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : s1 = σ := by
    unfold isValidTimeoutHandler at h1
    obtain ⟨⟨sl, s0'⟩, g1, g2⟩ := bind_mem h1
    have e1 : (sl, s0') = (getTcbTimeoutHandlerPtr c, σ) := pure_mem g1
    rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at g2
    obtain ⟨⟨cp, s00⟩, g3, g4⟩ := bind_mem g2
    have e4 : (valid, s1) = (isEpCap cp, s00) := pure_mem g4
    rw [(Prod.mk.inj e4).2]
    exact (getCap_memC g3).2
  rw [e1] at h2
  obtain ⟨⟨u, s2⟩, a1, a2⟩ := bind_mem h2
  have es2 : s2 = σ := (Prod.mk.inj (assert_memS a1).2).2
  rw [es2] at a2
  obtain ⟨⟨slot, s3⟩, a3, a4⟩ := bind_mem a2
  have e3 : (slot, s3) = (getTcbTimeoutHandlerPtr c, σ) := pure_mem a3
  rw [(Prod.mk.inj e3).1, (Prod.mk.inj e3).2] at a4
  obtain ⟨⟨cp, s4⟩, a5, a6⟩ := bind_mem a4
  have g5 := getCap_memC a5
  have es4 : s4 = σ := g5.2
  have ecp : cp = .endpointCap ref badge rights := Option.some.inj (g5.1.symm.trans hcs)
  rw [es4] at a6
  obtain ⟨⟨hb, s5⟩, a7, a8⟩ := bind_mem a6
  rw [ecp] at a7
  unfold sendFaultIpc at a7
  dsimp only at a7
  obtain ⟨⟨u1, s6⟩, b1, b2⟩ := bind_mem a7
  have k' : SendK aag σ0 c (B ∪ recvB aag dest σ) σ :=
    { k with mem := fun a ha => k.mem a (fun hb => ha (Or.inl hb)) }
  have k2 := SendK2.base (q := dest) k' hdb hcd
  obtain ⟨k6, h6c, h6o⟩ := k2.setFault hm ht b1
  obtain ⟨⟨u2, s7⟩, c1, c2⟩ := bind_mem b2
  have e7 : (hb, s5) = (true, s7) := pure_mem c2
  have e8 : x.2 = s7 := by
    rw [(Prod.mk.inj (pure_mem a8)).2]
    exact (Prod.mk.inj e7).2
  rw [fl4SendIpc_eqG] at c1
  have hne : ref ≠ c := by
    intro e'
    rw [e', ht] at hep
    cases hep
  have hep6 : s6.kheap ref = some (.endpoint (.recvEP (dest :: q'))) := by rw [h6o ref hne]; exact hep
  have hd6 : s6.kheap dest = some (.tcb td) := by rw [h6o dest (Ne.symm hcd)]; exact hdb
  obtain ⟨regs', st', kF, hst', hcF, hdF⟩ := sendWaiting faultXfer_fl4 hm k6 h6c (by simp) hep6 hdb hd6 hst hal hnw hrep hres
    hsendE (fun hg => by
      rcases hg with g | g
      · exact hcallG (of_decide_eq_true g)
      · exact hcallR (of_decide_eq_true g)) c1
  have hrb : epRecvBlocked ref td.tcbState := by rw [hst]; rfl
  have hchq : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs dest)) (σ0.kheap dest)
      (some (.tcb td)) := by
    have i := k.hold.int.obj dest
    have e : (restoreAt σ0 c σ).kheap dest = σ.kheap dest := Function.update_of_ne (Ne.symm hcd) _ _
    rw [e, hdb] at i
    exact i
  have hint : Integrity aag σ0 s7 := by
    refine kF.hold.close2 hm hcd htc0 hdb hcF hdF (fun _ => rfl) (fun _ => rfl) ?_ hchq ?_ ?_
    · refine Relation.ReflTransGen.single (IntegrityAtomic.tcbTimeoutReply tc ex ref regs osc st' hawait hrep
        (Or.inl hsendE) ?_ hsb)
      rcases hst' with e | ⟨r', _, e⟩
      · exact Or.inr e
      · exact Or.inl (by rw [e]; exact trivial)
    · exact Relation.ReflTransGen.single (IntegrityAtomic.tcbSendVia td regs' ref (aag.objAbs c) hrep (Or.inl hsendE) hrb)
    · intro a
      by_cases ha : a ∈ B ∪ recvB aag dest σ
      swap
      · exact .orefl (kF.mem a ha).symm
      rcases ha with ha | ha
      · rw [hB] at ha
        by_cases hl : aag.objAbs c ∈ ({aag.subject} : Set L)
        · refine .write ⟨aag.subject, rfl, ?_⟩
          have es : aag.objAbs c = aag.subject := hl
          rw [← es]
          exact ha.2
        · exact .replyBuf c ⟨tc.tcbState, by unfold tcbStates tcbOf; rw [htc0]; rfl,
            by revert hawait; cases tc.tcbState <;> simp [awaitingReply, blockedBR]⟩ hrep ha.1 hl
      · by_cases hl : aag.objAbs dest ∈ ({aag.subject} : Set L)
        · refine .write ⟨aag.subject, rfl, ?_⟩
          have es : aag.objAbs dest = aag.subject := hl
          rw [← es]
          exact ha.2
        · exact .ipcBuf dest ⟨a0, hs0, hrc0⟩ ⟨.running, by unfold tcbStates tcbOf; rw [hdF]; rfl, rfl⟩ (hauth a ha.1) hl
  rw [e8]
  exact ⟨hint, kF.pas⟩

end

end Fl4Proofs.P4
