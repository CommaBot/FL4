/-
P3 (AArch64): the live Reply timeout update and send.
[J] The local FL4 fault-send continuation uses the exact timeout successor
and the row-12 payload computation.
-/
import Fl4ProofsA64.P3.IpcScReplyTransferA
import Fl4ProofsA64.P3.LocalInvokePostA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64 Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

variable (st) in
/-- The four stores in the timeout branch of `faults.set_fault`. -/
def timeoutFaultWordsA (s : S) (t badge : U64) : S :=
  L.wr (L.wr (L.wr (L.wr s (faultA t) fl4_abi.consts.fault.Timeout)
    (tFw0A t) badge) (tFw1A t) 0#u64) (tFw2A t) 0#u64

theorem setTimeoutFault_exactA (s : S) (t badge : U64) :
    faults.set_fault st s t (.Timeout badge) = ok (timeoutFaultWordsA st s t badge) := by
  unfold faults.set_fault timeoutFaultWordsA
  simp only [bind_ok, uncurry_apply_pair]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_type.spec (st := st) s t _), bind_ok]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w0.wr (st := st) _ t badge), bind_ok]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w1.wr (st := st) _ t 0#u64), bind_ok]
  exact eq_of_spec_fd (P1.obj.Tcb.set_fault_w2.wr _ t 0#u64)

private theorem handleTimeout_memA {σ σ' : State Unit} {t ep b : ObjRef} {badge : Badge}
    {x : Tcb} {send recv grant grantReply : Bool}
    (hk : σ.kheap t = some (.tcb x))
    (hc : getCap (Z := Unit) (getTcbTimeoutHandlerPtr t) σ =
      ({(.endpointCap ep b (rightsOfA send recv grant grantReply), σ)}, False))
    (hs : ((), σ') ∈ (fl4SendIpc (Z := Unit) true false b grant grantReply false t ep
      (updKSc σ t (.tcb { x with tcbFault := some (.timeout badge) }))).1) :
    ((), σ') ∈ (fl4HandleTimeout (Z := Unit) t (.timeout badge) σ).1 := by
  have valid : isValidTimeoutHandler (Z := Unit) t σ = ({(true, σ)}, False) := by
    unfold isValidTimeoutHandler
    rw [nd_pure_bindSc, nd_bind_oneSc hc]
    rfl
  unfold fl4HandleTimeout
  rw [nd_bind_oneSc valid, nd_bind_oneSc (assert_trueSc (show true = true from rfl) σ),
    nd_pure_bindSc, nd_bind_oneSc hc]
  have hg (d : Decidable (Rights.allowGrant ∈ rightsOfA send recv grant grantReply)) :
      @decide _ d = grant := by
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    rfl
  have hgr (d : Decidable (Rights.allowGrantReply ∈ rightsOfA send recv grant grantReply)) :
      @decide _ d = grantReply := by
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    rfl
  simp only [fl4SendFaultIpc, capEpBadge, capEpPtr, hg, hgr, nd_bind_assocSc]
  rw [nd_bind_oneSc (threadSet_eqSc _ hk)]
  exact mem_bind_ndD (mem_bind_ndD (y := (true, σ')) hs rfl) rfl

/-- The live timeout arm reads the endpoint cap and installs its fault before
sending. [J] The local endpoint send supplies the precise FL4 successor,
including message delivery through the row-12 consumed-time operation. -/
theorem replyHandleTimeout_refinesA {s : S} {a : A} {σ : State Unit} {t faultBadge ep handlerBadge slot : U64}
    {send recv grant grantReply : Bool} {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hslot : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot)
    (hc : obj.Slot.cap st slot s = ok (.Endpoint ep handlerBadge send recv grant grantReply))
    (ha : getCap (Z := Unit) (getTcbTimeoutHandlerPtr (specPtr t)) σ =
      ({(.endpointCap (specPtr ep) handlerBadge.bv (rightsOfA send recv grant grantReply), σ)}, False))
    {R : S → A → State Unit → Prop}
    (deliver : endpoint.send_ipc st ar (timeoutFaultWordsA st s t faultBadge) a true false handlerBadge
        grant grantReply false t ep ⦃ r => ∃ σ',
      ((), σ') ∈ (fl4SendIpc (Z := Unit) true false handlerBadge.bv grant grantReply false (specPtr t) (specPtr ep)
        (updKSc σ (specPtr t) (.tcb { x with tcbFault := some (.timeout faultBadge.bv) }))).1 ∧ R r.1 r.2 σ' ⦄) :
    faults.handle_timeout st ar s a t (.Timeout faultBadge) ⦃ r => ∃ σ',
      ((), σ') ∈ (fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout faultBadge.bv) σ).1 ∧ R r.1 r.2 σ' ⦄ := by
  unfold faults.handle_timeout faults.send_fault_ipc
  simp only [hslot, bind_ok, hc, setTimeoutFault_exactA, uncurry_apply_pair, Std.bind_assoc]
  refine WP.spec_bind deliver ?_
  rintro ⟨s', a'⟩ ⟨σ', hm, hR⟩
  have hpost : ∃ σ', ((), σ') ∈ (fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout faultBadge.bv) σ).1 ∧
      R s' a' σ' := ⟨σ', handleTimeout_memA hk ha hm, hR⟩
  simpa only [bind_ok, uncurry_apply_pair, WP.spec_ok] using hpost

/-- Write the timeout badge and the FL4 consumed-time word to the
receiver's message. [J] The message law is for the concrete state after
the SC update and carries the receiver register or IPC buffer frame. -/
theorem replyTimeoutMrs_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    {sender receiver buf : U64} (hs : sender ∈ Z.T)
    (hsc : L.mem s (scA sender) ≠ 0#u64) (htu : Fl4TicksToUsAgreeA ar a)
    (hty : L.mem s (tFaultA sender) = 5#u64)
    {badge : Badge} (hb : (L.mem s (tFw0A sender)).bv = badge)
    {Bf : Set (U64 × Word)} {g : Nat → Nat} (hg : g 1 = 1)
    {M : S → State Unit → S → List Word → Prop}
    (message : ∀ s1 σ1 consumed,
      fl4MakeFaultMsg (Z := Unit) (.timeout badge) (specPtr sender) σ =
        ({((5, [badge, consumed]), σ1)}, False) →
      SchedSRA st Z m κ s1 σ1 →
      MsgLawA st Bf (M s1 σ1) receiver buf g s1) :
    faults.set_mrs_fault st ar s a sender receiver buf ⦃ r => ∃ s1 σ1 consumed,
      fl4MakeFaultMsg (Z := Unit) (.timeout badge) (specPtr sender) σ =
        ({((5, [badge, consumed]), σ1)}, False) ∧ SchedSRA st Z m κ s1 σ1 ∧
      r.1.val = g 2 ∧ M s1 σ1 r.2 [badge, consumed] ⦄ := by
  refine set_mrs_fault_tmo_specA s a hty (fun h => absurd h hsc) (fun _ => ?_)
  refine WP.spec_bind (fl4ReplyTimeoutConsumedA H hs hsc htu badge) ?_
  rintro ⟨cv, s1⟩ ⟨σ1, hmsg, HS, -⟩
  have hmsg' : fl4MakeFaultMsg (Z := Unit) (.timeout badge) (specPtr sender) σ =
      ({((5, [badge, cv.bv]), σ1)}, False) := by
    simpa [wordsFromTime, ucast] using hmsg
  have hM := message s1 σ1 cv.bv hmsg' HS
  refine WP.spec_bind (hM.set _ _ hM.start 0#u64 rfl (by decide) (L.mem s (tFw0A sender))) ?_
  rintro ⟨len, s2⟩ ⟨hl, hi⟩
  have hl' : len.val = 1 := hl.trans hg
  refine WP.spec_mono (hM.set _ _ hi len (by rw [hl']; rfl) (by rw [hl']; decide) cv) ?_
  rintro ⟨k, s3⟩ ⟨hk, hi'⟩
  refine ⟨s1, σ1, cv.bv, hmsg', HS, ?_, ?_⟩
  · rw [hk, hl']
  · rw [hb] at hi'
    exact hi'

/-- The Reply dispatch post after the actual Restart, including a live
Reply transfer or the detached identity arm. [J] The chosen transfer
supplies its successor and writes at that Restart state. -/
theorem reply_local_performA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {a : A}
    {σ : State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {x : Tcb} (hx : σ.kheap σ.curThread = some (.tcb x)) (hr : runnable x.tcbState = true)
    {lbl len src buf reply : U64} {grant block call donate first : Bool}
    {extra : Array obj.Slot 3#usize} {R : S → A → State Unit → Prop}
    (step : ∀ s1 σ1, SchedSRA st Z m κ s1 σ1 → StEqA Z.T (L.mem s1) σ1 →
      σ1.kheap = (updKSc σ (specPtr (L.curW s)) (.tcb { x with tcbState := .restart })).kheap →
      WritesIn st s s1 (fun b => SWrA (st := st) Z s b ∨ b = stA (L.curW s)) →
      ipc.do_reply_transfer st ar s1 a (L.curW s) reply grant ⦃ r =>
        ∃ σ2, ((), σ2) ∈ ((NonDet.gets (fun s : State Unit => s.curThread) >>= fun sender =>
          fl4DoReplyTransfer sender (specPtr reply) grant) σ1).1 ∧ R r.1 r.2 σ2 ⦄) :
    syscall.decode_invocation st ar s a lbl len src (.Reply reply grant) block call donate first buf extra
      ⦃ LocalInvokePostA R block call donate (.invokeReply (specPtr reply) grant) σ ⦄ := by
  rw [decodeReply_programA]
  refine WP.spec_mono (ipcInvokeProgram_refinesA H hst H.curT H.sch.curThread hx hr step) ?_
  rintro r ⟨he, σ1, σ2, h1, h2, hR⟩
  refine ⟨he, σ1, σ2, [], h1, ?_, hR⟩
  apply mem_liftED
  rw [nd_gets_bindSc] at h2 ⊢
  exact mem_bind_ndD h2 rfl

end
end
end Fl4ProofsA64.P3.Endp
