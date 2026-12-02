/-
P3 (AArch64): Endpoint, Notification, Reply and SchedContext dispatch.
The IPC success theorem composes the actual caller Restart and the
selected operation. Its [J] continuation is the operation proof at the
post-Restart state. In particular, it retains the local scope of the IPC
operation and does not assume a global scheduler or reply-transfer post.
-/
import Fl4ProofsA64.P3.ScSetStateA
import Fl4ProofsA64.P3.EpSpecA
import Fl4ProofsA64.P3.DelSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s : S} {a : A} {lbl length slot buf : U64} {block call donate first : Bool}
variable {extra : Array obj.Slot 3#usize}

/-- The successful IPC dispatch preserves the concrete result of the operation
after setting the caller's state to Restart. -/
def ipcInvokeProgramA (st : machine.Store S) (s : S)
    (body : S → Result (S × A)) : Result (core.result.Result Unit error.Exc × S × A) := do
  let t ← sched.cur_thread st s
  let s1 ← sched.set_thread_state st s t sched.TS_RESTART
  let (s2, a2) ← body s1
  ok (.Ok (), s2, a2)

theorem decodeEndpoint_programA {p badge : U64} {send recv grant grantReply : Bool} :
    syscall.decode_invocation st ar s a lbl length slot (.Endpoint p badge send recv grant grantReply)
      block call donate first buf extra =
    if send then
      ipcInvokeProgramA st s
        (fun s1 => endpoint.send_ipc st ar s1 a block call badge grant grantReply donate (L.curW s) p)
    else ok (.Err (.Sys (.InvalidCapability 0#u64)), s, a) := by
  cases send <;> simp [syscall.decode_invocation, ipcInvokeProgramA, cur_thread_ok, bind_ok]

theorem decodeNotification_programA {p badge : U64} {send recv : Bool} :
    syscall.decode_invocation st ar s a lbl length slot (.Notification p badge send recv)
      block call donate first buf extra =
    if send then ipcInvokeProgramA st s (fun s1 => notification.send_signal st ar s1 a p badge)
    else ok (.Err (.Sys (.InvalidCapability 0#u64)), s, a) := by
  cases send <;> simp [syscall.decode_invocation, ipcInvokeProgramA, cur_thread_ok, bind_ok]

theorem decodeReply_programA {p : U64} {grant : Bool} :
    syscall.decode_invocation st ar s a lbl length slot (.Reply p grant) block call donate first buf extra =
      ipcInvokeProgramA st s (fun s1 => ipc.do_reply_transfer st ar s1 a (L.curW s) p grant) := by
  simp [syscall.decode_invocation, ipcInvokeProgramA, cur_thread_ok, bind_ok]

theorem decodeSc_programA {p size : U64} :
    syscall.decode_invocation st ar s a lbl length slot (.SchedContext p size)
      block call donate first buf extra =
    if first then ok (.Err (.Sys (.InvalidCapability 0#u64)), s, a)
    else schedcontext.decode st ar s a lbl p call extra := by
  simp [syscall.decode_invocation, cur_thread_ok, bind_ok]

/-- Compose the actual Restart and the chosen body. [J] The continuation
relates the body from that exact intermediate state and may carry its
operation-specific IPC, SC, queue, register and write-footprint facts. -/
theorem ipcInvokeProgram_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {σ : State Unit} (H : Sched.SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    (ht : L.curW s ∈ Z.T) (hcur : σ.curThread = specPtr (L.curW s))
    {x : Tcb} (hx : σ.kheap σ.curThread = some (.tcb x)) (hr : runnable x.tcbState = true)
    {body : S → Result (S × A)} {op : SMonad Unit Unit} {R : S → A → State Unit → Prop}
    (step : ∀ s1 σ1, Sched.SchedSRA st Z m κ s1 σ1 → StEqA Z.T (L.mem s1) σ1 →
      σ1.kheap = (Sched.updKSc σ (specPtr (L.curW s)) (.tcb { x with tcbState := .restart })).kheap →
      WritesIn st s s1 (fun b => Sched.SWrA (st := st) Z s b ∨ b = stA (L.curW s)) →
      body s1 ⦃ r => ∃ σ2, ((), σ2) ∈ (op σ1).1 ∧ R r.1 r.2 σ2 ⦄) :
    ipcInvokeProgramA st s body ⦃ r => r.1 = .Ok () ∧ ∃ σ1 σ2,
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (op σ1).1 ∧ R r.2.1 r.2.2 σ2 ⦄ := by
  have code : sched.TS_RESTART.val = tsCodeA .restart := by
    rw [ts_vals.2.1]; rfl
  rw [hcur] at hx
  simp only [ipcInvokeProgramA, cur_thread_ok, bind_ok]
  refine WP.spec_bind (Sched.sc_set_runnable_stateA H hst ht hx hr (ts := .restart) rfl code) ?_
  rintro s1 ⟨σ1, hR, HS, hS, hk, hw⟩
  refine WP.spec_bind (step s1 σ1 HS hS hk hw) ?_
  rintro ⟨s2, a2⟩ ⟨σ2, h2, hpost⟩
  exact (WP.spec_ok _).2 ⟨rfl, σ1, σ2, by simpa only [hcur] using hR, h2, hpost⟩

/-- A detached reply executes no transfer after the dispatcher has run
the caller's Restart. -/
theorem replyTransfer_detachedA {t r : U64} {grant : Bool}
    (h : obj.Reply.tcb st r s = ok 0#u64) :
    ipc.do_reply_transfer st ar s a t r grant = ok (s, a) := by
  simp only [ipc.do_reply_transfer, h, bind_ok, obj.Tcb.is_null, decide_true, ↓reduceIte]

end

section
variable {σ : State Unit} {lbl : Data} {args : List Data} {ci : CapRef} {sl : CslotPtr}
variable {caps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {call first : Bool}

theorem decodeEndpoint_specA {p badge : U64} {send recv grant grantReply : Bool} :
    (fl4DecodeInvocation call first lbl args ci sl (absCapA (.Endpoint p badge send recv grant grantReply))
      caps buffer).run σ =
    if send then ({(.ok (.invokeEndpoint (specPtr p) badge.bv grant grantReply), σ)}, False)
    else ({(.error (.invalidCapability 0), σ)}, False) := by
  cases send <;> cases grant <;> cases grantReply <;>
    simp [fl4DecodeInvocation, absCapA, AllowSend, rightsOfA] <;> rfl

theorem decodeNotification_specA {p badge : U64} {send recv : Bool} :
    (fl4DecodeInvocation call first lbl args ci sl (absCapA (.Notification p badge send recv))
      caps buffer).run σ =
    if send then ({(.ok (.invokeNotification (specPtr p) badge.bv), σ)}, False)
    else ({(.error (.invalidCapability 0), σ)}, False) := by
  cases send <;> simp [fl4DecodeInvocation, absCapA, AllowSend, rightsOfA] <;> rfl

theorem decodeReply_specA {p : U64} {grant : Bool} :
    (fl4DecodeInvocation call first lbl args ci sl (absCapA (.Reply p grant)) caps buffer).run σ =
    ({(.ok (.invokeReply (specPtr p) grant), σ)}, False) := by
  cases grant <;> simp [fl4DecodeInvocation, absCapA, replyRightsA] <;> rfl

theorem decodeSc_specA {p : ObjRef} {size : Nat} :
    fl4DecodeInvocation (Z := Unit) call first lbl args ci sl (.schedContextCap p size) caps buffer =
      if first then Fl4Spec.NonDetE.throwError (.invalidCapability 0) else
        Fl4Spec.NonDetE.liftME Fl4Invocation.invokeSchedContext
          (decodeSchedContextInvocation (specLabelWord (fl4LabelOf lbl)) p (caps.map Prod.fst)) := rfl

/-- Lift the selected MCS arm's result through the outer cap-kind decoder.
This applies to each of the ratified Bind, Unbind, Consumed and YieldTo
lemmas with its own post, including any reply produced by the arm. -/
theorem decodeSc_okA {p : ObjRef} {size : Nat} {inv : SchedContextInvocation}
    (h : (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf lbl))
      p (caps.map Prod.fst)).run σ = ({(.ok inv, σ)}, False)) :
    (fl4DecodeInvocation call false lbl args ci sl (.schedContextCap p size) caps buffer).run σ =
      ({(.ok (.invokeSchedContext inv), σ)}, False) := by
  rw [decodeSc_specA]
  change (Fl4Spec.NonDetE.liftME Fl4Invocation.invokeSchedContext
    (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf lbl))
      p (caps.map Prod.fst))).run σ = _
  unfold Fl4Spec.NonDetE.liftME
  rw [run_bind_okD h]
  rfl

theorem decodeSc_errorA {p : ObjRef} {size : Nat} {e : SyscallError}
    (h : (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf lbl))
      p (caps.map Prod.fst)).run σ = ({(.error e, σ)}, False)) :
    (fl4DecodeInvocation call false lbl args ci sl (.schedContextCap p size) caps buffer).run σ =
      ({(.error e, σ)}, False) := by
  rw [decodeSc_specA]
  change (Fl4Spec.NonDetE.liftME Fl4Invocation.invokeSchedContext
    (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf lbl))
      p (caps.map Prod.fst))).run σ = _
  unfold Fl4Spec.NonDetE.liftME
  exact run_bind_errorD h _

theorem replyTransfer_detached_specA {t r : ObjRef} {grant : Bool} {x : Reply}
    (hk : σ.kheap r = some (.reply x)) (h : x.replyTcb = none) :
    doReplyTransfer (Z := Unit) t r grant σ = ({((), σ)}, False) := by
  unfold doReplyTransfer
  rw [Sched.nd_bind_oneSc (Endp.getReplyTcb_eq hk), h]
  rfl

end

end

end Fl4ProofsA64.P3
