/-
P3 (AArch64): normal and fault Reply bodies.
[J] Message/register transfer and scheduler entry relations are supplied at
their exact states, including the sender's native IPC buffer and the
receiver's SC backlink. The original fault remains available to the caller.
-/
import Fl4ProofsA64.P3.IpcScReplyTransferA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64 Sched Notif

noncomputable section
section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The normal Reply transfers a message first and then makes the receiver
Running. [J] The message step supplies the receiver's actual successor
and the local scheduler step uses that state. -/
theorem replyNormalBody_refinesA {s : S} {a : A} {σ : State Unit} {sender t : U64}
    {grant : Bool} {x y : Tcb}
    (hkx : σ.kheap (specPtr sender) = some (.tcb x)) (hky : σ.kheap (specPtr t) = some (.tcb y))
    (hfx : x.tcbFault = none) {M : S → State Unit → Prop} {R : S → A → State Unit → Prop}
    (transfer : ipc.do_ipc_transfer st ar s a sender 0#u64 0#u64 grant t ⦃ s1 =>
      ∃ σ1, ((), σ1) ∈ (doIpcTransfer (Z := Unit) (specPtr sender) none 0 grant (specPtr t) σ).1 ∧
        M s1 σ1 ⦄)
    (run : ∀ s1 σ1, M s1 σ1 → sched.set_thread_state st s1 t sched.TS_RUNNING ⦃ s2 =>
      ∃ σ2, ((), σ2) ∈ (setThreadState (Z := Unit) (specPtr t) .running σ1).1 ∧ R s2 a σ2 ⦄) :
    replyBodyProgramA st ar s a sender t fl4_abi.consts.fault.NullFault grant ⦃ r =>
      ∃ σ2, ((), σ2) ∈ ((fl4DoIpcTransfer (Z := Unit)
        (specPtr sender) none 0 grant (specPtr t) >>= fun _ => setThreadState (specPtr t) .running) σ).1 ∧
        R r.1 r.2 σ2 ⦄ := by
  unfold replyBodyProgramA
  rw [if_pos rfl]
  refine WP.spec_bind transfer ?_
  rintro s1 ⟨σ1, h1, HM⟩
  refine WP.spec_bind (run s1 σ1 HM) ?_
  rintro s2 ⟨σ2, h2, HR⟩
  rw [WP.spec_ok]
  have h1' : ((), σ1) ∈ (fl4DoIpcTransfer (Z := Unit) (specPtr sender) none 0 grant (specPtr t) σ).1 := by
    rw [fl4ReplyNormalTransferA hkx hky hfx]
    exact h1
  exact ⟨σ2, mem_bind_ndD h1' h2, HR⟩

private theorem replyFaultBody_memA {σ σ1 σ2 : State Unit} {sender t : ObjRef}
    {fault : Fault} {restart : Bool} {x : Tcb}
    (hk : σ1.kheap t = some (.tcb x))
    (payload : (restart, σ1) ∈ ((do
      let mi ← getMessageInfo (Z := Unit) sender
      let buf ← lookupIpcBuffer false sender
      let mrs ← getMrs sender buf mi
      fl4HandleFaultReply fault t mi.miLabel mrs) σ).1)
    (run : ((), σ2) ∈ (setThreadState (Z := Unit) t (if restart then .restart else .inactive)
      (updKSc σ1 t (.tcb { x with tcbFault := none }))).1) :
    ((), σ2) ∈ (replyFaultBodyA sender t fault σ).1 := by
  have h := mem_bind_ndD (f := fun b => do
      threadSet (fun tcb => { tcb with tcbFault := none }) t
      setThreadState t (if b then .restart else .inactive)) payload (by
        rw [nd_bind_oneSc (threadSet_eqSc _ hk)]
        exact run)
  simpa only [replyFaultBodyA, nd_bind_assocSc, reply_bind_assocA] using h

/-- The fault Reply applies the chosen payload law, clears the fault,
then sets Restart or Inactive using the handler's result. [J] The exact
payload and final scheduler steps carry their intermediate relations. -/
theorem replyFaultBody_refinesA {s : S} {a : A} {σ : State Unit} {sender t ft : U64}
    {grant : Bool} {fault : Fault} (hft : ft ≠ fl4_abi.consts.fault.NullFault)
    {M : S → A → State Unit → Prop} {R : S → A → State Unit → Prop}
    (payload : faults.handle_fault_reply st ar s a t sender ⦃ r =>
      ∃ σ1 x, σ1.kheap (specPtr t) = some (.tcb x) ∧ M r.2.1 r.2.2 σ1 ∧
        (r.1, σ1) ∈ ((do
          let mi ← getMessageInfo (Z := Unit) (specPtr sender)
          let buf ← lookupIpcBuffer false (specPtr sender)
          let mrs ← getMrs (specPtr sender) buf mi
          fl4HandleFaultReply fault (specPtr t) mi.miLabel mrs) σ).1 ⦄)
    (run : ∀ (s1 : S) (a1 : A) σ1 x (restart : Bool), M s1 a1 σ1 →
      σ1.kheap (specPtr t) = some (.tcb x) →
      sched.set_thread_state st (L.wr s1 (faultA t) fl4_abi.consts.fault.NullFault) t
        (if restart then sched.TS_RESTART else sched.TS_INACTIVE) ⦃ s2 => ∃ σ2,
          ((), σ2) ∈ (setThreadState (Z := Unit) (specPtr t) (if restart then .restart else .inactive)
            (updKSc σ1 (specPtr t) (.tcb { x with tcbFault := none }))).1 ∧ R s2 a1 σ2 ⦄) :
    replyBodyProgramA st ar s a sender t ft grant ⦃ r => ∃ σ2,
      ((), σ2) ∈ (replyFaultBodyA (specPtr sender) (specPtr t) fault σ).1 ∧ R r.1 r.2 σ2 ⦄ := by
  unfold replyBodyProgramA
  rw [if_neg hft]
  refine WP.spec_bind payload ?_
  rintro ⟨restart, s1, a1⟩ ⟨σ1, x, hk, HM, h1⟩
  have hclear : faults.clear_fault st s1 t = ok (L.wr s1 (faultA t) fl4_abi.consts.fault.NullFault) := by
    unfold faults.clear_fault
    exact eq_of_spec_fd (P1.obj.Tcb.set_fault_type.spec _ _ _)
  change (do
      let s2 ← faults.clear_fault st s1 t
      if restart then
        let s3 ← sched.set_thread_state st s2 t sched.TS_RESTART
        ok (s3, a1)
      else
        let s3 ← sched.set_thread_state st s2 t sched.TS_INACTIVE
        ok (s3, a1)) ⦃ r => ∃ σ2,
      ((), σ2) ∈ (replyFaultBodyA (specPtr sender) (specPtr t) fault σ).1 ∧ R r.1 r.2 σ2 ⦄
  rw [hclear, bind_ok]
  have hr := run s1 a1 σ1 x restart HM hk
  cases restart <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;>
    (refine WP.spec_bind hr ?_; rintro s2 ⟨σ2, h2, HR⟩; rw [WP.spec_ok]
     exact ⟨σ2, replyFaultBody_memA hk h1 h2, HR⟩)

end
end
end Fl4ProofsA64.P3.Endp
