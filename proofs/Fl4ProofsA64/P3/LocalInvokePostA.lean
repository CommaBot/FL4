/-
P3 (AArch64): lift local invocation bodies to FL4's common perform result.
The state relation parameter carries the operation's actual successor
and can include the Stage-3 joint ghost. The caller finish is separate:
SC Consumed and completed YieldTo can already have written the reply.
-/
import Fl4ProofsA64.P3.IpcInvokeDispatchA
import Fl4ProofsA64.P3.DomainSetDispatchA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64 Sched

noncomputable section

/-- The concrete call after its Restart and perform steps. The spec's
reply words remain available for the caller's finish step. -/
def LocalInvokePostA {S A : Type} (R : S → A → State Unit → Prop)
    (block call donate : Bool) (op : Fl4Invocation) (σ : State Unit)
    (r : core.result.Result Unit error.Exc × S × A) : Prop :=
  r.1 = .Ok () ∧ ∃ σ1 σ2 data,
    setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    (.ok data, σ2) ∈ ((fl4PerformInvocation (Z := Unit) block call donate op).run σ1).1 ∧
    R r.2.1 r.2.2 σ2

section
variable {σ σ' : State Unit} {block call donate : Bool}

theorem performEndpoint_memA {ep : ObjRef} {badge : Badge} {grant grantReply : Bool}
    (h : ((), σ') ∈ (sendIpc (Z := Unit) block call badge grant grantReply donate σ.curThread ep σ).1) :
    (.ok [], σ') ∈ ((fl4PerformInvocation (Z := Unit) block call donate
      (.invokeEndpoint ep badge grant grantReply)).run σ).1 := by
  apply mem_liftED
  rw [nd_gets_bindSc]
  exact mem_bind_ndD h rfl

theorem performNotification_memA {n : ObjRef} {badge : Badge}
    (h : ((), σ') ∈ (sendSignal (Z := Unit) n badge σ).1) :
    (.ok [], σ') ∈ ((fl4PerformInvocation (Z := Unit) block call donate
      (.invokeNotification n badge)).run σ).1 := by
  exact mem_bindE_okD (mem_liftED h) rfl

theorem performDomain_memA {d : DomainInvocation}
    (h : ((), σ') ∈ (invokeDomain (Z := Unit) d σ).1) :
    (.ok [], σ') ∈ ((fl4PerformInvocation (Z := Unit) block call donate (.invokeDomain d)).run σ).1 :=
  mem_liftED (mem_bind_ndD h rfl)

theorem performSchedContext_memA {op : SchedContextInvocation} {data : List Data}
    (h : (data, σ') ∈ (invokeSchedContext (Z := Unit) op σ).1) :
    (.ok data, σ') ∈ ((fl4PerformInvocation (Z := Unit) block call donate
      (.invokeSchedContext op)).run σ).1 :=
  mem_liftED h

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- [J] The selected local endpoint arm supplies its concrete successor and
the Stage-3 frame after the actual Restart. -/
theorem endpoint_local_performA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {a : A}
    {σ : State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {x : Tcb} (hkc : σ.kheap σ.curThread = some (.tcb x)) (hr : runnable x.tcbState = true)
    {lbl len src buf ep badge : U64} {recv grant grantReply block call donate first : Bool}
    {extra : Array obj.Slot 3#usize} {R : S → A → State Unit → Prop}
    (step : ∀ s1 σ1, SchedSRA st Z m κ s1 σ1 → StEqA Z.T (L.mem s1) σ1 →
      σ1.kheap = (updKSc σ (specPtr (L.curW s)) (.tcb { x with tcbState := .restart })).kheap →
      WritesIn st s s1 (fun b => SWrA (st := st) Z s b ∨ b = stA (L.curW s)) →
      endpoint.send_ipc st ar s1 a block call badge grant grantReply donate (L.curW s) ep ⦃ r =>
        ∃ σ2, ((), σ2) ∈ (sendIpc (Z := Unit) block call badge.bv grant grantReply donate σ1.curThread
          (specPtr ep) σ1).1 ∧ R r.1 r.2 σ2 ⦄) :
    syscall.decode_invocation st ar s a lbl len src (.Endpoint ep badge true recv grant grantReply)
      block call donate first buf extra ⦃ LocalInvokePostA R block call donate
        (.invokeEndpoint (specPtr ep) badge.bv grant grantReply) σ ⦄ := by
  rw [decodeEndpoint_programA]
  simp only [↓reduceIte]
  let op : SMonad Unit Unit := do
    let sender ← NonDet.gets fun s : State Unit => s.curThread
    sendIpc block call badge.bv grant grantReply donate sender (specPtr ep)
  have hstep : ∀ s1 σ1, SchedSRA st Z m κ s1 σ1 → StEqA Z.T (L.mem s1) σ1 →
      σ1.kheap = (updKSc σ (specPtr (L.curW s)) (.tcb { x with tcbState := .restart })).kheap →
      WritesIn st s s1 (fun b => SWrA (st := st) Z s b ∨ b = stA (L.curW s)) →
      endpoint.send_ipc st ar s1 a block call badge grant grantReply donate (L.curW s) ep ⦃ r =>
        ∃ σ2, ((), σ2) ∈ (op σ1).1 ∧ R r.1 r.2 σ2 ⦄ := by
    intro s1 σ1 h1 h2 hk hw
    simpa only [op, nd_gets_bindSc] using step s1 σ1 h1 h2 hk hw
  refine WP.spec_mono (ipcInvokeProgram_refinesA H hst H.curT H.sch.curThread hkc hr hstep) ?_
  rintro r ⟨he, σ1, σ2, h1, h2, hR⟩
  have h2' : ((), σ2) ∈ (sendIpc (Z := Unit) block call badge.bv grant grantReply donate σ1.curThread
      (specPtr ep) σ1).1 := by simpa only [op, nd_gets_bindSc] using h2
  exact ⟨he, σ1, σ2, [], h1, performEndpoint_memA h2', hR⟩

/-- [J] The notification arm is selected at the exact Restart state. Its
local wake or badge update supplies the corresponding joint successor. -/
theorem notification_local_performA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {a : A}
    {σ : State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {x : Tcb} (hkc : σ.kheap σ.curThread = some (.tcb x)) (hr : runnable x.tcbState = true)
    {lbl len src buf n badge : U64} {recv block call donate first : Bool}
    {extra : Array obj.Slot 3#usize} {R : S → A → State Unit → Prop}
    (step : ∀ s1 σ1, SchedSRA st Z m κ s1 σ1 → StEqA Z.T (L.mem s1) σ1 →
      σ1.kheap = (updKSc σ (specPtr (L.curW s)) (.tcb { x with tcbState := .restart })).kheap →
      WritesIn st s s1 (fun b => SWrA (st := st) Z s b ∨ b = stA (L.curW s)) →
      notification.send_signal st ar s1 a n badge ⦃ r =>
        ∃ σ2, ((), σ2) ∈ (sendSignal (Z := Unit) (specPtr n) badge.bv σ1).1 ∧ R r.1 r.2 σ2 ⦄) :
    syscall.decode_invocation st ar s a lbl len src (.Notification n badge true recv)
      block call donate first buf extra ⦃ LocalInvokePostA R block call donate
        (.invokeNotification (specPtr n) badge.bv) σ ⦄ := by
  rw [decodeNotification_programA]
  simp only [↓reduceIte]
  refine WP.spec_mono (ipcInvokeProgram_refinesA H hst H.curT H.sch.curThread hkc hr step) ?_
  rintro r ⟨he, σ1, σ2, h1, h2, hR⟩
  exact ⟨he, σ1, σ2, [], h1, performNotification_memA h2, hR⟩

/-- Transport a ratified SC body and its return data through the cap-kind
dispatcher. Early-finishing SC cases can carry their separate finish proof. -/
theorem sc_local_performA {s : S} {a : A} {σ : State Unit}
    {lbl len src buf sc size : U64} {block call donate : Bool}
    {extra : Array obj.Slot 3#usize} {op : SchedContextInvocation} {R : S → A → State Unit → Prop}
    (h : schedcontext.decode st ar s a lbl sc call extra ⦃ r => r.1 = .Ok () ∧ ∃ σ1 σ2 data,
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (data, σ2) ∈ (invokeSchedContext (Z := Unit) op σ1).1 ∧ R r.2.1 r.2.2 σ2 ⦄) :
    syscall.decode_invocation st ar s a lbl len src (.SchedContext sc size) block call donate false buf extra
      ⦃ LocalInvokePostA R block call donate (.invokeSchedContext op) σ ⦄ := by
  rw [decodeSc_programA]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine WP.spec_mono h ?_
  rintro r ⟨he, σ1, σ2, data, h1, h2, hR⟩
  exact ⟨he, σ1, σ2, data, h1, performSchedContext_memA h2, hR⟩

/-- Transfer the one-domain local DomainSet result to the same
perform post as IPC and scheduling-context invocations. -/
theorem domainSet_local_performA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {a : A}
    {σ : State Unit} (H : SchedSRA st Z m κ s σ) (hs : StEqA Z.T (L.mem s) σ)
    {len src buf x0 t : U64} {extra : Array obj.Slot 3#usize} {block call donate : Bool}
    (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hstall : smp.remote_tcb_stall st ar s a t = ok (s, a))
    {xc : Tcb} (hc : σ.kheap (specPtr (L.curW s)) = some (.tcb xc))
    (hr : runnable xc.tcbState = true)
    (hl : len ≠ 0#u64) (hd : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok 0#u64)
    (he : Array.index_usize extra 0#usize = ok x0) (hx : x0 ≠ 0#u64)
    (hextra : obj.Slot.cap st x0 s = ok (.Thread t)) :
    syscall.decode_invocation st ar s a fl4_abi.label.DomainSetSet len src .Domain block call donate
      false buf extra ⦃ LocalInvokePostA (fun s' a' σ' => a' = a ∧ ∃ Q',
        SchedSRA st { Z with Q := Q' } m κ s' σ' ∧ StEqA Z.T (L.mem s') σ')
        block call donate (.invokeDomain (.invokeDomainSet (specPtr t) 0)) σ ⦄ := by
  refine WP.spec_mono (decodeInvocation_domainSet_localA H hs ht hon hstall hc hr hl hd he hx hextra) ?_
  rintro r ⟨hr, har, σ1, σ2, Q', hR, hD, H2, hs2⟩
  refine ⟨hr, σ1, σ2, [], hR, performDomain_memA ?_, har, Q', H2, hs2⟩
  rw [hD]
  rfl

end
end
end Fl4ProofsA64.P3
