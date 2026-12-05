/-
P3 (AArch64): invoke local IPC bodies at the reached Restart state.

[J] The restart proof supplies the phase relation, including the actual
current thread, IPC queues and selected capability. Each local body
uses its own branch selector and returns its actual IPC successor.
-/
import Fl4ProofsA64.P3.InvokeRestartJointA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.NtfnSendA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- Compose the perform stage directly with an exact Restart post. -/
theorem localInvokeAtRestartA {s : S} {σ : State Unit}
    {J : S → State Unit → Prop} {R : S → A → State Unit → Prop}
    {op : Fl4Invocation} {blk call donate : Bool} {body : S → Result (S × A)}
    (restart : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ J s1 σ1 ⦄)
    (perform : ∀ s1 σ1, J s1 σ1 → body s1 ⦃ r => ∃ σ2 data,
      (.ok data, σ2) ∈ ((fl4PerformInvocation (Z := Unit) blk call donate op).run σ1).1 ∧
      R r.1 r.2 σ2 ⦄) :
    ipcInvokeProgramA st s body ⦃ LocalInvokePostA R blk call donate op σ ⦄ := by
  simp only [ipcInvokeProgramA, cur_thread_ok, bind_ok]
  refine WP.spec_bind restart ?_
  rintro s1 ⟨σ1, step, joint⟩
  refine WP.spec_bind (perform s1 σ1 joint) ?_
  rintro ⟨s2, a2⟩ ⟨σ2, data, invoke, post⟩
  exact (WP.spec_ok _).2 ⟨rfl, σ1, σ2, data, step, invoke, post⟩

/-- When an endpoint has no receiver, the reached relation selects
either the blocking queue append or the nonblocking identity. -/
theorem endpointNoReceiver_localA {s : S} {a : A} {σ : State Unit}
    {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}
    {Wr : State Unit → S → U64 → Prop}
    (ops : Endp.SchedOpsEA st T E R Bf SR) (hF : Endp.SchedFootEA st T E R Bf SR Wr)
    (place : Endp.EPlaced T E R Bf)
    {lbl len src buf e badge : U64} {recv grant grantReply block call donate first : Bool}
    {extra : Array obj.Slot 3#usize} {J : S → State Unit → Prop}
    (restart : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ J s1 σ1 ⦄)
    (ep : e ∈ E) (thread : L.curW s ∈ T)
    (selected : ∀ s1 σ1, J s1 σ1 →
      Endp.EpStateRel T E R Bf (L.mem s1) σ1 ∧ SR s1 σ1 ∧ σ1.curThread = specPtr (L.curW s) ∧
      (∃ x, σ1.kheap (specPtr e) = some (.endpoint x) ∧ Endp.CanBlockA false x) ∧
      (block = true → (∃ tcb, σ1.kheap (specPtr (L.curW s)) = some (.tcb tcb) ∧
        Endp.SndRunA σ1 (specPtr (L.curW s)) tcb) ∧
        ∀ xs, QueueRel (L.mem s1) T .Ep (Notif.qOf (L.mem s1) e) xs →
          PrioSorted (fun y => L.mem s1 (prioA y)) xs)) :
    syscall.decode_invocation st ar s a lbl len src (.Endpoint e badge true recv grant grantReply)
      block call donate first buf extra ⦃ LocalInvokePostA
        (fun s2 a2 σ2 => a2 = a ∧ Endp.EpStateRel T E R Bf (L.mem s2) σ2 ∧ SR s2 σ2)
        block call donate (.invokeEndpoint (specPtr e) badge.bv grant grantReply) σ ⦄ := by
  rw [decodeEndpoint_programA]
  simp only [↓reduceIte]
  refine localInvokeAtRestartA restart ?_
  intro s1 σ1 hs1
  obtain ⟨HE, HS, hc, ⟨x, hx, hb⟩, active⟩ := selected s1 σ1 hs1
  cases block
  · refine WP.spec_mono (Endp.send_ipc_noblockA s1 a σ1 HE ep hx hb call badge
      grant grantReply donate (L.curW s)) ?_
    rintro r ⟨rfl, h⟩
    refine ⟨σ1, [], performEndpoint_memA ?_, rfl, HE, HS⟩
    rw [hc, h]
    rfl
  · obtain ⟨⟨tcb, htcb, sndRun⟩, sorted⟩ := active rfl
    refine WP.spec_mono (Endp.send_ipc_blockA ops hF place s1 a σ1 HE HS thread htcb sndRun
      ep hx hb sorted call badge grant grantReply donate) ?_
    rintro r ⟨har, σ2, h, HE', HS', -⟩
    refine ⟨σ2, [], performEndpoint_memA ?_, har, HE', HS'⟩
    rw [hc, h]
    rfl

/-- An already active notification returns the matched badge update at
the exact Restart state. -/
theorem notificationActive_localA {s : S} {a : A} {σ : State Unit}
    {N T : Set U64} (place : Notif.NPlaced T N)
    {lbl len src buf n badge : U64} {recv block call donate first : Bool}
    {extra : Array obj.Slot 3#usize} {J : S → State Unit → Prop}
    (restart : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ J s1 σ1 ⦄)
    (hn : n ∈ N)
    (selected : ∀ s1 σ1, J s1 σ1 →
      Notif.NtfnStateRel N T (L.mem s1) σ1 ∧
        ∃ x b, σ1.kheap (specPtr n) = some (.notification x) ∧ x.ntfnObj = .activeNtfn b) :
    syscall.decode_invocation st ar s a lbl len src (.Notification n badge true recv)
      block call donate first buf extra ⦃ LocalInvokePostA
        (fun s2 a2 σ2 => a2 = a ∧ Notif.NtfnStateRel N T (L.mem s2) σ2)
        block call donate (.invokeNotification (specPtr n) badge.bv) σ ⦄ := by
  rw [decodeNotification_programA]
  simp only [↓reduceIte]
  refine localInvokeAtRestartA restart ?_
  intro s1 σ1 hs1
  obtain ⟨HN, x, b, hx, hb⟩ := selected s1 σ1 hs1
  refine WP.spec_mono (Notif.send_signal_active place s1 a σ1 HN hn hx hb badge) ?_
  rintro r ⟨har, σ2, step, HN', _, _⟩
  refine ⟨σ2, [], performNotification_memA ?_, har, HN'⟩
  rw [step]
  rfl

/-- The idle notification stores the first badge, including the case of
a bound TCB that is neither receiving nor running a guest. -/
theorem notificationIdle_localA {s : S} {a : A} {σ : State Unit}
    {N T : Set U64} (place : Notif.NPlaced T N)
    {lbl len src buf n badge : U64} {recv block call donate first : Bool}
    {extra : Array obj.Slot 3#usize} {J : S → State Unit → Prop}
    (restart : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ J s1 σ1 ⦄)
    (hn : n ∈ N)
    (selected : ∀ s1 σ1, J s1 σ1 →
      Notif.NtfnStateRel N T (L.mem s1) σ1 ∧
        ∃ x, σ1.kheap (specPtr n) = some (.notification x) ∧ x.ntfnObj = .idleNtfn ∧
          (x.ntfnBoundTcb = none ∨ ∃ t xt, x.ntfnBoundTcb = some t ∧
            σ1.kheap t = some (.tcb xt) ∧ receiveBlocked xt.tcbState = false ∧
              xt.tcbState ≠ .ext .runningVM)) :
    syscall.decode_invocation st ar s a lbl len src (.Notification n badge true recv)
      block call donate first buf extra ⦃ LocalInvokePostA
        (fun s2 a2 σ2 => a2 = a ∧ Notif.NtfnStateRel N T (L.mem s2) σ2)
        block call donate (.invokeNotification (specPtr n) badge.bv) σ ⦄ := by
  rw [decodeNotification_programA]
  simp only [↓reduceIte]
  refine localInvokeAtRestartA restart ?_
  intro s1 σ1 hs1
  obtain ⟨HN, x, hx, idle, bound⟩ := selected s1 σ1 hs1
  have send : notification.send_signal st ar s1 a n badge ⦃ r =>
      r.2 = a ∧ Notif.SingleRel (st := st) N T s1 σ1 (sendSignal (specPtr n) badge.bv σ1) r.1 ⦄ := by
    rcases bound with h | ⟨t, xt, hb, ht, hr, hv⟩
    · exact Notif.send_signal_idle_unbound place s1 a σ1 HN hn hx idle h badge
    · exact Notif.send_signal_idle_bound_idle place s1 a σ1 HN hn hx idle hb ht hr hv badge
  refine WP.spec_mono send ?_
  rintro r ⟨har, σ2, step, HN', _, _⟩
  refine ⟨σ2, [], performNotification_memA ?_, har, HN'⟩
  rw [step]
  rfl

/-- Wake the first waiting TCB with the selected scheduler operation at
the reached Restart state. -/
theorem notificationWaiting_localA {s : S} {a : A} {σ : State Unit}
    {N T : Set U64} {SR : S → State Unit → Prop} {DL : S → U64 → Prop}
    (hyps : Notif.SchedHypsA st N T SR) (ops : Notif.SchedOpsA st ar N T SR DL)
    (place : Notif.NPlaced T N)
    {lbl len src buf n badge : U64} {recv block call donate first : Bool}
    {extra : Array obj.Slot 3#usize} {J : S → State Unit → Prop}
    (restart : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ J s1 σ1 ⦄)
    (hn : n ∈ N)
    (selected : ∀ s1 σ1, J s1 σ1 →
      Notif.NtfnStateRel N T (L.mem s1) σ1 ∧ SR s1 σ1 ∧ DL s1 n ∧
        ∃ x q, σ1.kheap (specPtr n) = some (.notification x) ∧ x.ntfnObj = .waitingNtfn q ∧
          (∀ d ∈ T, specPtr d ∈ q → L.mem s1 (affA d) = L.cpu s1)) :
    syscall.decode_invocation st ar s a lbl len src (.Notification n badge true recv)
      block call donate first buf extra ⦃ LocalInvokePostA
        (fun s2 _ σ2 => Notif.NtfnStateRel N T (L.mem s2) σ2 ∧ SR s2 σ2)
        block call donate (.invokeNotification (specPtr n) badge.bv) σ ⦄ := by
  rw [decodeNotification_programA]
  simp only [↓reduceIte]
  refine localInvokeAtRestartA restart ?_
  intro s1 σ1 hs1
  obtain ⟨HN, HS, Hd, x, q, hx, hq, local'⟩ := selected s1 σ1 hs1
  refine WP.spec_mono (Notif.send_signal_waiting hyps ops place s1 a σ1 HN HS hn hx hq badge local' Hd) ?_
  rintro r ⟨_, σ2, step, HN', HS'⟩
  exact ⟨σ2, [], performNotification_memA step, HN', HS'⟩

end
end
end Fl4ProofsA64.P3
