/-
P3 (AArch64): the remaining local IPC invocations at the reached Restart.

An endpoint with a waiting receiver (without and with selected local SC
donation) and an idle notification bound to a receive-blocked TCB.
Each reuses the ratified body theorem and returns its actual successor
through `LocalInvokePostA`. The caller supplies the reached branch facts
as `selected` at the exact post-Restart state.
-/
import Fl4ProofsA64.P3.LocalIpcInvokeA
import Fl4ProofsA64.P3.LocalInvokePostA
import Fl4ProofsA64.P3.IpcScSendPushA
import Fl4ProofsA64.P3.EpSendRecvA
import Fl4ProofsA64.P3.IpcCancelA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- Endpoint with a waiting receiver and no selected reply donation. -/
theorem endpointRecv_localA {s : S} {a : A} {σ : State Unit}
    {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}
    {Wr : State Unit → S → U64 → Prop}
    (ops : Endp.SchedOpsEA st T E R Bf SR) (hF : Endp.SchedFootEA st T E R Bf SR Wr)
    (place : Endp.EPlaced T E R Bf)
    {lbl len src buf e badge : U64} {recv grant grantReply block call donate first : Bool}
    {extra : Array obj.Slot 3#usize} {J : S → State Unit → Prop}
    (restart : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ J s1 σ1 ⦄)
    (ep : e ∈ E) (thread : L.curW s ∈ T)
    (selected : ∀ s1 σ1, J s1 σ1 → σ1.curThread = specPtr (L.curW s) ∧
      ∃ (th : TypedHeapA) (kb : U64), PlaceA th kb ∧
        Endp.EpStateRel T E R Bf (L.mem s1) σ1 ∧ SR s1 σ1 ∧ StateRelA th (L.mem s1) σ1 ∧
        SlotsValidA th (L.mem s1) ∧ Endp.BufCover st T Bf s1 σ1 ∧ Endp.BufNativeA T (L.mem s1) ∧
        (∀ y, IsSlotA th y → ¬ Endp.EWrite T E R Bf y ∧
          ¬ Endp.EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64)) ∧
        th (L.curW s) = some .tcb ∧
        ∃ xt, σ1.kheap (specPtr (L.curW s)) = some (.tcb xt) ∧ tsCode xt.tcbState ≠ 3 ∧
        ∃ (d : U64) (q : List ObjRef),
          σ1.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))) ∧
          th d = some .tcb ∧
          ∃ xd, σ1.kheap (specPtr d) = some (.tcb xd) ∧
          (∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ1) ∧
          RepOKA σ1 (specPtr d) ∧ L.mem s1 (affA d) = L.cpu s1 ∧
          ((xt.tcbFault = none ∧ (grant = false ∨ ipcBufOfA false xt = none ∨
            unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
            ∃ f, xt.tcbFault = some f ∧ Endp.FaultOKA (L := L) s1 (L.curW s) (ipcBufOfA true xd) xt f) ∧
          ((call = false ∧ xt.tcbFault = none ∧ donate = false) ∨
            ((call = true ∨ xt.tcbFault ≠ none) ∧
              ((grant = false ∧ grantReply = false) ∨
                ∀ e' r dd, xd.tcbState ≠ .blockedOnReceive e' (some r) dd) ∧
              Endp.SndRunA σ1 (specPtr (L.curW s)) xt))) :
    syscall.decode_invocation st ar s a lbl len src (.Endpoint e badge true recv grant grantReply)
      block call donate first buf extra ⦃ LocalInvokePostA
        (fun s2 a2 σ2 => a2 = a ∧ Endp.EpStateRel T E R Bf (L.mem s2) σ2 ∧ SR s2 σ2)
        block call donate (.invokeEndpoint (specPtr e) badge.bv grant grantReply) σ ⦄ := by
  rw [decodeEndpoint_programA]
  simp only [↓reduceIte]
  refine localInvokeAtRestartA restart ?_
  intro s1 σ1 hs1
  obtain ⟨hc, th, kb, hPl, HE, HS, hSt, hV, hC, hNat, hoff, hth, xt, hkt, hnb, d, q, hk, hdh,
    xd, hkd, hu, hrep, hon, hcase, hbr⟩ := selected s1 σ1 hs1
  refine WP.spec_mono (Endp.send_ipc_recvA ops hF place hPl s1 a σ1 HE HS hSt hV hC hNat hoff
    thread hth hkt hnb ep hk hdh hkd hu hrep hon badge grant grantReply block call
    donate hcase hbr) ?_
  rintro r ⟨har, _, σ2, h, HE', HS', -⟩
  have h' : ((), σ2) ∈ (sendIpc (Z := Unit) block call badge.bv grant grantReply donate σ1.curThread
      (specPtr e) σ1).1 := by rw [hc]; exact h
  exact ⟨σ2, [], performEndpoint_memA h', har, HE', HS'⟩

/-- Endpoint with a waiting receiver that has a reply object: the selected
send pushes the sender's SC donation, then wakes the receiver. -/
theorem endpointRecvDonate_localA {s : S} {a : A} {σ : State Unit}
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : Endp.EPlaced Z.T E R Bf)
    {lbl len src buf e badge : U64} {recv grant grantReply block call first : Bool}
    {extra : Array obj.Slot 3#usize} {J : S → State Unit → Prop}
    (restart : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ J s1 σ1 ⦄)
    (ep : e ∈ E) (thread : L.curW s ∈ Z.T)
    (selected : ∀ s1 σ1, J s1 σ1 → σ1.curThread = specPtr (L.curW s) ∧
      ∃ (stack : U64 → List U64) (kb : U64),
        SchedSRA st Z m κ s1 σ1 ∧ Endp.EpStateRel Z.T E R Bf (L.mem s1) σ1 ∧
        ReplyStackRelA (L.mem s1) R Z.C σ1 (scNameA m) stack ∧ PlaceA Z.th kb ∧
        StateRelA Z.th (L.mem s1) σ1 ∧ SlotsValidA Z.th (L.mem s1) ∧
        Endp.BufCover st Z.T Bf s1 σ1 ∧ Endp.BufNativeA Z.T (L.mem s1) ∧
        (∀ y, IsSlotA Z.th y → ¬ Endp.EWrite Z.T E R Bf y ∧
          ¬ Endp.EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64)) ∧
        ∃ xt, σ1.kheap (specPtr (L.curW s)) = some (.tcb xt) ∧
          Endp.SndRunA σ1 (specPtr (L.curW s)) xt ∧
        ∃ (d : U64) (q : List ObjRef),
          σ1.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))) ∧ d ∈ Z.T ∧
          ∃ xd, σ1.kheap (specPtr d) = some (.tcb xd) ∧
          (∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ1) ∧
          RepOKA σ1 (specPtr d) ∧
          ((xt.tcbFault = none ∧ (grant = false ∨ ipcBufOfA false xt = none ∨
            unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
            ∃ f, xt.tcbFault = some f ∧ Endp.FaultOKA (L := L) s1 (L.curW s) (ipcBufOfA true xd) xt f) ∧
          ∃ (sc r : U64), sc ∈ Z.C ∧ sc ≠ 0#u64 ∧ r ∈ R ∧ ReplyIsolatedA (L.mem s1) Z.C stack r ∧
            L.mem s1 (scA (L.curW s)) = sc ∧ L.mem s1 (scA d) = 0#u64 ∧
            L.mem s1 (affA (L.curW s)) = L.cpu s1 ∧ L.mem s1 (affA d) = L.cpu s1 ∧
            L.mem s1 (affA d) = L.mem s1 (scCoreA sc) ∧
            L.mem s1 (core.num.U64.wrapping_add (L.curW s) 3664#u64) = 0#u64 ∧
            NotIdleScA m (scNameA m sc) ∧
            (∃ dd : ReceiverPayload, xd.tcbState = .blockedOnReceive (specPtr e) (some (specPtr r)) dd) ∧
            (call = true ∨ xt.tcbFault ≠ none) ∧ (grant = true ∨ grantReply = true) ∧
            (∀ σ2 σ3 σ4,
              doIpcTransfer (Z := Unit) (specPtr (L.curW s)) (some (specPtr e)) badge.bv grant (specPtr d)
                (updK σ1 (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))) =
                  ({((), σ2)}, False) →
              replyUnlinkTcb (Z := Unit) (specPtr d) (specPtr r) σ2 = ({((), σ3)}, False) →
              replyPush (Z := Unit) (specPtr (L.curW s)) (specPtr d) (specPtr r) true σ3 =
                ({((), σ4)}, False) →
              RelIfBoundSc σ4 (specPtr d))) :
    syscall.decode_invocation st ar s a lbl len src (.Endpoint e badge true recv grant grantReply)
      block call true first buf extra ⦃ LocalInvokePostA
        (fun s2 a2 σ2 => a2 = a ∧ Endp.EpStateRel Z.T E R Bf (L.mem s2) σ2 ∧
          IpcSchedRelA st Z m κ s2 σ2 ∧ ∃ stack', ReplyStackRelA (L.mem s2) R Z.C σ2 (scNameA m) stack')
        block call true (.invokeEndpoint (specPtr e) badge.bv grant grantReply) σ ⦄ := by
  rw [decodeEndpoint_programA]
  simp only [↓reduceIte]
  refine localInvokeAtRestartA restart ?_
  intro s1 σ1 hs1
  obtain ⟨hc, stack, kb, H, HE, HS, hPl, hSt, hV, hC, hNat, hoff, xt, hkt, hRun, d, q, hk, hd, xd, hkd,
    hu, hrep, hcase, sc, r, hsc, hsc0, hr, hi, hfs, hd0, hfon, hon, hmig, hvcpu, hni, ⟨dd, hRecv⟩,
    hcf, hg, hRel⟩ := selected s1 σ1 hs1
  refine WP.spec_mono (Endp.send_ipc_recv_pushDonateA a H P PE HE HS hPl hSt hV hC hNat hoff thread hkt
    hRun ep hk hd hkd hu hrep badge grant grantReply block call hcase hsc hsc0 hr hi hfs hd0 hfon hon hmig
    hvcpu hni hRecv hcf hg hRel) ?_
  rintro r' ⟨har, σ2, h, HE', H', HS'⟩
  have h' : ((), σ2) ∈ (sendIpc (Z := Unit) block call badge.bv grant grantReply true σ1.curThread
      (specPtr e) σ1).1 := by rw [hc, h]; rfl
  exact ⟨σ2, [], performEndpoint_memA h', har, HE', H', _, HS'⟩

/-- An idle notification whose bound TCB is receive-blocked: the bound TCB's
IPC is cancelled and it is woken with the badge. -/
theorem notificationIdleBoundRecv_localA {s : S} {a : A} {σ : State Unit}
    {N T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop} {DL : S → U64 → Prop}
    (hyps : Notif.SchedHypsA st N T SR) (ops : Notif.SchedOpsA st ar N T SR DL)
    (opsE : Endp.SchedOpsEA st T E R Bf SR) (place : IPlacedA N T E R Bf)
    {lbl len src buf n badge : U64} {recv block call donate first : Bool}
    {extra : Array obj.Slot 3#usize} {J : S → State Unit → Prop}
    (restart : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ J s1 σ1 ⦄)
    (hn : n ∈ N)
    (selected : ∀ s1 σ1, J s1 σ1 →
      Notif.NtfnStateRel N T (L.mem s1) σ1 ∧ Endp.EpStateRel T E R Bf (L.mem s1) σ1 ∧ SR s1 σ1 ∧
        ∃ x, σ1.kheap (specPtr n) = some (.notification x) ∧ x.ntfnObj = .idleNtfn ∧
        ∃ t tcb, x.ntfnBoundTcb = some t ∧ σ1.kheap t = some (.tcb tcb) ∧
          receiveBlocked tcb.tcbState = true ∧ RepOKA σ1 t ∧
          L.mem s1 (tBlockA (L.mem s1 (nBoundA n))) ∈ E ∧
          (∀ e', epBlocked tcb.tcbState = some e' →
            ∃ z, σ1.kheap e' = some (.endpoint z) ∧ t ∈ z.epQueue) ∧
          L.mem s1 (affA (L.mem s1 (nBoundA n))) = L.cpu s1 ∧ DL s1 n) :
    syscall.decode_invocation st ar s a lbl len src (.Notification n badge true recv)
      block call donate first buf extra ⦃ LocalInvokePostA
        (fun s2 _ σ2 => Notif.NtfnStateRel N T (L.mem s2) σ2 ∧ SR s2 σ2)
        block call donate (.invokeNotification (specPtr n) badge.bv) σ ⦄ := by
  rw [decodeNotification_programA]
  simp only [↓reduceIte]
  refine localInvokeAtRestartA restart ?_
  intro s1 σ1 hs1
  obtain ⟨HN, HE, HS, x, hx, idle, t, tcb, hb, hkt, hrb, hrep, heE, hz, hon, hdl⟩ := selected s1 σ1 hs1
  refine WP.spec_mono (Notif.send_signal_idle_bound_recv hyps ops opsE place s1 a σ1 HN HE HS hn hx idle
    hb hkt hrb hrep heE hz badge hon hdl) ?_
  rintro r ⟨_, σ2, step, HN', HS'⟩
  exact ⟨σ2, [], performNotification_memA step, HN', HS'⟩

end
end
end Fl4ProofsA64.P3
