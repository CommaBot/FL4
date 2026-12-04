/-
P3 (aarch64, A64-P3 line RecvPreA): **`NBSendRecv` / `NBSendWait` whose send half wakes a thread, from the syscall
entry to `handle_recv`** (`P3/Stage3CombinedFrontA`'s front end over the first halves of
`P3/Stage3NBSignalWakeA` and `P3/Stage3NBSendIpcA`).

* **`JSyscallA.nbSignalWaitingRecvEntryA`**, **`nbSignalBoundRecvEntryA`**: the waking signals.
* **`JSyscallA.nbSendDeliverRecvEntryA`**: a send to a waiting receiver with its own SC.
* **`JSyscallA.nbSendDonRecvEntryA`**: a send donating the caller's SC to a passive receiver.

Compose with `JSyscallA.combinedDispatchA` and a `Recv` arm's `HRecvPostA`. [S] those of the first half. No named
premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CombinedFrontA
import Fl4ProofsA64.P3.Stage3NBSendIpcA
import Fl4ProofsA64.P3.Stage3SendDonPlainArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 1000000 in
/-- **A signal on a waiting notification, from the syscall entry to `handle_recv`** (module docstring). -/
theorem JSyscallA.nbSignalWaitingRecvEntryA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hn : fl4A64Platform.numNodes ≤ n)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e))
    {p badge : U64} {recv : Bool} (hcap : capA st s r1.slot = .Notification p badge true recv)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    {q : List ObjRef} (hw : x.ntfnObj = .waitingNtfn q) :
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧ L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨mi, sl, c, excaps, buffer, argsU, T⟩ := J.siteA einfo ebuf elr eex
  obtain ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hop, get2, mem3, hdec, hstate, eRun, haft, hcur3, own3, Q, Rl, P⟩ :=
    J.nbSignalWaitingFirstA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (blk := false) (call := false)
      (don := true) (fp := true) hA hM hPl hfm hCs h1 hn hmb hmax htu T.hOS T.cov hcap T.hext T.hSC hp hk hw
  have perf : (.ok [], σ2) ∈ ((fl4PerformInvocation (Z := Unit) false false true
      (.invokeNotification (specPtr p) badge.bv)).run σ1).1 := by
    have run : fl4PerformInvocation (Z := Unit) false false true (.invokeNotification (specPtr p) badge.bv) =
        (do withoutPreemption <| sendSignal (specPtr p) badge.bv
            Fl4Spec.NonDetE.returnOk []) := rfl
    rw [run, ExceptT.run_bind]
    exact mem_bindA.2 ⟨(.ok (), σ2), liftE_memA hop, Set.mem_singleton _⟩
  have F := J.frontOkA rep einfo ebuf elr eex (oper := .invokeNotification (specPtr p) badge.bv)
    (σ1 := σ1) (σ2 := σ2) (σ3 := σ3) (s2 := s2) (s3 := s3) (fun c hcr lbl args ci sl excaps buffer => by
      have h2 : CapEqA (.Notification p badge true recv) c := hcap ▸ hcr.2
      have ec : absCapA (.Notification p badge true recv) = c := h2
      rw [← ec, decodeNotification_specA, if_pos rfl]
      exact Set.mem_singleton _)
    hsp perf get2 mem3 hdec hstate eRun
  exact ⟨s3, σ3, F.1, F.2, haft, hcur3, own3, Q, Rl, P⟩

set_option maxHeartbeats 1000000 in
/-- **A signal to a bound receiver, from the syscall entry to `handle_recv`** (module docstring). -/
theorem JSyscallA.nbSignalBoundRecvEntryA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hn : fl4A64Platform.numNodes ≤ n)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e))
    {p badge : U64} {recv : Bool} (hcap : capA st s r1.slot = .Notification p badge true recv)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hidle : x.ntfnObj = .idleNtfn) {t : ObjRef} (hb : x.ntfnBoundTcb = some t) {xt : Tcb}
    (hkt : σ.kheap t = some (.tcb xt)) {e' : ObjRef} {ro : Option ObjRef} {d : ReceiverPayload}
    (hs : xt.tcbState = .blockedOnReceive e' ro d) :
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧ L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨mi, sl, c, excaps, buffer, argsU, T⟩ := J.siteA einfo ebuf elr eex
  obtain ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hop, get2, mem3, hdec, hstate, eRun, haft, hcur3, own3, Q, Rl, P⟩ :=
    J.nbSignalBoundFirstA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (blk := false) (call := false)
      (don := true) (fp := true) hA hM hPl hfm hCs h1 hn hmb hmax htu T.hOS T.cov hcap T.hext T.hSC hp hk hidle hb hkt hs
  have perf : (.ok [], σ2) ∈ ((fl4PerformInvocation (Z := Unit) false false true
      (.invokeNotification (specPtr p) badge.bv)).run σ1).1 := by
    have run : fl4PerformInvocation (Z := Unit) false false true (.invokeNotification (specPtr p) badge.bv) =
        (do withoutPreemption <| sendSignal (specPtr p) badge.bv
            Fl4Spec.NonDetE.returnOk []) := rfl
    rw [run, ExceptT.run_bind]
    exact mem_bindA.2 ⟨(.ok (), σ2), liftE_memA hop, Set.mem_singleton _⟩
  have F := J.frontOkA rep einfo ebuf elr eex (oper := .invokeNotification (specPtr p) badge.bv)
    (σ1 := σ1) (σ2 := σ2) (σ3 := σ3) (s2 := s2) (s3 := s3) (fun c hcr lbl args ci sl excaps buffer => by
      have h2 : CapEqA (.Notification p badge true recv) c := hcap ▸ hcr.2
      have ec : absCapA (.Notification p badge true recv) = c := h2
      rw [← ec, decodeNotification_specA, if_pos rfl]
      exact Set.mem_singleton _)
    hsp perf get2 mem3 hdec hstate eRun
  exact ⟨s3, σ3, F.1, F.2, haft, hcur3, own3, Q, Rl, P⟩

set_option maxHeartbeats 1000000 in
/-- **A send to a receiver with its own SC, from the syscall entry to `handle_recv`** (module docstring). -/
theorem JSyscallA.nbSendDeliverRecvEntryA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e))
    {p badge : U64} {recv grant grantReply : Bool}
    (hcap : capA st s r1.slot = .Endpoint p badge true recv grant grantReply)
    (hp : p ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext ≠ none)
    (hdne : specPtr d ≠ σ.curThread) :
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧ L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨mi, sl, c, excaps, buffer, argsU, T⟩ := J.siteA einfo ebuf elr eex
  obtain ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hop, get2, mem3, hdec, hstate, eRun, haft, hcur3, own3, Q, Rl, P⟩ :=
    J.nbSendDeliverFirstA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (fp := true) hA hM hPl hfm
      hCs h1 hmb hmax htu T.hOS T.cov hcap T.hext T.hSC hp hk hsnd hrcv hdne
  have f1 : σ1.curThread = σ.curThread := by rw [hσ1]; rfl
  have perf : (.ok [], σ2) ∈ ((fl4PerformInvocation (Z := Unit) false false true
      (.invokeEndpoint (specPtr p) badge.bv grant grantReply)).run σ1).1 := by
    refine liftE_memA (mem_bindA.2 ⟨(σ.curThread, σ1), ?_, ?_⟩)
    · rw [← f1]; exact Set.mem_singleton _
    · exact mem_bindA.2 ⟨((), σ2), hop, Set.mem_singleton _⟩
  have F := J.frontOkA rep einfo ebuf elr eex (oper := .invokeEndpoint (specPtr p) badge.bv grant grantReply)
    (σ1 := σ1) (σ2 := σ2) (σ3 := σ3) (s2 := s2) (s3 := s3) (fun c hcr lbl args ci sl excaps buffer => by
      have h2 : CapEqA (.Endpoint p badge true recv grant grantReply) c := hcap ▸ hcr.2
      have ec : absCapA (.Endpoint p badge true recv grant grantReply) = c := h2
      rw [← ec, decodeEndpoint_specA, if_pos rfl]
      exact Set.mem_singleton _)
    hsp perf get2 mem3 hdec hstate eRun
  exact ⟨s3, σ3, F.1, F.2, haft, hcur3, own3, Q, Rl, P⟩

set_option maxHeartbeats 1000000 in
/-- **A send donating to a passive receiver, from the syscall entry to `handle_recv`** (module docstring). -/
theorem JSyscallA.nbSendDonRecvEntryA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e))
    {p badge : U64} {recv grant grantReply : Bool}
    (hcap : capA st s r1.slot = .Endpoint p badge true recv grant grantReply)
    (hp : p ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbSchedContext = none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd)
    (hV : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) = 0#u64) :
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧ L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = none) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨mi, sl, c, excaps, buffer, argsU, T⟩ := J.siteA einfo ebuf elr eex
  obtain ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hop, get2, mem3, hdec, hstate, eRun, haft, hcur3, own3, Q, Rl, P⟩ :=
    J.nbSendDonFirstA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (fp := true) hA hM hPl hfm
      hCs h1 hmb hmax htu T.hOS T.cov hcap T.hext T.hSC hp hk hsnd hrcv hV
  have f1 : σ1.curThread = σ.curThread := by rw [hσ1]; rfl
  have perf : (.ok [], σ2) ∈ ((fl4PerformInvocation (Z := Unit) false false true
      (.invokeEndpoint (specPtr p) badge.bv grant grantReply)).run σ1).1 := by
    refine liftE_memA (mem_bindA.2 ⟨(σ.curThread, σ1), ?_, ?_⟩)
    · rw [← f1]; exact Set.mem_singleton _
    · exact mem_bindA.2 ⟨((), σ2), hop, Set.mem_singleton _⟩
  have F := J.frontOkA rep einfo ebuf elr eex (oper := .invokeEndpoint (specPtr p) badge.bv grant grantReply)
    (σ1 := σ1) (σ2 := σ2) (σ3 := σ3) (s2 := s2) (s3 := s3) (fun c hcr lbl args ci sl excaps buffer => by
      have h2 : CapEqA (.Endpoint p badge true recv grant grantReply) c := hcap ▸ hcr.2
      have ec : absCapA (.Endpoint p badge true recv grant grantReply) = c := h2
      rw [← ec, decodeEndpoint_specA, if_pos rfl]
      exact Set.mem_singleton _)
    hsp perf get2 mem3 hdec hstate eRun
  exact ⟨s3, σ3, F.1, F.2, haft, hcur3, own3, Q, Rl, P⟩

end

end

end Fl4ProofsA64.P3
