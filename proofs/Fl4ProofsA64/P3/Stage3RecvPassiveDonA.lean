/-
P3 (aarch64, A64-P3 line asmrecv): **the consumers of the three donating receive arms**.

* **`RecvPreA.waitActiveDon_oneNodeA`**, **`recvBoundActiveDon_oneNodeA`**: `hdl` (`DonLocalA`) discharged by
  `JStage3BA.donLocal_single` (`numNodes = 1`).
* **`JSyscallA.replyPassiveRecvWaitDonEntryA`**, **`replyPassiveRecvPushDonEntryA`**,
  **`nbSendDonRecvBoundDonEntryA`**: a first half that leaves the caller passive, composed with the arm; `hpas` comes
  from the first half.

[S] `hne` (notification's SC is not the current SC; `ntfnSc = curSc` is reachable and in the scope table), `hV`
  (sender
without a bound VCPU), and those of both halves, the receive half's on the state after the first. No named premise.
New module.
-/
import Fl4ProofsA64.P3.Stage3NBWakeEntryA
import Fl4ProofsA64.P3.Stage3RecvBoundDonA
import Fl4ProofsA64.P3.Stage3RecvPushDonA
import Fl4ProofsA64.P3.Stage3SigWakeRecA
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
/-- **`waitActiveDonA` with `hdl` discharged** (`numNodes = 1`). [S] `hne`: the notification's SC is
not the current SC (the case `ntfnSc = curSc` is reachable and belongs to the scope table). -/
theorem RecvPreA.waitActiveDon_oneNodeA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ
      m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot : U64} {send canReply blk : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Notification p badge send true)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hsc : capA st s slot = .Notification p badge send true)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    {b0 : Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (hbt : x.ntfnBoundTcb = some σ.curThread ∨ x.ntfnBoundTcb = none)
    (hpas : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = none)
    (hne : x.ntfnSc ≠ some σ.curSc) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk canReply σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        ((), σ') ∈ (specRecvTail σ.curThread (specPtr p) (rsPreσA σ σ.curThread (specPtr p) y x b0)).1) :=
  RecvPreA.waitActiveDonA hA hPl J hCs hmb hmax htu hcap hslot hcov hsc hp hk hact hbt hpas hne
    (J.toJStage3A.toBA.donLocal_single hCs h1 hp)

set_option maxHeartbeats 1000000 in
/-- **`recvBoundActiveDonA` with `hdl` discharged** (`numNodes = 1`). [S] `hne`: the notification's SC is
not the current SC (the case `ntfnSc = curSc` is reachable and belongs to the scope table). -/
theorem RecvPreA.recvBoundActiveDon_oneNodeA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ
      m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {pe badge slot : U64} {send grant grantReply blk : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint pe badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint pe badge send true grant grantReply)
    (hpe : pe ∈ E) {xe : Endpoint} (hke : σ.kheap (specPtr pe) = some (.endpoint xe))
    {p : U64} (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    {b0 : Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbBoundNotification = some (specPtr p))
    (hpas : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = none)
    (hne : x.ntfnSc ≠ some σ.curSc) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk false σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        ((), σ') ∈ (specCompleteTail σ.curThread (specPtr p) (rsPreσA σ σ.curThread (specPtr p) y x b0)).1) :=
  RecvPreA.recvBoundActiveDonA hA hPl J hCs hmb hmax htu hcap hslot hcov hsc hpe hke hp hk hact hbn hpas hne
    (J.toJStage3A.toBA.donLocal_single hCs h1 hp)

set_option maxHeartbeats 1000000 in
/-- **A passive server's `ReplyRecv` on an active notification with an SC**, from the syscall entry. [S] `hne`. -/
theorem JSyscallA.replyPassiveRecvWaitDonEntryA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ
      m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e))
    {r : U64} {grant : Bool} (hcap : capA st s r1.slot = .Reply r grant)
    (hr : r ∈ Rp) {xr : Reply} (hk : σ.kheap (specPtr r) = some (.reply xr)) {d : U64}
    (hcl : xr.replyTcb = some (specPtr d))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hdsc : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext = none)
    (hsw : scWithReply (specPtr r) σ = some σ.curSc)
    (hhd : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → y.scReplies.head? = some (specPtr r))
    (hnt : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → isEpCap y.tcbTimeoutHandler = false) :
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧ L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = none) ∧
      ∀ {pr badge' slot : U64} {send canReply blk : Bool} {x : Notification} {b0 : Badge},
        cspace.lookup_cap st s3 (L.curW s3) (L.mem s3 (regWA (L.curW s3) layout.reg.CAP)) =
      ok (.Ok (.Notification pr badge' send true)) →
        slot ∈ OS →
        SlotCov st OS s3 slot →
        capA st s3 slot = .Notification pr badge' send true →
        pr ∈ N →
        σ3.kheap (specPtr pr) = some (.notification x) →
        x.ntfnObj = .activeNtfn b0 →
        (x.ntfnBoundTcb = some σ3.curThread ∨ x.ntfnBoundTcb = none) →
        x.ntfnSc ≠ some σ3.curSc →
        HRecvPostA st AR ar hPl.ipa n Z.Cs s3 a m blk canReply σ3
          (fun σ' => ∃ y, σ3.kheap σ3.curThread = some (.tcb y) ∧
            ((), σ') ∈ (specRecvTail σ3.curThread (specPtr pr) (rsPreσA σ3 σ3.curThread (specPtr pr) y x b0)).1) := by
  obtain ⟨s3, σ3, h1', h2, h3, h4, h5, Q, Rl, stack', P⟩ :=
    J.replyPassiveRecvEntryA hA hM hPl hfm hCs h1 hag hmb rep einfo ebuf elr eex hcap hr hk hcl hsnd hrcv hmax
      htu hconv hdsc hsw hhd hnt
  refine ⟨s3, σ3, h1', h2, h3, h4, h5, ?_⟩
  intro pr badge' slot send canReply blk x b0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  exact RecvPreA.waitActiveDon_oneNodeA (Z := { Z with Q := Q, R := Rl }) hA hPl P hCs h1 
    (fun b => by have := hmb b; unfold Fl4MinBudgetAgreeA at this; rwa [hag] at this) hmax htu
    c1 c2 c3 c4 c5 c6 c7 c8 h5 c9

set_option maxHeartbeats 1000000 in
/-- **A passive server's `ReplyRecv` that finds a pushing sender with an SC**, from the syscall entry. [S] `hV`. -/
theorem JSyscallA.replyPassiveRecvPushDonEntryA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ
      m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e))
    {r : U64} {grant : Bool} (hcap : capA st s r1.slot = .Reply r grant)
    (hr : r ∈ Rp) {xr : Reply} (hk : σ.kheap (specPtr r) = some (.reply xr)) {d : U64}
    (hcl : xr.replyTcb = some (specPtr d))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hdsc : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext = none)
    (hsw : scWithReply (specPtr r) σ = some σ.curSc)
    (hhd : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → y.scReplies.head? = some (specPtr r))
    (hnt : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → isEpCap y.tcbTimeoutHandler = false) :
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧ L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = none) ∧
      ∀ {pr badge' slot rr rslot : U64} {send grant' grantReply' blk rg : Bool} {sd : U64} {qr : List ObjRef},
        cspace.lookup_cap st s3 (L.curW s3) (L.mem s3 (regWA (L.curW s3) layout.reg.CAP)) =
      ok (.Ok (.Endpoint pr badge' send true grant' grantReply')) →
        slot ∈ OS →
        SlotCov st OS s3 slot →
        capA st s3 slot = .Endpoint pr badge' send true grant' grantReply' →
        cspace.lookup_cap st s3 (L.curW s3) (L.mem s3 (regWA (L.curW s3) layout.reg.REPLY)) = ok (.Ok (.Reply rr rg))
          →
        rslot ∈ OS →
        capA st s3 rslot = .Reply rr rg →
        rr ∈ Rp →
        L.mem s3 (Endp.rTcbA rr) = 0#u64 →
        pr ∈ E →
        σ3.kheap (specPtr pr) = some (.endpoint (.sendEP (specPtr sd :: qr))) →
        (∀ y, σ3.kheap σ3.curThread = some (.tcb y) → BndOKA N (L.mem s3) σ3 (L.curW s3) y blk) →
        (∀ y xt, σ3.kheap (specPtr sd) = some (.tcb y) → σ3.kheap σ3.curThread = some (.tcb xt) →
      y.tcbSchedContext ≠ none ∧ ∀ e' dd,
      y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
        (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true)) →
        (∀ y xt, σ3.kheap (specPtr sd) = some (.tcb y) → σ3.kheap σ3.curThread = some (.tcb xt) →
      (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false y = none ∨
        unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      ∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s3 sd (ipcBufOfA true xt) y f) →
        L.mem s3 (core.num.U64.wrapping_add sd 3664#u64) = 0#u64 →
        HRecvPostA st AR ar hPl.ipa n Z.Cs s3 a m blk true σ3
          (fun σ' => ((), σ') ∈ (specRecvSendA σ3.curThread (specPtr pr) (some (specPtr rr)) (specPtr sd :: qr)
            σ3).1) := by
  obtain ⟨s3, σ3, h1', h2, h3, h4, h5, Q, Rl, stack', P⟩ :=
    J.replyPassiveRecvEntryA hA hM hPl hfm hCs h1 hag hmb rep einfo ebuf elr eex hcap hr hk hcl hsnd hrcv hmax
      htu hconv hdsc hsw hhd hnt
  refine ⟨s3, σ3, h1', h2, h3, h4, h5, ?_⟩
  intro pr badge' slot rr rslot send grant' grantReply' blk rg sd qr c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
    c15
  exact RecvPreA.recvPushDonA (Z := { Z with Q := Q, R := Rl }) hA hPl P hCs h1 
    (fun b => by have := hmb b; unfold Fl4MinBudgetAgreeA at this; rwa [hag] at this) hmax htu
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 h5 c15

set_option maxHeartbeats 1000000 in
/-- **A donating `NBSendWait` on an endpoint with an active bound notification**, from the syscall entry. [S] `hne`.
  -/
theorem JSyscallA.nbSendDonRecvBoundDonEntryA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ
      m)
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
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext = none)
    (hV : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) = 0#u64) :
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧ L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = none) ∧
      ∀ {pe badge' slot : U64} {send grant' grantReply' blk : Bool} {xe : Endpoint} {pr : U64} {x : Notification} {b0
        : Badge},
        cspace.lookup_cap st s3 (L.curW s3) (L.mem s3 (regWA (L.curW s3) layout.reg.CAP)) =
      ok (.Ok (.Endpoint pe badge' send true grant' grantReply')) →
        slot ∈ OS →
        SlotCov st OS s3 slot →
        capA st s3 slot = .Endpoint pe badge' send true grant' grantReply' →
        pe ∈ E →
        σ3.kheap (specPtr pe) = some (.endpoint xe) →
        pr ∈ N →
        σ3.kheap (specPtr pr) = some (.notification x) →
        x.ntfnObj = .activeNtfn b0 →
        (∀ y, σ3.kheap σ3.curThread = some (.tcb y) → y.tcbBoundNotification = some (specPtr pr)) →
        x.ntfnSc ≠ some σ3.curSc →
        HRecvPostA st AR ar hPl.ipa n Z.Cs s3 a m blk false σ3
          (fun σ' => ∃ y, σ3.kheap σ3.curThread = some (.tcb y) ∧
            ((), σ') ∈ (specCompleteTail σ3.curThread (specPtr pr) (rsPreσA σ3 σ3.curThread (specPtr pr) y x b0)).1)
              := by
  obtain ⟨s3, σ3, h1', h2, h3, h4, h5, Q, Rl, P⟩ :=
    J.nbSendDonRecvEntryA hA hM hPl hfm hCs h1 hmb hmax htu rep einfo ebuf elr eex hcap hp hk hsnd hrcv hV
  refine ⟨s3, σ3, h1', h2, h3, h4, h5, ?_⟩
  intro pe badge' slot send grant' grantReply' blk xe pr x b0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  exact RecvPreA.recvBoundActiveDon_oneNodeA (Z := { Z with Q := Q, R := Rl }) hA hPl P hCs h1 hmb hmax htu c1 c2 c3
    c4 c5 c6 c7 c8 c9 c10 h5 c11

end

end

end Fl4ProofsA64.P3
