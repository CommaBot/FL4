/-
P3 (aarch64, A64-P3 line RecvPreA): **a passive server's `ReplyRecv` that finds a waiting sender**, end to end: the
reply half from the syscall entry (`replyPassiveRecvEntryA`) composed with `handle_recv` on an endpoint with a waiting
sender that pushes no reply (`RecvPreA.recvSendA`).

* **`JSyscallA.replyPassiveRecvSendEntryA`**.

[S] those of the two halves; the receive half's are on the state after the reply half. No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CombinedFrontA
import Fl4ProofsA64.P3.Stage3RecvSendA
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
/-- **A passive server's `ReplyRecv` with a waiting non-pushing sender, from the syscall entry** (module docstring). -/
theorem JSyscallA.replyPassiveRecvSendEntryA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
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
      ∀ {p badge slot rv : U64} {send pg pgr blk canReply : Bool} {rc : capability.Cap} {sd : U64} {q : List ObjRef},
        cspace.lookup_cap st s3 (L.curW s3) (L.mem s3 (regWA (L.curW s3) layout.reg.CAP)) =
          ok (.Ok (.Endpoint p badge send true pg pgr)) →
        slot ∈ OS → SlotCov st OS s3 slot → capA st s3 slot = .Endpoint p badge send true pg pgr →
        RecvReplyPinA (st := st) s3 (L.curW s3) Rp canReply rc →
        ((rc = .Null ∧ rv = 0#u64) ∨ ∃ g, rc = .Reply rv g) →
        (∀ r g, rc = .Reply r g → ∃ rslot ∈ OS, capA st s3 rslot = .Reply r g) →
        p ∈ E → σ3.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))) →
        (∀ y, σ3.kheap σ3.curThread = some (.tcb y) → BndOKA N (L.mem s3) σ3 (L.curW s3) y blk) →
        (∀ y xt, σ3.kheap (specPtr sd) = some (.tcb y) → σ3.kheap σ3.curThread = some (.tcb xt) →
          (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
            ipcBufOfA false y = none ∨
            unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
          ∃ f, y.tcbFault = some f ∧
            ((∀ b, f ≠ .timeout b) → Endp.FaultOKA (L := L) s3 sd (ipcBufOfA true xt) y f)) →
        (rv ≠ 0#u64 → ∀ y, σ3.kheap (specPtr sd) = some (.tcb y) → ∀ e' dd, y.tcbState = .blockedOnSend e' dd →
          (dd.senderIsCall = true ∨ y.tcbFault ≠ none) →
            dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) →
        HRecvPostA st AR ar hPl.ipa n Z.Cs s3 a m blk canReply σ3
          (fun σ' => ((), σ') ∈ (specRecvSendA σ3.curThread (specPtr p) (optRef rv) (specPtr sd :: q) σ3).1) := by
  obtain ⟨s3, σ3, h1', h2, h3, h4, h5, Q, Rl, stack', P⟩ :=
    J.replyPassiveRecvEntryA hA hM hPl hfm hCs h1 hag hmb rep einfo ebuf elr eex hcap hr hk hcl hsnd hrcv hmax htu
      hconv hdsc hsw hhd hnt
  refine ⟨s3, σ3, h1', h2, h3, h4, h5, ?_⟩
  intro p badge slot rv send pg pgr blk canReply rc sd q c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  exact RecvPreA.recvSendA (Z := { Z with Q := Q, R := Rl }) hA hPl P hCs h1
    (fun b => by have := hmb b; unfold Fl4MinBudgetAgreeA at this; rwa [hag] at this) hmax htu c1 c2 c3 c4 c5 c6 c7
    c8 c9 c10 c11 c12

end

end

end Fl4ProofsA64.P3
