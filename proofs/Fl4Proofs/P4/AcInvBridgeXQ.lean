/-
P4 (DESIGN.md §9), S2f, x86: **`AcInvBridgeXQ` — stub compile of the queue / link bridge** (`AcInvQcapA`, `AcInvQrA`; Step-0
`handoff/x86-acinv-bridge-step0.md`).  The non-syscall events (interrupt, faults) read only these two records, so this is the part of the bridge
they need.  `BridgeQ` collects the x86 P3 facts they come from (`SchedValid`, `SInv.NtfnQB`, `SInv.EpQB`) and, labelled **`[J-x86-bridge?]`**, the
facts I did not find on x86 P3 (cap → object existence over the *spec* slots, endpoint queue kind, notification back link, reply-stack `Nodup`,
uniqueness and the reply → SC back link).
-/
import Fl4Proofs.P4.AcInvQA
import Fl4Proofs.P3.SchedValid
import Fl4Proofs.P3.SpecInvNtfnQ

namespace Fl4Proofs.P4

open Fl4Spec

noncomputable section

structure BridgeQ (σ : State Unit) : Prop where
  /-- x86 P3: `JAtZ.sv`. -/
  sv : Fl4Proofs.P3.Sched.SchedValid σ
  /-- x86 P3: `SInvA.nq` (`SInvXV` ∋ `SInvBV` ∋ `SInvA`). -/
  nq : Fl4Proofs.P3.SInv.NtfnQB σ
  /-- **[J-x86-bridge?]** l4v `valid_cap` for caps in holder slots of the spec heap: the object of the cap's kind exists
  (`P3.Sched.CapObjAt`, used by P3's finalise proofs; its entry-level source is not located). -/
  capObj : ∀ sl c, HolderOkA σ sl.1 → capsOfState σ sl = some c → Fl4Proofs.P3.Sched.CapObjAt σ c
  /-- **[J-x86-bridge?]** the queue kind: a queued thread of a send (receive) queue is `blockedOnSend` (`blockedOnReceive`) on it
  (`SchedValid.sendQ/recvQ` give the converse; `JEntryAt.epQ : EpQPre` is the candidate). -/
  epKind : ∀ e y, σ.kheap e = some (.endpoint y) → ∀ u ∈ y.epQueue, ∃ x, σ.kheap u = some (.tcb x) ∧ EpQueuedSt y e x.tcbState
  /-- **[J-x86-bridge?]** the notification back link: a notification's bound TCB is bound to it (`SchedValid.ntfnTcb` is existence only). -/
  boundBack : ∀ n y t, σ.kheap n = some (.notification y) → y.ntfnBoundTcb = some t →
    ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbBoundNotification = some n
  /-- **[J-x86-bridge?]** a reply stack has no repeats. -/
  nodup : ∀ sc y k, σ.kheap sc = some (.schedContext y k) → y.scReplies.Nodup
  /-- **[J-x86-bridge?]** a reply is in the stack of at most one SC. -/
  uniq : ∀ sc y k sc' y' k' r, σ.kheap sc = some (.schedContext y k) → σ.kheap sc' = some (.schedContext y' k') →
    r ∈ y.scReplies → r ∈ y'.scReplies → sc = sc'
  /-- **[J-x86-bridge?]** the reply → SC back link: a Reply object's SC has it at the head of its stack. -/
  replyScHead : ∀ r z p, σ.kheap r = some (.reply z) → z.replySc = some p →
    ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scReplies.head? = some r

variable {σ : State Unit}

theorem AcInvQcapA.ofBridgeQ (X : BridgeQ σ) : AcInvQcapA σ where
  epCap sl p b r hh hc := by
    obtain ⟨y, hy⟩ := X.capObj sl _ hh hc
    exact ⟨y, hy, fun u hu => X.epKind p y hy u hu⟩
  ntfnCap sl p b r hh hc := by
    obtain ⟨y, hy⟩ := X.capObj sl _ hh hc
    exact ⟨y, hy, fun q hq u hu => (Fl4Proofs.P3.SInv.ntfnQB_iff σ).1 X.nq p y q u hy hq hu |>.imp fun _ h => h,
      fun t ht => X.boundBack p y t hy ht⟩
  replyCap sl r rr hh hc := by
    obtain ⟨z, hz⟩ := X.capObj sl _ hh hc
    exact ⟨z, hz, fun t ht => X.sv.replyTcb r z t hz ht⟩

theorem AcInvQrA.ofBridgeQ (X : BridgeQ σ) : AcInvQrA σ where
  scStack sc y k hk := by
    refine ⟨X.nodup sc y k hk, fun r hr => ?_⟩
    obtain ⟨xr, hxr, h1, h2⟩ := X.sv.replies sc y k r hk hr
    refine ⟨xr, hxr, ?_⟩
    by_cases hh : y.scReplies.head? = some r
    · rw [if_pos hh]; exact h1 hh
    · rw [if_neg hh]; exact h2 hh
  scStackUniq := X.uniq
  tcbReplySc t x r z p _ _ hz hp := X.replyScHead r z p hz hp
  capReplySc sl r rr z p _ _ hz hp := X.replyScHead r z p hz hp

end

end Fl4Proofs.P4
