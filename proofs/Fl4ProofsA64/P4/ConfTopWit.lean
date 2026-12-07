/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, the stitched tops hold on the partner branches**: in the two-label pairs of
`P4/ConfSendPartnerWit` (`pW`: sender `1`, endpoint `2`, Reply object `3`, a receiver `5` waiting) and `P4/ConfRecvPartnerWit`
(`qW`: receiver `1`, a sender `5` waiting), every partner predicate of `ConfSendTop` / `ConfRecvTop` holds at both states, `lo` can
read `1`, `2` and the head thread, and `lo` cannot tell the two states apart. Covered: a plain Send, a Call with GrantReply, a Call
without Grant to a receiver with and without a Reply object; a plain receive, a Call received without a Reply cap, a Call received
with a Reply cap with GrantReply and without Grant.

**Limit:** the states `pW` / `qW` are not shown to be `PasRefined`, so this is satisfiability of the predicates, not a reachability
result; the same-state witness with `PasRefined` is the end-of-wave-2 item.

These use the raw tops (`canRead e` and `canRead p` as hypotheses, discharged here by the policy); the invariant-form tops need
`EpCapPre` at a state that also has a waiting thread, which is not built. No premises.
-/
import Fl4ProofsA64.P4.ConfSendTop
import Fl4ProofsA64.P4.ConfRecvTop
import Fl4ProofsA64.P4.ConfSendPartnerWit
import Fl4ProofsA64.P4.ConfRecvPartnerWit

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

theorem ep52 : EpPeer (wAag gW ExL.lo) 5 2 := ⟨.syncSend, Or.inl rfl, by simp [wAag, gW, gOf]⟩

theorem canRead_lo {x : ObjRef} (hx : x ≠ 0) : (wAag gW ExL.lo).canRead x := by
  show SubjectReads gW ExL.lo ((wAag gW ExL.lo).objAbs x)
  have e : (wAag gW ExL.lo).objAbs x = ExL.lo := if_neg hx
  rw [e]; exact .lrefl

theorem plN : plP.senderCanGrant = false := rfl

/-- The call payload without Grant or GrantReply. -/
def cnP : SenderPayload := { senderBadge := 7, senderCanGrant := false, senderCanGrantReply := false, senderIsCall := true }

theorem qW_callN (o : Notification) : CallWait 1 2 5 3 cnP (qW cnP o) where
  toSendHead := qW_head cnP rfl o
  reply := ⟨{ replyTcb := none, replySc := none }, by simp [qW, qB, updK], rfl⟩

theorem pW_pairs : ∀ r, ReadsEquiv (wAag gW ExL.lo) (pW r nIdle) (pW r nAct) ∧
    AffectsEquiv (wAag gW ExL.lo) ExL.lo (pW r nIdle) (pW r nAct) := fun r => ⟨(pW_pair r).1, (pW_pair r).2.1⟩

/-- `sendIpc`: the partner predicate holds at both states of each pair, for each of the four kinds of partner. -/
theorem sendIpc_top_partner_nonvacuous :
    (∀ o, SendPre (wAag gW ExL.lo) 1 2 true false false false (pW none o)) ∧           -- plain Send
    (∀ o, SendPre (wAag gW ExL.lo) 1 2 true true false true (pW (some 3) o)) ∧           -- Call, GrantReply
    (∀ o, SendPre (wAag gW ExL.lo) 1 2 true true false false (pW none o)) ∧             -- Call, no grant, no Reply object
    (∀ o, SendPre (wAag gW ExL.lo) 1 2 true true false false (pW (some 3) o)) ∧         -- Call, no grant, linked Reply object
    (∀ r, ReadsEquiv (wAag gW ExL.lo) (pW r nIdle) (pW r nAct) ∧ AffectsEquiv (wAag gW ExL.lo) ExL.lo (pW r nIdle) (pW r nAct) ∧
      pW r nIdle ≠ pW r nAct) ∧
    (wAag gW ExL.lo).canRead (1 : ObjRef) ∧ (wAag gW ExL.lo).canRead (2 : ObjRef) := by
  refine ⟨fun o => Or.inl ⟨5, pW_head none o, ep52⟩, fun o => Or.inl ⟨(5, 3), pW_call o, ep52⟩,
    fun o => Or.inl (Or.inl ⟨5, pW_head none o, ep52⟩), fun o => Or.inl (Or.inr ⟨(5, 3), pW_call o, ep52⟩),
    fun r => ⟨(pW_pair r).1, (pW_pair r).2.1, (pW_pair r).2.2⟩, canRead_lo (by decide), canRead_lo (by decide)⟩

/-- `receiveIpc`: the same for the receive side. -/
theorem receiveIpc_top_partner_nonvacuous :
    (∀ o, RecvPre (wAag gW ExL.lo) 1 2 true (qW plP o)) ∧                              -- plain Send waiting
    (∀ o, RecvPre (wAag gW ExL.lo) 1 2 true (qW clP o)) ∧                              -- Call waiting, no Reply cap passed
    (∀ o, RecvReplyPre (wAag gW ExL.lo) 1 2 3 (qW clP o)) ∧                            -- Call with GrantReply, Reply cap
    (∀ o, RecvReplyPre (wAag gW ExL.lo) 1 2 3 (qW cnP o)) ∧                            -- Call without Grant, Reply cap
    (∀ p, ReadsEquiv (wAag gW ExL.lo) (qW p nIdle) (qW p nAct) ∧ AffectsEquiv (wAag gW ExL.lo) ExL.lo (qW p nIdle) (qW p nAct) ∧
      qW p nIdle ≠ qW p nAct) ∧
    (wAag gW ExL.lo).canRead (2 : ObjRef) := by
  refine ⟨fun o => Or.inl (Or.inl ⟨(5, plP), qW_head plP rfl o, ep52⟩), fun o => Or.inl (Or.inl ⟨(5, clP), qW_head clP rfl o, ep52⟩),
    fun o => Or.inl (Or.inl ⟨(5, clP), qW_call o, rfl, ep52⟩), fun o => Or.inl (Or.inl ⟨(5, cnP), qW_callN o, rfl, ep52⟩),
    fun p => ⟨(qW_pair p).1, (qW_pair p).2.1, (qW_pair p).2.2⟩, canRead_lo (by decide)⟩

end

end Fl4ProofsA64.P4
