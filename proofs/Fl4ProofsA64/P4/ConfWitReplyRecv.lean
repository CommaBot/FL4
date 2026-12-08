/-
P4 (DESIGN.md §9), confidentiality **C3d, the `ReplyRecv` precondition is satisfiable**: in the state `jS (fBase o)` (the subject's thread `1`
with an idle endpoint `2`, a free Reply object `3`, no sender) the Reply branch `ReplyNone` holds, the Reply does nothing, and the receive with
a Reply cap then satisfies `RecvReplyPreD` (the no-sender branch). So `ReplyRecvPre` (the per-state precondition of
`replyRecv_reads_respects`) and the premises `hp`, `hr`, `hown`, `he` of that theorem hold together under `wAag gF ExL.lo`.
**Note**: object `3` is used twice, as the Reply object of the first invocation (`r`) and as the Reply object the receive reserves (`r'`); this witness has the Reply do nothing
(`ReplyNone`). The Reply that does something is `replyRecv_wit_plain` below.
-/
import Fl4ProofsA64.P4.ConfReplyRecv
import Fl4ProofsA64.P4.ConfWitVar

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

theorem replyRecv_pre_wit (o : Notification) :
    ReplyRecvPre (wAag gF ExL.lo) 1 3 2 3 false (jS (fBase o)) := by
  have hn : ReplyNone 3 (jS (fBase o)) := ⟨defaultReply, k3_of _, rfl⟩
  refine ⟨Or.inl (Or.inl hn), fun x hx => ?_⟩
  rw [doReplyTransfer_none_out hn] at hx
  obtain rfl : x = ((), jS (fBase o)) := hx
  exact Or.inl (Or.inr ⟨fBase_reply_wait o, fBase_ns o, fBase_quiet o, fun y h => by
    rw [k3_of] at h; simp only [Option.some.injEq, KernelObject.reply.injEq] at h; subst h; rfl⟩)

/-- All premises of `replyRecv_reads_respects` and its precondition hold at once. -/
theorem replyRecv_wit (o : Notification) :
    (wAag gF ExL.lo).canRead 1 ∧ (wAag gF ExL.lo).canRead 3 ∧ (wAag gF ExL.lo).objAbs 1 = (wAag gF ExL.lo).subject ∧
      (wAag gF ExL.lo).canRead 2 ∧ ReplyRecvPre (wAag gF ExL.lo) 1 3 2 3 false (jS (fBase o)) :=
  ⟨gF_canRead (by decide), gF_canRead (by decide), gF_own, gF_canRead (by decide), replyRecv_pre_wit o⟩

end

end Fl4ProofsA64.P4
