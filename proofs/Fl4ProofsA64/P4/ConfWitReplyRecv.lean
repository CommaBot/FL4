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
import Fl4ProofsA64.P4.ConfWitReply

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

theorem fBase_recvReplyPreD (o : Notification) : RecvReplyPreD (wAag gF ExL.lo) 1 2 3 (jS (fBase o)) :=
  Or.inl (Or.inr ⟨fBase_reply_wait o, fBase_ns o, fBase_quiet o, fun y h => by
    rw [k3_of] at h; simp only [Option.some.injEq, KernelObject.reply.injEq] at h; subst h; rfl⟩)

theorem replyRecv_pre_wit (o : Notification) :
    ReplyRecvPre (wAag gF ExL.lo) 1 3 2 3 false (jS (fBase o)) := by
  have hn : ReplyNone 3 (jS (fBase o)) := ⟨defaultReply, k3_of _, rfl⟩
  refine ⟨Or.inl (Or.inl hn), fun x hx => ?_⟩
  rw [doReplyTransfer_none_out hn] at hx
  obtain rfl : x = ((), jS (fBase o)) := hx
  exact fBase_recvReplyPreD o

/-- All premises of `replyRecv_reads_respects` and its precondition hold at once. -/
theorem replyRecv_wit (o : Notification) :
    (wAag gF ExL.lo).canRead 1 ∧ (wAag gF ExL.lo).canRead 3 ∧ (wAag gF ExL.lo).objAbs 1 = (wAag gF ExL.lo).subject ∧
      (wAag gF ExL.lo).canRead 2 ∧ ReplyRecvPre (wAag gF ExL.lo) 1 3 2 3 false (jS (fBase o)) :=
  ⟨gF_canRead (by decide), gF_canRead (by decide), gF_own, gF_canRead (by decide), replyRecv_pre_wit o⟩


theorem replyPlainStep_kheap_reply {σ : State Unit} {p r d : ObjRef} {y : Reply} (hy : σ.kheap r = some (.reply y)) (hrd : r ≠ d) :
    (replyPlainStep σ p r d).kheap r = some (.reply { y with replyTcb := none }) := by
  have er : replyAt σ r = y := by simp only [replyAt, hy]
  simp [replyPlainStep, runStep, blockStep_kheap, unlinkStep, updK_kheap, Function.update_of_ne, hrd, er]

/-- **`ReplyRecvPre` where the Reply does something**: a plain Reply to the waiting caller `5` (`repS o`, Reply object `3` links it), after which the thread's endpoint `2` is
idle with no sender, the Reply object `3` is free again (the Reply unlinked it) and the thread has no bound notification: `RecvReplyPreD` holds in the post-state. -/
theorem replyRecv_wit_plain (o : Notification) : ReplyRecvPre (wAag gF ExL.lo) 1 3 2 3 false (repS o) := by
  refine ⟨Or.inl (Or.inr (Or.inl ⟨5, repS_head o⟩)), fun x hx => ?_⟩
  rw [doReplyTransfer_plain_out (repS_head o)] at hx
  obtain rfl : x = ((), replyPlainStep (repS o) 1 3 5) := hx
  have k1 : (replyPlainStep (repS o) 1 3 5).kheap 1 = some (.tcb (fRply o).t1) := by
    rw [replyPlainStep_kheap_other (by decide) (by decide)]; exact k1_of _
  have k2 : (replyPlainStep (repS o) 1 3 5).kheap 2 = some (.endpoint .idleEP) := by
    rw [replyPlainStep_kheap_other (by decide) (by decide)]; exact k2_of _
  have k3 : (replyPlainStep (repS o) 1 3 5).kheap 3 = some (.reply { (fRply o).rp with replyTcb := none }) :=
    replyPlainStep_kheap_reply (σ := repS o) (p := 1) (r := 3) (d := 5) (k3_of (fRply o)) (by decide)
  have hw : EpWaitReplyPre (wAag gF ExL.lo) 1 2 3 (replyPlainStep (repS o) 1 3 5) :=
    { thread := ⟨_, k1⟩
      peer := gF_peer 1 (by decide)
      ep := ⟨.idleEP, k2, fun y hy => by simp [Endpoint.epQueue] at hy⟩
      reply := ⟨_, k3⟩ }
  refine Or.inl (Or.inr ⟨hw, ?_, ?_, ?_⟩)
  · intro q h
    rw [k2] at h
    simp only [Option.some.injEq, KernelObject.endpoint.injEq] at h
    subst h
    exact Or.inl rfl
  · intro x h
    rw [k1] at h
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
    subst h
    exact Or.inl rfl
  · intro y h
    rw [k3] at h
    simp only [Option.some.injEq, KernelObject.reply.injEq] at h
    subst h
    rfl

/-- A non-blocking Send on an idle endpoint does nothing. -/
theorem sendIpc_nb_idle {σ : State Unit} {e : ObjRef} (call : Bool) (badge : Badge) (cg cgr cd : Bool) (p : ObjRef)
    (hq : σ.kheap e = some (.endpoint .idleEP)) : sendIpc (Z := Unit) false call badge cg cgr cd p e σ = ({((), σ)}, False) := by
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  rfl

/-- **`NbSendRecvPre` is satisfiable**: a non-blocking Send on the idle endpoint `2` is dropped, then the receive with the free Reply object `3` finds no sender. -/
theorem nbSendRecv_pre_wit (o : Notification) (badge : Badge) :
    NbSendRecvPre (wAag gF ExL.lo) 1 2 2 3 badge false false (jS (fBase o)) := by
  refine ⟨Or.inr (Or.inr ⟨rfl, ⟨.idleEP, k2_of _⟩, fBase_nr o⟩), fun x hx => ?_⟩
  rw [sendIpc_nb_idle false badge false false true 1 (k2_of _)] at hx
  obtain rfl : x = ((), jS (fBase o)) := hx
  exact fBase_recvReplyPreD o

end

end Fl4ProofsA64.P4
