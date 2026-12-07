/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, `replyPush` without donation**: the Reply object is linked to the caller and the
caller blocks on it. Holds for every policy and all labels: the two writes are of objects that, when observed, are equal in the
two runs. The donating branch (`bindScReply`, `schedContextDonate`: scheduler and release queues) is **not** covered.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfIpcWait

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] [ExtView Z]

/-- Caller, callee and Reply object exist, and the push does not donate a scheduling context. -/
structure NoDonatePre (caller callee r : ObjRef) (canDonate : Bool) (σ : State Z) : Prop where
  hasCaller : ∃ x, σ.kheap caller = some (.tcb x)
  hasCallee : ∃ x, σ.kheap callee = some (.tcb x)
  hasReply : ∃ y, σ.kheap r = some (.reply y)
  noDonate : ¬ ((tcbAt σ caller).tcbSchedContext ≠ none ∧ (tcbAt σ callee).tcbSchedContext = none ∧ canDonate = true)

def replyPushStep (σ : State Z) (caller r : ObjRef) : State Z :=
  blockStep (updK σ r (.reply { replyAt σ r with replyTcb := some caller })) caller (tcbAt σ caller) (.blockedOnReply r)

theorem replyPush_noDonate_out {caller callee r : ObjRef} {cd : Bool} {σ : State Z}
    (h : NoDonatePre caller callee r cd σ) :
    replyPush (Z := Z) caller callee r cd σ = ({((), replyPushStep σ caller r)}, False) := by
  obtain ⟨x, hx⟩ := h.hasCaller
  obtain ⟨z, hz⟩ := h.hasCallee
  obtain ⟨y, hy⟩ := h.hasReply
  have ex : tcbAt σ caller = x := by simp only [tcbAt, hx]
  have ez : tcbAt σ callee = z := by simp only [tcbAt, hz]
  have ey : replyAt σ r = y := by simp only [replyAt, hy]
  have nd := h.noDonate
  rw [ex, ez] at nd
  have cr : caller ≠ r := fun c => by rw [c, hy] at hx; simp at hx
  have k : (updK σ r (.reply { y with replyTcb := some caller })).kheap caller = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne cr, hx]
  unfold replyPush replyPushStep
  rw [ex, ey,
    nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbSchedContext caller σ = ({(x.tcbSchedContext, σ)}, False) from
      threadGet_eq _ hx),
    nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbSchedContext callee σ = ({(z.tcbSchedContext, σ)}, False) from
      threadGet_eq _ hz),
    nd_bind_one (setReplyTcb_eq (some caller) hy),
    nd_bind_one (setThreadState_block_eq (ts := .blockedOnReply r) k rfl)]
  unfold NonDet.when
  rw [if_neg nd]
  rfl

/-- **`replyPush` without donation respects reads.** -/
theorem replyPush_noDonate_reads_respects (aag : PASA L) (l : L) (caller callee r : ObjRef) (cd : Bool) :
    ReadsRespects aag l (NoDonatePre (Z := Z) caller callee r cd) (replyPush caller callee r cd) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => replyPushStep σ caller r)
    (fun σ h => congrArg Prod.fst (replyPush_noDonate_out h)) (fun s t hI hA hs ht => ?_)
  obtain ⟨x, hx⟩ := hs.hasCaller
  obtain ⟨x', hx'⟩ := ht.hasCaller
  obtain ⟨y, hy⟩ := hs.hasReply
  obtain ⟨y', hy'⟩ := ht.hasReply
  have e1 : tcbAt s caller = x := by simp only [tcbAt, hx]
  have e2 : tcbAt t caller = x' := by simp only [tcbAt, hx']
  have e3 : replyAt s r = y := by simp only [replyAt, hy]
  have e4 : replyAt t r = y' := by simp only [replyAt, hy']
  have cr : caller ≠ r := fun c => by rw [c, hy] at hx; simp at hx
  have w := write2_equiv hI hA r (NonArch.reply { y with replyTcb := some caller })
    (NonArch.reply { y' with replyTcb := some caller }) fun h => by
      have c := kheap_eq_of_obs hI hA h
      rw [hy, hy'] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  unfold replyPushStep
  rw [e1, e2, e3, e4]
  -- the TCB write: when `caller` is observed, the two runs' TCBs are equal in `s` and `t`
  have ko : ∀ (u : State Z) (z : Reply), u.kheap caller = (updK u r (.reply z)).kheap caller := fun u z => by
    rw [updK_kheap, Function.update_of_ne cr]
  exact blockStep_equiv w.1 w.2 (.blockedOnReply r) ((ko s _).symm.trans hx) ((ko t _).symm.trans hx')

end

end Fl4ProofsA64.P4
