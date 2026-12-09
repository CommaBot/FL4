/-
P4 (DESIGN.md §9), confidentiality **C3r, `cancelIpc` of a thread blocked receiving with a Reply object** (l4v `cancel_ipc_reads_respects`, the `blocked_cancel_ipc` arm with `reply_opt`).

Also the one non-local read of the reply stack, `scWithReply`: `scWithReply_agree`. `scWithReply r` scans every scheduling context of the heap; under `PasRefined`
in both runs and `canRead r` every scheduling context whose reply stack holds `r` is readable (the `scReply` edge and the C0 rule `schedBind`: a reader of the Reply
object reads the stack's context, the Architect-accepted reply-stack rule), so the two runs find the same context.

`cancelIpc t` for `t` blocked on the endpoint `e` with the Reply object `r` linking back to it: the fault clear, the endpoint dequeue, `reply_unlink_tcb` (the reply
object's `replyTcb := none`, the thread `Inactive`), then `Inactive` again (`cancelStR`). The thread has the Reply object's label (`recvReplyLabel`), so the reply is
readable and written the same in both runs.

Hypotheses: `hsub : canRead t`, `PasRefined` in both runs, and the branch precondition `CancelRcvPre` (both runs in the same branch). No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.ConfInvGenLemmas
import Fl4ProofsA64.P4.ConfCancel
import Fl4ProofsA64.P4.ConfSc
import Fl4ProofsA64.P3.EpCancelIpcA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-! ### The reply stack's scheduling context -/

theorem sc_stack_readable {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {sc r : ObjRef}
    (h : ∃ s n, σ.kheap sc = some (.schedContext s n) ∧ r ∈ s.scReplies) (hr : aag.canRead r) : aag.canRead sc :=
  SubjectReads.schedBind hr (hp.objs _ _ _ (StateObjsToPolicy.scReply sc r h))

/-- **`scWithReply` agrees in two related runs** when the Reply object is readable. -/
theorem scWithReply_agree {aag : PASA L} {l : L} {s t : State Z} (hps : PasRefined aag s) (hpt : PasRefined aag t)
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {r : ObjRef} (hr : aag.canRead r) :
    scWithReply (Z := Z) r s = scWithReply (Z := Z) r t := by
  have hf : (fun p => decide (∃ sc n, s.kheap p = some (.schedContext sc n) ∧ r ∈ sc.scReplies)) =
      (fun p => decide (∃ sc n, t.kheap p = some (.schedContext sc n) ∧ r ∈ sc.scReplies)) := by
    funext p
    apply decide_eq_decide.mpr
    constructor
    · intro h
      have e := kheap_eq_of_obs hI hA (Or.inl (sc_stack_readable hps h hr) : aag.canRead p ∨ aag.canAffect l p)
      obtain ⟨sc, n, hk, hm⟩ := h
      exact ⟨sc, n, by rw [← e]; exact hk, hm⟩
    · intro h
      have e := kheap_eq_of_obs hI hA (Or.inl (sc_stack_readable hpt h hr) : aag.canRead p ∨ aag.canAffect l p)
      obtain ⟨sc, n, hk, hm⟩ := h
      exact ⟨sc, n, by rw [e]; exact hk, hm⟩
  unfold scWithReply
  rw [hf]

/-! ### A thread blocked receiving with a Reply object -/

/-- The thread `t` is blocked receiving on the endpoint `e` with the Reply object `r`, queued there, and `r` links back to it. -/
def CancelRcvPre (t e r : ObjRef) (σ : State Z) : Prop :=
  ∃ x z xr d, σ.kheap t = some (.tcb x) ∧ x.tcbState = .blockedOnReceive e (some r) d ∧ σ.kheap e = some (.endpoint z) ∧ t ∈ z.epQueue ∧
    σ.kheap r = some (.reply xr) ∧ xr.replyTcb = some t

/-- The writes of the receive-with-reply cancel: the fault clear `T1`, the dequeued endpoint `Q`, the unlinked reply `R`, the thread `T2` (inactive, twice). -/
def cancelStR (σ : State Z) (t e r : ObjRef) (T1 T2 : Tcb) (Q R : KernelObject) : State Z :=
  stsAct (updK (stsAct (updK (updK (updK (updK σ t (.tcb T1)) e Q) r R) t (.tcb T2)) t) t (.tcb T2)) t

theorem cancelIpc_rcv_eq {σ : State Z} {t e r : ObjRef} {x : Tcb} {z : Endpoint} {xr : Reply} {d : ReceiverPayload}
    (hk : σ.kheap t = some (.tcb x)) (hs : x.tcbState = .blockedOnReceive e (some r) d) (hke : σ.kheap e = some (.endpoint z))
    (hq : t ∈ z.epQueue) (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t) :
    cancelIpc t σ = ({((), cancelStR σ t e r { x with tcbFault := none } { { x with tcbFault := none } with tcbState := .inactive }
      (.endpoint (epDeq z t)) (.reply { xr with replyTcb := none }))}, False) := by
  have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
  have hrt : r ≠ t := fun c => by subst c; rw [hk] at hkr; cases hkr
  have hre : r ≠ e := fun c => by subst c; rw [hke] at hkr; cases hkr
  refine cancelIpc_blockedD hk (some r) (Or.inr ⟨e, d, hs⟩) ?_
  generalize hT1 : ({ x with tcbFault := none } : Tcb) = T1
  rw [hs]
  have hke1 : (updK σ t (.tcb T1)).kheap e = some (.endpoint z) := by
    rw [updK_kheap, Function.update_of_ne het]; exact hke
  have hdq := tcbEpDequeue_eq (t := t) hke1 hq
  have hkr2 : (updK (updK σ t (.tcb T1)) e (.endpoint (epDeq z t))).kheap r = some (.reply xr) := by
    rw [updK_kheap, Function.update_of_ne hre, updK_kheap, Function.update_of_ne hrt]; exact hkr
  have hkt2 : (updK (updK σ t (.tcb T1)) e (.endpoint (epDeq z t))).kheap t = some (.tcb T1) := by
    rw [updK_kheap, Function.update_of_ne het.symm, updK_kheap, Function.update_self]
  have hun := replyUnlinkTcb_eqD (σ := updK (updK σ t (.tcb T1)) e (.endpoint (epDeq z t))) hkr2 hback hkt2
    (ep := e) (d := d) (by rw [← hT1]; exact hs)
  have hk4 : (stsAct (updK (updK (updK (updK σ t (.tcb T1)) e (.endpoint (epDeq z t))) r (.reply { xr with replyTcb := none })) t
      (.tcb { T1 with tcbState := .inactive })) t).kheap t = some (.tcb { T1 with tcbState := .inactive }) := by
    rw [stsAct_kheap, updK_kheap, Function.update_self]
  have := bci_replyD (ts := .blockedOnReceive e (some r) d) (t := t) (e := e) (r := r) rfl hdq hun hk4
  exact this

/-- **Both equivalences across the writes of `cancelStR`**. -/
theorem cancelStR_equiv {aag : PASA L} {l : L} {s s' : State Z} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (t e r : ObjRef) (T1 T2 : Tcb) (hT2 : runnable T2.tcbState = false) (Qs Qt Rs Rt : KernelObject) (hQs : NonArch Qs)
    (hQt : NonArch Qt) (hQ : (aag.canRead e ∨ aag.canAffect l e) → Qs = Qt) (hRs : NonArch Rs) (hRt : NonArch Rt)
    (hR : (aag.canRead r ∨ aag.canAffect l r) → Rs = Rt) :
    ReadsEquiv aag (cancelStR s t e r T1 T2 Qs Rs) (cancelStR s' t e r T1 T2 Qt Rt) ∧
      AffectsEquiv aag l (cancelStR s t e r T1 T2 Qs Rs) (cancelStR s' t e r T1 T2 Qt Rt) := by
  have I1 := hI.write_same t (NonArch.tcb T1)
  have A1 := hA.write_same t (NonArch.tcb T1)
  have wr : ∀ {a b : State Z} (q : ObjRef) (Os Ot : KernelObject), NonArch Os → NonArch Ot → ((aag.canRead q ∨ aag.canAffect l q) → Os = Ot) →
      ReadsEquiv aag a b → AffectsEquiv aag l a b →
      ReadsEquiv aag (updK a q Os) (updK b q Ot) ∧ AffectsEquiv aag l (updK a q Os) (updK b q Ot) := by
    intro a b q Os Ot hOs hOt hO hIa hAa
    by_cases hobs : aag.canRead q ∨ aag.canAffect l q
    · obtain rfl := hO hobs
      exact ⟨hIa.write_same q hOs, hAa.write_same q hOs⟩
    · push_neg at hobs
      exact ⟨hIa.write_unobs hOs hOt hobs.1, hAa.write_unobs hOs hOt hobs.2⟩
  have k1 := wr e Qs Qt hQs hQt hQ I1 A1
  have k2 := wr r Rs Rt hRs hRt hR k1.1 k1.2
  have hns : ∀ σ' : State Z, ¬ schedulable t (updK σ' t (.tcb T2)) = true := fun σ' h => by
    have := (Fl4ProofsA64.P3.Sched.schedulable_partsAD h).1 T2 (by rw [updK_kheap, Function.update_self])
    rw [hT2] at this; cases this
  have I3 := k2.1.write_same t (NonArch.tcb T2)
  have A3 := k2.2.write_same t (NonArch.tcb T2)
  have I4 := ReadsEquiv.stsAct_equiv I3 (hns _) (hns _)
  have A4 := AffectsEquiv.stsAct_equiv I3 A3 (hns _) (hns _)
  have I5 := I4.write_same t (NonArch.tcb T2)
  have A5 := A4.write_same t (NonArch.tcb T2)
  exact ⟨ReadsEquiv.stsAct_equiv I5 (hns _) (hns _), AffectsEquiv.stsAct_equiv I5 A5 (hns _) (hns _)⟩

/-- **`reads_respects` of `cancelIpc` for a thread blocked receiving with a Reply object.** -/
theorem cancelIpc_rcv_reads_respects (aag : PASA L) (l : L) (t e r : ObjRef) (hsub : aag.canRead t) :
    ReadsRespects aag l (fun s => PasRefined aag s ∧ CancelRcvPre t e r s) (cancelIpc t : SMonad Z Unit) := by
  intro s s' hI hA ⟨hp, x, z, xr, d, hk, hs, hke, hq, hkr, hb⟩ ⟨hp', x', z', xr', d', hk', hs', hke', hq', hkr', hb'⟩ a ha a' ha'
  rw [cancelIpc_rcv_eq hk hs hke hq hkr hb] at ha
  rw [cancelIpc_rcv_eq hk' hs' hke' hq' hkr' hb'] at ha'
  obtain rfl := Set.mem_singleton_iff.mp ha
  obtain rfl := Set.mem_singleton_iff.mp ha'
  refine ⟨rfl, ?_⟩
  have e0 := kheap_eq_of_obs hI hA (Or.inl hsub)
  rw [hk, hk'] at e0
  obtain rfl : x = x' := KernelObject.tcb.inj (Option.some.inj e0)
  have hrr : aag.canRead r := by
    have := hp.recvReplyLabel t x e r d hk hs
    show SubjectReads aag.policy aag.subject (aag.objAbs r)
    rw [← this]; exact hsub
  have e3 := kheap_eq_of_obs hI hA (Or.inl hrr : aag.canRead r ∨ aag.canAffect l r)
  rw [hkr, hkr'] at e3
  obtain rfl : xr = xr' := KernelObject.reply.inj (Option.some.inj e3)
  exact cancelStR_equiv hI hA t e r _ _ rfl _ _ _ _ (NonArch.endpoint _) (NonArch.endpoint _) (fun hobs => by
    have e2 := kheap_eq_of_obs hI hA hobs
    rw [hke, hke'] at e2
    obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
    try rfl) (NonArch.reply _) (NonArch.reply _) (fun _ => rfl)

end

end Fl4ProofsA64.P4
