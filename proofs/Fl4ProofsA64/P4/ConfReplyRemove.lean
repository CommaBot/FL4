/-
P4 (DESIGN.md §9), confidentiality **C3r, `cancelIpc` of a thread blocked on a reply** (l4v `cancel_ipc_reads_respects`, the `reply_remove_tcb` arm).

`cancelIpc t` for `t` in `blockedOnReply r` clears the fault and runs `replyRemoveTcb t r`: it finds the scheduling context whose reply stack holds `r`
(`scWithReply r`, a scan of the whole heap: `scWithReply_agree`), drops `r` and everything after it from the stack (one write to that context) and unlinks `r`
(its `replySc` when it is the head, then `reply_unlink_tcb`: its `replyTcb`, the thread `Inactive`). Two shapes, by whether a context holds `r`:
no context (`cancelSt`, with the reply object), or one (`cancelStS`: the fault clear, the context, the reply twice, the thread).

The Reply object is readable when the thread is (`replyTcb` edge and the C0 rule `replyFwd`); the stack's context is readable when the Reply object is (`schedBind`):
every write is to an object whose value is the same in both runs. Hypotheses: `hsub : canRead t`, `PasRefined` in both runs, `CancelReplyPre` in both runs.
No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.ConfInvGenLemmas
import Fl4ProofsA64.P4.ConfCancelReply
import Fl4ProofsA64.P3.EpFaultTmoA
import Fl4ProofsA64.P3.ScReplyA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- Replacing a TCB by a TCB does not change which scheduling context holds a reply. -/
theorem scWithReply_updTcb {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (y : Tcb) (r : ObjRef) :
    scWithReply (Z := Z) r (updK σ t (.tcb y)) = scWithReply (Z := Z) r σ := by
  have hf : (fun p => decide (∃ sc n, (updK σ t (.tcb y)).kheap p = some (.schedContext sc n) ∧ r ∈ sc.scReplies)) =
      (fun p => decide (∃ sc n, σ.kheap p = some (.schedContext sc n) ∧ r ∈ sc.scReplies)) := by
    funext p
    apply decide_eq_decide.mpr
    by_cases e : p = t
    · subst e
      rw [updK_kheap, Function.update_self, hk]
      simp
    · rw [updK_kheap, Function.update_of_ne e]
  unfold scWithReply
  rw [hf]

/-- `reply_unlink_tcb` of a thread blocked on a reply (the receiver case is `replyUnlinkTcb_eqD`). -/
theorem replyUnlinkTcb_eqR {σ : State Z} {t r : ObjRef} {xr : Reply} {x : Tcb} (hkr : σ.kheap r = some (.reply xr))
    (hback : xr.replyTcb = some t) (hkt : σ.kheap t = some (.tcb x)) (hst : x.tcbState = .blockedOnReply r) :
    replyUnlinkTcb (Z := Z) t r σ = ({((), stsAct (updK (updK σ r (.reply { xr with replyTcb := none })) t
      (.tcb { x with tcbState := .inactive })) t)}, False) := by
  have hrt : r ≠ t := by intro h; rw [h, hkt] at hkr; cases hkr
  have hkt' : (updK σ r (.reply { xr with replyTcb := none })).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne hrt.symm, hkt]
  unfold replyUnlinkTcb
  rw [nd_bind_one (getReply_eq hkr), nd_bind_one (assert_true hback σ), nd_bind_one (getThreadState_eq hkt),
    nd_bind_one (assert_true (Or.inl hst) σ), nd_bind_one (setReplyTcb_eq none hkr)]
  exact setThreadState_eq .inactive hkt'

/-- The thread `t` is blocked on the reply `r`, which links back to it; the stack's context (if any) satisfies `replyRemoveTcb`'s assertion. -/
def CancelReplyPre (t r : ObjRef) (σ : State Z) : Prop :=
  ∃ x xr, σ.kheap t = some (.tcb x) ∧ x.tcbState = .blockedOnReply r ∧ σ.kheap r = some (.reply xr) ∧ xr.replyTcb = some t ∧
    (scWithReply (Z := Z) r σ = none ∨
      ∃ p y n, scWithReply (Z := Z) r σ = some p ∧ σ.kheap p = some (.schedContext y n) ∧
        (if the y.scReplies.head? = r then xr.replySc = some p else xr.replySc = none))

/-- The fault clear, the context `S`, the reply `R1` (`replySc`) then `R2` (`replyTcb`), the thread `T2`. -/
def cancelStS (σ : State Z) (t p r : ObjRef) (T1 T2 : Tcb) (S R1 R2 : KernelObject) : State Z :=
  stsAct (updK (updK (updK (updK (updK σ t (.tcb T1)) p S) r R1) r R2) t (.tcb T2)) t

theorem cancelIpc_reply_none_eq {σ : State Z} {t r : ObjRef} {x : Tcb} {xr : Reply} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbState = .blockedOnReply r) (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t)
    (hf : scWithReply (Z := Z) r σ = none) :
    cancelIpc t σ = ({((), cancelSt σ t r { x with tcbFault := none } { { x with tcbFault := none } with tcbState := .inactive }
      (.reply { xr with replyTcb := none }))}, False) := by
  have hrt : r ≠ t := fun c => by subst c; rw [hk] at hkr; cases hkr
  rw [cancelIpc_replyEqAD hk hs]
  generalize hT1 : ({ x with tcbFault := none } : Tcb) = T1
  have hk1 : (updK σ t (.tcb T1)).kheap t = some (.tcb T1) := by rw [updK_kheap, Function.update_self]
  have hkr1 : (updK σ t (.tcb T1)).kheap r = some (.reply xr) := by rw [updK_kheap, Function.update_of_ne hrt]; exact hkr
  have hs1 : T1.tcbState = .blockedOnReply r := by rw [← hT1]; exact hs
  have hf1 : scWithReply (Z := Z) r (updK σ t (.tcb T1)) = none := by rw [scWithReply_updTcb hk]; exact hf
  rw [replyRemoveTcb_noneAD hk1 hs1 hf1, replyUnlinkTcb_eqR hkr1 hback hk1 hs1]
  rfl

theorem cancelIpc_reply_some_eq {σ : State Z} {t r p : ObjRef} {x : Tcb} {xr : Reply} {y : SchedContext} {n : Nat}
    (hk : σ.kheap t = some (.tcb x)) (hs : x.tcbState = .blockedOnReply r) (hkr : σ.kheap r = some (.reply xr))
    (hback : xr.replyTcb = some t) (hf : scWithReply (Z := Z) r σ = some p) (hy : σ.kheap p = some (.schedContext y n))
    (hrs : if the y.scReplies.head? = r then xr.replySc = some p else xr.replySc = none) :
    cancelIpc t σ = ({((), cancelStS σ t p r { x with tcbFault := none } { { x with tcbFault := none } with tcbState := .inactive }
      (.schedContext ((scRepliesUpdate (List.takeWhile fun d => decide (d ≠ r))) y) n) (.reply { xr with replySc := none })
      (.reply { { xr with replySc := none } with replyTcb := none }))}, False) := by
  have hrt : r ≠ t := fun c => by subst c; rw [hk] at hkr; cases hkr
  have hpt : p ≠ t := fun c => by subst c; rw [hk] at hy; cases hy
  have hpr : p ≠ r := fun c => by subst c; rw [hkr] at hy; cases hy
  rw [cancelIpc_replyEqAD hk hs]
  generalize hT1 : ({ x with tcbFault := none } : Tcb) = T1
  have hk1 : (updK σ t (.tcb T1)).kheap t = some (.tcb T1) := by rw [updK_kheap, Function.update_self]
  have hkr1 : (updK σ t (.tcb T1)).kheap r = some (.reply xr) := by rw [updK_kheap, Function.update_of_ne hrt]; exact hkr
  have hy1 : (updK σ t (.tcb T1)).kheap p = some (.schedContext y n) := by rw [updK_kheap, Function.update_of_ne hpt]; exact hy
  have hs1 : T1.tcbState = .blockedOnReply r := by rw [← hT1]; exact hs
  have hf1 : scWithReply (Z := Z) r (updK σ t (.tcb T1)) = some p := by rw [scWithReply_updTcb hk]; exact hf
  have hu : (updateSchedContext (Z := Z) p (scRepliesUpdate (List.takeWhile fun d => decide (d ≠ r))) >>=
      fun _ => setReplyObjRef (Z := Z) replyScUpdate r none) (updK σ t (.tcb T1)) =
      ({((), updK (updK (updK σ t (.tcb T1)) p (.schedContext ((scRepliesUpdate (List.takeWhile fun d => decide (d ≠ r))) y) n)) r
        (.reply { xr with replySc := none }))}, False) := by
    rw [nd_bind_one (updateSchedContext_eqAD hy1 _)]
    have hkrm : (updK (updK σ t (.tcb T1)) p (.schedContext ((scRepliesUpdate (List.takeWhile fun d => decide (d ≠ r))) y) n)).kheap r =
        some (.reply xr) := by
      rw [updK_kheap, Function.update_of_ne hpr.symm]; exact hkr1
    exact Fl4ProofsA64.P3.Sched.setReplySc_eqAD hkrm none
  rw [replyRemoveTcb_someAD hk1 hs1 hf1 hy1 hkr1 hrs hu]
  have hkrm : (updK (updK (updK σ t (.tcb T1)) p (.schedContext ((scRepliesUpdate (List.takeWhile fun d => decide (d ≠ r))) y) n)) r
      (.reply { xr with replySc := none })).kheap r = some (.reply { xr with replySc := none }) := by
    rw [updK_kheap, Function.update_self]
  have hktm : (updK (updK (updK σ t (.tcb T1)) p (.schedContext ((scRepliesUpdate (List.takeWhile fun d => decide (d ≠ r))) y) n)) r
      (.reply { xr with replySc := none })).kheap t = some (.tcb T1) := by
    rw [updK_kheap, Function.update_of_ne hrt.symm, updK_kheap, Function.update_of_ne hpt.symm, updK_kheap, Function.update_self]
  rw [replyUnlinkTcb_eqR hkrm hback hktm hs1]
  rfl

/-! ### The equivalences and the theorem -/

theorem wr_equiv {aag : PASA L} {l : L} {a b : State Z} (q : ObjRef) (Os Ot : KernelObject) (hOs : NonArch Os) (hOt : NonArch Ot)
    (hO : (aag.canRead q ∨ aag.canAffect l q) → Os = Ot) (hIa : ReadsEquiv aag a b) (hAa : AffectsEquiv aag l a b) :
    ReadsEquiv aag (updK a q Os) (updK b q Ot) ∧ AffectsEquiv aag l (updK a q Os) (updK b q Ot) := by
  by_cases hobs : aag.canRead q ∨ aag.canAffect l q
  · obtain rfl := hO hobs
    exact ⟨hIa.write_same q hOs, hAa.write_same q hOs⟩
  · push_neg at hobs
    exact ⟨hIa.write_unobs hOs hOt hobs.1, hAa.write_unobs hOs hOt hobs.2⟩

theorem cancelStS_equiv {aag : PASA L} {l : L} {s s' : State Z} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (t p r : ObjRef) (T1 T2 : Tcb) (hT2 : runnable T2.tcbState = false) (Ss St R1s R1t R2s R2t : KernelObject)
    (h1 : NonArch Ss) (h2 : NonArch St) (h3 : NonArch R1s) (h4 : NonArch R1t) (h5 : NonArch R2s) (h6 : NonArch R2t)
    (hS : (aag.canRead p ∨ aag.canAffect l p) → Ss = St) (hR1 : (aag.canRead r ∨ aag.canAffect l r) → R1s = R1t)
    (hR2 : (aag.canRead r ∨ aag.canAffect l r) → R2s = R2t) :
    ReadsEquiv aag (cancelStS s t p r T1 T2 Ss R1s R2s) (cancelStS s' t p r T1 T2 St R1t R2t) ∧
      AffectsEquiv aag l (cancelStS s t p r T1 T2 Ss R1s R2s) (cancelStS s' t p r T1 T2 St R1t R2t) := by
  have k1 := wr_equiv p Ss St h1 h2 hS (hI.write_same t (NonArch.tcb T1)) (hA.write_same t (NonArch.tcb T1))
  have k2 := wr_equiv r R1s R1t h3 h4 hR1 k1.1 k1.2
  have k3 := wr_equiv r R2s R2t h5 h6 hR2 k2.1 k2.2
  have hns : ∀ σ' : State Z, ¬ schedulable t (updK σ' t (.tcb T2)) = true := fun σ' h => by
    have := (Fl4ProofsA64.P3.Sched.schedulable_partsAD h).1 T2 (by rw [updK_kheap, Function.update_self])
    rw [hT2] at this; cases this
  have I3 := k3.1.write_same t (NonArch.tcb T2)
  have A3 := k3.2.write_same t (NonArch.tcb T2)
  exact ⟨ReadsEquiv.stsAct_equiv I3 (hns _) (hns _), AffectsEquiv.stsAct_equiv I3 A3 (hns _) (hns _)⟩

/-- The Reply object of a thread blocked on it is readable when the thread is (`replyTcb` edge, `replyFwd`). -/
theorem scWithReply_mem {σ : State Z} {r p : ObjRef} (h : scWithReply (Z := Z) r σ = some p) :
    ∃ y n, σ.kheap p = some (.schedContext y n) ∧ r ∈ y.scReplies := by
  unfold scWithReply partialInv at h
  split_ifs at h with hu
  have e := Option.some.inj h
  unfold The at e
  rw [dif_pos hu] at e
  have := (Classical.choose_spec hu).1
  rw [e] at this
  exact of_decide_eq_true this

theorem reply_readable {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {t r : ObjRef} {xr : Reply}
    (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t) (hsub : aag.canRead t) : aag.canRead r :=
  SubjectReads.replyFwd hsub (hp.objs _ _ _ (StateObjsToPolicy.replyTcb r t ⟨xr, hkr, hback⟩))

/-- **`reads_respects` of `cancelIpc` for a thread blocked on a reply.** -/
theorem cancelIpc_reply_reads_respects (aag : PASA L) (l : L) (t r : ObjRef) (hsub : aag.canRead t) :
    ReadsRespects aag l (fun s => PasRefined aag s ∧ CancelReplyPre t r s) (cancelIpc t : SMonad Z Unit) := by
  intro s s' hI hA ⟨hp, x, xr, hk, hs, hkr, hb, hsc⟩ ⟨hp', x', xr', hk', hs', hkr', hb', hsc'⟩ a ha a' ha'
  have e0 := kheap_eq_of_obs hI hA (Or.inl hsub : aag.canRead t ∨ aag.canAffect l t)
  rw [hk, hk'] at e0
  obtain rfl : x = x' := KernelObject.tcb.inj (Option.some.inj e0)
  have hrr := reply_readable hp hkr hb hsub
  have e3 := kheap_eq_of_obs hI hA (Or.inl hrr : aag.canRead r ∨ aag.canAffect l r)
  rw [hkr, hkr'] at e3
  obtain rfl : xr = xr' := KernelObject.reply.inj (Option.some.inj e3)
  have hag := scWithReply_agree hp hp' hI hA hrr
  rcases hsc with h0 | ⟨p, y, n, h1, hy, hrs⟩
  · rcases hsc' with h0' | ⟨p', y', n', h1', hy', hrs'⟩
    · rw [cancelIpc_reply_none_eq hk hs hkr hb h0] at ha
      rw [cancelIpc_reply_none_eq hk' hs' hkr' hb' h0'] at ha'
      obtain rfl := Set.mem_singleton_iff.mp ha
      obtain rfl := Set.mem_singleton_iff.mp ha'
      exact ⟨rfl, cancelStep_equiv hI hA t r _ _ rfl _ _ (NonArch.reply _) (NonArch.reply _) (fun _ => rfl)⟩
    · exfalso; rw [h0, h1'] at hag; cases hag
  · rcases hsc' with h0' | ⟨p', y', n', h1', hy', hrs'⟩
    · exfalso; rw [h1, h0'] at hag; cases hag
    · obtain rfl : p = p' := by rw [h1, h1'] at hag; exact Option.some.inj hag
      have hpr : aag.canRead p := by
        obtain ⟨y1, n1, hy1, hm⟩ := scWithReply_mem h1
        exact sc_stack_readable hp ⟨y1, n1, hy1, hm⟩ hrr
      have e4 := kheap_eq_of_obs hI hA (Or.inl hpr : aag.canRead p ∨ aag.canAffect l p)
      rw [hy, hy'] at e4
      obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj e4)
      rw [cancelIpc_reply_some_eq hk hs hkr hb h1 hy hrs] at ha
      rw [cancelIpc_reply_some_eq hk' hs' hkr' hb' h1' hy' hrs'] at ha'
      obtain rfl := Set.mem_singleton_iff.mp ha
      obtain rfl := Set.mem_singleton_iff.mp ha'
      exact ⟨rfl, cancelStS_equiv hI hA t p r _ _ rfl _ _ _ _ _ _ (NonArch.schedContext _ _) (NonArch.schedContext _ _)
        (NonArch.reply _) (NonArch.reply _) (NonArch.reply _) (NonArch.reply _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

end

end Fl4ProofsA64.P4
