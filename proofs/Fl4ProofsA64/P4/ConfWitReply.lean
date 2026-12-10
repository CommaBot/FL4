/-
P4 (DESIGN.md §9), confidentiality **C3d witnesses of the Reply invocation** (one-label policy, the family `jS` of `ConfWitFam`):
`fRply` is the family member in which the caller `5` is blocked on the Reply object `3` (a plain Call, no scheduling contexts) and the
subject's thread `1` is current (`curUpd`). The plain Reply (`ConfReplyXfer`) has a full outcome witness: the head holds, the pre-state
is `PasRefined`, both runs have an outcome, the outcomes are `ReadsEquiv` and `PasRefined`. No premises.
-/
import Fl4ProofsA64.P4.ConfReplyXfer
import Fl4ProofsA64.P4.ConfWitDon

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-- The caller `5` is blocked on the Reply object `3`, which links it. -/
def fRply (o : Notification) : WFam :=
  { fBase o with t5 := tcbF (.blockedOnReply 3) none, rp := { replyTcb := some 5, replySc := none } }

theorem fRply_ok (o : Notification) (ho : o.ntfnSc = none) : FamOk (fRply o) :=
  { n0 := ho, n6 := rfl, t1 := wt_run (fun _ h => nomatch h),
    t5 := witTcb_of (stAuth_none (Or.inr (Or.inr ⟨3, rfl⟩))) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h), rp := rfl,
    rpt := fun t h => by simp only [fRply, Option.some.injEq] at h; subst h; decide }

/-- The state of the Reply witness: the subject's thread `1` is current. -/
def repS (o : Notification) : State Unit := curUpd (jS (fRply o)) 1

theorem repS_witSt (o : Notification) (ho : o = nIdle ∨ o = nAct) : WitSt (repS o) :=
  (jS_witSt (fRply_ok o (ntfn_ok ho))).of_eq rfl rfl rfl rfl

theorem replyPlain_witSt {σ : State Unit} (S : WitSt σ) {p r d : ObjRef} {x xs : Tcb} {y : Reply} (hx : σ.kheap d = some (.tcb x))
    (hy : σ.kheap r = some (.reply y)) (hp : σ.kheap p = some (.tcb xs)) (pd : p ≠ d) (hdr : d ≠ r) :
    WitSt (replyPlainStep σ p r d) := by
  obtain ⟨S1, hU, hUr, hUd⟩ := S.of_unlink hx hy hdr
  have pr : p ≠ r := fun e => by rw [e, hy] at hp; cases hp
  have hp1 : (unlinkStep σ d r).kheap p = some (.tcb xs) := by rw [hU p pd pr]; exact hp
  obtain ⟨hd0, w⟩ := S.tcb _ _ hx
  have exo : xferObj p d 0 (unlinkStep σ d r) = .tcb (xferTcb xs { x with tcbState := .inactive } 0) := by
    unfold xferObj tcbOf; rw [hp1, hUd]; rfl
  unfold replyPlainStep
  rw [exo]
  have S2 := S1.upd d (ko := .tcb (xferTcb xs { x with tcbState := .inactive } 0))
    (Or.inr (Or.inl ⟨_, rfl, hd0, witTcb_xfer (witTcb_inactive w) xs 0⟩))
  exact S2.of_runStep hd0 (by rw [updK_kheap, Function.update_self]) (witTcb_xfer (witTcb_inactive w) xs 0)

theorem replyPlainStep_kheap_other {σ : State Unit} {p r d x : ObjRef} (hd : x ≠ d) (hr : x ≠ r) :
    (replyPlainStep σ p r d).kheap x = σ.kheap x := by
  simp [replyPlainStep, runStep, blockStep_kheap, unlinkStep, updK_kheap, Function.update_of_ne, hd, hr]

theorem repS_head (o : Notification) : ReplyHead 1 3 5 false (repS o) where
  reply := ⟨(fRply o).rp, k3_of _, rfl⟩
  caller := ⟨(fRply o).t5, k5_of _, rfl, rfl, rfl⟩
  unbound := fun q y n h => by
    have h' : (jS (fRply o)).kheap q = some (.schedContext y n) := h
    rw [jS_kheap] at h'
    unfold jK at h'
    split_ifs at h' <;> cases h'
  xfer := by
    have k3 : (repS o).kheap 3 = some (.reply (fRply o).rp) := k3_of _
    have k5 : (repS o).kheap 5 = some (.tcb (fRply o).t5) := k5_of _
    have e := unlinkStep_facts k3 k5
    refine ⟨by decide, (fRply o).t1, { (fRply o).t5 with tcbState := .inactive }, ?_, ?_, rfl, ?_, Or.inl rfl⟩
    · rw [e, blockStep_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide)]
      exact k1_of _
    · rw [e, blockStep_kheap, Function.update_self]
    · simp [ipcBufOfA, fRply, fBase, tcbF, defaultTcb]
  dcur := by show (5 : ObjRef) ≠ 1; decide

/-- **The plain Reply, in full** (one-label policy). -/
def ReplyPlainOutcome : Prop :=
  (∀ o, (o = nIdle ∨ o = nAct) → PasRefined (wAag gF ExL.lo) (repS o) ∧ ReplyHead 1 3 5 false (repS o)) ∧
  ReadsEquiv (wAag gF ExL.lo) (repS nIdle) (repS nAct) ∧ repS nIdle ≠ repS nAct ∧
  ∃ s' t' : State Unit,
    ((), s') ∈ (doReplyTransfer (Z := Unit) 1 3 false (repS nIdle)).1 ∧ ((), t') ∈ (doReplyTransfer (Z := Unit) 1 3 false (repS nAct)).1 ∧
    ReadsEquiv (wAag gF ExL.lo) s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
    PasRefined (wAag gF ExL.lo) s' ∧ PasRefined (wAag gF ExL.lo) t'

theorem replyPlain_outcome : ReplyPlainOutcome := by
  have P := jS_pair (fRply nIdle) pair_ne
  have D1 := P.1.curUpd_same 1
  have D2 := P.2.1.curUpd_same 1
  have ms : ((), replyPlainStep (repS nIdle) 1 3 5) ∈ (doReplyTransfer (Z := Unit) 1 3 false (repS nIdle)).1 := by
    rw [doReplyTransfer_plain_out (repS_head nIdle)]; rfl
  have mt : ((), replyPlainStep (repS nAct) 1 3 5) ∈ (doReplyTransfer (Z := Unit) 1 3 false (repS nAct)).1 := by
    rw [doReplyTransfer_plain_out (repS_head nAct)]; rfl
  have post : ∀ o, (o = nIdle ∨ o = nAct) → PasRefined (wAag gF ExL.lo) (replyPlainStep (repS o) 1 3 5) := fun o ho =>
    wit_refined (replyPlain_witSt (repS_witSt o ho) (k5_of _) (k3_of _) (k1_of _) (by decide) (by decide))
  have k0 : ∀ o, (replyPlainStep (repS o) 1 3 5).kheap 0 = some (.notification o) := fun o => by
    rw [replyPlainStep_kheap_other (by decide) (by decide)]
    show (jK (fRply o)) 0 = _
    simp [jK, fRply, fBase]
  refine ⟨fun o ho => ⟨wit_refined (repS_witSt o ho), repS_head o⟩, D1, ?_, _, _, ms, mt,
    (replyPlain_reads_respects _ ExL.lo 1 3 5 false (gF_canRead (by decide)) _ _ D1 D2 (repS_head nIdle) (repS_head nAct) _ ms _ mt).2.1,
    k0 nIdle, k0 nAct, post nIdle (Or.inl rfl), post nAct (Or.inr rfl)⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [repS, curUpd, jS_kheap, jK, fRply, fBase] at this
  exact pair_ne this

end

end Fl4ProofsA64.P4
