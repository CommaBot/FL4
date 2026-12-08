/-
P4 (DESIGN.md §9), confidentiality **C3d pass 2, W4: the Reply to a fault, in full** (one-label policy `wAag gF ExL.lo`).

The caller `5` is blocked on the Reply object `3` with the fault `userException 0 0` and no scheduling context (`fRplyF`); the subject's thread `1`
is current and replies. In two states differing in the hidden notification `0`, `FaultReplyHead` holds, `doReplyTransfer 1 3 false` has the one
outcome `faultReplyStep` (`doReplyTransfer_fault_out`), both outcomes are `PasRefined` and `ReadsEquiv`, and they keep the differing notification.
The sender's message has length 0 (no register is written; the reply label `0` restarts the caller): the register writes of the other fault kinds are
covered by the general theorem, the witness is for the branch's satisfiability and the outcome's shape. No premises.
-/
import Fl4ProofsA64.P4.ConfReplyTop
import Fl4ProofsA64.P4.ConfWitReplySc

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3
open Classical

noncomputable section

def fFaultR : Fault := .userException 0 0

/-- The caller `5` of `fRply` with a fault. -/
def fRplyF (o : Notification) : WFam := { fRply o with t5 := { (fRply o).t5 with tcbFault := some fFaultR } }

theorem witTcb_fault {x : Tcb} (w : WitTcb x) (f : Option Fault) : WitTcb { x with tcbFault := f } :=
  ⟨w.c1, w.c2, w.c3, w.c4, w.c5, w.c6, w.c7, w.sc, w.vcpu, w.run, w.dom, w.st, w.rr, w.bn, w.buf⟩

theorem fRplyF_ok (o : Notification) (ho : o.ntfnSc = none) : FamOk (fRplyF o) :=
  { fRply_ok o ho with t5 := witTcb_fault (fRply_ok o ho).t5 _ }

def repSF (o : Notification) : State Unit := curUpd (jS (fRplyF o)) 1

theorem repSF_witSt (o : Notification) (ho : o = nIdle ∨ o = nAct) : WitSt (repSF o) :=
  (jS_witSt (fRplyF_ok o (ntfn_ok ho))).of_eq rfl rfl rfl rfl

theorem repSF_head (o : Notification) : FaultReplyHead (wAag gF ExL.lo) 1 3 5 fFaultR (repSF o) where
  reply := ⟨(fRplyF o).rp, k3_of _, rfl⟩
  caller := ⟨(fRplyF o).t5, k5_of _, rfl, rfl, rfl⟩
  unbound := fun q y n h => by
    have h' : (jS (fRplyF o)).kheap q = some (.schedContext y n) := h
    rw [jS_kheap] at h'
    unfold jK at h'
    split_ifs at h' <;> cases h'
  sender := ⟨(fRplyF o).t1, k1_of _, fun sb hs => by
    simp [ipcBufOfA, fRplyF, fRply, fBase, tcbF, defaultTcb] at hs⟩
  pd := by decide
  dcur := by show (5 : ObjRef) ≠ 1; decide

theorem wtFaultRegs : ∀ (l : List (Register × Word)) (x : Tcb), WitTcb x → WitTcb (faultRegsA x l)
  | [], _, w => w
  | _ :: l, _, w => wtFaultRegs l _ (witTcb_setReg w _ _)

theorem witTcb_faultTcb {x : Tcb} (w : WitTcb x) (f : Fault) (g : Bool) (lab : Data) (V : List Word) :
    WitTcb (faultTcb f g x lab V).2 := by
  cases f <;> first | exact w | exact wtFaultRegs _ _ w

theorem witTcb_frFinal {x : Tcb} (w : WitTcb x) (f : Fault) (g : Bool) (lab : Data) (V : List Word) :
    WitTcb { (faultTcb f g x lab V).2 with tcbFault := none, tcbState := if (faultTcb f g x lab V).1 then .restart else .inactive } := by
  have w1 := witTcb_fault (witTcb_faultTcb w f g lab V) none
  split_ifs
  · exact witTcb_state w1 (stAuth_none (Or.inr (Or.inr (Or.inl rfl)))) (fun _ _ _ h => nomatch h)
  · exact witTcb_state w1 (stAuth_none (Or.inr (Or.inl rfl))) (fun _ _ _ h => nomatch h)

theorem faultReplyStep_witSt {σ : State Unit} (S : WitSt σ) {p r d : ObjRef} {x : Tcb} {y : Reply} (f : Fault)
    (hx : σ.kheap d = some (.tcb x)) (hy : σ.kheap r = some (.reply y)) (hp : ∃ xs, σ.kheap p = some (.tcb xs)) (pd : p ≠ d)
    (hdr : d ≠ r) : WitSt (faultReplyStep σ p r d f) := by
  obtain ⟨S1, hU, hUr, hUd⟩ := S.of_unlink hx hy hdr
  obtain ⟨xs, hp⟩ := hp
  have pr : p ≠ r := fun e => by rw [e, hy] at hp; cases hp
  have hp1 : (unlinkStep σ d r).kheap p = some (.tcb xs) := by rw [hU p pd pr]; exact hp
  obtain ⟨hd0, w⟩ := S.tcb _ _ hx
  have eD : tcbD (unlinkStep σ d r) d = { x with tcbState := .inactive } := tcbD_eq hUd
  have eP : tcbD (unlinkStep σ d r) p = xs := tcbD_eq hp1
  unfold faultReplyStep frObj
  simp only [eD, eP]
  exact S1.upd d (Or.inr (Or.inl ⟨_, rfl, hd0, witTcb_frFinal (witTcb_inactive w) _ _ _ _⟩))

/-- **The Reply to a fault, in full** (one-label policy). -/
def FaultReplyOutcome : Prop :=
  (∀ o, (o = nIdle ∨ o = nAct) → PasRefined (wAag gF ExL.lo) (repSF o) ∧ FaultReplyHead (wAag gF ExL.lo) 1 3 5 fFaultR (repSF o)) ∧
  ReadsEquiv (wAag gF ExL.lo) (repSF nIdle) (repSF nAct) ∧ repSF nIdle ≠ repSF nAct ∧
  ∃ s' t' : State Unit,
    ((), s') ∈ (doReplyTransfer (Z := Unit) 1 3 false (repSF nIdle)).1 ∧ ((), t') ∈ (doReplyTransfer (Z := Unit) 1 3 false (repSF nAct)).1 ∧
    ReadsEquiv (wAag gF ExL.lo) s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
    PasRefined (wAag gF ExL.lo) s' ∧ PasRefined (wAag gF ExL.lo) t'

theorem faultReply_outcome : FaultReplyOutcome := by
  have P := jS_pair (fRplyF nIdle) pair_ne
  have D1 := P.1.curUpd_same 1
  have D2 := P.2.1.curUpd_same 1
  have ms : ((), faultReplyStep (repSF nIdle) 1 3 5 fFaultR) ∈ (doReplyTransfer (Z := Unit) 1 3 false (repSF nIdle)).1 := by
    rw [doReplyTransfer_fault_out (repSF_head nIdle)]; rfl
  have mt : ((), faultReplyStep (repSF nAct) 1 3 5 fFaultR) ∈ (doReplyTransfer (Z := Unit) 1 3 false (repSF nAct)).1 := by
    rw [doReplyTransfer_fault_out (repSF_head nAct)]; rfl
  have post : ∀ o, (o = nIdle ∨ o = nAct) → PasRefined (wAag gF ExL.lo) (faultReplyStep (repSF o) 1 3 5 fFaultR) := fun o ho =>
    wit_refined (faultReplyStep_witSt (repSF_witSt o ho) fFaultR (k5_of _) (k3_of _) ⟨_, k1_of _⟩ (by decide) (by decide))
  have k0 : ∀ o, (faultReplyStep (repSF o) 1 3 5 fFaultR).kheap 0 = some (.notification o) := fun o => by
    have e0 : (repSF o).kheap 0 = some (.notification o) := by
      show (jK (fRplyF o)) 0 = _
      simp [jK, fRplyF, fRply, fBase]
    unfold faultReplyStep
    rw [updK_kheap, Function.update_of_ne (by decide), unlinkStep_kheap_ne (by decide) (by decide)]
    exact e0
  refine ⟨fun o ho => ⟨wit_refined (repSF_witSt o ho), repSF_head o⟩, D1, ?_, _, _, ms, mt,
    (faultReply_reads_respects _ ExL.lo 1 3 5 fFaultR false (gF_canRead (by decide)) _ _ D1 D2 (repSF_head nIdle) (repSF_head nAct) _ ms _ mt).2.1,
    k0 nIdle, k0 nAct, post nIdle (Or.inl rfl), post nAct (Or.inr rfl)⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [repSF, curUpd, jS_kheap, jK, fRplyF, fRply, fBase] at this
  exact pair_ne this

end

end Fl4ProofsA64.P4
