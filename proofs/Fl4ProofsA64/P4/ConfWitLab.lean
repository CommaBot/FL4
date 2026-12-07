/-
P4 (DESIGN.md §9), confidentiality **two-label witnesses** (`P4/ConfWitOut`). The same family `jS`, a different policy: the partner
thread `5` has its own label `mid`, the subject's objects are `lo`, the notification `0` is `hi`. The policy has every edge
between `lo` and `mid` objects, so the partner's `(mid, syncSend / receive, lo)` edge to the subject's endpoint is in it, and
`lo` reads the partner through `EpPeer.read` (the policy's `epSenders` / `epReceivers` rule), not through `lrefl`. Three tops, each
with its full outcome statement: a plain Send, a plain receive, a receive with a Reply cap (the Call's sender, thread `5`, is the
`mid` one). The policy fits `WitAag`, so the outcome witnesses of `P4/ConfWitOut` apply unchanged. No premises.
-/
import Fl4ProofsA64.P4.ConfWitOut

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

inductive Lb3 | lo | mid | hi
  deriving DecidableEq

/-- Every edge between objects that are not `hi`. -/
def gF3 : AuthGraph Lb3 := {x | x.1 ≠ Lb3.hi ∧ x.2.2 ≠ Lb3.hi}

def aag3 : PASA Lb3 where
  objAbs := fun p => if p = 0 then Lb3.hi else if p = 5 then Lb3.mid else Lb3.lo
  asidAbs := fun _ => Lb3.lo
  irqAbs := fun _ => Lb3.lo
  policy := gF3
  subject := Lb3.lo
  mayActivate := False
  mayEditReadyQueues := False
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs := fun _ => {Lb3.lo, Lb3.mid}
  replyGrantLabels := ∅

theorem aag3_wf : aag3.PolicyWf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals simp_all [aag3, gF3]

theorem gF3_reads {d : Lb3} (h : SubjectReads gF3 Lb3.lo d) : d ≠ Lb3.hi := by
  induction h <;> first
    | decide
    | exact (‹_ ∈ gF3›).1
    | exact (‹_ ∈ gF3›).2
    | assumption

theorem aag3_obj {p : ObjRef} (hp : p ≠ 0) : aag3.objAbs p ≠ Lb3.hi := by
  show (if p = 0 then Lb3.hi else if p = 5 then Lb3.mid else Lb3.lo) ≠ Lb3.hi
  split_ifs <;> simp_all

theorem aag3_peer : EpPeer aag3 5 2 := ⟨.syncSend, Or.inl rfl, ⟨aag3_obj (by decide), aag3_obj (by decide)⟩⟩

theorem aag3_rd2 : aag3.canRead 2 := by
  show SubjectReads gF3 Lb3.lo (aag3.objAbs 2)
  have e : aag3.objAbs 2 = Lb3.lo := by simp [aag3]
  rw [e]; exact .lrefl

/-- The two-label policy fits the outcome witnesses; the partner `5` is read through `EpPeer.read`. -/
theorem A3 : WitAag aag3 Lb3.lo where
  lsub := rfl
  refined := fun σ S N => by
    refine pasRefined_wit aag3 S aag3_wf (fun i => by simp [aag3]) (fun p hp => ?_) (fun x y a hx hy => ⟨aag3_obj hx, aag3_obj hy⟩)
      (fun t x ep r pl hk hst => absurd hst (N t x ep r pl hk))
    show aag3.objAbs p ∈ ({Lb3.lo, Lb3.mid} : Set Lb3)
    have := aag3_obj hp
    simp only [aag3] at this ⊢
    split_ifs at this ⊢ <;> simp_all
  hidden := fun h => gF3_reads h (by simp [aag3])
  cap4 := by simp [aag3]
  rd1 := by
    show SubjectReads gF3 Lb3.lo (aag3.objAbs 1)
    have e : aag3.objAbs 1 = Lb3.lo := by simp [aag3]
    rw [e]; exact .lrefl
  rd5 := aag3_peer.read aag3_rd2

theorem sendIpc_plain_outcome3 :
    FullOutcome aag3 Lb3.lo (sendIpc (Z := Unit) true false 7 false false false 1 2) (fSend none) :=
  FullOutcome.of_core A3 (fun o ho => fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho)) (fSend_q none) (fun _ => rfl)
    (fun o ho => A3.refined _ (jS_witSt (fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho)))
      (jS_nrr (fun _ _ _ h => nomatch h) (fun _ _ _ h => by cases h)))
    (sendIpc_plain_core_gen A3)

theorem receiveIpc_plain_outcome3 :
    FullOutcome aag3 Lb3.lo (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 {}) true .nullCap) (fRecv plP) :=
  FullOutcome.of_core A3 (fun o ho => fRecv_ok plP o (ntfn_ok ho)) (fRecv_q plP) (fun _ => rfl)
    (fun o ho => A3.refined _ (jS_witSt (fRecv_ok plP o (ntfn_ok ho)))
      (jS_nrr (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)))
    (receiveIpc_plain_core_gen A3)

theorem receiveIpc_call_outcome3 :
    FullOutcome aag3 Lb3.lo (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 {}) true (.replyCap 3 {})) (fRecv clP) :=
  FullOutcome.of_core A3 (fun o ho => fRecv_ok clP o (ntfn_ok ho)) (fRecv_q clP) (fun _ => rfl)
    (fun o ho => A3.refined _ (jS_witSt (fRecv_ok clP o (ntfn_ok ho)))
      (jS_nrr (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)))
    (receiveIpc_call_core_gen A3)

end

end Fl4ProofsA64.P4
