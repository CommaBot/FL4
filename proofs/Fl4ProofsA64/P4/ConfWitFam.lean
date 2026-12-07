/-
P4 (DESIGN.md §9), confidentiality **the unified witness-state family** (replaces the pair states `iW`, `pW`, `qW`, `wW` of the
earlier witnesses). One two-label world, `lo` (everything but the notification `0`) and `hi` (the notification `0`), policy: every
`lo → lo` edge. Objects: `0` the `hi` notification; `1` the subject's thread; `2` an endpoint; `3` a Reply object; `4` a CNode whose
slot `[false]` holds the endpoint cap on `2` with rights `rwF`; `5` the partner thread; `6` a notification the subject may be bound to.
A state of the family is `jS f` for six objects `f` (`WFam`); its two members of a pair differ in the notification `0`. The
pre-states are `PasRefined` (`pasRefined_wit`), have `AcInvQcapA` (`WitSt.invQ`) and `EpCapPre`, and the post-states of every
operation are `WitSt`, hence `PasRefined`, by `WitSt.upd`. No premises.
-/
import Fl4ProofsA64.P4.ConfWitRefined
import Fl4ProofsA64.P4.ConfIpcInv
import Fl4ProofsA64.P4.ConfIpcWaitWit

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

def gF : AuthGraph ExL := {x | x.1 = ExL.lo ∧ x.2.2 = ExL.lo}

def rwF : CapRights := {Rights.allowRead, Rights.allowWrite}

def csF : CnodeContents := fun l =>
  if l = [false] then some (.endpointCap 2 0 rwF) else if l = [true] then some .nullCap else none

theorem csF_wf : wellFormedCnodeN 1 csF := by
  ext l
  show csF l ≠ none ↔ l.length = 1
  unfold csF
  match l with
  | [] => simp
  | [false] => simp
  | [true] => simp
  | _ :: _ :: _ => simp

theorem gF_wf : (wAag gF ExL.lo).PolicyWf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals simp_all [wAag, gF]

theorem gF_hidden : ¬ (wAag gF ExL.lo).canRead (0 : ObjRef) := fun h => by
  have all : ∀ d, SubjectReads gF ExL.lo d → d = ExL.lo := fun d hd => by
    induction hd <;> first | rfl | exact (‹_ ∈ gF›).1 | exact (‹_ ∈ gF›).2
  have := all _ h
  simp [wAag] at this

/-- The six objects of a state of the family (the CNode `4` is fixed). -/
structure WFam where
  n0 : Notification
  t1 : Tcb
  ep : Endpoint
  rp : Reply
  t5 : Tcb
  n6 : Notification

def jK (f : WFam) : ObjRef → Option KernelObject := fun x =>
  if x = 0 then some (.notification f.n0) else if x = 1 then some (.tcb f.t1) else if x = 2 then some (.endpoint f.ep)
  else if x = 3 then some (.reply f.rp) else if x = 4 then some (.cnode 1 csF) else if x = 5 then some (.tcb f.t5)
  else if x = 6 then some (.notification f.n6) else none

def jS (f : WFam) : State Unit :=
  { exS with kheap := jK f, cdt := fun _ => none, interruptIrqNode := fun _ => 100 }

/-- What `WitSt` needs of the objects, and that no thread waits on the notification `0`. -/
structure FamOk (f : WFam) : Prop where
  n0 : f.n0.ntfnSc = none
  n6 : f.n6.ntfnSc = none
  t1 : WitTcb f.t1
  t5 : WitTcb f.t5
  nw1 : f.t1.tcbState ≠ .blockedOnNotification 0
  nw5 : f.t5.tcbState ≠ .blockedOnNotification 0
  rp : f.rp.replySc = none
  rpt : ∀ t, f.rp.replyTcb = some t → t ≠ 0

/-- The queue facts of the pre-state: the queued threads are the partner, blocked on the endpoint. -/
structure FamQ (f : WFam) : Prop where
  q : ∀ u ∈ f.ep.epQueue, u = 5 ∧ EpQueuedSt f.ep 2 f.t5.tcbState

theorem jS_kheap (f : WFam) (x : ObjRef) : (jS f).kheap x = jK f x := rfl

theorem jS_witSt {f : WFam} (h : FamOk f) : WitSt (jS f) where
  cdt := fun _ => rfl
  irq := fun _ => rfl
  asid := fun _ => rfl
  shape := fun p ko hk => by
    rw [jS_kheap] at hk
    unfold jK at hk
    split_ifs at hk with h0 h1 h2 h3 h4 h5 h6
    · cases hk; exact Or.inl ⟨_, rfl, h.n0⟩
    · cases hk; exact Or.inr (Or.inl ⟨_, rfl, by rw [h1]; decide, h.t1⟩)
    · cases hk; exact Or.inr (Or.inr (Or.inl ⟨_, rfl, by rw [h2]; decide⟩))
    · cases hk; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, by rw [h3]; decide, h.rp, h.rpt⟩)))
    · cases hk
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨1, csF, rfl, by rw [h4]; decide, fun l c hc => ?_⟩)))
      unfold csF at hc
      split_ifs at hc
      · cases hc; exact Or.inr ⟨2, 0, rwF, rfl, by decide⟩
      · cases hc; exact Or.inl rfl
    · cases hk; exact Or.inr (Or.inl ⟨_, rfl, by rw [h5]; decide, h.t5⟩)
    · cases hk; exact Or.inl ⟨_, rfl, h.n6⟩

theorem jS_witQ {f : WFam} (hq : FamQ f) : WitQ (jS f) where
  queue := fun e q hk u hu => by
    rw [jS_kheap] at hk
    unfold jK at hk
    split_ifs at hk with h0 h1 h2 <;> try (cases hk; done)
    cases hk
    subst h2
    obtain ⟨rfl, hst⟩ := hq.q u hu
    exact ⟨f.t5, by simp [jS_kheap, jK], hst⟩
  capEp := fun p n cs l e b R hk hc => by
    rw [jS_kheap] at hk
    unfold jK at hk
    split_ifs at hk with h0 h1 h2 h3 h4 <;> try (cases hk; done)
    cases hk
    unfold csF at hc
    split_ifs at hc with hl
    · cases hc; exact ⟨f.ep, by simp [jS_kheap, jK]⟩
    · cases hc

theorem jS_refined {f : WFam} (h : FamOk f) : PasRefined (wAag gF ExL.lo) (jS f) := by
  have lab : ∀ x : ObjRef, x ≠ 0 → (wAag gF ExL.lo).objAbs x = ExL.lo := fun x hx => if_neg hx
  refine pasRefined_wit _ (jS_witSt h) gF_wf (fun i => ?_) (fun p hp => ?_) (fun x y a hx hy => ?_)
    (fun p q hp hq => by rw [lab p hp, lab q hq]) (fun p x hk hst => ?_)
  · show (wAag gF ExL.lo).objAbs 100 = ExL.lo; exact lab 100 (by decide)
  · show (wAag gF ExL.lo).objAbs p ∈ ({ExL.lo} : Set ExL)
    rw [lab p hp]; rfl
  · exact ⟨lab x hx, lab y hy⟩
  · rw [jS_kheap] at hk
    unfold jK at hk
    split_ifs at hk <;> first | (cases hk; done) | skip
    · cases hk; exact absurd hst h.nw1
    · cases hk; exact absurd hst h.nw5

end

end Fl4ProofsA64.P4
