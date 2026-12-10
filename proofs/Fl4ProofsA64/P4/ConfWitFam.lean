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
    · cases hk; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, by rw [h3]; decide, (fun s hs => by rw [h.rp] at hs; cases hs), h.rpt⟩)))
    · cases hk
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, csF, rfl, by rw [h4]; decide, fun l c hc => ?_⟩))))
      unfold csF at hc
      split_ifs at hc
      · cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩)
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

/-- Every witness state is `PasRefined` for the policy `gF`. -/
theorem wit_refined {σ : State Unit} (S : WitSt σ) : PasRefined (wAag gF ExL.lo) σ := by
  have lab : ∀ x : ObjRef, x ≠ 0 → (wAag gF ExL.lo).objAbs x = ExL.lo := fun x hx => if_neg hx
  refine pasRefined_wit _ S gF_wf (fun i => ?_) (fun p hp => ?_) (fun _ _ _ => False) (fun x y a hx hy _ => ?_)
    (fun _ _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ => not_false) (fun _ _ hx => by simp [wAag, gF]; exact hx) (fun _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ => not_false)
    (fun _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ _ _ _ => not_false) (fun t x ep r pl hk hst => by
      have w := S.tcb t x hk
      rw [lab t w.1, lab r (w.2.rr ep r pl hst)])
  · show (wAag gF ExL.lo).objAbs 100 = ExL.lo; exact lab 100 (by decide)
  · show (wAag gF ExL.lo).objAbs p ∈ ({ExL.lo} : Set ExL)
    rw [lab p hp]; rfl
  · exact ⟨lab x hx, lab y hy⟩

theorem jS_refined {f : WFam} (h : FamOk f) : PasRefined (wAag gF ExL.lo) (jS f) := wit_refined (jS_witSt h)

theorem jS_epCapPre_gen {L : Type} {aag : PASA L} {f : WFam} (hp : PasRefined aag (jS f)) (h4 : aag.objAbs 4 = aag.objAbs 1)
    (h : FamOk f) (hq : FamQ f) : EpCapPre aag 1 2 rwF (jS f) where
  refined := hp
  inv := (jS_witSt h).invQ (jS_witQ hq)
  cap := by
    have k : (jS f).kheap 4 = some (.cnode 1 csF) := by simp [jS_kheap, jK]
    refine ⟨(4, [false]), 0, ?_, Or.inr ⟨1, csF, k, csF_wf⟩, h4⟩
    unfold capsOfState
    dsimp only
    rw [k]
    simp [capOf, csF]
  thread := ⟨f.t1, by simp [jS_kheap, jK]⟩

theorem jS_epCapPre {f : WFam} (h : FamOk f) (hq : FamQ f) : EpCapPre (wAag gF ExL.lo) 1 2 rwF (jS f) :=
  jS_epCapPre_gen (jS_refined h) (by simp [wAag]) h hq

theorem jS_n0 (f : WFam) (o : Notification) : jS { f with n0 := o } = updK (jS f) 0 (.notification o) := by
  have hk : jK { f with n0 := o } = Function.update (jK f) 0 (some (.notification o)) := by
    funext x
    simp only [jK, Function.update_apply]
    split_ifs <;> simp_all
  have e : jS { f with n0 := o } = { jS f with kheap := jK { f with n0 := o } } := rfl
  rw [e, hk]
  rfl

/-- The two members of a pair, differing in the notification `0` of `hi`, are indistinguishable when `0` is not readable. -/
theorem jS_pair_gen {L : Type} (aag : PASA L) (l : L) (hl : l = aag.subject) (hid : ¬ aag.canRead 0) (f : WFam) {o o' : Notification} (hne : o ≠ o') :
    ReadsEquiv aag (jS { f with n0 := o }) (jS { f with n0 := o' }) ∧
      AffectsEquiv aag l (jS { f with n0 := o }) (jS { f with n0 := o' }) ∧
      jS { f with n0 := o } ≠ jS { f with n0 := o' } := by
  subst hl
  rw [jS_n0 f o, jS_n0 f o']
  refine ⟨(ReadsEquiv.refl _ (jS f)).write_unobs (NonArch.notification _) (NonArch.notification _) hid,
    (show AffectsEquiv aag aag.subject (jS f) (jS f) from fun _ => StatesEquivForLabels.refl _ _ _).write_unobs
      (NonArch.notification _) (NonArch.notification _) fun h => hid h.2, fun h => hne ?_⟩
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [updK] at this
  exact this

theorem jS_pair (f : WFam) {o o' : Notification} (hne : o ≠ o') :
    ReadsEquiv (wAag gF ExL.lo) (jS { f with n0 := o }) (jS { f with n0 := o' }) ∧
      AffectsEquiv (wAag gF ExL.lo) ExL.lo (jS { f with n0 := o }) (jS { f with n0 := o' }) ∧
      jS { f with n0 := o } ≠ jS { f with n0 := o' } :=
  jS_pair_gen _ ExL.lo rfl gF_hidden f hne

/-- A thread of the family: default but for its state and its bound notification. -/
def tcbF (st : ThreadState) (bn : Option ObjRef) : Tcb := { defaultTcb 0 with tcbState := st, tcbBoundNotification := bn }

theorem witTcb_of {st : ThreadState} {bn : Option ObjRef} (hst : ∀ o a, (o, a) ∈ tcbStToAuth st → o ≠ 0)
    (hrr : ∀ ep r pl, st = .blockedOnReceive ep (some r) pl → r ≠ 0)
    (hbn : ∀ n, bn = some n → n ≠ 0) : WitTcb (tcbF st bn) :=
  { c1 := Or.inl rfl, c2 := rfl, c3 := Or.inl rfl, c4 := rfl, c5 := rfl, c6 := rfl, c7 := rfl, sc := (fun _ h => nomatch h), vcpu := rfl, run := rfl, dom := rfl
    st := hst, rr := hrr, bn := hbn, buf := by simp [tcbF, defaultTcb] }

theorem stAuth_none {st : ThreadState} (h : st = .running ∨ st = .inactive ∨ ∃ r, st = .blockedOnReply r) :
    ∀ o a, (o, a) ∈ tcbStToAuth st → o ≠ 0 := by
  intro o a hm
  rcases h with rfl | rfl | ⟨r, rfl⟩ <;> simp [tcbStToAuth] at hm

theorem stAuth_send {ep : ObjRef} (hne : ep ≠ 0) (pl : SenderPayload) :
    ∀ o a, (o, a) ∈ tcbStToAuth (.blockedOnSend ep pl) → o ≠ 0 := by
  intro o a hm
  simp only [tcbStToAuth, Set.mem_setOf_eq] at hm
  rcases hm with h | ⟨-, h | h⟩ | ⟨-, h⟩ <;> (simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hne)

theorem stAuth_recv {ep : ObjRef} (hne : ep ≠ 0) (r : Option ObjRef) (pl : ReceiverPayload) :
    ∀ o a, (o, a) ∈ tcbStToAuth (.blockedOnReceive ep r pl) → o ≠ 0 := by
  intro o a hm
  simp only [tcbStToAuth, Set.mem_setOf_eq] at hm
  rcases hm with h | ⟨-, h⟩ <;> (simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hne)

/-! ### Closure of the post-states -/

theorem WitSt.of_blockStep {σ : State Unit} (S : WitSt σ) {t : ObjRef} {x : Tcb} {ts : ThreadState} (ht : t ≠ 0)
    (hx : WitTcb { x with tcbState := ts }) : WitSt (blockStep σ t x ts) := by
  unfold blockStep
  have U := S.upd t (ko := .tcb { x with tcbState := ts }) (Or.inr (Or.inl ⟨_, rfl, ht, hx⟩))
  split_ifs
  · exact U.of_eq rfl rfl rfl rfl
  · exact U


end

end Fl4ProofsA64.P4
