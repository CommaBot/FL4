/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, non-vacuity of the invariant form** (`P4/ConfIpcInv`): a two-label state pair
with `PasRefined` and `AcInvQcapA`. Thread `1`, endpoint `2`, Reply object `3` and a one-bit CNode `4` holding the endpoint cap are `lo`'s; the
states differ in `hi`'s notification at `0`; the policy is every `lo → lo` edge. No premises.
-/
import Fl4ProofsA64.P4.ConfIpcInv
import Fl4ProofsA64.P4.ConfIpcWaitWit

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

def gI : AuthGraph ExL := {x | x.1 = ExL.lo ∧ x.2.2 = ExL.lo}

def rwI : CapRights := {Rights.allowRead, Rights.allowWrite}

def csI : CnodeContents := fun l =>
  if l = [false] then some (.endpointCap 2 0 rwI) else if l = [true] then some .nullCap else none

def iB : State Unit :=
  { exS with
    kheap := fun x => if x = 1 then some (.tcb (defaultTcb 0)) else if x = 2 then some (.endpoint .idleEP)
      else if x = 3 then some (.reply defaultReply) else if x = 4 then some (.cnode 1 csI) else none
    cdt := fun _ => none
    interruptIrqNode := fun _ => 1 }

def iW (o : Notification) : State Unit := updK iB 0 (.notification o)

theorem iW_kheap (o : Notification) (x : ObjRef) : (iW o).kheap x =
    if x = 0 then some (.notification o) else if x = 1 then some (.tcb (defaultTcb 0))
    else if x = 2 then some (.endpoint .idleEP) else if x = 3 then some (.reply defaultReply)
    else if x = 4 then some (.cnode 1 csI) else none := by
  simp only [iW, iB, updK_kheap, Function.update_apply]

theorem csI_wf : wellFormedCnodeN 1 csI := by
  ext l
  show csI l ≠ none ↔ l.length = 1
  unfold csI
  match l with
  | [] => simp
  | [false] => simp
  | [true] => simp
  | _ :: _ :: _ => simp

theorem iW_caps {o : Notification} {ptr : CslotPtr} {c : Cap} (h : capsOfState (iW o) ptr = some c) :
    ptr.1 ≠ 0 ∧ (c = .nullCap ∨ c = .endpointCap 2 0 rwI) := by
  unfold capsOfState at h
  rw [iW_kheap] at h
  split_ifs at h with h0 h1 h2 h3 h4
  · simp [capOf] at h
  · refine ⟨h0, Or.inl ?_⟩
    simp only [capOf, tcbCnodeMap, defaultTcb, Function.update_apply] at h
    split_ifs at h <;> simp_all <;> exact h.symm
  · simp [capOf] at h
  · simp [capOf] at h
  · refine ⟨h0, ?_⟩
    simp only [capOf, csI] at h
    split_ifs at h <;> simp at h
    · exact Or.inr h.symm
    · exact Or.inl h.symm

theorem iW_tcb {o : Notification} {p : ObjRef} {t : Tcb} (h : (iW o).kheap p = some (.tcb t)) :
    p = 1 ∧ t = defaultTcb 0 := by
  rw [iW_kheap] at h
  split_ifs at h with h0 h1 <;> simp at h
  exact ⟨h1, h.symm⟩

theorem gI_wf : (wAag gI ExL.lo).PolicyWf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals simp_all [wAag, gI]

theorem iW_refined {o : Notification} (ho : o = nIdle ∨ o = nAct) : PasRefined (wAag gI ExL.lo) (iW o) := by
  have lab : ∀ x : ObjRef, x ≠ 0 → (wAag gI ExL.lo).objAbs x = ExL.lo := fun x hx => if_neg hx
  have noT : ∀ p t, Fl4ProofsA64.P4.tcbOf (iW o) p = some t → p = 1 ∧ t = defaultTcb 0 := fun p t h => by
    unfold Fl4ProofsA64.P4.tcbOf at h
    split at h
    · rename_i t' hk
      simp at h; subst h; exact iW_tcb hk
    · simp at h
  have noSc : ∀ p s n, (iW o).kheap p ≠ some (.schedContext s n) := fun p s n h => by
    rw [iW_kheap] at h; split_ifs at h <;> simp at h
  have noRep : ∀ p r, (iW o).kheap p = some (.reply r) → r.replyTcb = none := fun p r h => by
    rw [iW_kheap] at h; split_ifs at h <;> simp at h
    subst h; rfl
  have noArch : ∀ p a, (iW o).kheap p ≠ some (.archObj a) := fun p a h => by
    rw [iW_kheap] at h; split_ifs at h <;> simp at h
  have noN : ∀ p x, (iW o).kheap p = some (.notification x) → x.ntfnSc = none := fun p x h => by
    rw [iW_kheap] at h
    split_ifs at h <;> simp at h
    subst h; rcases ho with rfl | rfl <;> rfl
  have noReplyCap : ∀ sl r rr, capsOfState (iW o) sl ≠ some (.replyCap r rr) := fun sl r rr h => by
    rcases (iW_caps h).2 with c | c <;> simp at c
  have noTable : ∀ hi, (iW o).archState.armAsidTable hi = none := fun _ => rfl
  refine
    { wf := gI_wf
      irqMap := fun i => by show (wAag gI ExL.lo).objAbs 1 = ExL.lo; exact lab 1 (by decide)
      domMap := fun p t h => by rw [(iW_tcb h).1]; show _ ∈ ({ExL.lo} : Set ExL); rw [lab 1 (by decide)]; rfl
      objs := fun x a y h => ?_
      asids := fun _ _ _ h => ?_
      irqs := fun _ _ _ h => ?_
      replyCapLabel := fun sl r rr h => absurd h (noReplyCap sl r rr)
      recvReplyLabel := fun t x ep r pl h hs => by rw [(iW_tcb h).2] at hs; simp [defaultTcb] at hs
      replyGrantLabel := fun sl r rr h => absurd h (noReplyCap sl r rr) }
  · have both : x ≠ 0 → y ≠ 0 → ((wAag gI ExL.lo).objAbs x, a, (wAag gI ExL.lo).objAbs y) ∈ (wAag gI ExL.lo).policy :=
      fun hx hy => ⟨lab x hx, lab y hy⟩
    cases h with
    | caps ptr cap _ _ hc hr ha =>
      obtain ⟨h0, c | c⟩ := iW_caps hc <;> subst c
      · simp [objRefsAc, objRefs] at hr
      · simp [objRefsAc, objRefs] at hr
        exact both h0 (by rw [hr]; decide)
    | untyped ptr cap _ hc hr =>
      obtain ⟨-, c | c⟩ := iW_caps hc <;> subst c <;> simp [untypedRange] at hr
    | threadSt _ _ st _ hs hm =>
      simp only [tcbStates, Option.map_eq_some_iff] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      rw [(noT _ _ ht).2] at hm
      simp [defaultTcb, tcbStToAuth] at hm
    | bound _ _ _ hb => obtain ⟨t, ht, e⟩ := hb; rw [(noT _ _ ht).2] at e; simp [defaultTcb] at e
    | cdt _ _ e => simp [iW, iB, updK] at e
    | cdtDel _ _ e => simp [iW, iB, updK] at e
    | hrefTcb _ _ hb => obtain ⟨t, ht, e⟩ := hb; rw [(noT _ _ ht).2] at e; simp [defaultTcb, defaultArchTcb] at e
    | hrefVcpu _ _ hb => obtain ⟨_, e, -⟩ := hb; exact absurd e (noArch _ _)
    | runTcb _ _ hb => obtain ⟨t, ht, e⟩ := hb; rw [(noT _ _ ht).2] at e; simp [defaultTcb, ExtTcb.default] at e
    | runVcpu _ _ hb => obtain ⟨_, e, -⟩ := hb; exact absurd e (noArch _ _)
    | scTcb _ _ hb => obtain ⟨_, _, e, -⟩ := hb; exact absurd e (noSc _ _ _)
    | tcbSc _ _ hb => obtain ⟨t, ht, e⟩ := hb; rw [(noT _ _ ht).2] at e; simp [defaultTcb] at e
    | ntfnSc _ _ hb => obtain ⟨z, hz, e⟩ := hb; rw [noN _ _ hz] at e; simp at e
    | replyCapTcb _ r _ _ hb => obtain ⟨rr, e, -⟩ := hb; exact absurd e (noReplyCap _ _ _)
    | scReply _ _ hb => obtain ⟨_, _, e, -⟩ := hb; exact absurd e (noSc _ _ _)
    | replyTcb _ _ hb => obtain ⟨_, e, c⟩ := hb; rw [noRep _ _ e] at c; simp at c
    | vref _ _ _ hv =>
      obtain ⟨sh, _, hreach, -, -⟩ := hv
      exfalso
      clear both
      induction hreach with
      | pool _ _ _ ht => rw [noTable] at ht; simp at ht
      | root _ _ _ _ _ _ _ ih => exact ih
      | child _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
    | scYieldFrom _ _ hb => obtain ⟨_, _, e, -⟩ := hb; exact absurd e (noSc _ _ _)
  · cases h with
    | asid ptr ac _ hc => rcases (iW_caps hc).2 with c | c <;> simp at c
    | pool _ _ ht => rw [noTable] at ht; simp at ht
    | lookup _ _ _ ht => rw [noTable] at ht; simp at ht
  · cases h with
    | controlled ptr cap _ hc hi => rcases (iW_caps hc).2 with c | c <;> subst c <;> simp [capIrqsControlled] at hi

theorem iW_invQ (o : Notification) : AcInvQcapA (iW o) := by
  refine ⟨fun sl p b r _ hc => ?_, fun sl p b r _ hc => ?_, fun sl r rr _ hc => ?_⟩
  · rcases (iW_caps hc).2 with c | c <;> simp at c
    obtain ⟨rfl, -, -⟩ := c
    exact ⟨.idleEP, by rw [iW_kheap]; simp, fun u hu => by simp [Endpoint.epQueue] at hu⟩
  · rcases (iW_caps hc).2 with c | c <;> simp at c
  · rcases (iW_caps hc).2 with c | c <;> simp at c

theorem iW_pre {o : Notification} (ho : o = nIdle ∨ o = nAct) : EpCapPre (wAag gI ExL.lo) 1 2 rwI (iW o) where
  refined := iW_refined ho
  inv := iW_invQ o
  cap := by
    have k : (iW o).kheap 4 = some (.cnode 1 csI) := by rw [iW_kheap]; simp
    refine ⟨(4, [false]), 0, ?_, Or.inr ⟨1, csI, k, csI_wf⟩, by simp [wAag]⟩
    unfold capsOfState
    dsimp only
    rw [k]
    simp [capOf, csI]
  thread := ⟨defaultTcb 0, by rw [iW_kheap]; simp⟩

theorem iW_hidden : ¬ (wAag gI ExL.lo).canRead (0 : ObjRef) := fun h => by
  have all : ∀ d, SubjectReads gI ExL.lo d → d = ExL.lo := fun d hd => by
    induction hd <;> first | rfl | exact (‹_ ∈ gI›).1 | exact (‹_ ∈ gI›).2
  have := all _ h
  simp [wAag] at this

/-- The pair itself: `lo` cannot tell the two states apart, and they differ. -/
theorem iW_pair : ReadsEquiv (wAag gI ExL.lo) (iW nIdle) (iW nAct) ∧ iW nIdle ≠ iW nAct := by
  refine ⟨(ReadsEquiv.refl _ iB).write_unobs (NonArch.notification _) (NonArch.notification _) iW_hidden, fun h => ?_⟩
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [iW_kheap, nIdle, nAct] at this

/-- The two states of the pair satisfy the invariant-form precondition and `lo` cannot tell them apart. -/
theorem sendIpc_noReceiver_inv_nonvacuous :
    (EpCapPre (wAag gI ExL.lo) 1 2 rwI (iW nIdle) ∧ NoReceiver 2 (iW nIdle)) ∧
    (EpCapPre (wAag gI ExL.lo) 1 2 rwI (iW nAct) ∧ NoReceiver 2 (iW nAct)) ∧
    ReadsEquiv (wAag gI ExL.lo) (iW nIdle) (iW nAct) ∧ iW nIdle ≠ iW nAct := by
  have nr : ∀ o, NoReceiver 2 (iW o) := fun o q h => by
    rw [iW_kheap] at h; simp at h; exact Or.inl h.symm
  exact ⟨⟨iW_pre (Or.inl rfl), nr _⟩, ⟨iW_pre (Or.inr rfl), nr _⟩,
    iW_pair.1, iW_pair.2⟩

/-- The receive side's preconditions at both states: no sender, thread `1` unbound, Reply object `3` free. -/
theorem iW_recv (o : Notification) :
    NoSender 2 (iW o) ∧ NtfnQuiet 1 (iW o) ∧ (∃ y, (iW o).kheap 3 = some (.reply y)) ∧ ReplyFree 3 (iW o) := by
  have k1 : (iW o).kheap 1 = some (.tcb (defaultTcb 0)) := by rw [iW_kheap]; simp
  have k2 : (iW o).kheap 2 = some (.endpoint .idleEP) := by rw [iW_kheap]; simp
  have k3 : (iW o).kheap 3 = some (.reply defaultReply) := by rw [iW_kheap]; simp
  refine ⟨fun q h => Or.inl ?_, fun x h => ?_, ⟨_, k3⟩, fun y h => ?_⟩
  · rw [k2] at h; simp at h; exact h.symm
  · rw [k1] at h; simp at h; subst h; exact Or.inl rfl
  · rw [k3] at h; simp at h; subst h; rfl

theorem receiveIpc_noSender_inv_nonvacuous {o : Notification} (ho : o = nIdle ∨ o = nAct) :
    EpCapPre (wAag gI ExL.lo) 1 2 rwI (iW o) ∧ NoSender 2 (iW o) ∧ NtfnQuiet 1 (iW o) :=
  ⟨iW_pre ho, (iW_recv o).1, (iW_recv o).2.1⟩

theorem receiveIpc_noSender_reply_inv_nonvacuous {o : Notification} (ho : o = nIdle ∨ o = nAct) :
    EpCapPre (wAag gI ExL.lo) 1 2 rwI (iW o) ∧ (∃ y, (iW o).kheap 3 = some (.reply y)) ∧ NoSender 2 (iW o) ∧
      NtfnQuiet 1 (iW o) ∧ ReplyFree 3 (iW o) :=
  ⟨iW_pre ho, (iW_recv o).2.2.1, (iW_recv o).1, (iW_recv o).2.1, (iW_recv o).2.2.2⟩

end

end Fl4ProofsA64.P4
