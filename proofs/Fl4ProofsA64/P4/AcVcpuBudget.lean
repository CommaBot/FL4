/-
P4 (DESIGN.md §9), S4d, AArch64: **`fl4ChargeBudget` / `fl4CheckBudget` / `checkBudget` keep `Integrity` and `PasRefined`**
(closes the `hcb` premise of `VKs.exit`; retires S1's sufficient-refill scope for these). The charge of the current scheduling context
is a *charge frame* (`FrameC`, `IsFC`) that also keeps the current thread (`IsCK`, below: `FrameC` does not constrain it);
the end of the time slice is the current thread's own timeout fault (`fl4HandleTimeout_own`) or a queue operation
(`tcbSchedAction`, `postpone`); then `rescheduleRequired`.

Premises (named): the subject's `mayEditReadyQueues` (S0 clause `scCharge`), the current thread is the subject's (`hct`) and
its timeout handler facts at the entry state (`TmoCur`: a valid handler, and the receiver waiting at it, if any, has an
aligned, non-wrapping IPC buffer; discharged from `IpcInvA` + `VfhSpecA` by `TmoFacts`'s derivation). For `checkBudget`
(l4v's) the FL4 consistency constants `hlimit`, `hmin`, `hcap`, `hconv` of `fl4CheckBudget_eq_l4v`.
-/
import Fl4ProofsA64.P4.AcIpcTmoOwn
import Fl4ProofsA64.P4.AcIpcTmoTop
import Fl4ProofsA64.P4.AcVcpuExit
import Fl4ProofsA64.P4.AcSched4
import Fl4ProofsA64.P4.AcSc
import Fl4ProofsA64.P4.AcTcbSched

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-! ## Steps that keep the current thread (`FrameC` does not constrain it) -/

/-- `m` keeps the current thread. -/
def CKOp {α : Type} (m : SMonad Z α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, x.2.curThread = σ.curThread

class IsCK {α : Type} (m : SMonad Z α) : Prop where
  ck : CKOp m

section
variable {α β : Type}

theorem CKOp.same {m : SMonad Z α} (h : ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ) : CKOp m := fun σ x hx => by rw [h σ x hx]

instance (a : α) : IsCK (Pure.pure a : SMonad Z α) := ⟨CKOp.same fun σ x hx => (by have : x = (a, σ) := hx; rw [this])⟩
instance (f : State Z → α) : IsCK (NonDet.gets f : SMonad Z α) :=
  ⟨CKOp.same fun σ x hx => (by have : x = (f σ, σ) := hx; rw [this])⟩
instance (f : State Z → Option α) : IsCK (NonDet.getsThe f : SMonad Z α) :=
  ⟨CKOp.same fun σ x hx => by
    unfold NonDet.getsThe at hx
    cases hf : f σ with
    | none => simp [hf, NonDet.assertOpt, NonDet.fail] at hx
    | some a =>
      simp only [hf, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff] at hx
      rw [hx]⟩
instance : IsCK (NonDet.fail : SMonad Z α) := ⟨fun _ x hx => absurd hx (by simp [NonDet.fail])⟩
instance (P : Prop) : IsCK (NonDet.assert P : SMonad Z Unit) :=
  ⟨CKOp.same fun σ x hx => (by obtain ⟨_, e⟩ := hx; rw [e])⟩
instance (o : Option α) : IsCK (NonDet.assertOpt o : SMonad Z α) := by
  cases o with
  | none => exact ⟨fun _ x hx => absurd hx (by simp [NonDet.assertOpt, NonDet.fail])⟩
  | some a => exact ⟨CKOp.same fun σ x hx => (by have : x = (a, σ) := hx; rw [this])⟩
instance (m : SMonad Z α) (f : α → SMonad Z β) [h1 : IsCK m] [h2 : ∀ a, IsCK (f a)] : IsCK (m >>= f) :=
  ⟨fun σ x hx => by
    obtain ⟨y, hy, hx'⟩ := hx
    exact ((h2 y.1).ck y.2 x hx').trans (h1.ck σ y hy)⟩
instance (c : Prop) (d : Decidable c) (m1 m2 : SMonad Z α) [h1 : IsCK m1] [h2 : IsCK m2] :
    IsCK (@ite _ c d m1 m2) := ⟨by
  letI := d
  by_cases hc : c
  · rw [if_pos hc]; exact h1.ck
  · rw [if_neg hc]; exact h2.ck⟩
instance (c : Prop) (d : Decidable c) (m : SMonad Z Unit) [h : IsCK m] : IsCK (@NonDet.when _ c d m) := ⟨by
  letI := d
  unfold NonDet.when
  by_cases hc : c
  · rw [if_pos hc]; exact h.ck
  · rw [if_neg hc]; exact CKOp.same fun σ x hx => (by have : x = ((), σ) := hx; rw [this])⟩
instance (C : α → State Z → Prop) (B : α → SMonad Z α) (r : α) [h : ∀ r, IsCK (B r)] :
    IsCK (NonDet.whileLoop C B r) := ⟨fun s x hx => by
  have key : ∀ r s x, NonDet.WhileResults C B r s x → x.2.curThread = s.curThread := by
    intro r s x hw
    induction hw with
    | done _ => rfl
    | step _ hb _ ih => exact ih.trans ((h _).ck _ _ hb)
  exact key r s x hx⟩

end

instance (p : ObjRef) : IsCK (getObject p : SMonad Z KernelObject) := by unfold getObject; infer_instance
instance (ptr : ObjRef) (f : SchedContext → SchedContext) : IsCK (updateSchedContext ptr f : SMonad Z Unit) :=
  ⟨fun s x hx => by
    unfold Fl4SpecA64.updateSchedContext at hx
    obtain ⟨⟨ko, s1⟩, hy, hx1⟩ := hx
    obtain ⟨hk, hs1⟩ := getObject_mem hy
    simp only at hk hs1
    subst hs1
    cases ko with
    | schedContext sc n =>
      obtain ⟨_, e⟩ := setObject_mem hx1
      rw [e]
    | _ => simp [NonDet.fail] at hx1⟩
instance (p : ObjRef) : IsCK (getSchedContext p : SMonad Z SchedContext) := by
  unfold getSchedContext
  refine ⟨fun s x hx => ?_⟩
  obtain ⟨⟨obj, s1⟩, hy, hx1⟩ := hx
  have c1 : s1.curThread = s.curThread := (inferInstance : IsCK (getObject p : SMonad Z KernelObject)).ck s _ hy
  cases obj with
  | schedContext sc n =>
    have e : x = (sc, s1) := hx1
    rw [e]
    exact c1
  | _ => simp [NonDet.fail] at hx1
instance (p : ObjRef) : IsCK (getRefills p : SMonad Z (List Refill)) := by unfold getRefills; infer_instance
instance (p : ObjRef) : IsCK (getRefillHead p : SMonad Z Refill) := by unfold getRefillHead; infer_instance
instance (p : ObjRef) : IsCK (getRefillTail p : SMonad Z Refill) := by unfold getRefillTail; infer_instance
instance (p : ObjRef) : IsCK (isRoundRobin p : SMonad Z Bool) := by unfold isRoundRobin; infer_instance
instance (p : ObjRef) : IsCK (refillPopHead p : SMonad Z Refill) := by unfold refillPopHead; infer_instance
instance (p : ObjRef) (f : Refill → Refill) : IsCK (updateRefillHd p f : SMonad Z Unit) := by
  unfold updateRefillHd; infer_instance
instance (p : ObjRef) (f : Refill → Refill) : IsCK (updateRefillTl p f : SMonad Z Unit) := by
  unfold updateRefillTl; infer_instance
instance (p : ObjRef) (r : Refill) : IsCK (refillAddTail p r : SMonad Z Unit) := by
  unfold refillAddTail; infer_instance
instance (p : ObjRef) : IsCK (refillSize p : SMonad Z Nat) := by unfold refillSize; infer_instance
instance (p : ObjRef) : IsCK (refillSingle p : SMonad Z Bool) := by unfold refillSingle; infer_instance
instance (p : ObjRef) : IsCK (refillFull p : SMonad Z Bool) := by unfold refillFull; infer_instance
instance (p : ObjRef) : IsCK (mergeOverlappingRefills p : SMonad Z Unit) := by
  unfold mergeOverlappingRefills; infer_instance
instance (p : ObjRef) : IsCK (refillHeadOverlappingLoop p : SMonad Z Unit) := by
  unfold refillHeadOverlappingLoop; infer_instance
instance (p : ObjRef) : IsCK (mergeNonoverlappingHeadRefill p : SMonad Z Unit) := by
  unfold mergeNonoverlappingHeadRefill; infer_instance
instance (m : Ticks) (p : ObjRef) : IsCK (headInsufficientLoopWith m p : SMonad Z Unit) := by
  unfold headInsufficientLoopWith; infer_instance
instance (p : ObjRef) (r : Refill) : IsCK (scheduleUsed p r : SMonad Z Unit) := by
  unfold scheduleUsed; infer_instance
instance (p : ObjRef) (u : Ticks) : IsCK (chargeEntireHeadRefill p u : SMonad Z Ticks) := by
  unfold chargeEntireHeadRefill; first | infer_instance | (simp only [letFun]; infer_instance)
instance (l : Ticks) (p : ObjRef) (u : Ticks) : IsCK (handleOverrunWith l p u : SMonad Z Ticks) := by
  unfold handleOverrunWith; infer_instance
instance (l m u : Ticks) : IsCK (refillBudgetCheckWith l m u : SMonad Z Unit) := by
  unfold refillBudgetCheckWith; infer_instance
instance (u : Ticks) : IsCK (fl4RefillBudgetCheck u : SMonad Z Unit) := by
  unfold fl4RefillBudgetCheck; infer_instance
instance (p : ObjRef) : IsCK (refillResetRr p : SMonad Z Unit) := by unfold refillResetRr; infer_instance
instance (c : ObjRef) (n : Ticks) : IsCK (fl4ChargeHead c n : SMonad Z Unit) := by
  unfold fl4ChargeHead; infer_instance

instance (ptr : CslotPtr) : IsFC (getCap ptr : SMonad Z Cap) :=
  ⟨fun σ x hx => by rw [(getCap_memC hx).2]; exact FrameC.refl _⟩
instance (ptr : CslotPtr) : IsCK (getCap ptr : SMonad Z Cap) := ⟨fun σ x hx => by rw [(getCap_memC hx).2]⟩
instance {α : Type} (f : Tcb → α) (p : ObjRef) : IsCK (threadGet f p : SMonad Z α) := by
  unfold threadGet; infer_instance
instance (p : ObjRef) : IsCK (getThreadState p : SMonad Z ThreadState) := by unfold getThreadState; infer_instance
instance (p : ObjRef) : IsCK (getScRefillReady p : SMonad Z Bool) := by unfold getScRefillReady; infer_instance
instance (p : ObjRef) (u : Ticks) : IsCK (fl4GetScRefillSufficient p u : SMonad Z Bool) := by
  unfold fl4GetScRefillSufficient; infer_instance
instance (t : ObjRef) : IsFC (isValidTimeoutHandler t : SMonad Z Bool) := by unfold isValidTimeoutHandler; infer_instance
instance (t : ObjRef) : IsCK (isValidTimeoutHandler t : SMonad Z Bool) := by unfold isValidTimeoutHandler; infer_instance

instance (p : ObjRef) : IsFC (refillResetRr p : SMonad Z Unit) := by unfold refillResetRr; infer_instance
instance (c : ObjRef) (n : Ticks) : IsFC (fl4ChargeHead c n : SMonad Z Unit) := by
  unfold fl4ChargeHead; infer_instance

/-! ## The facts about the current thread -/

/-- The current thread's timeout handler is valid, and a receiver waiting at it has an aligned, non-wrapping IPC buffer
(heap facts only; `TmoFacts`'s content for the timeout fault). -/
def TmoCur (σ : State Z) : Prop :=
  ∀ tc, σ.kheap σ.curThread = some (.tcb tc) → validFaultHandler tc.tcbTimeoutHandler ∧
    ∀ ref badge rights, tc.tcbTimeoutHandler = .endpointCap ref badge rights →
      ∀ dest q, σ.kheap ref = some (.endpoint (.recvEP (dest :: q))) → ∃ reply td pl,
        σ.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ref reply pl ∧
        td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
        (∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
          p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)

/-- `TmoCur` from the IPC invariant and the valid-fault-handler spec (the derivation of `TmoFacts.ofInv`, at the current
thread). -/
theorem TmoCur.ofInv {σ : State Unit} (I : IpcInvA σ) (hv : VfhSpecA σ) : TmoCur σ := by
  intro tc htc
  refine ⟨(hv σ.curThread tc htc).2, fun ref badge rights hcap' dest q hep => ?_⟩
  have hh : HolderOkA σ (getTcbTimeoutHandlerPtr σ.curThread).1 := Or.inl ⟨tc, htc⟩
  have hc3 : capsOfState σ (getTcbTimeoutHandlerPtr σ.curThread) = some (.endpointCap ref badge rights) := by
    rw [capsOfState_timeout htc, hcap']
  obtain ⟨td, reply, pl, hd, hst⟩ := I.recvHead hh hc3 hep
  obtain ⟨hal', hnw'⟩ := I.buf hd
  exact ⟨reply, td, pl, hd, hst, hal', hnw'⟩

/-- What the end of the time slice reads: the policy invariant, the current thread is the subject's and a TCB, its
timeout facts. -/
def BudP (aag : PASA L) (σ : State Z) : Prop :=
  PasRefined aag σ ∧ aag.objAbs σ.curThread = aag.subject ∧ (∃ tc, σ.kheap σ.curThread = some (.tcb tc)) ∧ TmoCur σ

private theorem notSc_tcb (tc : Tcb) : ¬ IsSc (.tcb tc) := fun ⟨_, _, e⟩ => by cases e
private theorem notSc_ep (e : Endpoint) : ¬ IsSc (.endpoint e) := fun ⟨_, _, h⟩ => by cases h

/-- `BudP` from the entry facts: `PasRefined`, the current thread is the subject's and a TCB, the IPC invariant and the valid
fault handlers. -/
theorem BudP.ofInv {σ : State Unit} (hp : PasRefined aag σ) (ho : aag.objAbs σ.curThread = aag.subject)
    (htc : ∃ tc, σ.kheap σ.curThread = some (.tcb tc)) (I : IpcInvA σ) (hv : VfhSpecA σ) : BudP aag σ :=
  ⟨hp, ho, htc, TmoCur.ofInv I hv⟩

theorem BudP.fck {σ σ' : State Z} (h : BudP aag σ) (F : FrameC σ σ') (c : σ'.curThread = σ.curThread) :
    BudP aag σ' := by
  obtain ⟨hp, ho, ⟨tc0, hk0⟩, hT⟩ := h
  refine ⟨hp.of_frameC F, by rw [c]; exact ho, ⟨tc0, by rw [c]; exact F.fwd hk0 (notSc_tcb _)⟩, ?_⟩
  intro tc htc
  rw [c] at htc
  obtain ⟨hv, hw⟩ := hT tc (F.back htc (notSc_tcb _))
  refine ⟨hv, fun ref badge rights hh dest q hep => ?_⟩
  obtain ⟨reply, td, pl, hd, hst, hal, hnw⟩ := hw ref badge rights hh dest q (F.back hep (notSc_ep _))
  exact ⟨reply, td, pl, F.fwd hd (notSc_tcb _), hst, hal, hnw⟩

/-- The current thread is not blocked on a receive. -/
def NotRecvCur (σ : State Z) : Prop :=
  ∀ tc, σ.kheap σ.curThread = some (.tcb tc) → ∀ ep r pl, tc.tcbState ≠ .blockedOnReceive ep r pl

theorem NotRecvCur.fck {σ σ' : State Z} (h : NotRecvCur σ) (F : FrameC σ σ') (c : σ'.curThread = σ.curThread) :
    NotRecvCur σ' := fun tc htc => by
  rw [c] at htc
  exact h tc (F.back htc (notSc_tcb _))

theorem IV.ofFCK (hm : aag.mayEditReadyQueues) {P : State Z → Prop} {α : Type} {m : SMonad Z α} [h1 : IsFC m]
    [h2 : IsCK m] (hP : ∀ s s', P s → FrameC s s' → s'.curThread = s.curThread → P s')
    (hPas : ∀ s, P s → PasRefined aag s) : IV aag P m (fun _ s => P s) := fun s hs x hx =>
  ⟨Integrity.of_frameC (h1.fc s x hx) hm, hP s x.2 hs (h1.fc s x hx) (h2.ck s x hx)⟩

/-! ## The end of the time slice -/

theorem schedulable_runnable {σ : State Z} {t : ObjRef} {tc : Tcb} (h : schedulable t σ = true)
    (hk : σ.kheap t = some (.tcb tc)) : runnable tc.tcbState = true := by
  unfold schedulable at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, -⟩ := h
  have e : Fl4SpecA64.tcbOf (.tcb tc) = some tc := rfl
  simpa [optPred, optMapSome, tcbsOf, tcbsOfKh, optMap, e, hk] using h1

theorem endTs_timeout (hm : aag.mayEditReadyQueues) (scPtr ct : ObjRef) :
    IV aag (fun s : State Z => (BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread)
      (do
        let sc ← getSchedContext scPtr
        fl4HandleTimeout ct (Fault.timeout sc.scBadge) : SMonad Z Unit) (fun _ s => PasRefined aag s) := by
  have hP : ∀ s s' : State Z, ((BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread) → FrameC s s' →
      s'.curThread = s.curThread → ((BudP aag s' ∧ NotRecvCur s') ∧ ct = s'.curThread) :=
    fun s s' h F c => ⟨⟨h.1.1.fck F c, h.1.2.fck F c⟩, h.2.trans c.symm⟩
  refine IV.bind (Q' := fun _ s => (BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread) ?hsc fun sc => ?_
  case hsc => exact IV.ofFCK hm hP (fun s h => h.1.1.1)
  intro s hs x hx
  obtain ⟨⟨⟨hp, ho, ⟨tc, htc⟩, hT⟩, hnr⟩, hct⟩ := hs
  subst hct
  obtain ⟨hvh, hw⟩ := hT tc htc
  exact fl4HandleTimeout_own hm hp hvh ho ⟨htc, hnr tc htc, hw⟩ hx

theorem endTs_queue (hm : aag.mayEditReadyQueues) (scPtr ct : ObjRef) :
    IV aag (fun s : State Z => (BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread)
      (do
        let ready ← getScRefillReady scPtr
        let sufficient ← fl4GetScRefillSufficient scPtr 0
        if ready = true ∧ sufficient = true then tcbSchedAction tcbSchedAppend ct else postpone scPtr : SMonad Z Unit)
      (fun _ s => PasRefined aag s) := by
  have hP : ∀ s s' : State Z, ((BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread) → FrameC s s' →
      s'.curThread = s.curThread → ((BudP aag s' ∧ NotRecvCur s') ∧ ct = s'.curThread) :=
    fun s s' h F c => ⟨⟨h.1.1.fck F c, h.1.2.fck F c⟩, h.2.trans c.symm⟩
  refine IV.bind (Q' := fun _ s => (BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread) ?hrd fun ready => ?_
  case hrd => exact IV.ofFCK hm hP (fun s h => h.1.1.1)
  refine IV.bind (Q' := fun _ s => (BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread) ?hsf fun suf => ?_
  case hsf => exact IV.ofFCK hm hP (fun s h => h.1.1.1)
  refine IV.ite' _ _ (fun _ => ?_) (fun _ => ?_)
  · exact IV.conseq (tcbSchedAction_piv hm _ ct) (fun s hs => hs.1.1.1) (fun _ s h => h)
  · exact IV.conseq (postpone_piv hm scPtr) (fun s hs => hs.1.1.1) (fun _ s h => h)

theorem fl4EndTimeslice_iv (hm : aag.mayEditReadyQueues) (canTimeout : Bool) :
    IV aag (fun s => BudP aag s ∧ NotRecvCur s) (fl4EndTimeslice canTimeout : SMonad Z Unit)
      (fun _ s => PasRefined aag s) := by
  have hP : ∀ s s' : State Z, (BudP aag s ∧ NotRecvCur s) → FrameC s s' → s'.curThread = s.curThread →
      (BudP aag s' ∧ NotRecvCur s') := fun s s' h F c => ⟨h.1.fck F c, h.2.fck F c⟩
  have hPas : ∀ s : State Z, (BudP aag s ∧ NotRecvCur s) → PasRefined aag s := fun s h => h.1.1
  unfold fl4EndTimeslice
  refine IV.bind (Q' := fun _ s => BudP aag s ∧ NotRecvCur s) (IV.gets _ fun s hs => hs) fun scPtr => ?_
  refine IV.bind (Q' := fun _ s => BudP aag s ∧ NotRecvCur s) ?h1 fun roundRobin => ?_
  case h1 => exact IV.ofFCK hm hP hPas
  refine IV.bind (Q' := fun ct s => (BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread) (IV.gets _ fun s hs => ⟨hs, rfl⟩)
    fun ct => ?_
  have hP2 : ∀ s s' : State Z, ((BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread) → FrameC s s' →
      s'.curThread = s.curThread → ((BudP aag s' ∧ NotRecvCur s') ∧ ct = s'.curThread) :=
    fun s s' h F c => ⟨hP s s' h.1 F c, h.2.trans c.symm⟩
  have hPas2 : ∀ s : State Z, ((BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread) → PasRefined aag s :=
    fun s h => h.1.1.1
  refine IV.bind (Q' := fun _ s => (BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread) ?hts fun ts => ?_
  case hts => exact IV.ofFCK hm hP2 hPas2
  dsimp only
  have hvalid : IV aag (fun s : State Z => (BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread)
      (isValidTimeoutHandler ct : SMonad Z Bool) (fun _ s => (BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread) :=
    IV.ofFCK hm hP2 hPas2
  split
  · refine IV.bind (Q' := fun _ s => (BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread)
      (IV.pure _ fun s hs => hs) fun valid => ?_
    exact IV.ite' _ _ (fun _ => endTs_timeout hm scPtr ct) (fun _ => endTs_queue hm scPtr ct)
  · refine IV.bind (Q' := fun _ s => (BudP aag s ∧ NotRecvCur s) ∧ ct = s.curThread) hvalid fun valid => ?_
    exact IV.ite' _ _ (fun _ => endTs_timeout hm scPtr ct) (fun _ => endTs_queue hm scPtr ct)

/-! ## `fl4ChargeBudget`, `fl4CheckBudget`, `checkBudget` -/

theorem fl4ChargeBudget_iv (hm : aag.mayEditReadyQueues) (consumed : Ticks) (canTimeout : Bool) :
    IV aag (fun s => BudP aag s) (fl4ChargeBudget consumed canTimeout : SMonad Z Unit)
      (fun _ s => PasRefined aag s) := by
  have hP : ∀ s s' : State Z, BudP aag s → FrameC s s' → s'.curThread = s.curThread → BudP aag s' :=
    fun s s' h F c => h.fck F c
  unfold fl4ChargeBudget
  refine IV.bind (Q' := fun _ s => BudP aag s) (IV.gets _ fun s hs => hs) fun cscPtr => ?_
  refine IV.bind (Q' := fun _ s => BudP aag s) ?h3 fun _ => ?_
  case h3 => exact IV.ofFCK hm hP (fun s h => h.1)
  refine IV.bind (Q' := fun _ s => BudP aag s)
    (IV.modify_frame (fun s : State Z => { s with consumedTime := 0 })
      (fun s _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩)
      (fun s hs => hs.fck ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩ rfl)) fun _ => ?_
  refine IV.bind (Q' := fun ct s => BudP aag s ∧ ct = s.curThread) (IV.gets _ fun s hs => ⟨hs, rfl⟩) fun ct => ?_
  refine IV.bind (Q' := fun sched s => (BudP aag s ∧ ct = s.curThread) ∧ sched = schedulable ct s)
    (IV.gets _ fun s hs => ⟨hs, rfl⟩) fun sched => ?_
  refine IV.when' _ _ (fun hc => ?_) (fun s hs _ => hs.1.1.1)
  refine IV.bind (Q' := fun _ s => PasRefined aag s) ?_ fun _ => ?_
  · intro s hs x hx
    obtain ⟨⟨hB, hct⟩, hsch⟩ := hs
    have hs' : schedulable ct s = true := by rw [← hsch]; exact hc
    subst hct
    have hnr : NotRecvCur s := fun tc htc ep r pl e => by
      have := schedulable_runnable hs' htc
      rw [e] at this
      simp [runnable] at this
    exact fl4EndTimeslice_iv hm canTimeout s ⟨hB, hnr⟩ x hx
  · refine IV.bind (Q' := fun _ s => PasRefined aag s) (rescheduleRequired_piv hm) fun _ => ?_
    exact IV.ofFC hm (inferInstance : IsFC (NonDet.modify
      (fun s : State Z => { s with reprogramTimer := true }) : SMonad Z Unit)).fc

theorem fl4CheckBudget_iv (hm : aag.mayEditReadyQueues) :
    IV aag (fun s => BudP aag s) (fl4CheckBudget : SMonad Z Bool) (fun _ s => PasRefined aag s) := by
  have hP : ∀ s s' : State Z, BudP aag s → FrameC s s' → s'.curThread = s.curThread → BudP aag s' :=
    fun s s' h F c => h.fck F c
  unfold fl4CheckBudget
  refine IV.bind (Q' := fun _ s => BudP aag s) (IV.gets _ fun s hs => hs) fun csc => ?_
  refine IV.bind (Q' := fun _ s => BudP aag s) (IV.gets _ fun s hs => hs) fun consumed => ?_
  refine IV.bind (Q' := fun _ s => BudP aag s) ?h4 fun sufficient => ?_
  case h4 => exact IV.ofFCK hm hP (fun s h => h.1)
  refine IV.ite' _ _ (fun _ => ?_) (fun _ => ?_)
  · exact IV.bind (Q' := fun _ s => PasRefined aag s) (IV.gets _ fun s hs => hs.1) fun _ =>
      IV.pure _ fun s hs => hs
  · refine IV.bind (Q' := fun _ s => BudP aag s) (IV.gets _ fun s hs => hs) fun consumed' => ?_
    exact IV.bind (Q' := fun _ s => PasRefined aag s) (fl4ChargeBudget_iv hm _ true) fun _ =>
      IV.pure _ fun s hs => hs

/-- **`checkBudget`** (l4v's, as the guest-exit handler uses it) under FL4's consistency constants. -/
theorem checkBudget_iv (hm : aag.mayEditReadyQueues) (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hmin : fl4MinBudget = MIN_BUDGET) (hcap : fl4MaxConsumedTicks = maxTicksToUs)
    (hconv : Fl4TicksToUsLegacyAgree) :
    IV aag (fun s => BudP aag s) (checkBudget : SMonad Z Bool) (fun _ s => PasRefined aag s) := by
  rw [← fl4CheckBudget_eq_l4v hlimit hmin hcap hconv]
  exact fl4CheckBudget_iv hm

/-- **A guest exit of an `ARMVCPURun`** (`fl4HandleVcpuRunExit`): `Integrity ∧ PasRefined`. The budget check is
`checkBudget_iv`; the one remaining named premise `hCR` [J] says the end of the run (`fl4CompleteRun` of the subject's current
thread) keeps `BudP` (the current thread, its timeout handler and the handler's waiting receivers are untouched: it writes the
thread's own registers, state and run link, and the run VCPU). -/
theorem fl4HandleVcpuRunExit_ok (hm : aag.mayEditReadyQueues) (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hmin : fl4MinBudget = MIN_BUDGET) (hcap : fl4MaxConsumedTicks = maxTicksToUs)
    (hconv : Fl4TicksToUsLegacyAgree) (e : RunExit) {σ : State Unit}
    (hCR : ∀ s3 s5 : State Unit, PasRefined aag s3 → aag.objAbs s3.curThread = aag.subject →
      ((), s5) ∈ ((fl4CompleteRun s3.curThread e.stop e.w1 e.w2 e.w3 : SMonad Unit Unit) s3).1 → BudP aag s5)
    (hct : aag.objAbs σ.curThread = aag.subject) {tc : Tcb} (hk : σ.kheap σ.curThread = some (.tcb tc))
    (hf : FreeSt tc.tcbState) :
    PasRefined aag σ → FinK σ → ∀ x ∈ ((fl4HandleVcpuRunExit e : SMonad Unit Unit) σ).1,
      Integrity aag σ x.2 ∧ PasRefined aag x.2 :=
  VKs.exit e (B := fun s => BudP aag s) hCR
    (fun s5 hB _ => checkBudget_iv hm hlimit hmin hcap hconv s5 hB) hct hk hf

end

end Fl4ProofsA64.P4
