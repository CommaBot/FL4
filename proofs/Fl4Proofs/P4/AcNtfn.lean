/-
P4 (DESIGN.md §9), S1, AArch64: **notification updates.** `NtfnQueueBlockedA σ`: every thread queued on a waiting
notification is blocked on it ([J]: an entry-state fact over the objects of that state, to be derived from
`JStage3EntryA`; S1-local, subsumed by `AcInvQA` at integration). `IV.setNotification_rule`: `setNotification` of a
notification whose change is an `IntegrityObj` chain; `PasRefined.of_ntfnUpdate`: a notification update that keeps the
bound scheduling context keeps `PasRefined`. No other premises.
-/
import Fl4Proofs.P4.AcFinish

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- [J] every thread queued on a waiting notification is blocked on it. -/
def NtfnQueueBlockedA (S : Set ObjRef) (σ : State Z) : Prop :=
  ∀ n x q, n ∈ S → σ.kheap n = some (.notification x) → x.ntfnObj = .waitingNtfn q →
    ∀ t ∈ q, ∃ tc, σ.kheap t = some (.tcb tc) ∧ tc.tcbState = .blockedOnNotification n

theorem partialInv_ne {α β : Type} [Nonempty α] (f : α → β) (x : β) (h : partialInv f x ≠ none) :
    ∃ y, f y = x := by
  by_cases hu : ∃! y, f y = x
  · obtain ⟨y, hy, _⟩ := hu
    exact ⟨y, hy⟩
  · unfold partialInv at h
    rw [if_neg hu] at h
    exact absurd rfl h

theorem IV.assert' {P : State Z → Prop} {Q : Unit → State Z → Prop} (c : Prop)
    (hQ : ∀ s, P s → c → Q () s) : IV aag P (NonDet.assert c : SMonad Z Unit) Q := by
  intro s hs x hx
  obtain ⟨hc, rfl⟩ := hx
  exact ⟨Integrity.refl _ _, hQ s hs hc⟩

/-- `setNotification` whose change is an `IntegrityObj` chain at the notification's label. -/
theorem IV.setNotification_rule (hm : aag.mayEditReadyQueues) (n : ObjRef) (nt : Notification)
    {P : State Z → Prop} {Q : Unit → State Z → Prop}
    (hstep : ∀ σ x, P σ → σ.kheap n = some (.notification x) →
      IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs n)) (some (.notification x))
        (some (.notification nt)) ∧
      Q () { σ with kheap := Function.update σ.kheap n (some (.notification nt)) }) :
    IV aag P (setNotification n nt : SMonad Z Unit) Q := by
  unfold setNotification setSimpleKo
  refine IV.bind (Q' := fun obj σ => P σ ∧ σ.kheap n = some obj)
    (IV.getsThe (readObject (Z := Z) n) fun σ obj hs h => ⟨hs, h⟩) fun obj => ?_
  refine IV.bind (Q' := fun _ σ => P σ ∧ σ.kheap n = some obj ∧ isSimpleType obj)
    (IV.assert' _ fun σ hs hc => ⟨hs.1, hs.2, hc⟩) fun _ => ?_
  refine IV.bind (Q' := fun _ σ => P σ ∧ ∃ x, σ.kheap n = some (.notification x))
    (IV.assert' _ fun σ hs hc => ⟨hs.1, ?_⟩) fun _ => ?_
  · obtain ⟨y, hy⟩ := partialInv_ne KernelObject.notification obj hc
    exact ⟨y, by rw [hs.2.1, ← hy]⟩
  · refine IV.setObject_rule hm n _ (fun σ hs => ?_) fun σ hs => ?_
    · obtain ⟨x, hx⟩ := hs.2
      exact ⟨_, hx, trivial, trivial, fun hw => rfl, (hstep σ x hs.1 hx).1⟩
    · obtain ⟨x, hx⟩ := hs.2
      exact (hstep σ x hs.1 hx).2

/-- A notification update that keeps the bound scheduling context keeps `PasRefined`. -/
theorem PasRefined.of_ntfnUpdate {σ σ' : State Z} {n : ObjRef} {xo xo' : Notification} (hp : PasRefined aag σ)
    (hold : σ.kheap n = some (.notification xo)) (hk : σ'.kheap = Function.update σ.kheap n (some (.notification xo')))
    (hcdt : σ'.cdt = σ.cdt) (hirq : σ'.interruptIrqNode = σ.interruptIrqNode)
    (harch : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) (hsc : xo'.ntfnSc = xo.ntfnSc) :
    PasRefined aag σ' := by
  have hK : VsKeepA σ σ' := VsKeepA.of_update hold (by simp [IsVsObj]) (by simp [IsVsObj]) hk harch
  have cs : ∀ ptr, capsOfState σ' ptr = capsOfState σ ptr := by
    intro ptr
    unfold capsOfState
    by_cases hx : ptr.1 = n
    · rw [hk, hx, Function.update_self, hold]; rfl
    · rw [hk, Function.update_of_ne hx]
  have tc : tcbOf σ' = tcbOf σ := by
    funext q; unfold tcbOf
    by_cases hx : q = n
    · subst hx; rw [hk, Function.update_self, hold]
    · rw [hk, Function.update_of_ne hx]
  have ts : tcbStates σ' = tcbStates σ := by funext p; simp [tcbStates, tc]
  have vc : ∀ v, vcpuAt σ' v = vcpuAt σ v := fun v => by
    by_cases hx : v = n
    · subst hx; simp [vcpuAt, hk, hold]
    · simp [vcpuAt, hk, Function.update_of_ne hx]
  have nt : ∀ v ko, σ'.kheap v = some ko → (∀ y, ko ≠ .notification y) → σ.kheap v = some ko := by
    intro v ko hv hn
    by_cases hx : v = n
    · subst hx; rw [hk, Function.update_self] at hv; cases hv; exact absurd rfl (hn xo')
    · rw [hk, Function.update_of_ne hx] at hv; exact hv
  refine
  { wf := hp.wf
    replyCapLabel := fun sl r rr hs => hp.replyCapLabel sl r rr (by simpa [cs] using hs)
    replyGrantLabel := fun sl r rr hs hg => hp.replyGrantLabel sl r rr (by simpa [cs] using hs) hg
    recvReplyLabel := fun t x ep r pl hq hst => hp.recvReplyLabel t x ep r pl (nt t _ hq (by simp)) hst
    irqMap := fun i => by rw [hirq]; exact hp.irqMap i
    domMap := fun q tq hq => hp.domMap q tq (nt q _ hq (by simp))
    objs := fun x a y hs => hp.objs x a y ?_
    asids := fun l a l' hs => hp.asids l a l' (by
      cases hs with
      | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by simpa [cs] using h1) h2
      | pool asid pp h1 h2 => exact .pool asid pp (by simpa [harch] using h1) h2
      | lookup asid pp root h1 h2 => exact .lookup_of_keep hK h1 h2)
    irqs := fun l a l' hs => hp.irqs l a l' (by
      cases hs with
      | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by simpa [cs] using h1) h2)
    io := fun l a l' hs => hp.io l a l' (by
      cases hs with
      | port ptr f la o q h1 h2 h3 => exact .port ptr f la o q (by simpa [cs] using h1) h2 h3
      | ctl ptr q h1 => exact .ctl ptr q (by simpa [cs] using h1)) }
  match hs with
  | .caps _ _ _ _ h1 h2 h3 => exact .caps _ _ _ _ (by rwa [cs] at h1) h2 h3
  | .untyped _ _ _ h1 h2 => exact .untyped _ _ _ (by rwa [cs] at h1) h2
  | .threadSt _ _ _ _ h1 h2 => exact .threadSt _ _ _ _ (by unfold tcbStates at h1 ⊢; rwa [tc] at h1) h2
  | .bound _ _ _ h1 h2 => exact .bound _ _ _ (by rwa [tc] at h1) h2
  | .cdt _ _ h1 => exact .cdt _ _ (hcdt ▸ h1)
  | .cdtDel _ _ h1 => exact .cdtDel _ _ (hcdt ▸ h1)
  | .hrefTcb q v h1 => obtain ⟨w, hv, ht⟩ := h1; exact .hrefTcb q v ⟨w, (vc v) ▸ hv, ht⟩
  | .hrefVcpu v q h1 => obtain ⟨w, hv, ht⟩ := h1; exact .hrefVcpu v q ⟨w, (vc v) ▸ hv, ht⟩
  | .scTcb _ _ h1 =>
    obtain ⟨s, n0, hv, ht⟩ := h1
    exact .scTcb _ _ ⟨s, n0, nt _ _ hv (by simp), ht⟩
  | .scYieldFrom _ _ h1 =>
    obtain ⟨s, n0, hv, ht⟩ := h1
    exact .scYieldFrom _ _ ⟨s, n0, nt _ _ hv (by simp), ht⟩
  | .tcbSc _ _ h1 => exact .tcbSc _ _ (by rwa [tc] at h1)
  | .ntfnSc m sc h1 =>
    obtain ⟨y, hv, ht⟩ := h1
    by_cases hx : m = n
    · subst hx
      rw [hk, Function.update_self] at hv
      cases hv
      exact .ntfnSc m sc ⟨xo, hold, by rw [← hsc]; exact ht⟩
    · rw [hk, Function.update_of_ne hx] at hv
      exact .ntfnSc m sc ⟨y, hv, ht⟩
  | .replyTcb _ _ h1 =>
    obtain ⟨rep, hr, ht⟩ := h1
    exact .replyTcb _ _ ⟨rep, nt _ _ hr (by simp), ht⟩
  | .replyCapTcb _ _ _ _ h1 =>
    obtain ⟨r', hc, ha, rep, hr, ht⟩ := h1
    exact .replyCapTcb _ _ _ _ ⟨r', by rwa [cs] at hc, ha, rep, nt _ _ hr (by simp), ht⟩
  | .vref _ _ _ h1 => exact .vref_of_keep hK h1
  | .scReply _ _ h1 =>
    obtain ⟨s, n0, hv, hr⟩ := h1
    exact .scReply _ _ ⟨s, n0, nt _ _ hv (by simp), hr⟩

end

end Fl4Proofs.P4
