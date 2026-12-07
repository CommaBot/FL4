/-
P4 (DESIGN.md §9), S3a, AArch64: **`PasRefined` across the object writes of the Reply stack and of donation**
(`replyPush`, `bindScReply`, `replyRemove`, `schedContextDonate`). Each rule names exactly the policy edges the new object
contents need; an edge the old contents already conferred is free.

* `PasRefined.of_replyUpdate`: a Reply object write that may set `replyTcb = some t`: every holder of a cap to that
  Reply object needs the authority its cap rights confer over `t` (`StateObjsToPolicy.replyCapTcb`). A write that keeps
  `replyTcb` is `PasRefined.of_replyUpd` (`AcScLink`); scheduling-context writes are `PasRefined.of_scLink`.
* `PasRefined.of_tcbLink`: a TCB write that may change the thread state and the scheduling context.

No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcWake4
import Fl4ProofsA64.P4.AcScLink

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem PasRefined.of_replyUpdate {σ σ' : State Z} {p : ObjRef} {ro ro' : Reply} (hp : PasRefined aag σ)
    (hold : σ.kheap p = some (.reply ro)) (hk : σ'.kheap = Function.update σ.kheap p (some (.reply ro')))
    (hcdt : σ'.cdt = σ.cdt) (hirq : σ'.interruptIrqNode = σ.interruptIrqNode)
    (harch : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hlink : ∀ t, ro'.replyTcb = some t → ro.replyTcb = some t ∨
      ((aag.objAbs p, Auth.reply, aag.objAbs t) ∈ aag.policy ∧
        ∀ ptr rr a, capsOfState σ ptr = some (.replyCap p rr) → a ∈ replyCapRightsToAuth rr →
          (aag.objAbs ptr.1, a, aag.objAbs t) ∈ aag.policy)) :
    PasRefined aag σ' := by
  have cs : ∀ ptr, capsOfState σ' ptr = capsOfState σ ptr := by
    intro ptr
    unfold capsOfState
    by_cases hx : ptr.1 = p
    · rw [hk, hx, Function.update_self, hold]; rfl
    · rw [hk, Function.update_of_ne hx]
  have tc : tcbOf σ' = tcbOf σ := by
    funext q; unfold tcbOf
    by_cases hx : q = p
    · subst hx; rw [hk, Function.update_self, hold]
    · rw [hk, Function.update_of_ne hx]
  have hK : VsKeepA σ σ' := VsKeepA.of_update hold (by simp [IsVsObj]) (by simp [IsVsObj]) hk harch
  have nt : ∀ v ko, σ'.kheap v = some ko → (∀ y, ko ≠ .reply y) → σ.kheap v = some ko := by
    intro v ko hv hn
    by_cases hx : v = p
    · subst hx; rw [hk, Function.update_self] at hv; cases hv; exact absurd rfl (hn ro')
    · rw [hk, Function.update_of_ne hx] at hv; exact hv
  refine
  { wf := hp.wf
    irqMap := fun i => by rw [hirq]; exact hp.irqMap i
    domMap := fun q tq hq => hp.domMap q tq (nt q _ hq (by simp))
    objs := fun x a y hs => ?_
    asids := fun l a l' hs => hp.asids l a l' (by
      cases hs with
      | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by simpa [cs] using h1) h2
      | pool asid pp h1 h2 => exact .pool asid pp (by simpa [harch] using h1) h2
      | lookup asid pp root h1 h2 => exact .lookup_of_keep hK h1 h2)
    irqs := fun l a l' hs => hp.irqs l a l' (by
      cases hs with
      | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by simpa [cs] using h1) h2)
    replyCapLabel := fun sl r rr h => hp.replyCapLabel sl r rr (by simpa [cs] using h)
    replyGrantLabel := fun sl r rr h hg => hp.replyGrantLabel sl r rr (by simpa [cs] using h) hg
    recvReplyLabel := fun q x ep r pl h hst => hp.recvReplyLabel q x ep r pl (nt q _ h (by simp)) hst }
  match hs with
  | .caps _ _ _ _ h1 h2 h3 => exact hp.objs _ _ _ (.caps _ _ _ _ (by rwa [cs] at h1) h2 h3)
  | .untyped _ _ _ h1 h2 => exact hp.objs _ _ _ (.untyped _ _ _ (by rwa [cs] at h1) h2)
  | .threadSt _ _ _ _ h1 h2 =>
    exact hp.objs _ _ _ (.threadSt _ _ _ _ (by unfold tcbStates at h1 ⊢; rwa [tc] at h1) h2)
  | .bound _ _ _ h1 h2 => exact hp.objs _ _ _ (.bound _ _ _ (by rwa [tc] at h1) h2)
  | .cdt _ _ h1 => exact hp.objs _ _ _ (.cdt _ _ (hcdt ▸ h1))
  | .cdtDel _ _ h1 => exact hp.objs _ _ _ (.cdtDel _ _ (hcdt ▸ h1))
  | .hrefTcb _ _ h1 => exact hp.objs _ _ _ (.hrefTcb _ _ (by rwa [tc] at h1))
  | .hrefVcpu _ _ h1 =>
    obtain ⟨vc, hv, ht⟩ := h1
    exact hp.objs _ _ _ (.hrefVcpu _ _ ⟨vc, nt _ _ hv (by simp), ht⟩)
  | .runTcb _ _ h1 => exact hp.objs _ _ _ (.runTcb _ _ (by rwa [tc] at h1))
  | .runVcpu _ _ h1 =>
    obtain ⟨vc, hv, ht⟩ := h1
    exact hp.objs _ _ _ (.runVcpu _ _ ⟨vc, nt _ _ hv (by simp), ht⟩)
  | .scTcb _ _ h1 =>
    obtain ⟨s, n0, hv, ht⟩ := h1
    exact hp.objs _ _ _ (.scTcb _ _ ⟨s, n0, nt _ _ hv (by simp), ht⟩)
  | .scYieldFrom _ _ h1 =>
    obtain ⟨s, n0, hv, ht⟩ := h1
    exact hp.objs _ _ _ (.scYieldFrom _ _ ⟨s, n0, nt _ _ hv (by simp), ht⟩)
  | .tcbSc _ _ h1 => exact hp.objs _ _ _ (.tcbSc _ _ (by rwa [tc] at h1))
  | .ntfnSc _ _ h1 =>
    obtain ⟨y, hv, ht⟩ := h1
    exact hp.objs _ _ _ (.ntfnSc _ _ ⟨y, nt _ _ hv (by simp), ht⟩)
  | .replyTcb r t h1 =>
    obtain ⟨rep, hr, ht⟩ := h1
    by_cases hx : r = p
    · subst hx
      rw [hk, Function.update_self] at hr
      cases hr
      rcases hlink t ht with h | h
      · exact hp.objs _ _ _ (.replyTcb r t ⟨ro, hold, h⟩)
      · exact h.1
    · rw [hk, Function.update_of_ne hx] at hr
      exact hp.objs _ _ _ (.replyTcb r t ⟨rep, hr, ht⟩)
  | .replyCapTcb ptr r t a h1 =>
    obtain ⟨r', hc, ha, rep, hr, ht⟩ := h1
    rw [cs] at hc
    by_cases hx : r = p
    · subst hx
      rw [hk, Function.update_self] at hr
      cases hr
      rcases hlink t ht with h | h
      · exact hp.objs _ _ _ (.replyCapTcb ptr r t a ⟨r', hc, ha, ro, hold, h⟩)
      · exact h.2 ptr r' a hc ha
    · rw [hk, Function.update_of_ne hx] at hr
      exact hp.objs _ _ _ (.replyCapTcb ptr r t a ⟨r', hc, ha, rep, hr, ht⟩)
  | .vref _ _ _ h1 => exact hp.objs _ _ _ (.vref_of_keep hK h1)
  | .scReply sc r h1 =>
    obtain ⟨y, m, hv, hrr⟩ := h1
    exact hp.objs _ _ _ (.scReply sc r ⟨y, m, nt _ _ hv (by simp), hrr⟩)

theorem PasRefined.of_tcbLink {σ σ' : State Z} {p : ObjRef} {t t' : Tcb} (hp : PasRefined aag σ)
    (hold : σ.kheap p = some (.tcb t)) (hk : σ'.kheap = Function.update σ.kheap p (some (.tcb t')))
    (hcdt : σ'.cdt = σ.cdt) (hirq : σ'.interruptIrqNode = σ.interruptIrqNode)
    (harch : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hcaps : capOf (.tcb t') = capOf (.tcb t)) (hbound : t'.tcbBoundNotification = t.tcbBoundNotification)
    (hvcpu : t'.tcbArch.tcbVcpu = t.tcbArch.tcbVcpu) (hrun : t'.tcbExt.tcbRunVcpu = t.tcbExt.tcbRunVcpu)
    (hdom : t'.tcbDomain = t.tcbDomain)
    (hsc : ∀ sc, t'.tcbSchedContext = some sc → t.tcbSchedContext = some sc ∨
      (aag.objAbs sc, .schedBind, aag.objAbs p) ∈ aag.policy)
    (hst : ∀ x ∈ tcbStToAuth t'.tcbState, x ∈ tcbStToAuth t.tcbState ∨
      (aag.objAbs p, x.2, aag.objAbs x.1) ∈ aag.policy)
    (hrr : ∀ ep r pl, t'.tcbState = .blockedOnReceive ep (some r) pl → t.tcbState = t'.tcbState ∨
      aag.objAbs p = aag.objAbs r) : PasRefined aag σ' := by
  have cs : ∀ ptr, capsOfState σ' ptr = capsOfState σ ptr := by
    intro ptr
    unfold capsOfState
    by_cases hx : ptr.1 = p
    · rw [hk, hx, Function.update_self, hold]; exact congrFun hcaps ptr.2
    · rw [hk, Function.update_of_ne hx]
  have tc : ∀ q, q ≠ p → tcbOf σ' q = tcbOf σ q := by
    intro q hq; unfold tcbOf; rw [hk, Function.update_of_ne hq]
  have tp : tcbOf σ' p = some t' := by unfold tcbOf; rw [hk, Function.update_self]
  have tp0 : tcbOf σ p = some t := by unfold tcbOf; rw [hold]
  have hK : VsKeepA σ σ' := VsKeepA.of_update hold (by simp [IsVsObj]) (by simp [IsVsObj]) hk harch
  have nt : ∀ v ko, σ'.kheap v = some ko → (∀ t2, ko ≠ .tcb t2) → σ.kheap v = some ko := by
    intro v ko hv hn
    by_cases hx : v = p
    · subst hx; rw [hk, Function.update_self] at hv; cases hv; exact absurd rfl (hn t')
    · rw [hk, Function.update_of_ne hx] at hv; exact hv
  refine
  { wf := hp.wf
    irqMap := fun i => by rw [hirq]; exact hp.irqMap i
    domMap := fun q tq hq => ?_
    objs := fun x a y hs => ?_
    asids := fun l a l' hs => hp.asids l a l' (by
      cases hs with
      | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by simpa [cs] using h1) h2
      | pool asid pp h1 h2 => exact .pool asid pp (by simpa [harch] using h1) h2
      | lookup asid pp root h1 h2 => exact .lookup_of_keep hK h1 h2)
    irqs := fun l a l' hs => hp.irqs l a l' (by
      cases hs with
      | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by simpa [cs] using h1) h2)
    replyCapLabel := fun sl r rr h => hp.replyCapLabel sl r rr (by simpa [cs] using h)
    replyGrantLabel := fun sl r rr h hg => hp.replyGrantLabel sl r rr (by simpa [cs] using h) hg
    recvReplyLabel := fun q x ep r pl h hs => ?_ }
  · by_cases hx : q = p
    · subst hx
      rw [hk, Function.update_self] at hq
      cases hq
      rw [hdom]; exact hp.domMap q t hold
    · rw [hk, Function.update_of_ne hx] at hq; exact hp.domMap q tq hq
  · match hs with
    | .caps _ _ _ _ h1 h2 h3 => exact hp.objs _ _ _ (.caps _ _ _ _ (by rwa [cs] at h1) h2 h3)
    | .untyped _ _ _ h1 h2 => exact hp.objs _ _ _ (.untyped _ _ _ (by rwa [cs] at h1) h2)
    | .threadSt q q' st a h1 h2 =>
      by_cases hx : q = p
      · subst hx
        unfold tcbStates at h1; rw [tp] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        subst h1
        rcases hst _ h2 with h | h
        · exact hp.objs _ _ _ (.threadSt q q' _ a (by unfold tcbStates; rw [tp0]; rfl) h)
        · exact h
      · exact hp.objs _ _ _ (.threadSt q q' st a (by unfold tcbStates at h1 ⊢; rwa [tc q hx] at h1) h2)
    | .bound q q' a h1 h2 =>
      obtain ⟨t2, ht2, hb⟩ := h1
      by_cases hx : q = p
      · subst hx
        rw [tp] at ht2; cases ht2
        exact hp.objs _ _ _ (.bound q q' a ⟨t, tp0, by rw [← hbound]; exact hb⟩ h2)
      · exact hp.objs _ _ _ (.bound q q' a ⟨t2, by rwa [tc q hx] at ht2, hb⟩ h2)
    | .cdt _ _ h1 => exact hp.objs _ _ _ (.cdt _ _ (hcdt ▸ h1))
    | .cdtDel _ _ h1 => exact hp.objs _ _ _ (.cdtDel _ _ (hcdt ▸ h1))
    | .hrefTcb q v h1 =>
      obtain ⟨t2, ht2, hb⟩ := h1
      by_cases hx : q = p
      · subst hx
        rw [tp] at ht2; cases ht2
        exact hp.objs _ _ _ (.hrefTcb q v ⟨t, tp0, by rw [← hvcpu]; exact hb⟩)
      · exact hp.objs _ _ _ (.hrefTcb q v ⟨t2, by rwa [tc q hx] at ht2, hb⟩)
    | .hrefVcpu v q h1 =>
      obtain ⟨vc, hv, ht⟩ := h1
      exact hp.objs _ _ _ (.hrefVcpu v q ⟨vc, nt v _ hv (by simp), ht⟩)
    | .runTcb q v h1 =>
      obtain ⟨t2, ht2, hb⟩ := h1
      by_cases hx : q = p
      · subst hx
        rw [tp] at ht2; cases ht2
        exact hp.objs _ _ _ (.runTcb q v ⟨t, tp0, by rw [← hrun]; exact hb⟩)
      · exact hp.objs _ _ _ (.runTcb q v ⟨t2, by rwa [tc q hx] at ht2, hb⟩)
    | .runVcpu v q h1 =>
      obtain ⟨vc, hv, ht⟩ := h1
      exact hp.objs _ _ _ (.runVcpu v q ⟨vc, nt v _ hv (by simp), ht⟩)
    | .scTcb sc q h1 =>
      obtain ⟨s, n, hv, ht⟩ := h1
      exact hp.objs _ _ _ (.scTcb sc q ⟨s, n, nt sc _ hv (by simp), ht⟩)
    | .scYieldFrom sc q h1 =>
      obtain ⟨s, n, hv, ht⟩ := h1
      exact hp.objs _ _ _ (.scYieldFrom sc q ⟨s, n, nt sc _ hv (by simp), ht⟩)
    | .tcbSc q sc h1 =>
      obtain ⟨t2, ht2, hb⟩ := h1
      by_cases hx : q = p
      · subst hx
        rw [tp] at ht2; cases ht2
        rcases hsc sc hb with h | h
        · exact hp.objs _ _ _ (.tcbSc q sc ⟨t, tp0, h⟩)
        · exact h
      · exact hp.objs _ _ _ (.tcbSc q sc ⟨t2, by rwa [tc q hx] at ht2, hb⟩)
    | .ntfnSc n sc h1 =>
      obtain ⟨x, hv, ht⟩ := h1
      exact hp.objs _ _ _ (.ntfnSc n sc ⟨x, nt n _ hv (by simp), ht⟩)
    | .replyTcb r q h1 =>
      obtain ⟨rep, hr, ht⟩ := h1
      exact hp.objs _ _ _ (.replyTcb r q ⟨rep, nt r _ hr (by simp), ht⟩)
    | .replyCapTcb ptr r q a h1 =>
      obtain ⟨r', hc, ha, rep, hr, ht⟩ := h1
      exact hp.objs _ _ _ (.replyCapTcb ptr r q a ⟨r', by rwa [cs] at hc, ha, rep, nt r _ hr (by simp), ht⟩)
    | .vref _ _ _ h1 => exact hp.objs _ _ _ (.vref_of_keep hK h1)
    | .scReply sc r h1 =>
      obtain ⟨y, m, hv, hr⟩ := h1
      exact hp.objs _ _ _ (.scReply sc r ⟨y, m, nt sc _ hv (by simp), hr⟩)
  · by_cases hx : q = p
    · subst hx
      rw [hk, Function.update_self] at h
      cases h
      rcases hrr ep r pl hs with e | e
      · exact hp.recvReplyLabel q t ep r pl hold (e.trans hs)
      · exact e
    · rw [hk, Function.update_of_ne hx] at h
      exact hp.recvReplyLabel q x ep r pl h hs

end

end Fl4ProofsA64.P4
