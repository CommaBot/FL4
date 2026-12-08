/-
P4 (DESIGN.md §9), S1, AArch64: **`PasRefined` across a TCB update.** `PasRefined.of_tcbUpdate`: replacing one TCB by
another with the same capability slots, bound notification, VCPU links, scheduling context and domain, and whose new
thread state confers no authority the old one did not, keeps `PasRefined`. No premises.
-/
import Fl4Proofs.P4.AcObjOps

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- The VCPU an object is (`vcpuAt`'s match). -/
def vcpuOfKo : Option KernelObject → Option VcpuState
  | some (.archObj (.vcpu v)) => some v
  | _ => none

theorem vcpuOfKo_none {ko : KernelObject} (h : ∀ v, ko ≠ .archObj (.vcpu v)) : vcpuOfKo (some ko) = none := by
  cases ko <;> first | rfl | (rename_i a; cases a <;> first | rfl | exact absurd rfl (h _))

/-- A write replacing a non-VCPU object by a non-VCPU object leaves every VCPU view alone (x86 `hrefTcb`/`hrefVcpu` edges). -/
theorem vcpuAt_upd {σ σ' : State Z} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (hk : σ'.kheap = Function.update σ.kheap p (some new)) (ho : ∀ v, old ≠ .archObj (.vcpu v))
    (hn : ∀ v, new ≠ .archObj (.vcpu v)) (v : ObjRef) : vcpuAt σ' v = vcpuAt σ v := by
  show vcpuOfKo (σ'.kheap v) = vcpuOfKo (σ.kheap v)
  by_cases hx : v = p
  · subst hx
    rw [hk, Function.update_self, hold, vcpuOfKo_none hn, vcpuOfKo_none ho]
  · rw [hk, Function.update_of_ne hx]

theorem PasRefined.of_tcbUpdate {σ σ' : State Z} {p : ObjRef} {t t' : Tcb} (hp : PasRefined aag σ)
    (hold : σ.kheap p = some (.tcb t)) (hk : σ'.kheap = Function.update σ.kheap p (some (.tcb t')))
    (hcdt : σ'.cdt = σ.cdt) (hirq : σ'.interruptIrqNode = σ.interruptIrqNode)
    (harch : σ'.archState.x64AsidTable = σ.archState.x64AsidTable)
    (hcaps : capOf (.tcb t') = capOf (.tcb t)) (hbound : t'.tcbBoundNotification = t.tcbBoundNotification)
    (hsc : t'.tcbSchedContext = t.tcbSchedContext) (hdom : t'.tcbDomain = t.tcbDomain)
    (hst : ∀ x ∈ tcbStToAuth t'.tcbState, x ∈ tcbStToAuth t.tcbState)
    (hrr : ∀ ep r pl, t'.tcbState = .blockedOnReceive ep (some r) pl → t.tcbState = .blockedOnReceive ep (some r) pl := by
      intro _ _ _ h; first | exact h | (simp at h) | simp_all) : PasRefined aag σ' := by
  have hK : VsKeepA σ σ' := VsKeepA.of_update hold (by simp [IsVsObj]) (by simp [IsVsObj]) hk harch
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
  have vc : ∀ v, vcpuAt σ' v = vcpuAt σ v := fun v => by
    by_cases hx : v = p
    · subst hx; simp [vcpuAt, hk, hold]
    · simp [vcpuAt, hk, Function.update_of_ne hx]
  have nt : ∀ v, σ'.kheap v ≠ some (.tcb t') → ∀ ko, σ'.kheap v = some ko → (∀ t2, ko ≠ .tcb t2) → σ.kheap v = some ko := by
    intro v _ ko hv hn
    by_cases hx : v = p
    · subst hx; rw [hk, Function.update_self] at hv
      cases hv; exact absurd rfl (hn t')
    · rw [hk, Function.update_of_ne hx] at hv; exact hv
  refine
  { wf := hp.wf
    replyCapLabel := fun sl r rr hs => hp.replyCapLabel sl r rr (by simpa [cs] using hs)
    replyGrantLabel := fun sl r rr hs hg => hp.replyGrantLabel sl r rr (by simpa [cs] using hs) hg
    recvReplyLabel := fun q x ep r pl hq hst => by
      by_cases hx : q = p
      · subst hx
        rw [hk, Function.update_self] at hq
        cases hq
        exact hp.recvReplyLabel q t ep r pl hold (hrr ep r pl hst)
      · rw [hk, Function.update_of_ne hx] at hq
        exact hp.recvReplyLabel q x ep r pl hq hst
    irqMap := fun i => by rw [hirq]; exact hp.irqMap i
    domMap := fun q tq hq => ?_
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
  · by_cases hx : q = p
    · subst hx
      rw [hk, Function.update_self] at hq
      cases hq
      rw [hdom]; exact hp.domMap q t hold
    · rw [hk, Function.update_of_ne hx] at hq; exact hp.domMap q tq hq
  · match hs with
    | .caps _ _ _ _ h1 h2 h3 => exact .caps _ _ _ _ (by rwa [cs] at h1) h2 h3
    | .untyped _ _ _ h1 h2 => exact .untyped _ _ _ (by rwa [cs] at h1) h2
    | .threadSt q q' st a h1 h2 =>
      by_cases hx : q = p
      · subst hx
        unfold tcbStates at h1; rw [tp] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        subst h1
        exact .threadSt q q' _ a (by unfold tcbStates; rw [tp0]; rfl) (hst _ h2)
      · exact .threadSt q q' st a (by unfold tcbStates at h1 ⊢; rwa [tc q hx] at h1) h2
    | .bound q q' a h1 h2 =>
      by_cases hx : q = p
      · subst hx
        obtain ⟨t2, ht2, hb⟩ := h1
        rw [tp] at ht2; cases ht2
        exact .bound q q' a ⟨t, tp0, by rw [← hbound]; exact hb⟩ h2
      · obtain ⟨t2, ht2, hb⟩ := h1
        exact .bound q q' a ⟨t2, by rwa [tc q hx] at ht2, hb⟩ h2
    | .cdt _ _ h1 => exact .cdt _ _ (hcdt ▸ h1)
    | .cdtDel _ _ h1 => exact .cdtDel _ _ (hcdt ▸ h1)
    | .hrefTcb q v h1 => obtain ⟨w, hv, ht⟩ := h1; exact .hrefTcb q v ⟨w, (vc v) ▸ hv, ht⟩
    | .hrefVcpu v q h1 => obtain ⟨w, hv, ht⟩ := h1; exact .hrefVcpu v q ⟨w, (vc v) ▸ hv, ht⟩
    | .scTcb sc q h1 =>
      obtain ⟨s, n, hv, ht⟩ := h1
      exact .scTcb sc q ⟨s, n, nt sc (by rw [hv]; simp) _ hv (by simp), ht⟩
    | .scYieldFrom sc q h1 =>
      obtain ⟨s, n, hv, ht⟩ := h1
      exact .scYieldFrom sc q ⟨s, n, nt sc (by rw [hv]; simp) _ hv (by simp), ht⟩
    | .tcbSc q sc h1 =>
      by_cases hx : q = p
      · subst hx
        obtain ⟨t2, ht2, hb⟩ := h1
        rw [tp] at ht2; cases ht2
        exact .tcbSc q sc ⟨t, tp0, by rw [← hsc]; exact hb⟩
      · obtain ⟨t2, ht2, hb⟩ := h1
        exact .tcbSc q sc ⟨t2, by rwa [tc q hx] at ht2, hb⟩
    | .ntfnSc n sc h1 =>
      obtain ⟨x, hv, ht⟩ := h1
      exact .ntfnSc n sc ⟨x, nt n (by rw [hv]; simp) _ hv (by simp), ht⟩
    | .replyTcb r q h1 =>
      obtain ⟨rep, hr, ht⟩ := h1
      exact .replyTcb r q ⟨rep, nt r (by rw [hr]; simp) _ hr (by simp), ht⟩
    | .replyCapTcb ptr r q a h1 =>
      obtain ⟨r', hc, ha, rep, hr, ht⟩ := h1
      exact .replyCapTcb ptr r q a ⟨r', by rwa [cs] at hc, ha, rep, nt r (by rw [hr]; simp) _ hr (by simp), ht⟩
    | .vref _ _ _ h1 => exact .vref_of_keep hK h1
    | .scReply sc r h1 =>
      obtain ⟨s, n, hv, hr⟩ := h1
      exact .scReply sc r ⟨s, n, nt sc (by rw [hv]; simp) _ hv (by simp), hr⟩

end

end Fl4Proofs.P4
