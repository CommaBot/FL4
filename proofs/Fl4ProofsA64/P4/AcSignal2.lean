/-
P4 (DESIGN.md §9), S1, AArch64: **`PasRefined` across a scheduling-context binding.** A donation writes the
scheduling context's `scTcb` (`PasRefined.of_scTcbSet`) and the thread's `tcbSchedContext` (`PasRefined.of_tcbScBind`);
each adds one `schedBind` edge, which must already be in the policy (it is: `PolicyWf`'s donation closure over the
notification's bound context and the waiting thread's `receive` edge). No premises.
-/
import Fl4ProofsA64.P4.AcSignal1

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem PasRefined.of_scTcbSet {σ σ' : State Z} {p t : ObjRef} {s : SchedContext} {n : Nat} (hp : PasRefined aag σ)
    (hold : σ.kheap p = some (.schedContext s n))
    (hk : σ'.kheap = Function.update σ.kheap p (some (.schedContext { s with scTcb := some t } n)))
    (hcdt : σ'.cdt = σ.cdt) (hirq : σ'.interruptIrqNode = σ.interruptIrqNode)
    (harch : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hedge : (aag.objAbs p, .schedBind, aag.objAbs t) ∈ aag.policy) : PasRefined aag σ' := by
  have hK : VsKeepA σ σ' := VsKeepA.of_update hold (by simp [IsVsObj]) (by simp [IsVsObj]) hk harch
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
  have ts : tcbStates σ' = tcbStates σ := by funext q; simp [tcbStates, tc]
  have nt : ∀ v ko, σ'.kheap v = some ko → (∀ y m, ko ≠ .schedContext y m) → σ.kheap v = some ko := by
    intro v ko hv hn
    by_cases hx : v = p
    · subst hx; rw [hk, Function.update_self] at hv; cases hv; exact absurd rfl (hn _ _)
    · rw [hk, Function.update_of_ne hx] at hv; exact hv
  refine
  { wf := hp.wf
    replyCapLabel := fun sl r rr hs => hp.replyCapLabel sl r rr (by simpa [cs] using hs)
    replyGrantLabel := fun sl r rr hs hg => hp.replyGrantLabel sl r rr (by simpa [cs] using hs) hg
    recvReplyLabel := fun t x ep r pl hq hst => hp.recvReplyLabel t x ep r pl (nt t _ hq (by simp)) hst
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
      | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by simpa [cs] using h1) h2) }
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
  | .scTcb sc q h1 =>
    obtain ⟨s2, n2, hv, ht⟩ := h1
    by_cases hx : sc = p
    · subst hx
      rw [hk, Function.update_self] at hv
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      simp only [Option.some.injEq] at ht
      subst ht
      exact hedge
    · rw [hk, Function.update_of_ne hx] at hv
      exact hp.objs _ _ _ (.scTcb sc q ⟨s2, n2, hv, ht⟩)
  | .scYieldFrom sc q h1 =>
    obtain ⟨s2, n2, hv, ht⟩ := h1
    by_cases hx : sc = p
    · subst hx
      rw [hk, Function.update_self] at hv
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact hp.objs _ _ _ (.scYieldFrom sc q ⟨s, n, hold, ht⟩)
    · rw [hk, Function.update_of_ne hx] at hv
      exact hp.objs _ _ _ (.scYieldFrom sc q ⟨s2, n2, hv, ht⟩)
  | .tcbSc _ _ h1 => exact hp.objs _ _ _ (.tcbSc _ _ (by rwa [tc] at h1))
  | .ntfnSc _ _ h1 =>
    obtain ⟨y, hv, ht⟩ := h1
    exact hp.objs _ _ _ (.ntfnSc _ _ ⟨y, nt _ _ hv (by simp), ht⟩)
  | .replyTcb _ _ h1 =>
    obtain ⟨rep, hr, ht⟩ := h1
    exact hp.objs _ _ _ (.replyTcb _ _ ⟨rep, nt _ _ hr (by simp), ht⟩)
  | .replyCapTcb _ _ _ _ h1 =>
    obtain ⟨r', hc, ha, rep, hr, ht⟩ := h1
    exact hp.objs _ _ _ (.replyCapTcb _ _ _ _ ⟨r', by rwa [cs] at hc, ha, rep, nt _ _ hr (by simp), ht⟩)
  | .vref _ _ _ h1 => exact hp.objs _ _ _ (.vref_of_keep hK h1)
  | .scReply x y h1 =>
    obtain ⟨s0, n0, hv, hr⟩ := h1
    by_cases hx : x = p
    · subst hx; rw [hk, Function.update_self] at hv; cases hv
      exact hp.objs _ _ _ (.scReply x y ⟨s, n, hold, hr⟩)
    · rw [hk, Function.update_of_ne hx] at hv
      exact hp.objs _ _ _ (.scReply x y ⟨s0, n0, hv, hr⟩)

theorem PasRefined.of_tcbScBind {σ σ' : State Z} {p sc : ObjRef} {t : Tcb} (hp : PasRefined aag σ)
    (hold : σ.kheap p = some (.tcb t))
    (hk : σ'.kheap = Function.update σ.kheap p (some (.tcb { t with tcbSchedContext := some sc })))
    (hcdt : σ'.cdt = σ.cdt) (hirq : σ'.interruptIrqNode = σ.interruptIrqNode)
    (harch : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hedge : (aag.objAbs sc, .schedBind, aag.objAbs p) ∈ aag.policy) : PasRefined aag σ' := by
  have hK : VsKeepA σ σ' := VsKeepA.of_update hold (by simp [IsVsObj]) (by simp [IsVsObj]) hk harch
  have cs : ∀ ptr, capsOfState σ' ptr = capsOfState σ ptr := by
    intro ptr
    unfold capsOfState
    by_cases hx : ptr.1 = p
    · rw [hk, hx, Function.update_self, hold]; rfl
    · rw [hk, Function.update_of_ne hx]
  have tc : ∀ q, q ≠ p → tcbOf σ' q = tcbOf σ q := by
    intro q hq; unfold tcbOf; rw [hk, Function.update_of_ne hq]
  have tp : tcbOf σ' p = some { t with tcbSchedContext := some sc } := by unfold tcbOf; rw [hk, Function.update_self]
  have tp0 : tcbOf σ p = some t := by unfold tcbOf; rw [hold]
  have nt : ∀ v ko, σ'.kheap v = some ko → (∀ t2, ko ≠ .tcb t2) → σ.kheap v = some ko := by
    intro v ko hv hn
    by_cases hx : v = p
    · subst hx; rw [hk, Function.update_self] at hv; cases hv; exact absurd rfl (hn _)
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
        exact hp.recvReplyLabel q t ep r pl hold hst
      · rw [hk, Function.update_of_ne hx] at hq
        exact hp.recvReplyLabel q x ep r pl hq hst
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
      | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by simpa [cs] using h1) h2) }
  · by_cases hx : q = p
    · subst hx
      rw [hk, Function.update_self] at hq
      cases hq
      exact hp.domMap q t hold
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
        exact hp.objs _ _ _ (.threadSt q q' _ a (by unfold tcbStates; rw [tp0]; rfl) h2)
      · exact hp.objs _ _ _ (.threadSt q q' st a (by unfold tcbStates at h1 ⊢; rwa [tc q hx] at h1) h2)
    | .bound q q' a h1 h2 =>
      by_cases hx : q = p
      · subst hx
        obtain ⟨t2, ht2, hb⟩ := h1
        rw [tp] at ht2; cases ht2
        exact hp.objs _ _ _ (.bound q q' a ⟨t, tp0, hb⟩ h2)
      · obtain ⟨t2, ht2, hb⟩ := h1
        exact hp.objs _ _ _ (.bound q q' a ⟨t2, by rwa [tc q hx] at ht2, hb⟩ h2)
    | .cdt _ _ h1 => exact hp.objs _ _ _ (.cdt _ _ (hcdt ▸ h1))
    | .cdtDel _ _ h1 => exact hp.objs _ _ _ (.cdtDel _ _ (hcdt ▸ h1))
    | .hrefTcb q v h1 =>
      by_cases hx : q = p
      · subst hx
        obtain ⟨t2, ht2, hb⟩ := h1
        rw [tp] at ht2; cases ht2
        exact hp.objs _ _ _ (.hrefTcb q v ⟨t, tp0, hb⟩)
      · obtain ⟨t2, ht2, hb⟩ := h1
        exact hp.objs _ _ _ (.hrefTcb q v ⟨t2, by rwa [tc q hx] at ht2, hb⟩)
    | .hrefVcpu _ _ h1 =>
      obtain ⟨vc, hv, ht⟩ := h1
      exact hp.objs _ _ _ (.hrefVcpu _ _ ⟨vc, nt _ _ hv (by simp), ht⟩)
    | .runTcb q v h1 =>
      by_cases hx : q = p
      · subst hx
        obtain ⟨t2, ht2, hb⟩ := h1
        rw [tp] at ht2; cases ht2
        exact hp.objs _ _ _ (.runTcb q v ⟨t, tp0, hb⟩)
      · obtain ⟨t2, ht2, hb⟩ := h1
        exact hp.objs _ _ _ (.runTcb q v ⟨t2, by rwa [tc q hx] at ht2, hb⟩)
    | .runVcpu _ _ h1 =>
      obtain ⟨vc, hv, ht⟩ := h1
      exact hp.objs _ _ _ (.runVcpu _ _ ⟨vc, nt _ _ hv (by simp), ht⟩)
    | .scTcb _ _ h1 =>
      obtain ⟨s2, n2, hv, ht⟩ := h1
      exact hp.objs _ _ _ (.scTcb _ _ ⟨s2, n2, nt _ _ hv (by simp), ht⟩)
    | .scYieldFrom _ _ h1 =>
      obtain ⟨s2, n2, hv, ht⟩ := h1
      exact hp.objs _ _ _ (.scYieldFrom _ _ ⟨s2, n2, nt _ _ hv (by simp), ht⟩)
    | .tcbSc q sc2 h1 =>
      by_cases hx : q = p
      · subst hx
        obtain ⟨t2, ht2, hb⟩ := h1
        rw [tp] at ht2; cases ht2
        simp only [Option.some.injEq] at hb
        subst hb
        exact hedge
      · obtain ⟨t2, ht2, hb⟩ := h1
        exact hp.objs _ _ _ (.tcbSc q sc2 ⟨t2, by rwa [tc q hx] at ht2, hb⟩)
    | .ntfnSc _ _ h1 =>
      obtain ⟨y, hv, ht⟩ := h1
      exact hp.objs _ _ _ (.ntfnSc _ _ ⟨y, nt _ _ hv (by simp), ht⟩)
    | .replyTcb _ _ h1 =>
      obtain ⟨rep, hr, ht⟩ := h1
      exact hp.objs _ _ _ (.replyTcb _ _ ⟨rep, nt _ _ hr (by simp), ht⟩)
    | .replyCapTcb _ _ _ _ h1 =>
      obtain ⟨r', hc, ha, rep, hr, ht⟩ := h1
      exact hp.objs _ _ _ (.replyCapTcb _ _ _ _ ⟨r', by rwa [cs] at hc, ha, rep, nt _ _ hr (by simp), ht⟩)
    | .vref _ _ _ h1 => exact hp.objs _ _ _ (.vref_of_keep hK h1)
    | .scReply _ _ h1 =>
      obtain ⟨s0, n0, hv, hr⟩ := h1
      exact hp.objs _ _ _ (.scReply _ _ ⟨s0, n0, nt _ _ hv (by simp), hr⟩)

end

end Fl4ProofsA64.P4
