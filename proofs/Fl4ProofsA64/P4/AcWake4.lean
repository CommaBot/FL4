/-
P4 (DESIGN.md §9), S1, AArch64: **the wake-up, part 4: helpers for the scheduling-context donation.** The values the
`getTcbObjRef` / `getScObjRef` / `getNtfnObjRef` readers return (and that they leave the state unchanged),
`PolicyWf.donate` (the donation closure conjunct), `SigInv.of_scTcbSet`, `SigInv.of_tcbScBind` (`SigInv` across the two
writes of a donation). Tags: as in `P4/AcWake`; no new premises.
-/
import Fl4ProofsA64.P4.AcWake3

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {S : Set ObjRef}

theorem PolicyWf.donate (h : aag.PolicyWf) {t n sc : L} (h1 : (t, .receive, n) ∈ aag.policy)
    (h2 : (n, .schedBind, sc) ∈ aag.policy) : (sc, .schedBind, t) ∈ aag.policy :=
  h.2.2.2.2.2.2.2.2.2.1 t n sc h1 h2

/-! ### Reader values -/

theorem getTcbObjRef_mem {σ : State Z} {f : Tcb → Option ObjRef} {d : ObjRef} {x : Option ObjRef × State Z}
    (h : x ∈ ((getTcbObjRef f d : SMonad Z (Option ObjRef)) σ).1) :
    ∃ t, σ.kheap d = some (.tcb t) ∧ x = (f t, σ) := by
  unfold getTcbObjRef threadGet at h
  obtain ⟨⟨t, s1⟩, hy, hx'⟩ := h
  have e := (inferInstance : IsRO (NonDet.getsThe (getTcb (Z := Z) d))).ro σ _ hy
  simp only at e
  subst e
  have hf : getTcb d s1 = some t := by
    unfold NonDet.getsThe at hy
    cases hg : getTcb (Z := Z) d s1 with
    | none => simp [hg, NonDet.assertOpt, NonDet.fail] at hy
    | some a =>
      simp only [hg, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at hy
      rw [hy.1]
  refine ⟨t, getTcb_eq.mp hf, ?_⟩
  have : x = (f t, s1) := hx'
  exact this

theorem getScObjRef_mem {σ : State Z} {f : SchedContext → Option ObjRef} {p : ObjRef} {x : Option ObjRef × State Z}
    (h : x ∈ ((getScObjRef f p : SMonad Z (Option ObjRef)) σ).1) :
    ∃ s k, σ.kheap p = some (.schedContext s k) ∧ x = (f s, σ) := by
  unfold getScObjRef getSchedContext at h
  obtain ⟨⟨sc, s2⟩, hy, hx'⟩ := h
  obtain ⟨⟨ko, s1⟩, hy1, hy2⟩ := hy
  obtain ⟨hk, hs1⟩ := getObject_mem hy1
  simp only at hk hs1
  subst hs1
  cases ko
  case schedContext s k =>
    have e : (sc, s2) = (s, s1) := hy2
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨sc, k, hk, ?_⟩
    have : x = (f sc, s2) := hx'
    exact this
  all_goals simp [NonDet.fail] at hy2

theorem getNtfnObjRef_mem {σ : State Z} {f : Notification → Option ObjRef} {n : ObjRef} {x : Option ObjRef × State Z}
    (h : x ∈ ((getNtfnObjRef f n : SMonad Z (Option ObjRef)) σ).1) :
    ∃ y, σ.kheap n = some (.notification y) ∧ x = (f y, σ) := by
  unfold getNtfnObjRef getSkObjRef getSimpleKo at h
  obtain ⟨⟨y, s3⟩, hy, hx'⟩ := h
  obtain ⟨⟨ko, s1⟩, hy1, hy2⟩ := hy
  obtain ⟨hk, hs1⟩ := getObject_mem hy1
  simp only at hk hs1
  subst hs1
  obtain ⟨⟨u, s2⟩, hy3, hy4⟩ := hy2
  obtain ⟨_, e3⟩ := hy3
  simp only [Prod.mk.injEq] at e3
  obtain ⟨_, rfl⟩ := e3
  split at hy4
  · rename_i e he
    have e4 : (y, s3) = (e, _) := hy4
    cases e4
    have h6 := partialInv_some _ _ he
    exact ⟨_, hk.trans (congrArg some h6.symm), hx'⟩
  · simp [NonDet.fail] at hy4

/-! ### `SigInv` across the two writes of a donation -/

theorem SigInv.of_scTcbSet {σ σ' : State Z} {p t : ObjRef} {s : SchedContext} {n : Nat} (hI : SigInv aag S σ)
    (hold : σ.kheap p = some (.schedContext s n))
    (hk : σ'.kheap = Function.update σ.kheap p (some (.schedContext { s with scTcb := some t } n)))
    (hcdt : σ'.cdt = σ.cdt) (hirq : σ'.interruptIrqNode = σ.interruptIrqNode)
    (harch : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hedge : (aag.objAbs p, .schedBind, aag.objAbs t) ∈ aag.policy) : SigInv aag S σ' := by
  have nt : ∀ v ko, σ'.kheap v = some ko → (∀ y m, ko ≠ .schedContext y m) → σ.kheap v = some ko := by
    intro v ko hv hn
    by_cases hx : v = p
    · subst hx; rw [hk, Function.update_self] at hv; cases hv; exact absurd rfl (hn _ _)
    · rw [hk, Function.update_of_ne hx] at hv; exact hv
  have fw : ∀ v ko, σ.kheap v = some ko → (∀ y m, ko ≠ .schedContext y m) → σ'.kheap v = some ko := by
    intro v ko hv hn
    by_cases hx : v = p
    · subst hx; rw [hold] at hv; cases hv; exact absurd rfl (hn _ _)
    · rw [hk, Function.update_of_ne hx]; exact hv
  refine ⟨PasRefined.of_scTcbSet hI.pas hold hk hcdt hirq harch hedge, ?_, ?_, ?_, ?_⟩
  · intro m y q2 hmS hm hy2 t2 ht2
    obtain ⟨tc, htc, hts⟩ := hI.qb m y q2 hmS (nt m _ hm (by simp)) hy2 t2 ht2
    exact ⟨tc, fw _ _ htc (by simp), hts⟩
  · intro q u hq
    exact hI.inv0 q u (nt q _ hq (by simp))
  · intro m hmS y tp tc hm hb ht
    exact hI.bs m hmS y tp tc (nt m _ hm (by simp)) hb (nt tp _ ht (by simp))
  · intro tp tc n2 ht hb
    exact hI.bnd tp tc n2 (nt tp _ ht (by simp)) hb

theorem SigInv.of_tcbScBind {σ σ' : State Z} {d sc : ObjRef} {t : Tcb} (hI : SigInv aag S σ) (hnq : NotQueued S d σ)
    (hold : σ.kheap d = some (.tcb t))
    (hk : σ'.kheap = Function.update σ.kheap d (some (.tcb { t with tcbSchedContext := some sc })))
    (hcdt : σ'.cdt = σ.cdt) (hirq : σ'.interruptIrqNode = σ.interruptIrqNode)
    (harch : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hedge : (aag.objAbs sc, .schedBind, aag.objAbs d) ∈ aag.policy) : SigInv aag S σ' ∧ NotQueued S d σ' := by
  have nt : ∀ v ko, σ'.kheap v = some ko → (∀ t2, ko ≠ .tcb t2) → σ.kheap v = some ko := by
    intro v ko hv hn
    by_cases hx : v = d
    · subst hx; rw [hk, Function.update_self] at hv; cases hv; exact absurd rfl (hn _)
    · rw [hk, Function.update_of_ne hx] at hv; exact hv
  refine ⟨⟨PasRefined.of_tcbScBind hI.pas hold hk hcdt hirq harch hedge, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m y q2 hmS hm hy2 t2 ht2
    have hm' := nt m _ hm (by simp)
    obtain ⟨tc, htc, hts⟩ := hI.qb m y q2 hmS hm' hy2 t2 ht2
    have hne : t2 ≠ d := fun e => hnq m y q2 hmS hm' hy2 (e ▸ ht2)
    exact ⟨tc, by rw [hk, Function.update_of_ne hne]; exact htc, hts⟩
  · intro q u hq
    by_cases hx : q = d
    · subst hx
      rw [hk, Function.update_self] at hq
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at hq
      subst hq
      exact hI.inv0 q t hold
    · rw [hk, Function.update_of_ne hx] at hq
      exact hI.inv0 q u hq
  · intro m hmS y tp tc hm hb ht
    have hm' := nt m _ hm (by simp)
    by_cases hx : tp = d
    · subst hx
      rw [hk, Function.update_self] at ht
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at ht
      subst ht
      exact hI.bs m hmS y tp t hm' hb hold
    · rw [hk, Function.update_of_ne hx] at ht
      exact hI.bs m hmS y tp tc hm' hb ht
  · intro tp tc n2 ht hb
    by_cases hx : tp = d
    · subst hx
      rw [hk, Function.update_self] at ht
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at ht
      subst ht
      exact hI.bnd tp t n2 hold hb
    · rw [hk, Function.update_of_ne hx] at ht
      exact hI.bnd tp tc n2 ht hb
  · intro m y q2 hmS hm hy2
    exact hnq m y q2 hmS (nt m _ hm (by simp)) hy2

end

end Fl4ProofsA64.P4
