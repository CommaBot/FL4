/-
P4 (DESIGN.md §9), S2b, AArch64: **`retypeRegionWith` keeps `Integrity` and `PasRefined`** (l4v `retype_region_integrity`,
`retype_region_pas_refined`), for FL4's `fl4ObjBitsApi` and every object type, Ext kinds included.

Premises: every address a new object is created at has the subject's label (the Untyped cap's range and the decode's
`range_cover`: S2b-decode), and the subject's domain is the current domain (l4v `pas_cur_domain`; a new TCB carries
`curDomain`). No other premises.
-/
import Fl4ProofsA64.P4.AcUtBase

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-! ## Fresh objects have no policy edges -/

theorem defaultObject_noEdge {ty : ApiObjectType} (h : ty ≠ .untyped) (dev : Bool) (n : Nat) (d : Domain) :
    NoEdgeObj (some (defaultObject ty dev n d)) := by
  cases ty with
  | untyped => exact absurd rfl h
  | capTableObject =>
    refine ⟨fun idx cap hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; simp [defaultObject, PteIn, PoolEnt] at *; done)
    simp only [defaultObject, capOf, emptyCnode] at hc
    split_ifs at hc
    · exact (Option.some.inj hc).symm
  | tcbObject =>
    refine ⟨fun idx cap hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; simp [defaultObject, PteIn, PoolEnt] at *; done)
    · simp only [defaultObject, capOf] at hc
      obtain ⟨i, hi, -, hcap⟩ := tcbCnodeMap_some' hc
      subst hcap
      interval_cases i <;> simp [tcbField, defaultTcb, ExtTcb.default]
    · intro t ht
      simp only [defaultObject, KernelObject.tcb.injEq] at ht
      subst ht
      simp [defaultTcb, tcbStToAuth, defaultArchTcb, ExtTcb.default]
  | endpointObject =>
    refine ⟨fun idx cap hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; simp [defaultObject, PteIn, PoolEnt] at *; done)
    simp [defaultObject, capOf] at hc
  | notificationObject =>
    refine ⟨fun idx cap hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; simp [defaultObject, PteIn, PoolEnt] at *; done)
    · simp [defaultObject, capOf] at hc
    · intro n0 hn
      simp only [defaultObject, KernelObject.notification.injEq] at hn
      subst hn
      rfl
  | schedContextObject =>
    refine ⟨fun idx cap hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; simp [defaultObject, PteIn, PoolEnt] at *; done)
    · simp [defaultObject, capOf] at hc
    · intro sc n0 hs
      simp only [defaultObject, KernelObject.schedContext.injEq] at hs
      obtain ⟨rfl, -⟩ := hs
      rfl
    all_goals (intro sc n0 hs r hr; simp only [defaultObject, KernelObject.schedContext.injEq] at hs
               obtain ⟨rfl, -⟩ := hs; simp [defaultSchedContext] at hr)
  | replyObject =>
    refine ⟨fun idx cap hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; simp [defaultObject, PteIn, PoolEnt] at *; done)
    · simp [defaultObject, capOf] at hc
    · intro r hr
      simp only [defaultObject, KernelObject.reply.injEq] at hr
      subst hr
      rfl
  | archObject a =>
    refine ⟨fun idx cap hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; simp [defaultObject, PteIn, PoolEnt] at *; done)
    · simp [defaultObject, capOf] at hc
    · intro vc hv
      cases a <;> simp [defaultObject, defaultArchObject] at hv
      subst hv
      simp [defaultVcpu, ExtVcpu.blank]
    · intro e he
      cases a <;> simp [defaultObject, defaultArchObject, PteIn] at he
      · obtain ⟨i, rfl⟩ := he; rfl
      · obtain ⟨i, rfl⟩ := he; rfl
      · rename_i t; cases t <;> simp [ExtAObjectType.defaultObject, PteIn] at he <;> (first | (obtain ⟨i, rfl⟩ := he; rfl) | (obtain ⟨i, -, rfl⟩ := he; rfl))
    · intro r hr
      cases a <;> simp [defaultObject, defaultArchObject, PoolEnt] at hr

/-! ## The heap after a retype -/

/-- The heap `retypeRegionWith` leaves: fresh default objects at `ptrs`. -/
def retypeHeap (σ : State Z) (ptrs : List ObjRef) (ty : ApiObjectType) (dev : Bool) (oBits : Nat) :
    ObjRef → Option KernelObject :=
  ptrs.foldr (fun p kh => Function.update kh p (some (defaultObject ty dev oBits σ.curDomain))) σ.kheap

theorem retypeHeap_apply (σ : State Z) (ptrs : List ObjRef) (ty : ApiObjectType) (dev : Bool) (b : Nat) (q : ObjRef) :
    retypeHeap σ ptrs ty dev b q = if q ∈ ptrs then some (defaultObject ty dev b σ.curDomain) else σ.kheap q := by
  induction ptrs with
  | nil => simp [retypeHeap]
  | cons p ps ih =>
    simp only [retypeHeap, List.foldr_cons] at ih ⊢
    by_cases hq : q = p
    · subst hq; simp
    · simp [Function.update_of_ne hq, ih, hq]

theorem retypeRegionWith_mem {σ : State Z} {bitsApi : ApiObjectType → Nat → Nat} {ptr : ObjRef} {n oBits : Nat}
    {ty : ApiObjectType} {dev : Bool} {x : List ObjRef × State Z}
    (h : x ∈ ((retypeRegionWith bitsApi ptr n oBits ty dev : SMonad Z (List ObjRef)) σ).1) :
    x.1 = (List.range n).map (fun p => ptrAdd ptr (p * 2 ^ bitsApi ty oBits)) ∧ (ty = .untyped → x.2 = σ) ∧
    (ty ≠ .untyped → x.2 = { σ with kheap := retypeHeap σ x.1 ty dev oBits }) := by
  unfold retypeRegionWith at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (2 ^ bitsApi ty oBits, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : x = ((List.range n).map (fun p => ptrAdd ptr (p * 2 ^ bitsApi ty oBits)), y3.2) := h3
  subst e3
  by_cases hty : ty = .untyped
  · subst hty
    unfold NonDet.when at hy3
    rw [if_neg (by simp)] at hy3
    have : y3 = ((), σ) := hy3
    subst this
    exact ⟨rfl, fun _ => rfl, fun h => absurd rfl h⟩
  · unfold NonDet.when at hy3
    rw [if_pos hty] at hy3
    obtain ⟨y4, hy4, h4⟩ := bind_mem hy3
    have e4 : y4 = (σ.kheap, σ) := hy4
    subst e4
    obtain ⟨y5, hy5, h5⟩ := bind_mem h4
    have e5 : y5 = (σ.curDomain, σ) := hy5
    subst e5
    obtain ⟨y6, hy6, h6⟩ := bind_mem h5
    have e6 := pure_mem hy6
    subst e6
    have e7 : y3 = ((), { σ with kheap := retypeHeap σ ((List.range n).map (fun p => ptrAdd ptr (p * 2 ^ bitsApi ty oBits))) ty dev oBits }) := h6
    subst e7
    exact ⟨rfl, fun h => absurd h hty, fun _ => rfl⟩

/-- The addresses of the new objects. -/
theorem mem_retypeAddrs {bitsApi : ApiObjectType → Nat → Nat} {ptr : ObjRef} {n oBits : Nat} {ty : ApiObjectType}
    {q : ObjRef} (h : q ∈ (List.range n).map (fun p => ptrAdd ptr (p * 2 ^ bitsApi ty oBits))) :
    ∃ k, k < n ∧ q = ptrAdd ptr (k * 2 ^ bitsApi ty oBits) := by
  simp only [List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, hk, rfl⟩

/-- **`retypeRegionWith`** (module docstring). -/
theorem retypeRegionWith_step {σ : State Z} {bitsApi : ApiObjectType → Nat → Nat} {ptr : ObjRef} {n oBits : Nat}
    {ty : ApiObjectType} {dev : Bool} {x : List ObjRef × State Z} (hp : PasRefined aag σ)
    (hown : ∀ k, k < n → aag.objAbs (ptrAdd ptr (k * 2 ^ bitsApi ty oBits)) = aag.subject)
    (hdom : aag.subject ∈ aag.domainAbs σ.curDomain)
    (h : x ∈ ((retypeRegionWith bitsApi ptr n oBits ty dev : SMonad Z (List ObjRef)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ (∀ q ∈ x.1, aag.objAbs q = aag.subject) ∧
      (ty ≠ .untyped → ∀ q ∈ x.1, x.2.kheap q = some (defaultObject ty dev oBits σ.curDomain)) ∧
      x.2.cdt = σ.cdt ∧ x.2.isOriginalCap = σ.isOriginalCap ∧ x.2.curDomain = σ.curDomain := by
  obtain ⟨e1, e2, e3⟩ := retypeRegionWith_mem h
  have hq : ∀ q ∈ x.1, aag.objAbs q = aag.subject := by
    intro q hq
    rw [e1] at hq
    obtain ⟨k, hk, rfl⟩ := mem_retypeAddrs hq
    exact hown k hk
  by_cases hty : ty = .untyped
  · have := e2 hty
    rw [this]
    exact ⟨Integrity.refl _ _, hp, hq, fun h => absurd hty h, rfl, rfl, rfl⟩
  · rw [e3 hty]
    refine ⟨Integrity.of_ownedChange ?_ (fun _ h => absurd rfl h) rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ h => by rcases h with h | h <;> exact absurd rfl h), ?_, hq, fun _ q hqm => ?_, rfl, rfl, rfl⟩
    · intro q hne
      by_cases hqm : q ∈ x.1
      · exact hq q hqm
      · exfalso; apply hne; show retypeHeap σ x.1 ty dev oBits q = σ.kheap q
        rw [retypeHeap_apply, if_neg hqm]
    · refine PasRefined.of_noEdgeHeap hp ?_ ?_ rfl rfl rfl
      · intro q hne
        by_cases hqm : q ∈ x.1
        · left
          show NoEdgeObj (retypeHeap σ x.1 ty dev oBits q)
          rw [retypeHeap_apply, if_pos hqm]
          exact defaultObject_noEdge hty dev oBits σ.curDomain
        · exfalso; apply hne; show retypeHeap σ x.1 ty dev oBits q = σ.kheap q
          rw [retypeHeap_apply, if_neg hqm]
      · intro q tcb hne htcb
        by_cases hqm : q ∈ x.1
        · have hqs := hq q hqm
          have : retypeHeap σ x.1 ty dev oBits q = some (.tcb tcb) := htcb
          rw [retypeHeap_apply, if_pos hqm] at this
          have hd : tcb.tcbDomain = σ.curDomain := by
            cases ty with
            | untyped => exact absurd rfl hty
            | tcbObject =>
              simp only [defaultObject, Option.some.injEq, KernelObject.tcb.injEq] at this
              rw [← this]; rfl
            | archObject a => simp [defaultObject] at this
            | _ => simp [defaultObject] at this
          rw [hqs, hd]
          exact hdom
        · exfalso; apply hne; show retypeHeap σ x.1 ty dev oBits q = σ.kheap q
          rw [retypeHeap_apply, if_neg hqm]
    · show retypeHeap σ x.1 ty dev oBits q = _
      rw [retypeHeap_apply, if_pos hqm]

end

end Fl4ProofsA64.P4
