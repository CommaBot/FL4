/-
P4 (DESIGN.md §9), S2a, AArch64: **outcomes of the CSpace state primitives.** For `getObject`, `setObject`, `getCap`,
`setCap`, `setCdt`, `updateCdt`, `setOriginal`, `doExtendedOp`: the exact outcome state of every outcome (the monad
`NonDet` is a set of `(result, state)` pairs). No premises.
-/
import Fl4Proofs.P4.AcCsPol

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type}  {aag : PASX L}
variable {ioAbs : Fl4Spec.IoPort → L}

theorem pure_mem {α : Type} {σ : State Z} {a : α} {y : α × State Z} (h : y ∈ ((Pure.pure a : SMonad Z α) σ).1) :
    y = (a, σ) := h

theorem bind_mem {α β : Type} {σ : State Z} {m : SMonad Z α} {f : α → SMonad Z β} {x : β × State Z}
    (h : x ∈ ((m >>= f) σ).1) : ∃ y ∈ (m σ).1, x ∈ (f y.1 y.2).1 := h

theorem getObject_memC {σ : State Z} {p : ObjRef} {y : KernelObject × State Z} (h : y ∈ ((getObject p : SMonad Z KernelObject) σ).1) :
    ∃ ko, σ.kheap p = some ko ∧ y = (ko, σ) := by
  unfold getObject NonDet.getsThe readObject at h
  cases hk : σ.kheap p with
  | none => simp [hk, NonDet.assertOpt, NonDet.fail] at h
  | some ko =>
    simp [hk, NonDet.assertOpt, NonDet.pure] at h
    exact ⟨ko, rfl, h⟩

theorem setObject_memC {σ : State Z} {p : ObjRef} {ko' : KernelObject} {x : Unit × State Z}
    (h : x ∈ ((setObject p ko' : SMonad Z Unit) σ).1) :
    ∃ old, σ.kheap p = some old ∧ x = ((), updHeap σ p ko') := by
  unfold setObject at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  obtain ⟨old, hk, rfl⟩ := getObject_memC hy
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have hy2' : y2 = ((), σ) := hy2.2
  subst hy2'
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have hy3' : y3 = (σ, σ) := hy3
  subst hy3'
  exact ⟨old, hk, h3⟩

theorem getCap_memC {σ : State Z} {ptr : CslotPtr} {y : Cap × State Z} (h : y ∈ ((getCap ptr : SMonad Z Cap) σ).1) :
    capsOfState σ ptr = some y.1 ∧ y.2 = σ := by
  obtain ⟨oref, cref⟩ := ptr
  unfold getCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | cnode sz cn =>
    dsimp only at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have hw : wellFormedCnodeN sz cn := hy2.1
    have hy2' : y2 = ((), σ) := hy2.2
    subst hy2'
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    have : y3 = (cn, σ) := hy3
    subst this
    unfold NonDet.assertOpt at h3
    cases hc : cn cref with
    | none => simp [hc, NonDet.fail] at h3
    | some c =>
      simp [hc, NonDet.pure] at h3
      subst h3
      simp [capsOfState, hk, capOf, hc]
  | tcb t =>
    dsimp only at h1
    obtain ⟨y3, hy3, h3⟩ := bind_mem h1
    have : y3 = (tcbCnodeMap t, σ) := hy3
    subst this
    unfold NonDet.assertOpt at h3
    cases hc : tcbCnodeMap t cref with
    | none => simp [hc, NonDet.fail] at h3
    | some c =>
      simp [hc, NonDet.pure] at h3
      subst h3
      simp [capsOfState, hk, capOf, hc]
  | _ =>
    dsimp only at h1
    obtain ⟨y3, hy3, _⟩ := bind_mem h1
    simp [NonDet.fail] at hy3

/-- `setCap` replaces the object by a cap-slot update of it. -/
theorem setCap_mem {σ : State Z} {c : Cap} {p : ObjRef} {cref : CnodeIndex} {x : Unit × State Z}
    (h : x ∈ ((setCap c (p, cref) : SMonad Z Unit) σ).1) :
    ∃ ko ko', σ.kheap p = some ko ∧ CapSlotUpd cref c ko ko' ∧ x = ((), updHeap σ p ko') := by
  unfold setCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | cnode sz cn =>
    dsimp only at h1
    by_cases hc : cref ∈ dom cn ∧ wellFormedCnodeN sz cn
    · rw [if_pos hc] at h1
      obtain ⟨y2, hy2, h2⟩ := bind_mem h1
      have : y2 = (KernelObject.cnode sz (Function.update cn cref (some c)), σ) := hy2
      subst this
      obtain ⟨old, hk', hx⟩ := setObject_memC h2
      exact ⟨_, KernelObject.cnode sz (Function.update cn cref (some c)), hk, ⟨rfl, rfl, hc.1⟩, hx⟩
    · rw [if_neg hc] at h1
      obtain ⟨y2, hy2, _⟩ := bind_mem h1
      simp [NonDet.fail] at hy2
  | tcb t =>
    dsimp only at h1
    have key : ∀ i, i < 7 → cref = tcbCnodeIndex i →
        x ∈ ((bind (pure (KernelObject.tcb (tcbSetField t c i)) : SMonad Z KernelObject)
          (fun obj' => setObject p obj')) σ).1 →
        ∃ ko ko', σ.kheap p = some ko ∧ CapSlotUpd cref c ko ko' ∧ x = ((), updHeap σ p ko') := by
      intro i hi hci hx
      obtain ⟨y2, hy2, h2⟩ := bind_mem hx
      have : y2 = (KernelObject.tcb (tcbSetField t c i), σ) := hy2
      subst this
      obtain ⟨old, hk', hx'⟩ := setObject_memC h2
      exact ⟨_, KernelObject.tcb (tcbSetField t c i), hk, ⟨i, hi, hci, rfl⟩, hx'⟩
    by_cases h0 : cref = tcbCnodeIndex 0
    · rw [if_pos h0] at h1; exact key 0 (by omega) h0 h1
    rw [if_neg h0] at h1
    by_cases h1' : cref = tcbCnodeIndex 1
    · rw [if_pos h1'] at h1; exact key 1 (by omega) h1' h1
    rw [if_neg h1'] at h1
    by_cases h2' : cref = tcbCnodeIndex 2
    · rw [if_pos h2'] at h1; exact key 2 (by omega) h2' h1
    rw [if_neg h2'] at h1
    by_cases h3 : cref = tcbCnodeIndex 3
    · rw [if_pos h3] at h1; exact key 3 (by omega) h3 h1
    rw [if_neg h3] at h1
    by_cases h4 : cref = tcbCnodeIndex 4
    · rw [if_pos h4] at h1; exact key 4 (by omega) h4 h1
    rw [if_neg h4] at h1
    by_cases h5 : cref = tcbCnodeIndex tcbStage2Slot
    · rw [if_pos h5] at h1; exact key 5 (by omega) h5 h1
    rw [if_neg h5] at h1
    by_cases h6 : cref = tcbCnodeIndex tcbHighVSpaceSlot
    · rw [if_pos h6] at h1; exact key 6 (by omega) h6 h1
    rw [if_neg h6] at h1
    obtain ⟨y2, hy2, _⟩ := bind_mem h1
    simp [NonDet.fail] at hy2
  | _ =>
    dsimp only at h1
    obtain ⟨y2, hy2, _⟩ := bind_mem h1
    simp [NonDet.fail] at hy2

theorem setCdt_mem {σ : State Z} {t : Cdt} {x : Unit × State Z} (h : x ∈ ((setCdt t : SMonad Z Unit) σ).1) :
    x = ((), { σ with cdt := t }) := by
  unfold setCdt at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have : y = (σ, σ) := hy
  subst this
  exact h1

theorem updateCdt_mem {σ : State Z} {f : Cdt → Cdt} {x : Unit × State Z} (h : x ∈ ((updateCdt f : SMonad Z Unit) σ).1) :
    x = ((), { σ with cdt := f σ.cdt }) := by
  unfold updateCdt at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have : y = (σ.cdt, σ) := hy
  subst this
  exact setCdt_mem h1

theorem setOriginal_mem {σ : State Z} {slot : CslotPtr} {v : Bool} {x : Unit × State Z}
    (h : x ∈ ((setOriginal slot v : SMonad Z Unit) σ).1) :
    x = ((), { σ with isOriginalCap := Function.update σ.isOriginalCap slot v }) := by
  unfold setOriginal at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have : y = (σ.isOriginalCap, σ) := hy
  subst this
  exact h1

theorem doExtendedOp_mem {σ : State Z} {eop : DetExtMonad Unit} {x : Unit × State Z}
    (h : x ∈ ((doExtendedOp eop : SMonad Z Unit) σ).1) : ∃ e, x = ((), { σ with exst := e }) := by
  unfold doExtendedOp at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have : y = (σ, σ) := hy
  subst this
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨⟨a0, es'⟩, s2⟩ := y2
  have hs2 : s2 = σ := hy2.2
  subst hs2
  have : x = ((), { s2 with exst := es'.exst }) := h2
  exact ⟨_, this⟩

theorem capsOfState_of_kheap {σ σ' : State Z} (h : σ'.kheap = σ.kheap) : capsOfState σ' = capsOfState σ := by
  funext p; simp [capsOfState, h]

theorem setCdt_kheap {σ : State Z} {t : Cdt} {x : Unit × State Z} (h : x ∈ ((setCdt t : SMonad Z Unit) σ).1) :
    x.2.kheap = σ.kheap := by rw [setCdt_mem h]

theorem setOriginal_kheap {σ : State Z} {slot : CslotPtr} {v : Bool} {x : Unit × State Z}
    (h : x ∈ ((setOriginal slot v : SMonad Z Unit) σ).1) : x.2.kheap = σ.kheap := by rw [setOriginal_mem h]

theorem doExtendedOp_kheap {σ : State Z} {eop : DetExtMonad Unit} {x : Unit × State Z}
    (h : x ∈ ((doExtendedOp eop : SMonad Z Unit) σ).1) : x.2.kheap = σ.kheap := by
  obtain ⟨e, rfl⟩ := doExtendedOp_mem h; rfl

end

end Fl4Proofs.P4
