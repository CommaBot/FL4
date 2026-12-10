/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1c, the CNode runs exist**: the converse of `capMove_run` / `capInsert_run` / `capSwap_run` on the slots of a
TCB (`getCap` / `setCap` there are total once the TCB is in the heap). `capMove_ex`, `capInsert_ex`, `capSwap_ex` say a run exists; its shape is
then given by the `_run` lemmas. Used by `ConfWitCsX` to run the three operations on the witness world. No premises beyond the heap shape. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCsInvX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

theorem bind_ex {S α β : Type} {m : NonDet S α} {f : α → NonDet S β} {σ : S} {x : β × S} (y : α × S) (hy : y ∈ (m σ).1)
    (hx : x ∈ (f y.1 y.2).1) : x ∈ ((m >>= f) σ).1 := ⟨y, hy, hx⟩

theorem getObject_mk {σ : State DetExt} {p : ObjRef} {ko : KernelObject} (h : σ.kheap p = some ko) :
    (ko, σ) ∈ ((getObject p : SMonad DetExt KernelObject) σ).1 := by
  unfold getObject NonDet.getsThe readObject
  simp [h, NonDet.assertOpt, NonDet.pure]

theorem setObject_mk {σ : State DetExt} {p : ObjRef} {old ko' : KernelObject} (h : σ.kheap p = some old) (ha : aType old = aType ko') :
    ((), updHeap σ p ko') ∈ ((setObject p ko' : SMonad DetExt Unit) σ).1 := by
  unfold setObject
  exact bind_ex (old, σ) (getObject_mk h) (bind_ex ((), σ) ⟨ha, rfl⟩ (bind_ex (σ, σ) rfl rfl))

theorem setCap_tcb_mk {σ : State DetExt} {p : ObjRef} {t : Tcb} (h : σ.kheap p = some (.tcb t)) (c : Cap) {i : Nat} (hi : i < 3) :
    ((), updHeap σ p (.tcb (tcbSetField t c i))) ∈ ((setCap c (p, tcbCnodeIndex i) : SMonad DetExt Unit) σ).1 := by
  unfold setCap
  refine bind_ex (.tcb t, σ) (getObject_mk h) ?_
  dsimp only
  have hne : ∀ a b : Nat, a < 6 → b < 6 → a ≠ b → ¬ tcbCnodeIndex a = tcbCnodeIndex b :=
    fun a b ha hb h e => h ((tcbIdx_eq_iff ha hb).mp e)
  interval_cases i
  · rw [if_pos rfl]
    refine bind_ex (KernelObject.tcb (tcbSetField t c 0), σ) rfl ?_
    exact setObject_mk h rfl
  · rw [if_neg (hne 1 0 (by decide) (by decide) (by decide)), if_pos rfl]
    refine bind_ex (KernelObject.tcb (tcbSetField t c 1), σ) rfl ?_
    exact setObject_mk h rfl
  · rw [if_neg (hne 2 0 (by decide) (by decide) (by decide)), if_neg (hne 2 1 (by decide) (by decide) (by decide)), if_pos rfl]
    refine bind_ex (KernelObject.tcb (tcbSetField t c 2), σ) rfl ?_
    exact setObject_mk h rfl

theorem getCap_tcb_mk {σ : State DetExt} {p : ObjRef} {t : Tcb} (h : σ.kheap p = some (.tcb t)) {i : Nat} (hi : i < 6) :
    (tcbField t i, σ) ∈ ((getCap (p, tcbCnodeIndex i) : SMonad DetExt Cap) σ).1 := by
  unfold getCap
  refine bind_ex (.tcb t, σ) (getObject_mk h) ?_
  dsimp only
  refine bind_ex (tcbCnodeMap t, σ) rfl ?_
  simp [tcbCnodeMap_field t hi, NonDet.assertOpt, NonDet.pure]

theorem doExtendedOp_mk {σ : State DetExt} {eop : NonDet DetState Unit} {es : State DetExt} (h : ((), es) ∈ (eop σ).1) :
    ((), { σ with exst := es.exst }) ∈ ((doExtendedOp eop : SMonad DetExt Unit) σ).1 := by
  unfold doExtendedOp
  refine bind_ex (σ, σ) rfl (bind_ex (((), es), σ) ⟨?_, rfl⟩ rfl)
  simpa only [NonDet.mkEf, StateExt.wrapExtOp] using h

theorem updateCdtList_mk {σ : State DetExt} (f : CdtList → CdtList) :
    ((), cdtListUpdate (fun _ => f (cdtList σ)) σ) ∈ ((updateCdtList f : NonDet DetState Unit) σ).1 := by
  unfold updateCdtList setCdtList
  exact bind_ex (cdtList σ, σ) rfl (bind_ex (σ, σ) rfl rfl)

theorem bind_ex' {S α β : Type} {m : NonDet S α} {f : α → NonDet S β} {σ : S} (y : α × S) (hy : y ∈ (m σ).1)
    (hx : ∃ x, x ∈ (f y.1 y.2).1) : ∃ x, x ∈ ((m >>= f) σ).1 :=
  let ⟨x, h⟩ := hx; ⟨x, ⟨y, hy, h⟩⟩

theorem setCdt_mk {σ : State DetExt} (t : Cdt) : ((), { σ with cdt := t }) ∈ ((setCdt t : SMonad DetExt Unit) σ).1 := by
  unfold setCdt
  exact bind_ex (σ, σ) rfl rfl

theorem setOriginal_mk {σ : State DetExt} (slot : CslotPtr) (v : Bool) :
    ((), { σ with isOriginalCap := Function.update σ.isOriginalCap slot v }) ∈ ((setOriginal slot v : SMonad DetExt Unit) σ).1 := by
  unfold setOriginal
  exact bind_ex (σ.isOriginalCap, σ) rfl rfl

theorem updateCdt_mk {σ : State DetExt} (f : Cdt → Cdt) : ((), { σ with cdt := f σ.cdt }) ∈ ((updateCdt f : SMonad DetExt Unit) σ).1 := by
  unfold updateCdt
  exact bind_ex (σ.cdt, σ) rfl (setCdt_mk _)

theorem ex_unit {S : Type} {m : NonDet S Unit} {σ : S} (h : ∃ x, x ∈ (m σ).1) : ∃ es, ((), es) ∈ (m σ).1 :=
  let ⟨⟨_, es⟩, h⟩ := h; ⟨es, h⟩

theorem capMoveExt_ex (σ : State DetExt) (src dest : CslotPtr) (srcP destP : Option CslotPtr) :
    ∃ es : State DetExt, ((), es) ∈ ((capMoveExt src dest srcP destP : NonDet DetState Unit) σ).1 := by
  unfold capMoveExt
  apply ex_unit
  refine bind_ex' _ (updateCdtList_mk _) ?_
  by_cases e : src = dest
  · rw [if_pos e]; exact ⟨_, rfl⟩
  · rw [if_neg e]
    exact bind_ex' _ (updateCdtList_mk _) ⟨_, updateCdtList_mk _⟩

theorem capInsertExt_ex (σ : State DetExt) (sp : Bool) (src dest : CslotPtr) (srcP destP : Option CslotPtr) :
    ∃ es : State DetExt, ((), es) ∈ ((capInsertExt sp src dest srcP destP : NonDet DetState Unit) σ).1 := by
  unfold capInsertExt
  apply ex_unit
  exact bind_ex' _ (updateCdtList_mk _) ⟨_, updateCdtList_mk _⟩

theorem capSwapExt_ex (σ : State DetExt) (s1 s2 : CslotPtr) (op1 op2 : Option CslotPtr) :
    ∃ es : State DetExt, ((), es) ∈ ((capSwapExt s1 s2 op1 op2 : NonDet DetState Unit) σ).1 := by
  unfold capSwapExt
  apply ex_unit
  exact bind_ex' _ (updateCdtList_mk _) ⟨_, updateCdtList_mk _⟩

theorem updHeap_self (σ : State DetExt) (p : ObjRef) (ko : KernelObject) : (updHeap σ p ko).kheap p = some ko := by unfold updHeap; exact Function.update_self ..

/-- `capMove` between two of the first three slots of a TCB has a run. -/
theorem capMove_ex {σ : State DetExt} {p : ObjRef} {t : Tcb} (h : σ.kheap p = some (.tcb t)) (nc : Cap) {i j : Nat} (hi : i < 3) (hj : j < 3) :
    ∃ x, x ∈ ((capMove nc (p, tcbCnodeIndex i) (p, tcbCnodeIndex j) : SMonad DetExt Unit) σ).1 := by
  unfold capMove
  refine bind_ex' _ (setCap_tcb_mk h nc hj) ?_
  refine bind_ex' _ (setCap_tcb_mk (updHeap_self σ p _) .nullCap hi) ?_
  refine bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ (setCdt_mk _) ?_)))))
  refine bind_ex' _ (doExtendedOp_mk (capMoveExt_ex _ _ _ _ _).choose_spec) ?_
  exact bind_ex' _ rfl (bind_ex' _ (setOriginal_mk _ _) ⟨_, setOriginal_mk _ _⟩)

/-- `capSwap` between two of the first three slots of a TCB has a run. -/
theorem capSwap_ex {σ : State DetExt} {p : ObjRef} {t : Tcb} (h : σ.kheap p = some (.tcb t)) (c1 c2 : Cap) {i j : Nat} (hi : i < 3) (hj : j < 3) :
    ∃ x, x ∈ ((capSwap c1 (p, tcbCnodeIndex i) c2 (p, tcbCnodeIndex j) : SMonad DetExt Unit) σ).1 := by
  unfold capSwap
  refine bind_ex' _ (setCap_tcb_mk h c2 hi) ?_
  refine bind_ex' _ (setCap_tcb_mk (updHeap_self σ p _) c1 hj) ?_
  refine bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ (setCdt_mk _) ?_))))
  refine bind_ex' _ (doExtendedOp_mk (capSwapExt_ex _ _ _ _ _).choose_spec) ?_
  exact bind_ex' _ rfl (bind_ex' _ (setOriginal_mk _ _) ⟨_, setOriginal_mk _ _⟩)

/-- `capInsert` from slot `i` (holding a non-untyped cap) into the null slot `j` of a TCB has a run. -/
theorem capInsert_ex {σ : State DetExt} {p : ObjRef} {t : Tcb} (h : σ.kheap p = some (.tcb t)) (nc : Cap) {i j : Nat} (hi : i < 3) (hj : j < 3)
    (hn : tcbField t j = .nullCap) (hU : ¬ isUntypedCap (tcbField t i)) :
    ∃ x, x ∈ ((capInsert nc (p, tcbCnodeIndex i) (p, tcbCnodeIndex j) : SMonad DetExt Unit) σ).1 := by
  unfold capInsert
  refine bind_ex' _ (getCap_tcb_mk h (by omega : i < 6)) (bind_ex' _ rfl (bind_ex' _ (getCap_tcb_mk h (by omega : j < 6)) ?_))
  refine bind_ex' _ (⟨by simpa using hn, rfl⟩ : (((), σ) : Unit × State DetExt) ∈ (NonDet.assert (tcbField t j = .nullCap) σ).1) ?_
  have hu : ((), σ) ∈ ((setUntypedCapAsFull (tcbField t i) nc (p, tcbCnodeIndex i) : SMonad DetExt Unit) σ).1 := by
    unfold setUntypedCapAsFull
    rw [if_neg (fun hh => hU hh.1)]
    exact rfl
  refine bind_ex' _ hu ?_
  refine bind_ex' _ (setCap_tcb_mk h nc hj) ?_
  refine bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ (updateCdt_mk _) ?_))))
  refine bind_ex' _ (doExtendedOp_mk (capInsertExt_ex _ _ _ _ _ _).choose_spec) ?_
  exact ⟨_, setOriginal_mk _ _⟩

end

end Fl4Proofs.P4
