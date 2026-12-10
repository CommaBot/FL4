/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, the ASID pool witness** (world: `ConfWitVs2X`).
`xwv_pool_witness`: `asidPool assign` gives ASID `2` to the second, empty PML4 (`getCap`, `setCap`, `storeAsidPoolEntry`): entry and exit
`PasRefined`, runs on both sides, exits related and different. The theorem used is `asidPool_rr` (not the dispatcher). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitVs2X

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-! ### ASID pool assign -/

def xwv_pm (a : Option Asid) : Cap := .archObjectCap (.pml4Cap xwv_R2 a)
def xwv_g2 : AsidLowIndex → Option ObjRef := Function.update xwv_g0 (asidLowBitsOf 2) (some xwv_R2)

theorem xwv_poolOk {a : Option Asid} {g : AsidLowIndex → Option ObjRef}
    (hg : ∀ i r, nativeAsidRoot (g i) = some r → wAagSX.objAbs r = ExL.lo) : XwvOk (xwv_pm a) xwv_f1 g := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwv_lo (by decide)
  have a2 : wAagSX.objAbs xwv_R2 = ExL.lo := xwv_lo (by decide)
  have al : ∀ x, wAagSX.asidAbs x = ExL.lo := fun _ => rfl
  refine ⟨?_, fun _ _ _ _ h => (by cases h), hg⟩
  constructor <;> simp [xwv_pm, objRefsAc, archObjRefsAc, aobjRef, untypedRange, capIrqsControlled, acapAsid, a1, a2, al]

theorem xwv_g2Lo : ∀ i r, nativeAsidRoot (xwv_g2 i) = some r → wAagSX.objAbs r = ExL.lo := fun i r h => by
  unfold xwv_g2 at h
  rw [Function.update_apply] at h
  split_ifs at h
  · have hr : nativeAsidRoot (some xwv_R2) = some xwv_R2 := if_pos (by decide)
    obtain rfl := Option.some.inj (hr.symm.trans h)
    exact xwv_lo (by decide)
  · exact xwv_mapOk0.pool i r h

theorem xwv_poolRun (q : Priority) : ((), xwv_st2 q (xwv_pm (some 2)) xwv_f1 xwv_g2 xwv_m0) ∈
    ((performAsidPoolInvocation (.assign 2 xwv_P xwv_slot) : SMonad DetExt Unit) (xwv_st2 q (xwv_pm none) xwv_f1 xwv_g0 xwv_m0)).1 := by
  have get := getCap_tcb_mk (xwv_t1_2 q (xwv_pm none) xwv_f1 xwv_g0 xwv_m0) (by decide : 0 < 6)
  have set := setCap_tcb_mk (xwv_t1_2 q (xwv_pm none) xwv_f1 xwv_g0 xwv_m0) (xwv_pm (some 2)) (by decide : 0 < 3)
  have e1 : updHeap (xwv_st2 q (xwv_pm none) xwv_f1 xwv_g0 xwv_m0) xwp_t1
      (.tcb (tcbSetField (xwv_tcb (xwv_pm none)) (xwv_pm (some 2)) 0)) = xwv_st2 q (xwv_pm (some 2)) xwv_f1 xwv_g0 xwv_m0 := by
    unfold xwv_st2 updHeap
    simp only [Function.update_idem]
    rfl
  rw [e1] at set
  have hP : (xwv_st2 q (xwv_pm (some 2)) xwv_f1 xwv_g0 xwv_m0).kheap xwv_P = some (.archObj (.asidPool xwv_g0)) := by
    unfold xwv_st2 updHeap
    dsimp only
    rw [Function.update_of_ne (show xwv_P ≠ xwp_t1 by decide), Function.update_of_ne (show xwv_P ≠ xwv_R2 by decide),
      Function.update_self]
  have e2 : updHeap (xwv_st2 q (xwv_pm (some 2)) xwv_f1 xwv_g0 xwv_m0) xwv_P (.archObj (.asidPool xwv_g2)) =
      xwv_st2 q (xwv_pm (some 2)) xwv_f1 xwv_g2 xwv_m0 := by
    unfold xwv_st2 updHeap
    dsimp only
    rw [Function.update_comm (show xwp_t1 ≠ xwv_P by decide), Function.update_comm (show xwv_R2 ≠ xwv_P by decide),
      Function.update_idem]
  unfold performAsidPoolInvocation
  refine bind_ex (_, _) get ?_
  refine bind_ex (_, _) set ?_
  unfold storeAsidPoolEntry
  refine bind_ex (xwv_g0, _) (bind_ex (_, _) (getObject_mk hP) rfl) (bind_ex (_, _) rfl ?_)
  have s := setObject_mk (ko' := .archObj (.asidPool xwv_g2)) hP rfl
  rw [e2] at s
  exact s

/-- **The ASID pool witness.** -/
theorem xwv_pool_witness : PolicyWfNI wAagSX ∧
    PasRefined wAagSX (xwv_st2 0 (xwv_pm none) xwv_f1 xwv_g0 xwv_m0) ∧
    PasRefined wAagSX (xwv_st2 1 (xwv_pm none) xwv_f1 xwv_g0 xwv_m0) ∧
    xwv_st2 0 (xwv_pm none) xwv_f1 xwv_g0 xwv_m0 ≠ xwv_st2 1 (xwv_pm none) xwv_f1 xwv_g0 xwv_m0 ∧
    ∃ x y, x ∈ ((performAsidPoolInvocation (.assign 2 xwv_P xwv_slot) : SMonad DetExt Unit)
        (xwv_st2 0 (xwv_pm none) xwv_f1 xwv_g0 xwv_m0)).1 ∧
      y ∈ ((performAsidPoolInvocation (.assign 2 xwv_P xwv_slot) : SMonad DetExt Unit)
        (xwv_st2 1 (xwv_pm none) xwv_f1 xwv_g0 xwv_m0)).1 ∧
      x.1 = y.1 ∧ ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧
      PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 := by
  have eq := xwv_equiv2 (xwv_pm none) xwv_f1 xwv_g0
  have r := asidPool_rr eq.1 eq.2 2 xwv_P (ct := xwv_slot) (xwp_read (p := xwp_t1) (by decide))
    _ (xwv_poolRun 0) _ (xwv_poolRun 1)
  exact ⟨xwp_wfNI, xwv_refined2 0 (xwv_poolOk xwv_mapOk0.pool) _, xwv_refined2 1 (xwv_poolOk xwv_mapOk0.pool) _, xwv_ne2, _, _,
    xwv_poolRun 0, xwv_poolRun 1, r.1, r.2.1, r.2.2, xwv_refined2 0 (xwv_poolOk xwv_g2Lo) _,
    xwv_refined2 1 (xwv_poolOk xwv_g2Lo) _, xwv_ne2⟩

end

end Fl4Proofs.P4
