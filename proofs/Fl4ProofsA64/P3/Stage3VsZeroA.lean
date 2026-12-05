/-
P3 (AArch64, merge line, D8 step 5 (ii), Architect option X): the two generic facts the **mapped unmap arms** need.

* **The commute**: a `set_cap` taken after a VSpace step (the VSpace-first order of `perform_pg_inv_unmap` /
  `perform_pt_inv_unmap`) is a VSpace step after the same `set_cap` taken first (`VsSpecA.setCapCommA`); `set_cap`
  reads only the CNode or TCB object at its slot, which a VSpace step keeps.
* **A VSpace step that only zeroes** (`VsZ`) keeps the record's P1 VSpace typing at the same ghosts
  (`VsTyR.zeroStepA`) and `UtVsOkA` (`UtVsOkA.zeroStepA`): the reachable tables only shrink.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CapVsFrameA
import Fl4ProofsA64.P3.Stage3D1bA
import Fl4ProofsA64.P1.QueueUnmR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The commute -/

/-- The object `set_cap cap` writes for a slot index `cref` of the object read (`none`: `set_cap` fails). -/
def setCapObjA (cap : Cap) (cref : CnodeIndex) : KernelObject → Option KernelObject
  | .cnode sz cn =>
    if cref ∈ dom cn ∧ wellFormedCnodeN sz cn then some (.cnode sz (Function.update cn cref (some cap))) else none
  | .tcb tcb =>
    if cref = tcbCnodeIndex 0 then some (.tcb { tcb with tcbCtable := cap })
    else if cref = tcbCnodeIndex 1 then some (.tcb { tcb with tcbVtable := cap })
    else if cref = tcbCnodeIndex 2 then some (.tcb { tcb with tcbIpcframe := cap })
    else if cref = tcbCnodeIndex 3 then some (.tcb { tcb with tcbFaultHandler := cap })
    else if cref = tcbCnodeIndex 4 then some (.tcb { tcb with tcbTimeoutHandler := cap })
    else if cref = tcbCnodeIndex tcbStage2Slot then
      some (.tcb { tcb with tcbExt := { tcb.tcbExt with tcbStage2 := cap } })
    else if cref = tcbCnodeIndex tcbHighVSpaceSlot then
      some (.tcb { tcb with tcbExt := { tcb.tcbExt with tcbHighVSpace := cap } })
    else none
  | _ => none

/-- **`set_cap`'s outcome as a function of the object read.** -/
theorem setCap_objA {cap : Cap} {p : ObjRef} {cref : CnodeIndex} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (Fl4SpecA64.setCap (Z := Unit) cap (p, cref) σ).1) :
    ∃ o o', σ.kheap p = some o ∧ setCapObjA cap cref o = some o' ∧
      r.2 = { σ with kheap := Function.update σ.kheap p (some o') } := by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 e2 hr
  subst e1
  have key : ∀ o, setCapObjA cap cref obj = some o →
      r ∈ ((Pure.pure o >>= fun o' => setObject (Z := Unit) p o') σ1).1 →
      ∃ o o', σ1.kheap p = some o ∧ setCapObjA cap cref o = some o' ∧
        r.2 = { σ1 with kheap := Function.update σ1.kheap p (some o') } := by
    intro o ho h
    obtain ⟨y, hy, h⟩ := mem_bindA.1 h
    obtain rfl : y = (o, σ1) := hy
    obtain ⟨o0, -, hr2⟩ := setObject_mem h
    exact ⟨obj, o, e2, ho, hr2⟩
  have kfail : ∀ f : KernelObject → NonDet (State Unit) Unit, r ∈ ((NonDet.fail >>= f) σ1).1 → False := by
    intro f h
    obtain ⟨y, hy, -⟩ := mem_bindA.1 h
    exact absurd hy (Set.notMem_empty _)
  cases obj with
  | cnode sz cn =>
    simp only at hr
    split_ifs at hr with hd
    · exact key _ (by simp only [setCapObjA, if_pos hd]) hr
    · exact (kfail _ hr).elim
  | tcb t =>
    simp only at hr
    split_ifs at hr <;>
      first
      | exact (kfail _ hr).elim
      | exact key _ (by unfold setCapObjA; simp only; (repeat' split) <;> first | rfl | contradiction) hr
  | _ =>
    try simp only at hr
    exact (kfail _ hr).elim

/-- `set_cap` has an object to write only at a CNode or a TCB. -/
theorem setCapObjA_not_arch {cap : Cap} {cref : CnodeIndex} {o o' : KernelObject}
    (h : setCapObjA cap cref o = some o') : ∀ a, o ≠ .archObj a := by
  intro a e
  subst e
  cases h

/-- **The commute**: `σ → σu` a VSpace step, `set_cap` taken from `σ` (`σc`) and from `σu` (`σ'`): `σc → σ'` is the
VSpace step. -/
theorem VsSpecA.setCapCommA {σ σu σc σ' : State Unit} (HS : VsSpecA σ σu) {cap : Cap} {sl : CslotPtr}
    (hc : ((), σc) ∈ (Fl4SpecA64.setCap (Z := Unit) cap sl σ).1)
    (hu : ((), σ') ∈ (Fl4SpecA64.setCap (Z := Unit) cap sl σu).1) : VsSpecA σc σ' := by
  obtain ⟨p, cref⟩ := sl
  obtain ⟨o, o', h1, h2, e⟩ := setCap_objA hc
  obtain ⟨q, q', g1, g2, f⟩ := setCap_objA hu
  simp only at e f
  have eq : σu.kheap p = σ.kheap p := by
    rcases HS.kh p with h | ⟨a, a', k1, -⟩
    · exact h
    · exact absurd (Option.some.inj (h1.symm.trans k1)) (setCapObjA_not_arch h2 a)
  have eo : q = o := Option.some.inj (g1.symm.trans (eq.trans h1))
  rw [eo] at g2
  have eo' : q' = o' := Option.some.inj (g2.symm.trans h2)
  rw [eo'] at f
  have eu := HS.eq
  refine ⟨?_, fun r => ?_, fun i x hx => ?_⟩
  · rw [f, e]
    conv_lhs => rw [eu]
  · rw [f, e]
    show Function.update σu.kheap p (some o') r = Function.update σ.kheap p (some o') r ∨ _
    by_cases er : r = p
    · subst er
      exact Or.inl (by rw [Function.update_self, Function.update_self])
    · simp only [Function.update_of_ne er]
      exact HS.kh r
  · rw [f] at hx
    rw [e]
    exact HS.asid i x hx

/-! ## A VSpace step that only zeroes -/

section zero
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {OS V Pp Tb : Set U64} {Lv : U64 → Nat} {s s' : S}

/-- `VrOK` over fewer page-table pages. -/
theorem VrOK.monoPtA {Ω Sg Scs Vc Ub P Q : Set U64} {Z : U64 → Nat} {kb : U64}
    (h : VrOK Ω Sg Scs Z OS Vc Ub kb Q) (sub : P ⊆ Q) : VrOK Ω Sg Scs Z OS Vc Ub kb P := by
  have m : ∀ b, VsR kb P b → VsR kb Q b := fun b hb => hb.imp (ptw_mono sub) id
  exact ⟨fun b hb => h.al b (m b hb), fun b hb => h.om b (m b hb), fun b hb => h.sg b (m b hb),
    fun b hb => h.sc b (m b hb), fun b hb => h.os b (m b hb), fun b hb => h.vc b (m b hb),
    fun b hb => h.ub b (m b hb), fun b hb => h.ks b (m b hb)⟩

/-- The installed pools are the same when the ASID-table words are. -/
theorem PoolSet.keepAsA (hk : L.ksb s' = L.ksb s) (hs : ∀ b, AsW (L.ksb s) b → L.mem s' b = L.mem s b) :
    PoolSet st Pp s' = PoolSet st Pp s := by
  have key : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 →
      L.mem s' (wa (L.ksb s') o) = L.mem s (wa (L.ksb s) o) := fun o h1 h2 h3 => by
    rw [hk]; exact hs _ ⟨o, h1, h2, h3, rfl⟩
  ext p
  constructor
  · rintro ⟨hp, o, h1, h2, h3, h4, h5⟩
    exact ⟨hp, o, h1, h2, h3, (key o h1 h2 h3).symm.trans h4, h5⟩
  · rintro ⟨hp, o, h1, h2, h3, h4, h5⟩
    exact ⟨hp, o, h1, h2, h3, (key o h1 h2 h3).trans h4, h5⟩

/-- **The record's Stage-1 typing across a zeroing VSpace step**: the same ghosts, the reachable tables shrink. -/
theorem VsTyR.zeroStepA (hk : L.ksb s' = L.ksb s) (hs : ∀ b, AsW (L.ksb s) b → L.mem s' b = L.mem s b)
    (z : VsZ st (L.ksb s) (utVsPtA st Pp Tb Lv s) s s')
    (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) :
    VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tb Lv s' ∧
      utVsPtA st Pp Tb Lv s' ⊆ utVsPtA st Pp Tb Lv s := by
  have ep : PoolSet st Pp s' = PoolSet st Pp s := PoolSet.keepAsA hk hs
  have p1 : PoolSet st Pp s ⊆ utVsPtA st Pp Tb Lv s := Set.subset_union_left
  have p2 : VsRt st (PoolSet st Pp s) ∅ Tb Lv s ⊆ utVsPtA st Pp Tb Lv s := Set.subset_union_right
  have hR : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ (VsRt st (PoolSet st Pp s) ∅ Tb Lv s) Lv s := h.sub.toR
  have y : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s' :=
    (h.sub.keepZ p1 p2 z).toRsub VsRt_sub (hr_rt (Set.empty_subset _))
  refine ⟨by rw [hk, ep]; exact y, ?_⟩
  unfold utVsPtA
  rw [ep]
  refine Set.union_subset_union_right _ fun p hp => ?_
  exact ⟨hp.1, VsReach.vsz p1 p2 (Set.empty_subset _) hR z hp.2⟩

/-- **`UtVsOkA` across a zeroing VSpace step.** -/
theorem UtVsOkA.zeroStepA (hk : L.ksb s' = L.ksb s)
    (sub : utVsPtA st Pp Tb Lv s' ⊆ utVsPtA st Pp Tb Lv s) (h : UtVsOkA st H OS V Pp Tb Lv s) :
    UtVsOkA st H OS V Pp Tb Lv s' := by
  unfold UtVsOkA at h ⊢
  rw [hk]
  exact VrOK.monoPtA h sub

end zero

end

end Fl4ProofsA64.P3
