/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the witness for `invokeIrqHandler`: `ACKIrq` and `ClearIRQHandler`** (`ConfWitIrqBaseX`).
Each arm: runs on both sides, exits related, refined and different, with the premises discharged.
`xwdi_ack_witness` unmasks an interrupt (the line was not masked). `xwdi_clear_witness` empties the IRQ's slot, whose cap is not final.
Not covered: the deletion of a final cap (`XffPre` is not exercised); `SetIRQHandler` is in `ConfWitIrqSetX`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitIrqBaseX
import Fl4Proofs.P4.ConfInvIrqHandlerX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-! ### Clear -/

/-- The heap after the IRQ's slot is emptied. -/
def xwdi_K (q : Priority) : ObjRef → Option KernelObject :=
  Function.update (xwdi_W q).kheap xww_irqN (some (.cnode 0 (xwdi_cs .nullCap)))

theorem xwdi_clearRun (q : Priority) (irq : Irq) : ∃ y : State DetExt,
    ((), y) ∈ ((invokeIrqHandler (.clearIRQHandler irq) : SMonad DetExt Unit) (xwdi_W q)).1 ∧ y.kheap = xwdi_K q ∧
      y.cdt = (fun _ => none) ∧ y.interruptIrqNode = (fun _ => xww_irqN) ∧ y.archState = initArchState := by
  have m : ∀ σ : State DetExt, σ.kheap = (xwdi_W q).kheap →
      (xwdi_cap, σ) ∈ ((getCap (xww_irqN, []) : SMonad DetExt Cap) σ).1 := fun σ e => by
    unfold getCap
    refine bind_ex (_, σ) (getObject_mk (by rw [e]; exact xwdi_kN q)) ?_
    dsimp only
    exact bind_ex ((), σ) ⟨xwdi_wf _, rfl⟩ (bind_ex (xwdi_cs xwdi_cap, σ) rfl rfl)
  have slotP : (xwdi_W q).cdt (xww_irqN, []) = none := rfl
  set σ1 : State DetExt := { xwdi_W q with cdt := fun _ => none } with h1
  set σ2 : State DetExt := { σ1 with exst := (cdtListUpdate (fun _ => Function.update (cdtList σ1) (xww_irqN, []) []) σ1).exst }
    with h2
  set σ3 : State DetExt := { σ2 with isOriginalCap := Function.update σ2.isOriginalCap (xww_irqN, []) false } with h3
  have set0 : ((), updHeap σ3 xww_irqN (.cnode 0 (xwdi_cs .nullCap))) ∈
      ((setCap .nullCap (xww_irqN, []) : SMonad DetExt Unit) σ3).1 := by
    have k : σ3.kheap xww_irqN = some (.cnode 0 (xwdi_cs xwdi_cap)) := xwdi_kN q
    have u : Function.update (xwdi_cs xwdi_cap) [] (some .nullCap) = xwdi_cs .nullCap := by
      funext i
      by_cases c : i = [] <;> simp [xwdi_cs, c]
    unfold setCap
    refine bind_ex (_, σ3) (getObject_mk k) ?_
    dsimp only
    rw [if_pos ⟨by simp [dom, xwdi_cs], xwdi_wf _⟩, u]
    exact bind_ex (KernelObject.cnode 0 (xwdi_cs .nullCap), σ3) rfl (setObject_mk k (by simp [aType, xwdi_wf]))
  refine ⟨updHeap σ3 xww_irqN (.cnode 0 (xwdi_cs .nullCap)), ?_, rfl, rfl, rfl, rfl⟩
  unfold invokeIrqHandler getIrqSlot
  refine bind_ex ((xww_irqN, []), xwdi_W q) rfl ?_
  unfold capDeleteOne
  refine bind_ex (xwdi_cap, xwdi_W q) (m _ rfl) ?_
  unfold NonDet.unless
  rw [if_neg (show ¬ xwdi_cap = Cap.nullCap by intro e; cases e)]
  refine bind_ex (false, xwdi_W q) (show (false, xwdi_W q) = (decide (isFinalCap' xwdi_cap (xwdi_W q)), xwdi_W q) by
    rw [decide_eq_false (xwdi_notFinal q)]) ?_
  refine bind_ex ((), xwdi_W q) rfl ?_
  unfold emptySlot
  refine bind_ex (xwdi_cap, xwdi_W q) (m _ rfl) ?_
  rw [if_neg (show ¬ xwdi_cap = Cap.nullCap by intro e; cases e)]
  refine bind_ex (none, xwdi_W q) rfl (bind_ex (_, xwdi_W q) rfl (bind_ex (none, xwdi_W q) rfl ?_))
  have c : Function.update (fun p => if (xwdi_W q).cdt p = some (xww_irqN, []) then none else (xwdi_W q).cdt p) (xww_irqN, []) none =
      (fun _ => none) := by
    funext p
    by_cases e : p = (xww_irqN, [])
    · rw [e, Function.update_self]
    · rw [Function.update_of_ne e]; exact if_neg (fun h => by cases h)
  rw [c]
  refine bind_ex ((), σ1) (setCdt_mk _) ?_
  refine bind_ex ((), σ2) (doExtendedOp_mk (updateCdtList_mk _)) ?_
  refine bind_ex ((), σ3) (setOriginal_mk _ _) ?_
  exact bind_ex ((), _) set0 rfl

/-- **The clear witness.** -/
theorem xwdi_clear_witness (irq : Irq) : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwdi_W 0) ∧ PasRefined wAagSX (xwdi_W 1) ∧
    xwdi_W 0 ≠ xwdi_W 1 ∧
    ∃ x y, ((), x) ∈ ((invokeIrqHandler (.clearIRQHandler irq) : SMonad DetExt Unit) (xwdi_W 0)).1 ∧
      ((), y) ∈ ((invokeIrqHandler (.clearIRQHandler irq) : SMonad DetExt Unit) (xwdi_W 1)).1 ∧
      ReadsEquivX wAagSX x y ∧ AffectsEquivX wAagSX ExL.lo x y ∧ PasRefined wAagSX x ∧ PasRefined wAagSX y ∧ x ≠ y := by
  have j := xwdi_joint
  have del : XihDel wAagSX (xwdi_W 0) (xwdi_W 1) irq :=
    { rd := SubjectReads.lrefl, refined := j.1, labS := fun _ _ h => (by cases h), labT := fun _ _ h => (by cases h),
      final := xwdi_final, ff := fun c hc hf => by
        have e : c = xwdi_cap := by
          have h : capsOfState (xwdi_W 0) (xww_irqN, []) = some xwdi_cap := rfl
          exact Option.some.inj (hc.symm.trans h)
        exact absurd (e ▸ hf) (xwdi_notFinal 0) }
  obtain ⟨x, hx, kx, cx, ix, ax⟩ := xwdi_clearRun 0 irq
  obtain ⟨y, hy, ky, cy, iy, ay⟩ := xwdi_clearRun 1 irq
  have r := invokeIrqHandler_rr (l := ExL.lo) j.2.2.1 j.2.2.2.1 (.clearIRQHandler irq) del _ hx _ hy
  have ref : ∀ (q : Priority) (z : State DetExt), z.kheap = xwdi_K q → z.cdt = (fun _ => none) →
      z.interruptIrqNode = (fun _ => xww_irqN) → z.archState = initArchState → PasRefined wAagSX z := fun q z k c i a => by
    refine xws_refined (fun p ko h => ?_) i c a
    rw [k] at h
    unfold xwdi_K at h
    by_cases e : p = xww_irqN
    · rw [e, Function.update_self] at h
      cases h
      exact e ▸ xwdi_nodeOk (xws_null _)
    · rw [Function.update_of_ne e] at h
      exact xwdi_ok h
  refine ⟨xwp_wfNI, j.1, j.2.1, j.2.2.2.2.2.2, x, y, hx, hy, r.2.1, r.2.2, ref 0 x kx cx ix ax, ref 1 y ky cy iy ay, fun e => ?_⟩
  have h2 : ∀ q, xwdi_K q xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := fun q => by
    unfold xwdi_K
    rw [Function.update_of_ne (show xwp_t2 ≠ xww_irqN by decide)]
    rfl
  have h := congrArg (fun s : State DetExt => s.kheap xwp_t2) e
  simp only [kx, ky, h2] at h
  have q : (0 : Priority) ≠ 1 := by decide
  exact q (congrArg Tcb.tcbPriority (KernelObject.tcb.inj (Option.some.inj h)))

/-! ### Acknowledge -/

/-- **The acknowledge witness.** -/
theorem xwdi_ack_witness (irq : Irq) :
    ∃ x y, ((), x) ∈ ((invokeIrqHandler (.aCKIrq irq) : SMonad DetExt Unit) (xwdi_W 0)).1 ∧
      ((), y) ∈ ((invokeIrqHandler (.aCKIrq irq) : SMonad DetExt Unit) (xwdi_W 1)).1 ∧
      ReadsEquivX wAagSX x y ∧ AffectsEquivX wAagSX ExL.lo x y ∧ PasRefined wAagSX x ∧ PasRefined wAagSX y ∧ x ≠ y := by
  have j := xwdi_joint
  have run : ∀ q, ((), maskU (xwdi_W q) irq false) ∈ ((invokeIrqHandler (.aCKIrq irq) : SMonad DetExt Unit) (xwdi_W q)).1 :=
    fun q => by
      show _ ∈ ((doMachineOp (maskInterrupt false irq) : SMonad DetExt Unit) (xwdi_W q)).1
      unfold doMachineOp
      exact bind_ex ((xwdi_W q).machineState, xwdi_W q) rfl (bind_ex (((), (maskU (xwdi_W q) irq false).machineState), xwdi_W q)
        ⟨rfl, rfl⟩ (bind_ex ((), maskU (xwdi_W q) irq false) rfl rfl))
  have r := invokeIrqHandler_rr (l := ExL.lo) j.2.2.1 j.2.2.2.1 (.aCKIrq irq) trivial _ (run 0) _ (run 1)
  have p : ∀ q, PasRefined wAagSX (maskU (xwdi_W q) irq false) := fun q =>
    PasRefined.of_same (xwdi_refined q) rfl rfl rfl rfl
  refine ⟨_, _, run 0, run 1, r.2.1, r.2.2, p 0, p 1, fun e => ?_⟩
  have q : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  exact q (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e)

end

end Fl4Proofs.P4
