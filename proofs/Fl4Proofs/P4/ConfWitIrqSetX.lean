/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the witness for `invokeIrqHandler`: `SetIRQHandler`**, on the world of `ConfWitIrqBaseX`
with the IRQ's slot emptied. `xwdi_setIrq_witness`: the notification cap held by `xwtcb_t3` is inserted into the IRQ's slot; runs on both
sides, exits related, refined and different, with the premises discharged.
Not covered: replacing a handler that is present (the deletion step finds the slot empty here, so `XffPre` is not exercised). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitIrqBaseX
import Fl4Proofs.P4.ConfInvIrqHandlerX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-- The world with the IRQ's slot empty. -/
def xwdi_V (q : Priority) : State DetExt := updHeap (xwdi_W q) xww_irqN (.cnode 0 (xwdi_cs .nullCap))

theorem xwdi_Vok {q : Priority} {p : ObjRef} {ko : KernelObject} (h : (xwdi_V q).kheap p = some ko) : xws_Ok p ko :=
  xwtcb_upd (fun _ _ h => xwdi_ok h) (xwdi_nodeOk (xws_null _)) p ko h

theorem xwdi_Vrefined (q : Priority) : PasRefined wAagSX (xwdi_V q) := xws_refined (fun _ _ h => xwdi_Vok h) rfl rfl rfl

theorem xwdi_Vk (q : Priority) {p : ObjRef} (h : p ≠ xww_irqN) : (xwdi_V q).kheap p = (xwdi_W q).kheap p :=
  Function.update_of_ne h _ _

theorem xwdi_Vrel : ReadsEquivX wAagSX (xwdi_V 0) (xwdi_V 1) ∧ AffectsEquivX wAagSX ExL.lo (xwdi_V 0) (xwdi_V 1) := by
  have j := xwdi_joint
  exact xbl_write2 j.2.2.1 j.2.2.2.1 xww_irqN (a := .cnode 0 (xwdi_cs .nullCap)) (b := .cnode 0 (xwdi_cs .nullCap))
    trivial trivial (fun _ => rfl)

theorem xwdi_Vfinal : FinalAgree wAagSX (xwdi_V 0) (xwdi_V 1) := by
  have t2 : ∀ q, (xwdi_V q).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := fun q => by
    rw [xwdi_Vk q (show xwp_t2 ≠ xww_irqN by decide)]; rfl
  refine xwdi_finalOf (fun p h => ?_) (t2 0) (t2 1)
  by_cases n : p = xww_irqN
  · rw [n]; simp [xwdi_V, updHeap]
  · rw [xwdi_Vk 0 n, xwdi_Vk 1 n]; exact xwdi_look p h

/-- `xws_refined` for a state whose CDT edges stay inside labels. -/
theorem xwdi_refinedCdt {σ : State DetExt} (k : ∀ p ko, σ.kheap p = some ko → xws_Ok p ko)
    (h1 : σ.interruptIrqNode = fun _ => xww_irqN) (h2 : ∀ s s', σ.cdt s' = some s → wAagSX.objAbs s'.1 = wAagSX.objAbs s.1)
    (h3 : σ.archState = initArchState) : PasRefined wAagSX σ := by
  have vr : ∀ q, ¬ VsReach σ q := fun q r => by
    induction r with
    | pool _ _ _ h _ => rw [h3] at h; cases h
    | root _ _ _ _ _ _ ih => exact ih
    | child _ _ _ _ _ _ ih => exact ih
  refine xww_pasRefined
    { wf := xwp_wf, refl := fun _ _ => rfl, irqN := fun i => (by rw [h1]; exact show wAagSX.objAbs xww_irqN = ExL.lo from xwp_lo (by decide)),
      obj := fun p ko h => (k p ko h).1,
      cap := fun sl c h => ?_, cdt := h2, pool := fun _ _ h => (by rw [h3] at h; cases h), vs := fun p x h => ?_ }
  · unfold capsOfState at h
    split at h
    · rename_i ko hk
      exact (k _ _ hk).2 _ _ h
    · cases h
  · obtain ⟨_, r, -, -⟩ := h
    exact absurd r (vr p)

/-- The heap after the insert. -/
def xwdi_I (q : Priority) : ObjRef → Option KernelObject :=
  Function.update (xwdi_V q).kheap xww_irqN (some (.cnode 0 (xwdi_cs xwdi_cap)))

abbrev xwdi_src : CslotPtr := (xwtcb_t3, tcbCnodeIndex 0)

theorem xwdi_insRun (q : Priority) (irq : Irq) : ∃ (y : State DetExt) (b : Bool),
    ((), y) ∈ ((invokeIrqHandler (.setIRQHandler irq xwdi_cap xwdi_src) : SMonad DetExt Unit) (xwdi_V q)).1 ∧
      y.kheap = xwdi_I q ∧ y.cdt = Function.update (fun _ => none) (xww_irqN, []) (if b then some xwdi_src else none) ∧
      y.interruptIrqNode = (fun _ => xww_irqN) ∧ y.archState = initArchState := by
  have kN : (xwdi_V q).kheap xww_irqN = some (.cnode 0 (xwdi_cs .nullCap)) := by simp [xwdi_V, updHeap]
  have kH : (xwdi_V q).kheap xwtcb_t3 = some (.tcb xwdi_h) := by
    rw [xwdi_Vk q (show xwtcb_t3 ≠ xww_irqN by decide)]; rfl
  have gN : (Cap.nullCap, xwdi_V q) ∈ ((getCap (xww_irqN, []) : SMonad DetExt Cap) (xwdi_V q)).1 := by
    unfold getCap
    refine bind_ex (_, _) (getObject_mk kN) ?_
    dsimp only
    exact bind_ex ((), _) ⟨xwdi_wf _, rfl⟩ (bind_ex (xwdi_cs .nullCap, _) rfl rfl)
  have gS : (xwdi_cap, xwdi_V q) ∈ ((getCap xwdi_src : SMonad DetExt Cap) (xwdi_V q)).1 :=
    getCap_tcb_mk kH (by decide : 0 < 6)
  set σ1 : State DetExt := updHeap (xwdi_V q) xww_irqN (.cnode 0 (xwdi_cs xwdi_cap)) with h1
  have setN : ((), σ1) ∈ ((setCap xwdi_cap (xww_irqN, []) : SMonad DetExt Unit) (xwdi_V q)).1 := by
    have u : Function.update (xwdi_cs .nullCap) [] (some xwdi_cap) = xwdi_cs xwdi_cap := by
      funext i
      by_cases c : i = [] <;> simp [xwdi_cs, c]
    unfold setCap
    refine bind_ex (_, _) (getObject_mk kN) ?_
    dsimp only
    rw [if_pos ⟨by simp [dom, xwdi_cs], xwdi_wf _⟩, u]
    exact bind_ex (KernelObject.cnode 0 (xwdi_cs xwdi_cap), _) rfl (setObject_mk kN (by simp [aType, xwdi_wf]))
  set b : Bool := decide (shouldBeParentOf xwdi_cap (σ1.isOriginalCap xwdi_src) xwdi_cap
    (decide (isCapRevocable xwdi_cap xwdi_cap))) with hb
  set σ2 : State DetExt := { σ1 with cdt := Function.update σ1.cdt (xww_irqN, []) (if b then some xwdi_src else σ1.cdt xwdi_src) }
    with h2
  obtain ⟨es, hes⟩ := capInsertExt_ex σ2 b xwdi_src (xww_irqN, []) (σ1.cdt xwdi_src) (σ1.cdt (xww_irqN, []))
  refine ⟨{ σ2 with exst := es.exst,
                    isOriginalCap := Function.update σ2.isOriginalCap (xww_irqN, []) (decide (isCapRevocable xwdi_cap xwdi_cap)) },
    b, ?_, rfl, rfl, rfl, rfl⟩
  unfold invokeIrqHandler getIrqSlot
  refine bind_ex ((xww_irqN, []), xwdi_V q) rfl ?_
  refine bind_ex ((), xwdi_V q) ?_ ?_
  · unfold capDeleteOne
    refine bind_ex (Cap.nullCap, xwdi_V q) gN ?_
    unfold NonDet.unless
    rw [if_pos rfl]
    rfl
  unfold capInsert
  refine bind_ex (xwdi_cap, xwdi_V q) gS (bind_ex (_, xwdi_V q) rfl (bind_ex (Cap.nullCap, xwdi_V q) gN ?_))
  refine bind_ex ((), xwdi_V q) ⟨rfl, rfl⟩ ?_
  refine bind_ex ((), xwdi_V q) (by
    unfold setUntypedCapAsFull
    rw [if_neg (fun h => by simp [xwdi_cap, isUntypedCap] at h)]
    rfl) ?_
  refine bind_ex ((), σ1) setN ?_
  refine bind_ex (_, σ1) rfl (bind_ex (b, σ1) rfl (bind_ex (_, σ1) rfl (bind_ex (_, σ1) rfl ?_)))
  refine bind_ex ((), σ2) (updateCdt_mk _) ?_
  refine bind_ex ((), _) (doExtendedOp_mk hes) ?_
  exact setOriginal_mk _ _

/-- **The set witness.** -/
theorem xwdi_setIrq_witness (irq : Irq) : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwdi_V 0) ∧ PasRefined wAagSX (xwdi_V 1) ∧
    ∃ x y, ((), x) ∈ ((invokeIrqHandler (.setIRQHandler irq xwdi_cap xwdi_src) : SMonad DetExt Unit) (xwdi_V 0)).1 ∧
      ((), y) ∈ ((invokeIrqHandler (.setIRQHandler irq xwdi_cap xwdi_src) : SMonad DetExt Unit) (xwdi_V 1)).1 ∧
      ReadsEquivX wAagSX x y ∧ AffectsEquivX wAagSX ExL.lo x y ∧ PasRefined wAagSX x ∧ PasRefined wAagSX y ∧ x ≠ y := by
  obtain ⟨-, -, -, a4, -⟩ := xwtcb_lo
  have aN : wAagSX.objAbs xww_irqN = ExL.lo := xwp_lo (by decide)
  have del : XihDel wAagSX (xwdi_V 0) (xwdi_V 1) irq :=
    { rd := SubjectReads.lrefl, refined := xwdi_Vrefined 0, labS := fun _ _ h => (by cases h), labT := fun _ _ h => (by cases h),
      final := xwdi_Vfinal, ff := fun c hc _ => by
        have h : capsOfState (xwdi_V 0) (xww_irqN, []) = some Cap.nullCap := by
          simp [capsOfState, xwdi_V, updHeap, capOf, xwdi_cs]
        have e : c = .nullCap := Option.some.inj (hc.symm.trans h)
        subst e
        exact ⟨trivial, trivial⟩ }
  have ok : XihOk wAagSX (xwdi_V 0) (xwdi_V 1) (.setIRQHandler irq xwdi_cap xwdi_src) :=
    ⟨del, xwp_read (p := xwtcb_t3) (by decide), a4⟩
  obtain ⟨x, bx, hx, kx, cx, ix, ax⟩ := xwdi_insRun 0 irq
  obtain ⟨y, by', hy, ky, cy, iy, ay⟩ := xwdi_insRun 1 irq
  have r := invokeIrqHandler_rr (l := ExL.lo) xwdi_Vrel.1 xwdi_Vrel.2 _ ok _ hx _ hy
  have ref : ∀ (q : Priority) (z : State DetExt) (b : Bool), z.kheap = xwdi_I q →
      z.cdt = Function.update (fun _ => none) (xww_irqN, []) (if b then some xwdi_src else none) →
      z.interruptIrqNode = (fun _ => xww_irqN) → z.archState = initArchState → PasRefined wAagSX z := fun q z b k c i a => by
    have lab : ∀ s s', z.cdt s' = some s → wAagSX.objAbs s'.1 = wAagSX.objAbs s.1 := fun s s' h => by
      rw [c] at h
      by_cases e : s' = (xww_irqN, [])
      · rw [e, Function.update_self] at h
        cases b
        · cases h
        · cases h
          rw [e]
          exact aN.trans a4.symm
      · rw [Function.update_of_ne e] at h
        cases h
    refine xwdi_refinedCdt (fun p ko h => ?_) i lab a
    rw [k] at h
    exact xwtcb_upd (fun _ _ h => xwdi_Vok h) (xwdi_nodeOk (xwdi_capL aN)) p ko h
  refine ⟨xwp_wfNI, xwdi_Vrefined 0, xwdi_Vrefined 1, x, y, hx, hy, r.2.1, r.2.2, ref 0 x bx kx cx ix ax, ref 1 y by' ky cy iy ay,
    fun e => ?_⟩
  have h2 : ∀ q, xwdi_I q xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := fun q => by
    unfold xwdi_I
    rw [Function.update_of_ne (show xwp_t2 ≠ xww_irqN by decide), xwdi_Vk q (show xwp_t2 ≠ xww_irqN by decide)]
    rfl
  have h := congrArg (fun s : State DetExt => s.kheap xwp_t2) e
  simp only [kx, ky, h2] at h
  have q : (0 : Priority) ≠ 1 := by decide
  exact q (congrArg Tcb.tcbPriority (KernelObject.tcb.inj (Option.some.inj h)))

end

end Fl4Proofs.P4
