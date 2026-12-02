/-
P3 (DESIGN.md §9), kernel entry (KENTRY-PLAN sch12 (3)): **the inactive-line
case of the preemption path closed by a platform fact** (`IrqPlatI` [P]).

* `IrqPlatI` [P]: `IrqPlat` and `act`: at a `JAt` state, the line the platform
  reports pending (the spec's `getActiveIRQ` outcome) is not `IRQInactive` in
  the spec. Stated at `JAt` states only (an unrestricted `∀ σ` form would be
  unsatisfiable: a spec state with every line inactive). l4v
  `valid_irq_masks` (an inactive line is masked; seL4 masks a line when it
  is cleared: `invoke_irq_handler`'s `ClearIRQHandler`, `set_irq_state
  IRQInactive` with `maskInterrupt`) with the platform never raising a masked
  line (`getActiveIRQ`'s `irq_masks` filter; `IrqPlat.take` already gives
  `irqMasks i = false` for the reported line).
* `JAtZ.handleIrqJI`: `JAtZ.handleIrqJJ` (XTopJointIrqZR) with the post
  `inactive line ∨ JAt after` (the spec's `handleInterrupt` fails only on an
  inactive line there).
* `JHole.afterInvJZI`, `afterInv_of_mcsI`: the covered preemption paths end in
  `PPQJI` (`JAt` after the path, NO spec failure); `PPQCI := PPQJI ∨ (RestE ∧
  PPQ)`; `hPre_ofZECI`, `dispatch_invokeJEPZECI`.

(mmuAD gen 42b71) `JAtZ.handleIrqJIN` is XTopJointIrqZR's `JAtZB.handleIrqJBT` corollary (`JAtN.toJAt`), statement
unchanged (the ~180-line copy removed).
-/
import Fl4Proofs.P3.XTopJointIrqZR
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64}

variable (arI) in
/-- **[P] The platform's pending line is not inactive at a `JAt` state**
(module docstring; l4v `valid_irq_masks` with the platform raising no masked
line). -/
structure IrqPlatI (AR : A → Fl4Spec.Cr3 → Prop) : Prop where
  base : IrqPlat arI AR
  act : ∀ (s : S) (a : A) (σ : Fl4Spec.State Unit), JAt (L := L) arI AR s a σ →
    arI.take_pending_irq a ⦃ r => ∀ irq ms,
      Fl4Spec.doMachineOp (Z := Unit) (Fl4Spec.getActiveIRQ true) σ = ({(irq, { σ with machineState := ms })}, False) →
      ∀ i, irq = some i → σ.interruptStates i ≠ .irqInactive ⦄

/-- **`JAtZ.handleIrqJJ` with the inactive-line case named**: the spec fails
only on an inactive line, so the post is `JAt` after or that line inactive. -/
theorem JAtZ.handleIrqJIN (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hIP : IrqPlat arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) [VxE Z]
    (hN : NativeScope σ)
    (w : U64) (i : Fl4Spec.Irq) (hwi : w.val = i.toNat) (h126 : w.val ≠ 126) (h127 : w.val ≠ 127) :
    interrupt.handle_interrupt st arI s a w ⦃ r =>
      σ.interruptStates i = .irqInactive ∨
        ∃ z ∈ (Fl4Spec.handleInterrupt (Z := Unit) i σ).1, JAt (L := L) arI AR r.1 r.2 z.2 ⦄ :=
  WP.spec_mono (J.toB.handleIrqJBT hARI hAT hmb hN w i hwi h126 h127 fun a1 c h => hIP.ackAR a1 w c h)
    fun _ h => h.imp And.left fun ⟨z, hz, hN'⟩ => ⟨z, hz, hN'.toJAt J⟩

variable (arI) in
/-- What the covered preemption path ends in under `IrqPlatI`: `JAt` after an
outcome of `preemption_path` (no spec failure). -/
def PPQJI (AR : A → Fl4Spec.Cr3 → Prop) (σ1 : Fl4Spec.State Unit) (r : S × A) : Prop :=
  ∃ z ∈ (Fl4Spec.preemptionPath (Z := Unit) σ1).1, JAt (L := L) arI AR r.1 r.2 z.2

theorem PPQJI.toJ {σ1 : Fl4Spec.State Unit} {r : S × A} (h : PPQJI (L := L) arI AR σ1 r) :
    PPQJ (L := L) arI AR σ1 r := Or.inr h

set_option maxHeartbeats 16000000 in
/-- **`afterInv_of_mcsI` with `NativeScope` at the state after the MCS part**
(g3e): `hmcs` gives it beside `JAt` (as g3b's `afterInv_of_mcsIMN`), so no
∀-form `NativeScope` premise; the handler is `JAtZ.handleIrqJIN`. -/
theorem afterInv_of_mcsIN {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (hmcs : syscall.mcs_preemption_point st arI s a ⦃ r => ∃ σ',
      (∀ y, y ∈ (Fl4Spec.maybeHandleInterrupt (Z := Unit) true σ').1 → y ∈ (Fl4Spec.preemptionPath (Z := Unit) σ).1) ∧
      ((Fl4Spec.maybeHandleInterrupt (Z := Unit) true σ').2 → (Fl4Spec.preemptionPath (Z := Unit) σ).2) ∧
      JAt (L := L) arI AR r.1 r.2 σ' ∧ NativeScope σ' ⦄)
    (hIP : IrqPlatI (L := L) arI AR) (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hmbA : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (e : error.Exc) :
    syscall.after_invocation st arI s a (.Err e) ⦃ r => r.1 = false ∧ PPQJI (L := L) arI AR σ (r.2.1, r.2.2) ⦄ := by
  unfold syscall.after_invocation
  refine WP.spec_bind hmcs ?_
  rintro ⟨s1, a1⟩ ⟨σ', hm, hmf, ⟨Z', H', Cs', Ac', Lst', D', J', _⟩, hN'⟩
  have hAR1 : AR a1 σ'.archState.x64CurrentCr3 := J'.xtop.fin.1.1.2.2.2.2.2.2
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (hIP.base.take a1 σ') (hIP.base.takeAR a1 _ hAR1))
    (hIP.base.noIpi a1)) (hIP.act s1 a1 σ' ⟨Z', H', Cs', Ac', Lst', D', J', inferInstance⟩)) ?_
  rintro ⟨w, a2⟩ ⟨⟨⟨⟨irq, ms, hIq, hnone, hsome, hum⟩, hAR2⟩, h126, h127⟩, hact⟩
  obtain ⟨Lst2, J2⟩ := J'.msArJ ms a2 hum (fun _ => hAR2)
  unfold syscall.check_interrupt
  by_cases hw : w = syscall.NO_IRQ
  · have hirq : irq = none := hnone.1 hw
    subst hirq
    have e : (w != syscall.NO_IRQ) = false := by simp [hw]
    show (do
      let (s2, a3) ← (if (w != syscall.NO_IRQ) = true then interrupt.handle_interrupt st arI s1 a2 w else ok (s1, a2))
      ok (false, s2, a3)) ⦃ _ ⦄
    rw [e]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    refine (WP.spec_ok _).2 ⟨rfl, ⟨((), { σ' with machineState := ms }),
      hm _ (mem_maybeHandle_none hIq), ⟨Z', H', Cs', Ac', Lst2, D', J2, inferInstance⟩⟩⟩
  · obtain ⟨i, rfl⟩ : ∃ i, irq = some i := by
      cases irq with
      | none => exact absurd (hnone.2 rfl) hw
      | some i => exact ⟨i, rfl⟩
    obtain ⟨hwi, hmask⟩ := hsome i rfl
    have e : (w != syscall.NO_IRQ) = true := by simpa using hw
    show (do
      let (s2, a3) ← (if (w != syscall.NO_IRQ) = true then interrupt.handle_interrupt st arI s1 a2 w else ok (s1, a2))
      ok (false, s2, a3)) ⦃ _ ⦄
    rw [e]
    simp only [↓reduceIte]
    refine WP.spec_bind (J2.handleIrqJIN hARI hAT hIP.base hmbA (fun p x h => hN' p x h) w i hwi h126 h127) ?_
    rintro ⟨s2, a3⟩ (hf | ⟨z, hz, hJ⟩)
    · exact absurd hf (hact _ ms hIq i rfl)
    · exact (WP.spec_ok _).2 ⟨rfl, ⟨z, hm _ (mem_maybeHandle_some hIq hz), hJ⟩⟩

variable (arI) in
/-- `PPQC` with `PPQJI` for `PPQJ`. -/
def PPQCI (AR : A → Fl4Spec.Cr3 → Prop) (σ1 : Fl4Spec.State Unit) (r : S × A) : Prop :=
  PPQJI (L := L) arI AR σ1 r ∨ (RestE σ1 ∧ PPQ (L := L) arI AR σ1 r)

theorem PPQCI.toC {σ1 : Fl4Spec.State Unit} {r : S × A} (h : PPQCI (L := L) arI AR σ1 r) :
    PPQC (L := L) arI AR σ1 r :=
  h.imp PPQJI.toJ id

end

end

end Fl4Proofs.P3
