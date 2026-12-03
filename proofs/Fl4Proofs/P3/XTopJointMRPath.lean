/-
P3 (DESIGN.md §9), kernel entry (KENTRY-PLAN mr2): **the preemption path's IRQ
take and handler under `MachPlat`, ending in `PPQJI`** (no `IrqPlat`, no
`IrqPlatI`).

* `modelArch_mrKeep`: the model platform satisfies MachKeep's `MRKeep` [P].
* `ValidIrqMasks σ` [J] (l4v `valid_irq_masks`: an `IRQInactive` line is
  masked in the machine state; seL4 masks a line when it becomes inactive:
  `set_irq_state IRQInactive` with `maskInterrupt`). With `MachPlat.take` (the
  reported line is the spec's `getActiveIRQ` line, which is unmasked) it
  replaces sch12's `IrqPlatI.act` (stated at every `JAt` state, satisfiable
  only by a platform that never raises a line: `irqPlatI_of` derives it from
  `IrqPlat.take`).
* `JAtZ.handleIrqJIA` / `JAtZ.handleIrqJJA` / `jIrqHypJ_ofA`: XTopJointIrqZI's
  `handleIrqJI`, XTopJointIrqZR's `handleIrqJJ` / `jIrqHypJ_of` with
  `IrqPlatA` (they use only `ackAR`). Scripted copies (the statements differ
  only in the platform bundle).
* `afterInv_of_mcsIM`: XTopJointIrqZI's `afterInv_of_mcsI` with `MR r.2
  σ'.ms ∧ ValidIrqMasks σ'` after the MCS preemption point asked in its
  hypothesis, `MachPlat.takeAt` for `IrqPlat.take`, `IrqPlatA` for the rest.

(mmuAD gen 42b71, ruling (c2) items 1 and 4) `JAtZ.handleIrqJIAN` is XTopJointIrqZR's `JAtZB.handleIrqJBT` corollary
(statement unchanged, copy removed). **`JAtZB.irqTailB`**: the IRQ take and handler from `JAtN` at a `JAtZB` base;
**`afterInv_of_mcsIMNB`**: `afterInv_of_mcsIMN` from such a base, posts `JAtN` (no `JExt`); `afterInv_of_mcsIMN` now
runs `irqTailB` from the state after the MCS part (statement unchanged).
-/
import Fl4Proofs.P3.MachKeep
import Fl4Proofs.P3.XTopJointMRMcs
import Fl4Proofs.P3.XTopJointIrqZI
import Fl4Proofs.P3.ScChargeTR
import Fl4Proofs.P3.XTopJointPreemptQ
import Fl4Proofs.P3.ScSignalJN
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

/-- **[J] l4v `valid_irq_masks`** (module docstring). -/
def ValidIrqMasks (σ : Fl4Spec.State Unit) : Prop :=
  ∀ i, σ.interruptStates i = .irqInactive → σ.machineState.irqMasks i = true

/-- **The spec's reported line is not inactive under `ValidIrqMasks`.** -/
theorem gai_active {σ : Fl4Spec.State Unit} (hV : ValidIrqMasks σ) {irq : Option Fl4Spec.Irq}
    {ms : Fl4Spec.MachineState}
    (h : Fl4Spec.doMachineOp (Z := Unit) (Fl4Spec.getActiveIRQ true) σ =
      ({(irq, { σ with machineState := ms })}, False)) (i : Fl4Spec.Irq) (hi : irq = some i) :
    σ.interruptStates i ≠ .irqInactive := by
  rw [doMachineOp_single (getActiveIRQ_eq true σ.machineState)] at h
  have e := Set.singleton_eq_singleton_iff.1 (Prod.mk.inj h).1
  have e2 : gaiLine true σ.machineState = irq := (Prod.mk.inj e).1
  rw [hi] at e2
  intro hin
  have h1 := gaiLine_unmasked e2
  rw [hV i hin] at h1
  cases h1

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {MR : A → Fl4Spec.MachineState → Prop}

/-- `handleIrqJI` with `IrqPlatA` (module docstring), `NativeScope` at its own
state (g3b). -/
theorem JAtZ.handleIrqJIAN (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hIP : IrqPlatA arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) [VxE Z] (hN : NativeScope σ)
    (w : U64) (i : Fl4Spec.Irq) (hwi : w.val = i.toNat) (h126 : w.val ≠ 126) (h127 : w.val ≠ 127) :
    interrupt.handle_interrupt st arI s a w ⦃ r =>
      σ.interruptStates i = .irqInactive ∨
        ∃ z ∈ (Fl4Spec.handleInterrupt (Z := Unit) i σ).1, JAt (L := L) arI AR r.1 r.2 z.2 ⦄ :=
  WP.spec_mono (J.toB.handleIrqJBT hARI hAT hmb hN w i hwi h126 h127 fun a1 c h => hIP.ackAR a1 w c h)
    fun _ h => h.imp And.left fun ⟨z, hz, hN'⟩ => ⟨z, hz, hN'.toJAt J⟩

set_option maxHeartbeats 8000000 in
/-- (mmuAD gen 42b71, ruling (c2) item 4) **The IRQ take and handler of the preemption path from a native run**: after
the MCS part, at `JAtN` from a `JAtZB` base `(s0, σ0)`, with `MR`, `ValidIrqMasks` and `NativeScope` there, FL4's
`take_pending_irq` and `check_interrupt` end at an outcome of the spec's `preemption_path` (through `hm`) with `JAtN`
from the base (`JAtZB.msArJ`, `JAtZB.handleIrqJBT`, `JAtN.trans`). -/
theorem JAtZB.irqTailB {s0 : S} {a0 : A} {σ0 : Fl4Spec.State Unit}
    (J0 : JAtZB (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0) {s1 : S} {a1 : A} {σ σ' : Fl4Spec.State Unit}
    (hm : ∀ y, y ∈ (Fl4Spec.maybeHandleInterrupt (Z := Unit) true σ').1 → y ∈ (Fl4Spec.preemptionPath (Z := Unit) σ).1)
    (hJ : JAtN (L := L) arI AR Z H Cs s0 σ0 s1 a1 σ') (hR1 : MR a1 σ'.machineState) (hVI : ValidIrqMasks σ')
    (hN' : NativeScope σ')
    (hM : MachPlat arI MR) (hIP : IrqPlatA arI AR) (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hmbA : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄) :
    (do
      let (irq, a2) ← arI.take_pending_irq a1
      let (s2, a3) ← syscall.check_interrupt st arI s1 a2 irq
      ok (false, s2, a3)) ⦃ r => r.1 = false ∧
        ∃ z ∈ (Fl4Spec.preemptionPath (Z := Unit) σ).1, JAtN (L := L) arI AR Z H Cs s0 σ0 r.2.1 r.2.2 z.2 ⦄ := by
  obtain ⟨V1, Ac1, Lst1, D1, B1, F1⟩ := hJ
  have hAR1 : AR a1 σ'.archState.x64CurrentCr3 := B1.xtop.fin.1.1.2.2.2.2.2.2
  refine WP.spec_bind (WP.spec_and (WP.spec_and (hM.takeAt hR1) (hIP.takeAR a1 _ hAR1)) (hM.noIpi a1 _ hR1)) ?_
  rintro ⟨w, a2⟩ ⟨⟨⟨irq, ms, hIq, hnone, hsome, hum, -⟩, hAR2⟩, h126, h127⟩
  obtain ⟨Lst2, B2, F2⟩ := B1.msArJ ms a2 hum (fun _ => hAR2)
  have F12 := J0.natTrans F1 F2.cast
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
    exact (WP.spec_ok _).2 ⟨rfl, ((), { σ' with machineState := ms }), hm _ (mem_maybeHandle_none hIq),
      V1, Ac1, Lst2, D1, B2, F12⟩
  · obtain ⟨i, rfl⟩ : ∃ i, irq = some i := by
      cases irq with
      | none => exact absurd (hnone.2 rfl) hw
      | some i => exact ⟨i, rfl⟩
    obtain ⟨hwi, -⟩ := hsome i rfl
    have e : (w != syscall.NO_IRQ) = true := by simpa using hw
    show (do
      let (s2, a3) ← (if (w != syscall.NO_IRQ) = true then interrupt.handle_interrupt st arI s1 a2 w else ok (s1, a2))
      ok (false, s2, a3)) ⦃ _ ⦄
    rw [e]
    simp only [↓reduceIte]
    refine WP.spec_bind (B2.handleIrqJBT hARI hAT hmbA hN' w i hwi h126 h127 fun a c h => hIP.ackAR a w c h) ?_
    rintro ⟨s2, a3⟩ (hf | ⟨z, hz, hJ2⟩)
    · exact absurd hf.1 (gai_active hVI hIq i rfl)
    · exact (WP.spec_ok _).2 ⟨rfl, z, hm _ (mem_maybeHandle_some hIq hz), JAtN.trans J0 F12 hJ2⟩

/-- (mmuAD gen 42b71, ruling (c2) item 4) **`afterInv_of_mcsIMN` from a native base**: the MCS part ends at `JAtN`
from a `JAtZB` base, so does the whole path (`JAtZB.irqTailB`); no `JExt` anywhere. -/
theorem afterInv_of_mcsIMNB {s0 : S} {a0 : A} {σ0 : Fl4Spec.State Unit}
    (J0 : JAtZB (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0) {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (hmcs : syscall.mcs_preemption_point st arI s a ⦃ r => ∃ σ',
      (∀ y, y ∈ (Fl4Spec.maybeHandleInterrupt (Z := Unit) true σ').1 → y ∈ (Fl4Spec.preemptionPath (Z := Unit) σ).1) ∧
      ((Fl4Spec.maybeHandleInterrupt (Z := Unit) true σ').2 → (Fl4Spec.preemptionPath (Z := Unit) σ).2) ∧
      JAtN (L := L) arI AR Z H Cs s0 σ0 r.1 r.2 σ' ∧ MR r.2 σ'.machineState ∧ ValidIrqMasks σ' ∧ NativeScope σ' ⦄)
    (hM : MachPlat arI MR) (hIP : IrqPlatA arI AR) (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hmbA : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (e : error.Exc) :
    syscall.after_invocation st arI s a (.Err e) ⦃ r => r.1 = false ∧
      ∃ z ∈ (Fl4Spec.preemptionPath (Z := Unit) σ).1, JAtN (L := L) arI AR Z H Cs s0 σ0 r.2.1 r.2.2 z.2 ⦄ := by
  unfold syscall.after_invocation
  refine WP.spec_bind hmcs ?_
  rintro ⟨s1, a1⟩ ⟨σ', hm, -, hJ, hR1, hVI, hN'⟩
  exact J0.irqTailB hm hJ hR1 hVI hN' hM hIP hARI hAT hmbA

/-- **`afterInv_of_mcsI` under `MachPlat`** (module docstring), `NativeScope` at the
state after the MCS part from `hmcs` (g3b). (mmuAD gen 42b71) The IRQ part is `JAtZB.irqTailB` from the state after
the MCS part (`JAtN.toJAt`); statement unchanged. -/
theorem afterInv_of_mcsIMN {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (hmcs : syscall.mcs_preemption_point st arI s a ⦃ r => ∃ σ',
      (∀ y, y ∈ (Fl4Spec.maybeHandleInterrupt (Z := Unit) true σ').1 → y ∈ (Fl4Spec.preemptionPath (Z := Unit) σ).1) ∧
      ((Fl4Spec.maybeHandleInterrupt (Z := Unit) true σ').2 → (Fl4Spec.preemptionPath (Z := Unit) σ).2) ∧
      JAt (L := L) arI AR r.1 r.2 σ' ∧ MR r.2 σ'.machineState ∧ ValidIrqMasks σ' ∧ NativeScope σ' ⦄)
    (hM : MachPlat arI MR) (hIP : IrqPlatA arI AR) (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hmbA : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (e : error.Exc) :
    syscall.after_invocation st arI s a (.Err e) ⦃ r => r.1 = false ∧ PPQJI (L := L) arI AR σ (r.2.1, r.2.2) ⦄ := by
  unfold syscall.after_invocation
  refine WP.spec_bind hmcs ?_
  rintro ⟨s1, a1⟩ ⟨σ', hm, -, ⟨Z', H', Cs', Ac', Lst', D', J', _⟩, hR1, hVI, hN'⟩
  exact WP.spec_mono (J'.toB.irqTailB hm (JAtN.of J'.toB (NatFoot.refl _ _ _)) hR1 hVI hN' hM hIP hARI hAT hmbA)
    fun _ ⟨h1, z, hz, hN⟩ => ⟨h1, z, hz, hN.toJAt J'⟩

end

end

end Fl4Proofs.P3
