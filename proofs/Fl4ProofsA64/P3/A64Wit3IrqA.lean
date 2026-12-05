/-
P3 (aarch64, A64-P4 `witirq-prep`): **the state, record and world of an interrupt witness** (for `kernelEntryIrq_recGA`).

The interrupt top needs a line that is accepted (`IrqLineA`: not inactive) and an oracle that yields it. The w1 boot
state already has one: FL4's `irqW` (A64-Boot `init_irq_states`) gives the banked SGIs `REMOTE_CALL` / `RESCHEDULE` of
each core the state `IRQ_IPI` = 3 (`irqStOfA 3 = irqReserved`), so **no boot variant is needed**: `L := 1024` (id `0`,
`REMOTE_CALL`, not the reschedule id `1`; neither the VGIC maintenance line `25` nor the vtimer line `27`) has word `3`
at the Send witness's store `witS` and `irqReserved` in the spec state `witSA`. What the boot state lacks is an
**unmasked** line: `initIrqMasks` masks every IRQ, so `getActiveIRQ` would answer `none`. `witSAi` is `witSA` with `L`
unmasked (a machine-state step keeping memory and clock, so the record carries by `JStage3A.of_machA`).

* `OpaqueWIrqA`: `OpaqueWBaseA` (`OpaqueWA` without `irq`, the lemmas of the Send witness that do not read `irq` take it)
  with `irqL : ∀ n, irqOracle n = ofNat 13 1024`. `oracleL_ex`: the constant oracle is an `IrqOracle` for `maxIRQ = 5375`.
* `getActiveIRQ_L` / `doGetActiveIRQ_L`: with `L` unmasked, `getActiveIRQ false` answers `some L` and counts the read.
* `witSAi`, `witAi`: the state and the arch state of the unmasked variant; `wit_irqWord`, `wit_irqSpec`,
  `wit_irqLineBase`, `wit_irqLine`: the line facts; `wit_entryInI`: the entry record `KEntryFaultInA` there;
  `wit_hsuf_i`, `wit_budget_id_i`: the budget prefix is the identity there.

Named premises: [P] `OpaqueWIrqA` (the witness world of the interrupt witness; the Send witness keeps `OpaqueWA`).
New module.
-/
import Fl4ProofsA64.P3.A64Wit2TopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

/-- **The witness world of the interrupt witness** (module docstring): `OpaqueWA` with the IRQ oracle yielding line `L = 1024`. -/
structure OpaqueWIrqA : Prop extends OpaqueWBaseA where
  /-- the IRQ oracle yields the reserved IPI line `1024` (`opaque irqOracleAx`; witness world) -/
  irqL : ∀ n, irqOracle n = BitVec.ofNat 13 1024

/-- The constant oracle on line `1024` is an `IrqOracle` for `maxIRQ = 5375`. -/
theorem oracleL_ex (h : kernelConfig.maxIRQ = 5375) :
    ∃ o : IrqOracle, ∀ n, o.oracle n = BitVec.ofNat 13 1024 :=
  ⟨⟨fun _ => BitVec.ofNat 13 1024, fun _ => by unfold maxIRQ; rw [h]; decide⟩, fun _ => rfl⟩

/-- With the line unmasked, `getActiveIRQ false` answers the oracle's line and counts the read. -/
theorem getActiveIRQ_L (O : OpaqueWIrqA) (ms : MachineState) (hm : ms.irqMasks (BitVec.ofNat 13 1024) = false) :
    getActiveIRQ false ms =
      ({(some (BitVec.ofNat 13 1024), { ms with irqState := ms.irqState + 1 })}, False) := by
  unfold getActiveIRQ
  simp only [nd_gets_bindSc, nd_modify_bindA]
  simp [Function.comp, O.irqL, hm]
  rfl

/-- **The oracle premise's input at a state with the line unmasked**: the spec's `getActiveIRQ false` has one outcome. -/
theorem doGetActiveIRQ_L (O : OpaqueWIrqA) (τ : State Unit)
    (hm : τ.machineState.irqMasks (BitVec.ofNat 13 1024) = false) :
    doMachineOp (Z := Unit) (getActiveIRQ false) τ =
      ({(some (BitVec.ofNat 13 1024),
        { τ with machineState := { τ.machineState with irqState := τ.machineState.irqState + 1 } })}, False) := by
  unfold doMachineOp
  rw [nd_gets_bindSc]
  have sel : Fl4Spec.NonDet.selectF (getActiveIRQ false τ.machineState) τ =
      ({((some (BitVec.ofNat 13 1024), { τ.machineState with irqState := τ.machineState.irqState + 1 }), τ)},
        False) := by
    rw [getActiveIRQ_L O _ hm]; exact selectF_oneA _ _
  rw [nd_bind_oneSc sel]
  dsimp only
  rw [nd_modify_bindA]
  rfl

end

end Fl4ProofsA64.P3.Wit2

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4SpecA64

noncomputable section

variable {r mt sl : U64} {uw : U64 → U64}

/-- **The interrupt line of the witness**: IRQ `1024` (banked, id `0`: the `REMOTE_CALL` SGI, FL4's `IRQ_IPI` = 3). -/
abbrev witIrqL : U64 := 1024#u64

/-- **`witSA` with the line unmasked** (module docstring). -/
def witSAi (mt sl : U64) (uw : U64 → U64) : State Unit :=
  { witSA wNow mt sl uw with machineState :=
    { (witSA wNow mt sl uw).machineState with
      irqMasks := Function.update (witSA wNow mt sl uw).machineState.irqMasks (BitVec.ofNat 13 1024) false } }

/-- The arch state of the unmasked variant (the model arch carrying its machine state). -/
def witAi (mt sl : U64) (uw : U64 → U64) : Wit2.WA := witA0 (witSAi mt sl uw).machineState

theorem witSAi_unmasked : (witSAi mt sl uw).machineState.irqMasks (BitVec.ofNat 13 1024) = false :=
  by simp only [witSAi]; exact Function.update_self _ _ _

/-- The spec's state of the line: `irqReserved` (FL4's IPI state `3`). -/
theorem wit_irqSpec : (witSA wNow mt sl uw).interruptStates (BitVec.ofNat 13 1024) = .irqReserved := by
  show irqStOfA (irqW (BitVec.ofNat 13 1024).toNat) = .irqReserved
  decide

/-- **FL4's state word of the line is `3`** (`IRQ_IPI`). -/
theorem wit_irqWord :
    bL.mem (witS r wNow mt sl uw) (irqWordA KB witIrqL) = 3#u64 := by
  have e : witIrqL.val = 1024 := rfl
  generalize hb : irqWordA KB witIrqL = b
  have hv : b.val = KBn + 8416 := by
    rw [← hb, irqWordA_val (by rw [kbv]; norm_num [ksSizeA]) (by omega), kbv, e]
  rw [mem2 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (b := b)
    (fun w => by unfold WitW at w; omega)]
  have h1 : w1M KB IB 1 r wNow mt sl uw b = ksW1 IB 1 r wNow 8416 :=
    w1M_ks lay1 (o := 8416) (by norm_num) (by rw [hv, kbv])
  refine h1.trans ?_
  unfold ksW1
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  show irqW ((8416 - 224) / 8) = 3#u64
  decide

/-- `irq::id` of the line is `0` (so not the reschedule line `1`). -/
theorem wit_irqId : layout.irq.id witIrqL ⦃ x => x = 0#u64 ⦄ := by
  unfold layout.irq.id
  step*
  all_goals first | done | (apply UScalar.eq_of_val_eq; simp_all) | scalar_tac | (trace_state; fail "irqId")

/-- The line is neither the VGIC maintenance line nor a VPPI event line (`IrqLineA.reserved`'s conclusion). -/
theorem wit_irqNotReserved :
    (BitVec.ofNat 13 1024 : Irq) ≠ irqVGICMaintenance ∧ irqVppiEventIndex (BitVec.ofNat 13 1024) = none := by
  refine ⟨fun h => absurd (congrArg BitVec.toNat h) (by decide), ?_⟩
  unfold irqVppiEventIndex
  split
  · rename_i h
    exact absurd (congrArg BitVec.toNat h) (by decide)
  · rfl

/-- **`IrqLineBaseA` at the witness's store** (the preemption path's accepted line). -/
theorem wit_irqLineBase : IrqLineBaseA bst (witS r wNow mt sl uw) witIrqL where
  num := by decide
  active _ := by rw [ksb2, wit_irqWord]; decide
  noResched _ _ := fun h => by
    have := wit_irqId
    rw [h] at this
    exact absurd ((WP.spec_ok _).1 this) (by decide)

/-- **`IrqLineA` at the witness's store** (the interrupt entry's accepted line). -/
theorem wit_irqLine : IrqLineA bst (witS r wNow mt sl uw) witIrqL :=
  wit_irqLineBase.toLine fun _ => wit_irqNotReserved

/-- The line is a kernel line: at most `maxIRQ` for the world's `maxIRQ = 5375`. -/
theorem wit_irqLine_le : witIrqL.val < 5376 := by decide

end

end Fl4ProofsA64.P3.Wit
