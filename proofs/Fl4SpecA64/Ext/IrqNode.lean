/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **the IRQ node covers FL4's 5376 IRQs only**, the AArch64
counterpart of the x86 port's `Fl4Spec/Ext/IrqNode.lean` (same definitions and proofs; FL4's IRQ count, l4v's
13-bit `irq` and the AArch64 initial heap).

l4v `Invariants_AI.valid_irq_node` asks a one-slot CNode for every value of `irq` (here a 13-bit word, 8192
CNodes; `Fl4SpecA64/Machine.lean` `irqBits`), and l4v's dummy initial state (`Init_A.AARCH64_A.init_kheap`, ported
as `initKheap`) has them all. FL4 (AArch64) has 5376 IRQ numbers (`crates/fl4-core/src/arch/aarch64/layout.rs`,
`irq::COUNT = MAX + 1`: SPIs, 128 cores' banked SGIs/PPIs, 256 LPIs) and one capability slot each, in its
kernel-state block (`crates/fl4-core/src/layout.rs`, `ks::IRQ_NODE`: `irq::COUNT * cte::SIZE` bytes; `interrupt.rs`
`irq_slot`). So in FL4's configuration only the IRQs below 5376 have an IRQ-node CNode.

This module states that configuration fact; it changes no ported definition.
* `capTableAt` (l4v `cap_table_at`) and `validIrqNode` (l4v `valid_irq_node`, every IRQ): ported for reference;
* **`validIrqNodeFl4`**: `valid_irq_node` over FL4's IRQs (`irq < fl4IrqCount = 5376`);
* **`irqNodeDomFl4`**: no IRQ `≥ 5376` has an IRQ-node CNode (of any size);
* `IrqNodeFl4` = both: this replaces l4v's `valid_irq_node` in FL4's configuration
  (`not_validIrqNode_of_dom`: the two are exclusive; `validIrqNode.toFl4`: l4v's implies the first half);
* **`initKheapAt node n` / `initIocAt` / `initAStAt node n`**: l4v's `init_kheap` / `init_ioc` / `init_A_st` with
  the IRQ node at `node` and IRQ CNodes for `irq < n` only; `initAStAt_l4v`: `initAStAt initIrqNodePtr 8192 =
  initASt`; `initAStFl4 node := initAStAt node fl4IrqCount` is FL4's.

No premise. No ported module changed.
-/
import Fl4SpecA64.Init

namespace Fl4SpecA64

open Fl4Spec

noncomputable section
open Classical

/-- FL4: the number of IRQs (AArch64 `irq::COUNT`, `crates/fl4-core/src/arch/aarch64/layout.rs`). -/
def fl4IrqCount : Nat := 5376

variable {Z : Type}

/-- l4v: Invariants_AI.cap_table_at (`obj_at (λko. ∃cs. ko = CNode n cs ∧ well_formed_cnode_n n cs)`). -/
def capTableAt (n : Nat) (p : ObjRef) (s : State Z) : Prop :=
  ∃ cs, s.kheap p = some (.cnode n cs) ∧ wellFormedCnodeN n cs

/-- l4v: Invariants_AI.valid_irq_node (every IRQ, here 2^13). Not used by FL4: see `IrqNodeFl4`. -/
def validIrqNode (s : State Z) : Prop :=
  Function.Injective s.interruptIrqNode ∧ ∀ irq, capTableAt 0 (s.interruptIrqNode irq) s

/-- **FL4: `valid_irq_node` over FL4's IRQs** (l4v Invariants_AI.valid_irq_node restricted to `irq < 5376`). -/
def validIrqNodeFl4 (s : State Z) : Prop :=
  (∀ i j : Irq, i.toNat < fl4IrqCount → j.toNat < fl4IrqCount →
      s.interruptIrqNode i = s.interruptIrqNode j → i = j) ∧
    ∀ irq : Irq, irq.toNat < fl4IrqCount → capTableAt 0 (s.interruptIrqNode irq) s

/-- **FL4: no IRQ outside FL4's range has an IRQ-node CNode.** -/
def irqNodeDomFl4 (s : State Z) : Prop :=
  ∀ irq : Irq, fl4IrqCount ≤ irq.toNat → ∀ n, ¬ capTableAt n (s.interruptIrqNode irq) s

/-- **FL4's IRQ-node fact** (module docstring): it replaces l4v's `valid_irq_node`. -/
def IrqNodeFl4 (s : State Z) : Prop := validIrqNodeFl4 s ∧ irqNodeDomFl4 s

/-- l4v's `valid_irq_node` gives the FL4 half on FL4's IRQs. -/
theorem validIrqNode.toFl4 {s : State Z} (h : validIrqNode s) : validIrqNodeFl4 s :=
  ⟨fun _ _ _ _ e => h.1 e, fun irq _ => h.2 irq⟩

/-- **l4v's `valid_irq_node` fails wherever FL4's domain fact holds** (IRQ 5376 has no CNode). -/
theorem not_validIrqNode_of_dom {s : State Z} (h : irqNodeDomFl4 s) : ¬ validIrqNode s :=
  fun hv => h (BitVec.ofNat 13 5376) (by decide) 0 (hv.2 _)

/-- So l4v's and FL4's facts are exclusive. -/
theorem IrqNodeFl4.not_l4v {s : State Z} (h : IrqNodeFl4 s) : ¬ validIrqNode s := not_validIrqNode_of_dom h.2

/-! ## The initial state with the restricted IRQ node -/

/-- l4v: Init_A.AARCH64_A.init_kheap with the IRQ node at `node` and IRQ CNodes for `irq < n` only (every other
entry `initKheap`'s). -/
def initKheapAt (node : ObjRef) (n : Nat) : KHeap :=
  Function.update (Function.update (Function.update
    (fun x => if ∃ irq : Irq, irq.toNat < n ∧ node + (ucast 64 irq <<< cteLevelBits) = x
              then some (.cnode 0 (emptyCnode 0))
              else none)
    idleThreadPtr (some (.tcb
      { tcbCtable := .nullCap,
        tcbVtable := .nullCap,
        tcbIpcframe := .nullCap,
        tcbFaultHandler := .nullCap,
        tcbTimeoutHandler := .nullCap,
        tcbState := .idleThreadState,
        tcbIpcBuffer := 0,
        tcbFault := none,
        tcbBoundNotification := none,
        tcbMcpriority := 0,
        tcbSchedContext := some idleScPtr,
        tcbYieldTo := none,
        tcbPriority := 0,
        tcbDomain := defaultDomain,
        tcbFlags := ∅,
        tcbArch := initArchTcb,
        tcbExt := ExtTcb.default .nullCap })))
    idleScPtr (some (.schedContext
      { defaultSchedContext with
        scTcb := some idleThreadPtr,
        scRefills := [{ rTime := 0, rAmount := MAX_PERIOD }, { rTime := MAX_PERIOD, rAmount := 0 }],
        scBudget := MAX_PERIOD,
        scRefillMax := MIN_REFILLS } 0)))
    armGlobalPtPtr (some (.archObj globalPtObj))

/-- l4v: Init_A.AARCH64_A.init_ioc over `initKheapAt node n`. -/
def initIocAt (node : ObjRef) (n : Nat) : CslotPtr → Bool := fun (a, b) =>
  decide (∃ obj, initKheapAt node n a = some obj ∧ (∃ cap, capOf obj b = some cap ∧ ¬cap = .nullCap))

/-- l4v: Init_A.AARCH64_A.init_A_st with the IRQ node at `node` and IRQ CNodes for `irq < n` only. -/
def initAStAt [StateExt Z] (node : ObjRef) (n : Nat) : State Z :=
  { (initASt (Z := Z)) with
    kheap := initKheapAt node n,
    isOriginalCap := initIocAt node n,
    interruptIrqNode := fun irq => node + (ucast 64 irq <<< cteLevelBits) }

/-- **FL4's initial state at IRQ node `node`**: CNodes for FL4's 5376 IRQs only. -/
def initAStFl4 [StateExt Z] (node : ObjRef) : State Z := initAStAt node fl4IrqCount

/-- l4v's heap is the instance at l4v's node with all 2^13 IRQs. -/
theorem initKheapAt_l4v : initKheapAt initIrqNodePtr (2 ^ irqLen) = initKheap := by
  have h : (fun x => if ∃ irq : Irq, irq.toNat < 2 ^ irqLen ∧ initIrqNodePtr + (ucast 64 irq <<< cteLevelBits) = x
        then some (KernelObject.cnode 0 (emptyCnode 0)) else none) =
      (fun x => if ∃ irq : Irq, initIrqNodePtr + (ucast 64 irq <<< cteLevelBits) = x
        then some (KernelObject.cnode 0 (emptyCnode 0)) else none) := by
    funext x
    exact if_congr ⟨fun ⟨i, _, e⟩ => ⟨i, e⟩, fun ⟨i, e⟩ => ⟨i, i.isLt, e⟩⟩ rfl rfl
  unfold initKheapAt initKheap
  rw [h]

/-- **l4v's dummy initial state is the instance at l4v's node with all 2^13 IRQs.** -/
theorem initAStAt_l4v [StateExt Z] : initAStAt (Z := Z) initIrqNodePtr (2 ^ irqLen) = initASt := by
  unfold initAStAt initIocAt
  rw [initKheapAt_l4v]
  rfl

end

end Fl4SpecA64
