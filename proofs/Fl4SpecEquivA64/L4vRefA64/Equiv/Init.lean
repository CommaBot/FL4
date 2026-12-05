/-
Equivalence and explicit delta proofs for `Fl4SpecA64/Init.lean` directly against
unmodified `L4vRefA64.Spec.Init_A`.

Includes:
- Direct equalities for `armGlobalPtPtr`, `initIrqNodePtr`, `canonicalUser`,
  `globalPtObj`, `initVspaceUses`, `initArchState`, `initCdt`, and `initIoc`
  (proved identically `false` on both sides).
- **Bucket A `init_kheap` characterization** (arising from `irqBits = 9` in `l4v`
  vs `irqBits = 13` for GICv3 in `Fl4SpecA64`):
  - `initKheap_agree_below`: exact agreement `Fl4SpecA64.initKheap x = (Init_A.init_kheap x).map embKernelObject`
    for all `x < 0x8000010000#64` (covering `idleThreadPtr`, `idleScPtr`,
    `armGlobalPtPtr`, and all 512 l4v IRQ slots `0..511`).
  - `initKheap_agree_above`: exact agreement (both `none`) for all `x ≥ 0x800004c000#64`.
  - `initKheap_delta_high_irqs`: exact delta for every `irq : Irq` with `512 ≤ irq.toNat`:
    `Init_A.init_kheap x = none` while `Fl4SpecA64.initKheap x = some (.cnode 0 (emptyCnode 0))`.
- Full field-by-field correspondence for `initASt` ↔ `Init_A.init_A_st`.
-/
import L4vRefA64.Equiv.Retype

namespace L4vRefA64.Equiv.Init

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.Retype
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

theorem armGlobalPtPtr_eq : Fl4SpecA64.armGlobalPtPtr = Init_A.arm_global_pt_ptr := rfl

theorem initIrqNodePtr_eq : Fl4SpecA64.initIrqNodePtr = Init_A.init_irq_node_ptr := rfl

theorem canonicalUser_eq : Fl4SpecA64.canonicalUser = Init_A.canonical_user := by
  unfold Fl4SpecA64.canonicalUser Init_A.canonical_user
  rw [ipaSize_eq, mask_eq]

theorem globalPtObj_eq : Fl4SpecA64.globalPtObj = embArchKobj Init_A.global_pt_obj := rfl

theorem initVspaceUses_eq (p : VSpaceRef) :
    Fl4SpecA64.initVspaceUses p = embRegionUse (Init_A.init_vspace_uses p) := by
  unfold Fl4SpecA64.initVspaceUses Init_A.init_vspace_uses
  have hmem : holMember p (holAtLeastLessThan Machine_A.pptr_base
      (HolAdd.addVal Machine_A.pptr_base (holWordShiftl (HolOne.oneVal (α := BitVec 64)) (HolNumeral.ofNatVal (α := Nat) 30)))) = true ↔
      Fl4SpecA64.pptr_base ≤ p ∧ p < Fl4SpecA64.pptr_base + ((1 : Word) <<< 30) := by
    simp [holMember_eq_true, holAtLeastLessThan, HolOrd.leVal, HolOrd.ltVal,
      HolAdd.addVal, HolOne.oneVal, HolNumeral.ofNatVal, holWordShiftl,
      Fl4SpecA64.pptr_base, Machine_A.pptr_base, Fl4SpecA64.pptrBase, Platform.pptrBase]
  by_cases h : Fl4SpecA64.pptr_base ≤ p ∧ p < Fl4SpecA64.pptr_base + ((1 : Word) <<< 30)
  · have hH := hmem.mpr h
    simp only [h, hH, holIf_true]; rfl
  · have hH : holMember p (holAtLeastLessThan Machine_A.pptr_base
        (HolAdd.addVal Machine_A.pptr_base (holWordShiftl (HolOne.oneVal (α := BitVec 64)) (HolNumeral.ofNatVal (α := Nat) 30)))) = false :=
      Bool.eq_false_iff.mpr (mt hmem.mp h)
    simp only [h, ↓reduceIte, hH, holIf_false]; rfl

theorem initArchState_eq : Fl4SpecA64.initArchState = embArchState Init_A.init_arch_state := by
  unfold Fl4SpecA64.initArchState Init_A.init_arch_state embArchState
  simp only [vmidMin_eq, armGlobalPtPtr_eq]
  congr 1
  funext p
  exact initVspaceUses_eq p

theorem initCdt_eq : Fl4SpecA64.initCdt = Init_A.init_cdt := rfl

private theorem irqSlot_val (irq : Irq) :
    (Fl4SpecA64.initIrqNodePtr + (Fl4SpecA64.ucast 64 irq <<< Fl4SpecA64.cteLevelBits)).toNat =
      0x800000c000 + irq.toNat * 32 := by
  have hlt : irq.toNat < 8192 := irq.isLt
  have hbase : Fl4SpecA64.initIrqNodePtr.toNat = 0x800000c000 := by decide
  have hsh : ((Fl4SpecA64.ucast 64 irq : Word) <<< Fl4SpecA64.cteLevelBits).toNat = irq.toNat * 32 := by
    simp only [Fl4SpecA64.ucast, Fl4SpecA64.cteLevelBits, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth]
    have h1 : irq.toNat % 2 ^ 64 = irq.toNat := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, hbase, hsh]
  exact Nat.mod_eq_of_lt (by omega)

private theorem irqSlot9_val (irq : BitVec 9) :
    (Init_A.init_irq_node_ptr + (holUcast (w := 64) irq <<< Arch_Structs_A.cte_level_bits)).toNat =
      0x800000c000 + irq.toNat * 32 := by
  have hlt : irq.toNat < 512 := irq.isLt
  have hbase : Init_A.init_irq_node_ptr.toNat = 0x800000c000 := by decide
  have hcte : Arch_Structs_A.cte_level_bits = 5 := rfl
  have hsh : ((holUcast (w := 64) irq : BitVec 64) <<< Arch_Structs_A.cte_level_bits).toNat = irq.toNat * 32 := by
    rw [hcte]
    simp only [holUcast, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    have h1 : irq.toNat % 2 ^ 64 = irq.toNat := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, hbase, hsh]
  exact Nat.mod_eq_of_lt (by omega)

private theorem idleTcb_emb :
    embKernelObject (Structures_A.kernel_object.TCB
      (Structures_A.tcb_ext.mk Structures_A.cap.NullCap Structures_A.cap.NullCap
        Structures_A.cap.NullCap Structures_A.cap.NullCap Structures_A.cap.NullCap
        Structures_A.thread_state.IdleThreadState (HolZero.zeroVal (α := BitVec 64)) none none
        (holMinBound (α := BitVec 8)) (some Machine_A.idle_sc_ptr) none
        (HolZero.zeroVal (α := BitVec 8)) Structures_A.default_domain
        (HolCompleteLattice.holBot (α := Set Structs_B.tcb_flag)) ArchRetype_A.init_arch_tcb ())) =
    KernelObject.tcb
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
        tcbExt := ExtTcb.default .nullCap } := by
  have hmb : (holMinBound (α := BitVec 8)) = 0#8 := by decide
  have hbot : embTcbFlags (HolCompleteLattice.holBot (α := Set Structs_B.tcb_flag)) = ∅ := by
    ext x; simp [embTcbFlags, HolCompleteLattice.holBot]
  have hdom : Structures_A.default_domain = Fl4SpecA64.defaultDomain := rfl
  simp only [embKernelObject, embTcb, embCap, embThreadState, idleScPtr_eq, initArchTcb_eq,
    hmb, hbot, hdom, Option.map]
  rfl

private theorem idleSc_emb {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) :
    embKernelObject (Structures_A.kernel_object.SchedContext
      (Structures_A.sched_context.sc_refill_max_update (fun _ => Structures_A.MIN_REFILLS)
        (Structures_A.sched_context.sc_budget_update (fun _ => Time.MAX_PERIOD)
          (Structures_A.sched_context.sc_refills_update
            (fun _ => [Structures_A.refill_ext.mk (HolZero.zeroVal (α := BitVec 64)) Time.MAX_PERIOD (),
                       Structures_A.refill_ext.mk Time.MAX_PERIOD (HolZero.zeroVal (α := BitVec 64)) ()])
            (Structures_A.sched_context.sc_tcb_update (fun _ => some Machine_A.idle_thread_ptr)
              Structures_A.default_sched_context))))
      (HolZero.zeroVal (α := Nat))) =
    KernelObject.schedContext
      { defaultSchedContext with
        scTcb := some idleThreadPtr,
        scRefills := [{ rTime := 0, rAmount := MAX_PERIOD }, { rTime := MAX_PERIOD, rAmount := 0 }],
        scBudget := MAX_PERIOD,
        scRefillMax := MIN_REFILLS } 0 := by
  have hmp : Time.MAX_PERIOD = Fl4SpecA64.MAX_PERIOD := (MAX_PERIOD_eq hop).symm
  have hmr : Structures_A.MIN_REFILLS = Fl4SpecA64.MIN_REFILLS := rfl
  simp only [embKernelObject, embSchedContext, embRefill, idleThreadPtr_eq, hmp, hmr,
    Structures_A.sched_context.sc_refill_max_update, Structures_A.sched_context.sc_budget_update,
    Structures_A.sched_context.sc_refills_update, Structures_A.sched_context.sc_tcb_update,
    Structures_A.default_sched_context, Fl4SpecA64.defaultSchedContext,
    List.map]
  rfl

/-- **Bucket A `init_kheap` exact agreement below `0x8000010000`**:
on every address `< 0x8000010000` (including `idleThreadPtr`, `idleScPtr`,
`armGlobalPtPtr`, and all 512 l4v IRQ slots `0..511`), `Fl4SpecA64.initKheap`
agrees identically with `Init_A.init_kheap`. -/
theorem initKheap_agree_below {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) {x : ObjRef} (hx : x.toNat < 0x8000010000) :
    Fl4SpecA64.initKheap x = (Init_A.init_kheap x).map embKernelObject := by
  unfold Fl4SpecA64.initKheap Init_A.init_kheap
  simp only [holFunUpd]
  by_cases hgp : x = Fl4SpecA64.armGlobalPtPtr
  · subst hgp
    have hgpH : Fl4SpecA64.armGlobalPtPtr = Init_A.arm_global_pt_ptr := armGlobalPtPtr_eq
    simp only [Function.update, hgpH, ↓reduceDIte, Option.map, embKernelObject, globalPtObj_eq]
  · have hgpH : x ≠ Init_A.arm_global_pt_ptr := by rwa [← armGlobalPtPtr_eq]
    simp only [Function.update, hgp, hgpH, ↓reduceDIte]
    by_cases hsc : x = Fl4SpecA64.idleScPtr
    · subst hsc
      have hscH : Fl4SpecA64.idleScPtr = Machine_A.idle_sc_ptr := idleScPtr_eq
      simp only [hscH, ↓reduceDIte, Option.map, idleSc_emb hop]
    · have hscH : x ≠ Machine_A.idle_sc_ptr := by rwa [← idleScPtr_eq]
      simp only [hsc, hscH, ↓reduceDIte]
      by_cases hid : x = Fl4SpecA64.idleThreadPtr
      · subst hid
        have hidH : Fl4SpecA64.idleThreadPtr = Machine_A.idle_thread_ptr := idleThreadPtr_eq
        simp only [hidH, ↓reduceDIte, Option.map, idleTcb_emb]
      · have hidH : x ≠ Machine_A.idle_thread_ptr := by rwa [← idleThreadPtr_eq]
        simp only [hid, hidH, ↓reduceDIte]
        have hexIff : (∃ irq : Irq, Fl4SpecA64.initIrqNodePtr + (Fl4SpecA64.ucast 64 irq <<< Fl4SpecA64.cteLevelBits) = x) ↔
            holEx (fun irq : BitVec 9 => holEq (HolAdd.addVal Init_A.init_irq_node_ptr
              (holWordShiftl (holUcast (w := 64) irq) Arch_Structs_A.cte_level_bits)) x) = true := by
          simp only [holEx_eq_true, holEq_eq_true]
          constructor
          · rintro ⟨irq, hq⟩
            have hval : x.toNat = 0x800000c000 + irq.toNat * 32 := by rw [← hq]; exact irqSlot_val irq
            have hlt9 : irq.toNat < 512 := by omega
            refine ⟨BitVec.ofNat 9 irq.toNat, ?_⟩
            apply BitVec.eq_of_toNat_eq
            change (Init_A.init_irq_node_ptr + (holUcast (w := 64) (BitVec.ofNat 9 irq.toNat) <<< Arch_Structs_A.cte_level_bits)).toNat = x.toNat
            rw [irqSlot9_val, hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt9]
          · rintro ⟨irq9, hq⟩
            refine ⟨embIrq irq9, ?_⟩
            apply BitVec.eq_of_toNat_eq
            have hq' : (Init_A.init_irq_node_ptr + (holUcast (w := 64) irq9 <<< Arch_Structs_A.cte_level_bits)).toNat = x.toNat :=
              congrArg BitVec.toNat hq
            have h3 : (embIrq irq9).toNat = irq9.toNat :=
              (BitVec.toNat_setWidth 13 irq9).trans (Nat.mod_eq_of_lt (by have := irq9.isLt; omega))
            rw [irqSlot_val, h3, ← hq', irqSlot9_val]
        by_cases hL : ∃ irq : Irq, Fl4SpecA64.initIrqNodePtr + (Fl4SpecA64.ucast 64 irq <<< Fl4SpecA64.cteLevelBits) = x
        · have hH := hexIff.mp hL
          simp only [hL, hH, ↓reduceIte, holIf_true, Option.map, embKernelObject]
          congr 2
          exact emptyCnode_eq 0
        · have hH : holEx (fun irq : BitVec 9 => holEq (HolAdd.addVal Init_A.init_irq_node_ptr
              (holWordShiftl (holUcast (w := 64) irq) Arch_Structs_A.cte_level_bits)) x) = false :=
            Bool.eq_false_iff.mpr (mt hexIff.mpr hL)
          simp [hL, hH]

/-- **Bucket A `init_kheap` exact agreement at and above `0x800004c000`**:
both heaps are `none` everywhere above the GICv3 IRQ node array. -/
theorem initKheap_agree_above {x : ObjRef} (hx : 0x800004c000 ≤ x.toNat) :
    Fl4SpecA64.initKheap x = none ∧ Init_A.init_kheap x = none := by
  have hgp : x ≠ Fl4SpecA64.armGlobalPtPtr := by
    intro h; subst h; exact absurd hx (by decide)
  have hsc : x ≠ Fl4SpecA64.idleScPtr := by
    intro h; subst h; exact absurd hx (by decide)
  have hid : x ≠ Fl4SpecA64.idleThreadPtr := by
    intro h; subst h; exact absurd hx (by decide)
  have hno13 : ¬∃ irq : Irq, Fl4SpecA64.initIrqNodePtr + (Fl4SpecA64.ucast 64 irq <<< Fl4SpecA64.cteLevelBits) = x := by
    rintro ⟨irq, hq⟩
    have hval := irqSlot_val irq
    have hq' := congrArg BitVec.toNat hq
    rw [hq'] at hval
    have hlt : irq.toNat < 8192 := irq.isLt
    omega
  have hno9 : ¬∃ irq : BitVec 9,
      HolAdd.addVal Init_A.init_irq_node_ptr (holWordShiftl (holUcast (w := 64) irq) Arch_Structs_A.cte_level_bits) = x := by
    rintro ⟨irq, hq⟩
    have hval := irqSlot9_val irq
    have hq' : (Init_A.init_irq_node_ptr + (holUcast (w := 64) irq <<< Arch_Structs_A.cte_level_bits)).toNat = x.toNat :=
      congrArg BitVec.toNat hq
    rw [hq'] at hval
    have hlt := irq.isLt
    omega
  constructor
  · unfold Fl4SpecA64.initKheap
    simp [Function.update, hgp, hsc, hid, hno13]
  · unfold Init_A.init_kheap
    have hgpH : x ≠ Init_A.arm_global_pt_ptr := by rwa [← armGlobalPtPtr_eq]
    have hscH : x ≠ Machine_A.idle_sc_ptr := by rwa [← idleScPtr_eq]
    have hidH : x ≠ Machine_A.idle_thread_ptr := by rwa [← idleThreadPtr_eq]
    have hno9H : holEx (fun irq : BitVec 9 => holEq (HolAdd.addVal Init_A.init_irq_node_ptr
        (holWordShiftl (holUcast (w := 64) irq) Arch_Structs_A.cte_level_bits)) x) = false :=
      Bool.eq_false_iff.mpr (by simpa [holEx_eq_true, holEq_eq_true] using hno9)
    simp [holFunUpd, Function.update, hgpH, hscH, hidH, hno9H]

/-- **Bucket A `init_kheap` exact delta on high GICv3 IRQs (`512 ≤ irq < 8192`)**:
for every `irq : Irq` with `512 ≤ irq.toNat`, `x = initIrqNodePtr + (irq <<< 5)` lies in
`[0x8000010000, 0x800004c000)` and holds `some (.cnode 0 (emptyCnode 0))` in `Fl4SpecA64`,
whereas `Init_A.init_kheap x = none` because `l4v` uses 9-bit IRQs (`0..511`). -/
theorem initKheap_delta_high_irqs (irq : Irq) (hge : 512 ≤ irq.toNat) :
    let x := Fl4SpecA64.initIrqNodePtr + (Fl4SpecA64.ucast 64 irq <<< Fl4SpecA64.cteLevelBits)
    Fl4SpecA64.initKheap x = some (.cnode 0 (emptyCnode 0)) ∧ Init_A.init_kheap x = none := by
  intro x
  have hxval : x.toNat = 0x800000c000 + irq.toNat * 32 := irqSlot_val irq
  have hge_addr : 0x8000010000 ≤ x.toNat := by omega
  have hgp : x ≠ Fl4SpecA64.armGlobalPtPtr := by
    intro h; rw [h] at hge_addr; exact absurd hge_addr (by decide)
  have hsc : x ≠ Fl4SpecA64.idleScPtr := by
    intro h; rw [h] at hge_addr; exact absurd hge_addr (by decide)
  have hid : x ≠ Fl4SpecA64.idleThreadPtr := by
    intro h; rw [h] at hge_addr; exact absurd hge_addr (by decide)
  have hno9 : ¬∃ irq9 : BitVec 9,
      HolAdd.addVal Init_A.init_irq_node_ptr (holWordShiftl (holUcast (w := 64) irq9) Arch_Structs_A.cte_level_bits) = x := by
    rintro ⟨irq9, hq⟩
    have hval := irqSlot9_val irq9
    have hq' : (Init_A.init_irq_node_ptr + (holUcast (w := 64) irq9 <<< Arch_Structs_A.cte_level_bits)).toNat = x.toNat :=
      congrArg BitVec.toNat hq
    rw [hq'] at hval
    have hlt := irq9.isLt
    omega
  constructor
  · unfold Fl4SpecA64.initKheap
    have hex : ∃ irq' : Irq, Fl4SpecA64.initIrqNodePtr + (Fl4SpecA64.ucast 64 irq' <<< Fl4SpecA64.cteLevelBits) = x := ⟨irq, rfl⟩
    simp only [Function.update, hgp, hsc, hid, hex, ↓reduceDIte, ↓reduceIte]
  · unfold Init_A.init_kheap
    have hgpH : x ≠ Init_A.arm_global_pt_ptr := by rwa [← armGlobalPtPtr_eq]
    have hscH : x ≠ Machine_A.idle_sc_ptr := by rwa [← idleScPtr_eq]
    have hidH : x ≠ Machine_A.idle_thread_ptr := by rwa [← idleThreadPtr_eq]
    have hno9H : holEx (fun irq9 : BitVec 9 => holEq (HolAdd.addVal Init_A.init_irq_node_ptr
        (holWordShiftl (holUcast (w := 64) irq9) Arch_Structs_A.cte_level_bits)) x) = false :=
      Bool.eq_false_iff.mpr (by simpa [holEx_eq_true, holEq_eq_true] using hno9)
    simp only [holFunUpd, Function.update, hgpH, hscH, hidH, hno9H, ↓reduceDIte, holIf_false]

/-- Every cap stored in `Fl4SpecA64.initKheap` is `Cap.nullCap`, so `initIoc` is identically `false`. -/
theorem initIoc_eq_false (slot : CslotPtr) : Fl4SpecA64.initIoc slot = false := by
  rcases slot with ⟨a, b⟩
  unfold Fl4SpecA64.initIoc
  simp only [decide_eq_false_iff_not, not_exists, not_and, not_not]
  intro obj hobj cap hcap
  unfold Fl4SpecA64.initKheap at hobj
  by_cases h1 : a = Fl4SpecA64.armGlobalPtPtr
  · subst h1; simp only [Function.update, ↓reduceDIte, Option.some.injEq] at hobj
    subst hobj; simp [Fl4SpecA64.capOf] at hcap
  · by_cases h2 : a = Fl4SpecA64.idleScPtr
    · subst h2; simp only [Function.update, h1, ↓reduceDIte, Option.some.injEq] at hobj
      subst hobj; simp [Fl4SpecA64.capOf] at hcap
    · by_cases h3 : a = Fl4SpecA64.idleThreadPtr
      · subst h3; simp only [Function.update, h1, h2, ↓reduceDIte, Option.some.injEq] at hobj
        subst hobj
        simp only [Fl4SpecA64.capOf, Fl4SpecA64.tcbCnodeMap, Function.update] at hcap
        split_ifs at hcap <;> (try subst_vars) <;> cases hcap <;> rfl
      · simp only [Function.update, h1, h2, h3, ↓reduceDIte] at hobj
        split_ifs at hobj
        · cases hobj
          simp only [Fl4SpecA64.capOf, Fl4SpecA64.emptyCnode] at hcap
          split_ifs at hcap; simp_all

/-- Every cap stored in `Init_A.init_kheap` is `NullCap`, so `Init_A.init_ioc` is identically `false`. -/
theorem initIoc_hol_eq_false (slot : CslotPtr) : Init_A.init_ioc slot = false := by
  rcases slot with ⟨a, b⟩
  unfold Init_A.init_ioc
  change holEx (fun obj => holConj (holEq (Init_A.init_kheap a) (some obj))
    (holEx (fun cap => holConj (holEq (Structures_A.cap_of obj b) (some cap))
      (holNot (holEq cap Structures_A.cap.NullCap))))) = false
  apply Bool.eq_false_iff.mpr
  simp only [ne_eq, holEx_eq_true, holConj_eq_true, holEq_eq_true, holNot_eq_true, not_exists, not_and, not_not]
  intro obj hobj cap hcap
  unfold Init_A.init_kheap at hobj
  simp only [holFunUpd, Function.update] at hobj
  split_ifs at hobj with h1 h2 h3
  · subst h1; cases hobj; simp [Structures_A.cap_of, Structures_A.case_kernel_object] at hcap
  · subst h2; cases hobj; simp [Structures_A.cap_of, Structures_A.case_kernel_object] at hcap
  · subst h3; cases hobj
    simp only [Structures_A.cap_of, Structures_A.case_kernel_object,
      Structures_A.tcb_cnode_map, holFunUpd, Function.update] at hcap
    split_ifs at hcap <;> (try subst_vars) <;> cases hcap <;> rfl
  · by_cases hx : holEx (fun irq : BitVec 9 => holEq (HolAdd.addVal Init_A.init_irq_node_ptr
        (holWordShiftl (holUcast (w := 64) irq) Arch_Structs_A.cte_level_bits)) a) = true
    · rw [hx, holIf_true] at hobj
      cases hobj
      simp only [Structures_A.cap_of, Structures_A.case_kernel_object,
        Retype_A.empty_cnode, holIf] at hcap
      split_ifs at hcap; simp_all
    · have hxF : holEx (fun irq : BitVec 9 => holEq (HolAdd.addVal Init_A.init_irq_node_ptr
          (holWordShiftl (holUcast (w := 64) irq) Arch_Structs_A.cte_level_bits)) a) = false :=
        Bool.eq_false_iff.mpr hx
      rw [hxF, holIf_false] at hobj; cases hobj

theorem initIoc_eq (slot : CslotPtr) : Fl4SpecA64.initIoc slot = Init_A.init_ioc slot := by
  rw [initIoc_eq_false, initIoc_hol_eq_false]

/-- All non-`kheap` fields of `Fl4SpecA64.initASt` agree exactly with `Init_A.init_A_st`
(including `interruptIrqNode` and `interruptStates` on all 9-bit `l4v` IRQs). -/
theorem initASt_fields_agree {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH]
    [StateExt ZL] :
    let sH : Structures_A.state ZH := Init_A.init_A_st
    let sL : State ZL := Fl4SpecA64.initASt
    sL.cdt = sH.cdt ∧
    sL.isOriginalCap = sH.is_original_cap ∧
    sL.curThread = sH.cur_thread ∧
    sL.idleThread = sH.idle_thread ∧
    sL.consumedTime = sH.consumed_time ∧
    sL.curTime = sH.cur_time ∧
    sL.curSc = sH.cur_sc ∧
    sL.reprogramTimer = sH.reprogram_timer ∧
    sL.schedulerAction = embSchedulerAction sH.scheduler_action ∧
    sL.domainList = sH.domain_list ∧
    sL.domainIndex = sH.domain_index ∧
    sL.domainStartIndex = sH.domain_start_index ∧
    sL.curDomain = sH.cur_domain ∧
    sL.domainTime = sH.domain_time ∧
    sL.readyQueues = sH.ready_queues ∧
    sL.releaseQueue = sH.release_queue ∧
    (∀ irq : BitVec 9, sL.interruptIrqNode (embIrq irq) = sH.interrupt_irq_node irq) ∧
    (∀ irq : BitVec 9, sL.interruptStates (embIrq irq) = embIrqState (sH.interrupt_states irq)) ∧
    sL.archState = embArchState sH.arch_state := by
  refine ⟨rfl, funext initIoc_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ?_, fun _ => rfl, initArchState_eq⟩
  intro irq
  apply BitVec.eq_of_toNat_eq
  have h1 := irqSlot_val (embIrq irq)
  have h2 := irqSlot9_val irq
  have h3 : (embIrq irq).toNat = irq.toNat :=
    (BitVec.toNat_setWidth 13 irq).trans (Nat.mod_eq_of_lt (by have := irq.isLt; omega))
  rw [h3] at h1
  exact h1.trans h2.symm

end
end L4vRefA64.Equiv.Init
