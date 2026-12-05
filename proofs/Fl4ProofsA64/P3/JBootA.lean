/-
P3 (aarch64, A64-P3 S3 gens 1–2): **the early non-vacuity witness `jbootA`**: `JAtZAX` (the joint relation with its
three extension records) and `SInvXA` hold **jointly**, at `nc` cores (`0 < nc ≤ 128`), at the pair

* implementation: any `LawfulStore` state `s` whose words are A64-Boot's `w0` (`BootWordsA`, below), and
* abstract: **`bootSA kb ib nc now mt`**, l4v's `init_A_st` (`Fl4SpecA64.initASt`) with the heap laid out as FL4's boot
  (`bootKA`: core `c`'s idle TCB at `ib + 8192 c`, its idle SC at `+ 4096`; core 0's idle SC named
  `idle_sc_ptr`, `scRenA`; gen 3: the IRQ node's 5376 empty one-slot CNodes at `kb + 43232 + 32 i`, and
  `interrupt_irq_node` naming them, `irqNodeOfA`), with `m = bootMA ib nc` (core 0's view, each core's idle thread
  and SC, each idle TCB's affinity its core). Gen 30: each idle SC carries FL4's two boot refills `(now, mt), (now, 0)`
  (`idleScObjA now mt`, `configure_sched_context`), so `bootSA` takes the boot time slice `mt`.

So the relation is not vacuous at FL4's boot layout **with any number of cores**, unlike x86's (jboot gen 6:
`idle2_not_sinvX`, two idle TCBs against x86's `OnlyIdle`). `initASt` itself is not used as the abstract state for
the reason x86 found (JBootInitA `initASt_not_jAtZ`: l4v's fixed `idle_thread_ptr` is not FL4's idle TCB); `bootSA`
keeps every other field of `initASt`.

**Plugged into A64-Boot's `w0`** (gen 2, after `par/a64-boot` was merged): `P3/JBootW0A` proves `BootWordsA` at
`bootS kb ib nc r now mt` from `bootM`'s word lemmas and `BootLayA` from `BootLay` (with the distance from
`idle_sc_ptr`), so `jbootA_w0` / `jbootA_w0_ex` state the witness at the concrete `w0`. `w1` (post-`create_root_task`)
needs the CNode, untyped and VSpace rows of S4 and is not attempted.

Named premises of `jbootA`:
* `hW : BootWordsA st s ib now nc` **[J]** — the boot state's words (discharged by A64-Boot's `w0`, above);
* `hL : BootLayA ib nc` **[J]** — the idle area's layout (A64-Boot's `BootLay`, plus `scOff`); the block's layout
  `BootKsA kb ib nc` [J] is the field `hW.ks` (gen 3);
* `hAR : AR a (bootZA ib nc).hw` **[P]** — the platform's hardware root at boot is related to l4v's global user
  VSpace (`init_arch_state`'s `arm_us_global_vspace`, no ASID: `bootHwA`; the arch relation is a parameter).

Covered since gen 3: the IRQ node (`th`'s one-slot CNodes, `PlaceA.irq`, `IrqRelA` with every IRQ inactive); gen 4:
`SInvXA.irqN` (`boot_specIrq`: 5376 empty one-slot CNodes, none above, every cap null; `boot_sinvXA` now takes the
block's layout `hK`). Not
covered (S4): the global page table, the root task (`w1`).
-/
import Fl4ProofsA64.P3.JointA
import Fl4ProofsA64.P3.SInvXA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The boot layout -/

/-- Core `c`'s idle TCB (`idle_base + 8192 c`, A64-Boot's IdleArea). -/
def idleTA (ib : U64) (c : Nat) : U64 := ⟨ib.bv + BitVec.ofNat 64 (8192 * c)⟩

/-- Core `c`'s idle SC (`idle_base + 8192 c + 4096`). -/
def idleSA (ib : U64) (c : Nat) : U64 := ⟨ib.bv + BitVec.ofNat 64 (8192 * c + 4096)⟩

/-- `idle_sc_ptr` as a number (`pptr_base + 0x3000`, `pptr_base = 2^39`). -/
theorem idleScPtr_toNat : Fl4SpecA64.idleScPtr.toNat = 549755826176 := by decide

/-- **The idle area's layout** [J] (A64-Boot's `BootLay` for the idle area, and `scOff`: the area misses the FL4
pointer l4v's `idle_sc_ptr` names, `fl4Ptr idle_sc_ptr = 0xffff_8000_0000_3000`; gen 12: was `idle_sc_ptr` itself
under the identity naming). -/
structure BootLayA (ib : U64) (nc : Nat) : Prop where
  al : ib.val % 4096 = 0
  pos : 0 < ib.val
  nc0 : 0 < nc
  nc128 : nc ≤ 128
  fit : ib.val + nc * 8192 ≤ 2 ^ 64
  scOff : 18446603336221208576 < ib.val ∨ ib.val + nc * 8192 ≤ 18446603336221208576

/-- (gen 3) **The kernel-state block's layout at boot** [J] (A64-Boot's `BootLay` for the block: it fits, misses the
idle area, is 32-aligned, and misses the FL4 pointer of l4v's `idle_sc_ptr` (gen 12, as `BootLayA.scOff`), so the IRQ node's CNodes are not renamed away). -/
structure BootKsA (kb ib : U64) (nc : Nat) : Prop where
  fit : kb.val + ksSizeA ≤ 2 ^ 64
  apart : ib.val + nc * 8192 ≤ kb.val ∨ kb.val + ksSizeA ≤ ib.val
  al : kb.val % 32 = 0
  scOff : 18446603336221208576 < kb.val ∨ kb.val + ksSizeA ≤ 18446603336221208576

/-- `BootLayA` at A64-Boot's `boot_witness` constants (`ib = PPTR_BASE + 2^31`, 128 cores). -/
theorem bootLayA_ex : BootLayA 18446603338368679936#u64 128 := ⟨by decide, by decide, by decide, by decide, by decide,
  Or.inl (by decide)⟩

section lay
variable {ib : U64} {nc : Nat} (hL : BootLayA ib nc)
include hL

theorem idleTA_val {c : Nat} (hc : c < nc) : (idleTA ib c).val = ib.val + 8192 * c := by
  have hf := hL.fit
  show (ib.bv + BitVec.ofNat 64 (8192 * c)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : ib.bv.toNat = ib.val := rfl
  omega

theorem idleSA_val {c : Nat} (hc : c < nc) : (idleSA ib c).val = ib.val + 8192 * c + 4096 := by
  have hf := hL.fit
  show (ib.bv + BitVec.ofNat 64 (8192 * c + 4096)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : ib.bv.toNat = ib.val := rfl
  omega

theorem idleTA_inj {c d : Nat} (hc : c < nc) (hd : d < nc) (h : specPtr (idleTA ib c) = specPtr (idleTA ib d)) :
    c = d := by
  have e := congrArg UScalar.val (specPtr_inj h)
  have h1 := idleTA_val hL hc
  have h2 := idleTA_val hL hd
  have : (idleTA ib c).val = (idleTA ib d).val := e
  omega

theorem idleSA_inj {c d : Nat} (hc : c < nc) (hd : d < nc) (h : specPtr (idleSA ib c) = specPtr (idleSA ib d)) :
    c = d := by
  have e := congrArg UScalar.val (specPtr_inj h)
  have h1 := idleSA_val hL hc
  have h2 := idleSA_val hL hd
  have : (idleSA ib c).val = (idleSA ib d).val := e
  omega

theorem idleSA_ne_TA {c d : Nat} (hc : c < nc) (hd : d < nc) : specPtr (idleSA ib c) ≠ specPtr (idleTA ib d) := by
  intro h
  have e := congrArg UScalar.val (specPtr_inj h)
  have h1 := idleSA_val hL hc
  have h2 := idleTA_val hL hd
  have : (idleSA ib c).val = (idleTA ib d).val := e
  omega

theorem idleTA_ne_sc {c : Nat} (hc : c < nc) : specPtr (idleTA ib c) ≠ Fl4SpecA64.idleScPtr := by
  intro h
  have h1 := idleTA_val hL hc
  have : (idleTA ib c).val = 18446603336221208576 := specPtr_eq_idleSc.1 h
  have := hL.scOff
  omega

theorem idleSA_ne_sc {c : Nat} (hc : c < nc) : specPtr (idleSA ib c) ≠ Fl4SpecA64.idleScPtr := by
  intro h
  have h1 := idleSA_val hL hc
  have : (idleSA ib c).val = 18446603336221208576 := specPtr_eq_idleSc.1 h
  have := hL.scOff
  omega

theorem idleTA_ne0 {c : Nat} (hc : c < nc) : idleTA ib c ≠ 0#u64 := by
  intro h
  have h1 := congrArg UScalar.val h
  rw [idleTA_val hL hc] at h1
  have h2 := hL.pos
  have h3 : (0#u64 : U64).val = 0 := rfl
  omega

theorem idleSA_ne0 {c : Nat} (hc : c < nc) : idleSA ib c ≠ 0#u64 := by
  intro h
  have h1 := congrArg UScalar.val h
  rw [idleSA_val hL hc] at h1
  have h3 : (0#u64 : U64).val = 0 := rfl
  omega

end lay

/-- `SA` is `TA + 4096` (modular, no premise). -/
theorem idleTA_addR (ib : U64) (c : Nat) : (⟨(idleTA ib c).bv + 4096#64⟩ : U64) = idleSA ib c := by
  apply UScalar.eq_of_val_eq
  show ((ib.bv + BitVec.ofNat 64 (8192 * c)) + 4096#64).toNat = (ib.bv + BitVec.ofNat 64 (8192 * c + 4096)).toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- (gen 12) `TA + 4096` is `SA` at the spec names (modular, no premise). -/
theorem idleTA_add (ib : U64) (c : Nat) : fl4Ptr (specPtr (idleTA ib c) + 4096#64) = idleSA ib c := by
  rw [show specPtr (idleTA ib c) + 4096#64 = specPtr ⟨(idleTA ib c).bv + 4096#64⟩ from (specPtr_mk_add _ _).symm,
    fl4Ptr_specPtr]
  exact idleTA_addR ib c

/-- (gen 12) `SA - 4096` is `TA` at the spec names (modular, no premise). -/
theorem idleSA_sub (ib : U64) (c : Nat) : specPtr (idleSA ib c) - 4096#64 = specPtr (idleTA ib c) := by
  rw [← idleTA_addR, specPtr_mk_add]; exact BitVec.add_sub_cancel _ _

/-! ## The boot ghosts and abstract state -/

/-- The idle TCBs. -/
def bootTA (ib : U64) (nc : Nat) : Set U64 := {t | ∃ c < nc, t = idleTA ib c}

/-- The idle SCs. -/
def bootCA (ib : U64) (nc : Nat) : Set U64 := {x | ∃ c < nc, x = idleSA ib c}

/-- The typed heap at boot: the idle TCBs and (gen 3) the 5376 one-slot IRQ-node CNodes of the block at `kb`. -/
def bootThA (kb ib : U64) (nc : Nat) : TypedHeapA := fun p =>
  if p ∈ bootTA ib nc then some .tcb else if IrqNodeA kb p then some (.cnode 0) else none

/-- The multi-core state at boot, core 0's view. -/
def bootMA (ib : U64) (nc : Nat) : Fl4SpecA64.McState where
  curCore := 0
  idleThreadOf c := specPtr (idleTA ib c)
  idleScOf c := specPtr (idleSA ib c)
  tcbAffinity p := if h : ∃ c, c < nc ∧ p = (specPtr (idleTA ib c)) then some (Classical.choose h) else none

/-- The hardware root at boot: l4v's global user VSpace (`init_arch_state`), no ASID. -/
def bootHwA : HwRootA := ⟨(Fl4SpecA64.initASt (Z := Unit)).archState.armUsGlobalVspace, none⟩

/-- The ghost sets at boot (the IRQ node's CNodes only, no CDT edge, no VCPU, no FL4 root; each core runs its idle
thread on its idle SC). -/
def bootZA (kb ib : U64) (nc : Nat) : XSetsA :=
  ⟨bootThA kb ib nc, ⟨[], fun _ => none⟩, bootTA ib nc, bootCA ib nc, {c | c.val < nc}, ∅, ∅, ∅,
    fun c => (specPtr (idleTA ib c)), fun c => scRenA (bootMA ib nc) (idleSA ib c), bootHwA,
    fun _ _ => [], fun _ => [], ∅, ∅, fun _ => 0, ∅, fun _ => 0⟩

/-- An idle TCB: l4v's `init_kheap` idle TCB (`default_tcb` in `IdleThreadState`) with its SC. -/
def idleTcbA (sc : Fl4SpecA64.ObjRef) : Fl4SpecA64.Tcb :=
  { Fl4SpecA64.defaultTcb 0 with tcbState := .idleThreadState, tcbSchedContext := some sc }

/-- An idle SC bound to `t` (gen 3: `sc_refill_max` 2, FL4's `REFILL_MAX` at boot; gen 30: FL4's two boot refills
`(now, mt), (now, 0)`, `configure_sched_context` → `refill_new` at period 0 + `maybe_add_empty_tail`). -/
def idleScObjA (now mt : U64) (t : Fl4SpecA64.ObjRef) : Fl4SpecA64.SchedContext :=
  { Fl4SpecA64.defaultSchedContext with scTcb := some t, scRefills := [⟨now.bv, mt.bv⟩, ⟨now.bv, 0⟩], scRefillMax := 2 }

/-- **The boot heap** (module docstring): the idle TCBs and SCs and (gen 3) the IRQ node's empty one-slot CNodes. -/
def bootKA (kb ib : U64) (nc : Nat) (now mt : U64) : Fl4SpecA64.KHeap := fun p =>
  if p = Fl4SpecA64.idleScPtr then some (.schedContext (idleScObjA now mt (specPtr (idleTA ib 0))) 0)
  else if ∃ c, c < nc ∧ p = (specPtr (idleTA ib c)) then some (.tcb (idleTcbA (scRenA (bootMA ib nc) (fl4Ptr (p + 4096#64)))))
  else if ∃ c, 0 < c ∧ c < nc ∧ p = (specPtr (idleSA ib c)) then some (.schedContext (idleScObjA now mt (p - 4096#64)) 0)
  else if ∃ q, IrqNodeA kb q ∧ p = (specPtr q) then some (.cnode 0 (Fl4SpecA64.emptyCnode 0))
  else none

/-- (gen 3) The spec's IRQ node at boot: IRQ `irq`'s slot is FL4's `kb + 43232 + 32 irq` (`irqSlotA`). -/
def irqNodeOfA (kb : U64) (irq : Fl4SpecA64.Irq) : Fl4SpecA64.ObjRef :=
  specPtr (irqSlotA kb ⟨BitVec.ofNat 64 irq.toNat⟩)

/-- **The abstract boot state** (module docstring): `initASt` with FL4's boot heap, idle thread and (gen 3) IRQ
node. -/
def bootSA (kb ib : U64) (nc : Nat) (now mt : U64) : Fl4SpecA64.State Unit :=
  { Fl4SpecA64.initASt (Z := Unit) with
    kheap := bootKA kb ib nc now mt,
    isOriginalCap := fun _ => false,
    curThread := (specPtr (idleTA ib 0)),
    idleThread := (specPtr (idleTA ib 0)),
    curTime := now.bv,
    reprogramTimer := true,
    domainTime := 72057594037927935#64,
    interruptIrqNode := irqNodeOfA kb,
    -- boot has read the counter at `now`
    machineState := { (Fl4SpecA64.initASt (Z := Unit)).machineState with lastMachineTime := now.bv } }

/-- The boot state's heap is `bootKA`. -/
theorem bootSA_kheap (kb ib : U64) (nc : Nat) (now mt : U64) : (bootSA kb ib nc now mt).kheap = bootKA kb ib nc now mt := rfl

theorem idleScObjA_tcb {now mt : U64} (t : Fl4SpecA64.ObjRef) : (idleScObjA now mt t).scTcb = some t := rfl

/-! ## The boot words -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The words of the boot state the relation reads** [J] (module docstring: A64-Boot's `w0` writes each). -/
structure BootWordsA (st : machine.Store S) [L : LawfulStore st] (s : S) (kb ib now : U64) (nc : Nat) : Prop where
  cpu : L.cpu s = 0#u64
  /-- (gen 3) The block is at `kb`, laid out as `BootKsA`. -/
  ksb : L.ksb s = kb
  ks : BootKsA kb ib nc
  idleT : ∀ c : U64, c.val < nc → L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) = idleTA ib c.val
  idleS : ∀ c : U64, c.val < nc → L.mem s (L.nodeAt s c layout.node.IDLE_SC) = idleSA ib c.val
  curT : ∀ c : U64, c.val < nc → L.mem s (L.nodeAt s c layout.node.CUR_THREAD) = idleTA ib c.val
  curS : ∀ c : U64, c.val < nc → L.mem s (L.nodeAt s c layout.node.CUR_SC) = idleSA ib c.val
  act : L.mem s (L.nodeAt s 0#u64 layout.node.SCHED_ACTION) = 0#u64
  time : L.mem s (L.nodeAt s 0#u64 layout.node.CUR_TIME) = now
  tst : ∀ c < nc, L.mem s (stA (idleTA ib c)) = 7#u64
  aff : ∀ c < nc, (L.mem s (affA (idleTA ib c))).val = c
  tsc : ∀ c < nc, L.mem s (scA (idleTA ib c)) = idleSA ib c
  vcpu : ∀ c < nc, L.mem s (wa (idleTA ib c) 3664#u64) = 0#u64
  runV : ∀ c < nc, L.mem s (runVcpuA (idleTA ib c)) = 0#u64
  null : ∀ c < nc, ∀ i < tcbSlotsA, capAtA (L.mem s) (slotAddrA (specPtr (idleTA ib c)) (BitVec.ofNat 64 i)) = .Null
  rev : ∀ c < nc, ∀ i < tcbSlotsA, revA (L.mem s) (slotAddrA (specPtr (idleTA ib c)) (BitVec.ofNat 64 i)) = false
  scTcb : ∀ c < nc, L.mem s (wa (idleSA ib c) 24#u64) = idleTA ib c
  /-- (gen 3) The IRQ state words are `IRQ_INACTIVE` and the IRQ node's slots are null with the revocable bit clear
  (the cleared block). -/
  irqSt : ∀ i : U64, i.val < 5376 → L.mem s (irqWordA kb i) = 0#u64
  irqNull : ∀ i : U64, i.val < 5376 → capAtA (L.mem s) (irqSlotA kb i) = .Null
  irqRev : ∀ i : U64, i.val < 5376 → revA (L.mem s) (irqSlotA kb i) = false
  /-- (gen 3, `SchedRestA`) Core 0's `CONSUMED` = 0 and `REPROGRAM` = 1, `CUR_DOMAIN` = 0, `DOMAIN_TIME` =
  `2^56 - 1`, each idle TCB's `PRIO` / `DOMAIN` = 0, each idle SC's `REFILL_MAX` = 2. -/
  cons : L.mem s (L.nodeAt s 0#u64 layout.node.CONSUMED) = 0#u64
  repr : L.mem s (L.nodeAt s 0#u64 layout.node.REPROGRAM) = 1#u64
  curD : L.mem s (wa kb 8#u64) = 0#u64
  domT : L.mem s (wa kb 16#u64) = 72057594037927935#u64
  prio : ∀ c < nc, L.mem s (prioA (idleTA ib c)) = 0#u64
  dom : ∀ c < nc, L.mem s (domA (idleTA ib c)) = 0#u64
  rmax : ∀ c < nc, L.mem s (wa (idleSA ib c) 72#u64) = 2#u64
  /-- (gen 12, `VsRelA`) The ASID table is empty (A64-Boot's cleared block past the nodes). -/
  asid : ∀ hi : U64, hi.val < 128 → L.mem s (atAF kb hi) = 0#u64

end

/-! ## Facts of the boot state -/

/-- Every one of an idle TCB's seven slots is a null cap. -/
theorem idleTcbA_slot (sc : Fl4SpecA64.ObjRef) {i : Nat} (hi : i < tcbSlotsA) :
    Fl4SpecA64.tcbCnodeMap (idleTcbA sc) (Fl4SpecA64.tcbCnodeIndex i) = some .nullCap := by
  unfold tcbSlotsA at hi
  interval_cases i <;>
    simp [Fl4SpecA64.tcbCnodeMap, Function.update_apply, tcbIdx_eq, Fl4SpecA64.tcbStage2Slot,
      Fl4SpecA64.tcbHighVSpaceSlot, idleTcbA, Fl4SpecA64.defaultTcb, Fl4SpecA64.ExtTcb.default]

/-- (gen 3) A one-slot CNode's slot is the CNode. -/
theorem slotAddrA_zero (p : U64) : slotAddrA (specPtr p) (BitVec.ofNat 64 0) = p := by
  rw [slotAddrA_sp]
  apply UScalar.eq_of_val_eq
  show (p.bv + BitVec.ofNat 64 0 * 32#64).toNat = p.bv.toNat
  simp

theorem slotAddrA_nil (p : U64) : slotAddrA (specPtr p) (Fl4SpecA64.ofBl ([] : List Bool)) = p := slotAddrA_zero p

/-- An empty CNode is well formed. -/
theorem emptyCnode_wf (n : Nat) : Fl4SpecA64.wellFormedCnodeN n (Fl4SpecA64.emptyCnode n) := by
  unfold Fl4SpecA64.wellFormedCnodeN Fl4SpecA64.dom Fl4SpecA64.emptyCnode
  ext x; by_cases h : x.length = n <;> simp [h]

section ks
variable {kb ib now mt : U64} {nc : Nat} (hL : BootLayA ib nc) (hK : BootKsA kb ib nc)
include hK

/-- An IRQ-node slot by value. -/
theorem irqN_val {q : U64} (h : IrqNodeA kb q) : ∃ i : U64, i.val < 5376 ∧ q.val = kb.val + 43232 + 32 * i.val := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, hi, irqSlotA_val hK.fit hi⟩

theorem irqN_ne_sc {q : U64} (h : IrqNodeA kb q) : specPtr q ≠ Fl4SpecA64.idleScPtr := by
  intro e
  have : q.val = 18446603336221208576 := specPtr_eq_idleSc.1 e
  obtain ⟨i, hi, hv⟩ := irqN_val hK h
  have := hK.scOff
  have hf : ksSizeA = 788736 := rfl
  omega

include hL

theorem irqN_ne_TA {q : U64} (h : IrqNodeA kb q) {c : Nat} (hc : c < nc) : specPtr q ≠ specPtr (idleTA ib c) := by
  intro e
  have e' : q.val = (idleTA ib c).val := congrArg UScalar.val (specPtr_inj e)
  rw [idleTA_val hL hc] at e'
  obtain ⟨i, hi, hv⟩ := irqN_val hK h
  have := hK.apart
  have hf : ksSizeA = 788736 := rfl
  omega

theorem irqN_ne_SA {q : U64} (h : IrqNodeA kb q) {c : Nat} (hc : c < nc) : specPtr q ≠ specPtr (idleSA ib c) := by
  intro e
  have e' : q.val = (idleSA ib c).val := congrArg UScalar.val (specPtr_inj e)
  rw [idleSA_val hL hc] at e'
  obtain ⟨i, hi, hv⟩ := irqN_val hK h
  have := hK.apart
  have hf : ksSizeA = 788736 := rfl
  omega

theorem irqN_notT {q : U64} (h : IrqNodeA kb q) : q ∉ bootTA ib nc := by
  rintro ⟨c, hc, rfl⟩; exact irqN_ne_TA hL hK h hc rfl

/-- **Where a boot object lies** (gen 3): an idle TCB, or an IRQ-node slot. -/
theorem bootTh_loc {p : U64} {k : ObjKindA} (h : bootThA kb ib nc p = some k) :
    (∃ c < nc, p = idleTA ib c ∧ p.val = ib.val + 8192 * c ∧ k = .tcb ∧ k.size = 4096) ∨
      (IrqNodeA kb p ∧ ∃ i : U64, i.val < 5376 ∧ p.val = kb.val + 43232 + 32 * i.val ∧ k = .cnode 0 ∧
        k.size = 32) := by
  unfold bootThA at h
  split_ifs at h with h1 h2
  · cases h
    obtain ⟨c, hc, rfl⟩ := h1
    exact Or.inl ⟨c, hc, rfl, idleTA_val hL hc, rfl, rfl⟩
  · cases h
    obtain ⟨i, hi, hv⟩ := irqN_val hK h2
    exact Or.inr ⟨h2, i, hi, hv, rfl, rfl⟩

theorem bootThA_tcb {p : U64} (h : bootThA kb ib nc p = some .tcb) : p ∈ bootTA ib nc := by
  rcases bootTh_loc hL hK h with ⟨c, hc, rfl, -⟩ | ⟨-, -, -, -, e, -⟩
  · exact ⟨c, hc, rfl⟩
  · cases e

/-- The heap at an IRQ-node slot. -/
theorem bootKA_irq {q : U64} (h : IrqNodeA kb q) :
    bootKA kb ib nc now mt (specPtr q) = some (.cnode 0 (Fl4SpecA64.emptyCnode 0)) := by
  unfold bootKA
  rw [if_neg (irqN_ne_sc hK h), if_neg (fun ⟨c, hc, e⟩ => irqN_ne_TA hL hK h hc e),
    if_neg (fun ⟨c, _, hc, e⟩ => irqN_ne_SA hL hK h hc e), if_pos ⟨q, h, rfl⟩]

end ks

section heap
variable {kb ib now mt : U64} {nc : Nat} (hL : BootLayA ib nc)
include hL

/-- The heap at an idle TCB. -/
theorem bootKA_tcb {c : Nat} (hc : c < nc) :
    bootKA kb ib nc now mt (specPtr (idleTA ib c)) = some (.tcb (idleTcbA (scRenA (bootMA ib nc) (idleSA ib c)))) := by
  unfold bootKA
  rw [if_neg (idleTA_ne_sc hL hc), if_pos ⟨c, hc, rfl⟩, idleTA_add]

/-- The heap at `idle_sc_ptr`. -/
theorem bootKA_sc0 : bootKA kb ib nc now mt Fl4SpecA64.idleScPtr = some (.schedContext (idleScObjA now mt (specPtr (idleTA ib 0))) 0) := by
  unfold bootKA; rw [if_pos rfl]

/-- The heap at another core's idle SC. -/
theorem bootKA_sc {c : Nat} (h0 : 0 < c) (hc : c < nc) :
    bootKA kb ib nc now mt (specPtr (idleSA ib c)) = some (.schedContext (idleScObjA now mt (specPtr (idleTA ib c))) 0) := by
  unfold bootKA
  rw [if_neg (idleSA_ne_sc hL hc), if_neg, if_pos ⟨c, h0, hc, rfl⟩, idleSA_sub]
  rintro ⟨d, hd, e⟩; exact idleSA_ne_TA hL hc hd e

/-- What the heap holds: idle TCBs, idle SCs and (gen 3) empty one-slot CNodes. -/
theorem bootKA_cases {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject} (h : bootKA kb ib nc now mt p = some ko) :
    (∃ c < nc, p = (specPtr (idleTA ib c)) ∧ ∃ sc, ko = .tcb (idleTcbA sc)) ∨ (∃ t, ko = .schedContext (idleScObjA now mt t) 0) ∨
      ko = .cnode 0 (Fl4SpecA64.emptyCnode 0) := by
  unfold bootKA at h
  split_ifs at h with h1 h2 h3 h4
  · cases h; exact Or.inr (Or.inl ⟨_, rfl⟩)
  · cases h; obtain ⟨c, hc, e⟩ := h2; exact Or.inl ⟨c, hc, e, _, rfl⟩
  · cases h; exact Or.inr (Or.inl ⟨_, rfl⟩)
  · cases h; exact Or.inr (Or.inr rfl)

/-- `bootKA_cases` at the boot state. -/
theorem bootSA_cases {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject}
    (h : (bootSA kb ib nc now mt).kheap p = some ko) :
    (∃ c < nc, p = (specPtr (idleTA ib c)) ∧ ∃ sc, ko = .tcb (idleTcbA sc)) ∨ (∃ t, ko = .schedContext (idleScObjA now mt t) 0) ∨
      ko = .cnode 0 (Fl4SpecA64.emptyCnode 0) := by
  rw [bootSA_kheap] at h; exact bootKA_cases hL h

/-- The affinity of core `c`'s idle TCB is `c`. -/
theorem bootMA_aff {c : Nat} (hc : c < nc) : (bootMA ib nc).tcbAffinity (specPtr (idleTA ib c)) = some c := by
  have h : ∃ d, d < nc ∧ (specPtr (idleTA ib c)) = (specPtr (idleTA ib d)) := ⟨c, hc, rfl⟩
  show (if h : _ then _ else _) = _
  rw [dif_pos h]
  obtain ⟨hd, e⟩ := Classical.choose_spec h
  exact congrArg some (idleTA_inj hL hd hc e.symm)

/-- The renamed name of core `c`'s idle SC: `idle_sc_ptr` for core 0, its address otherwise. -/
theorem bootRen0 : scRenA (bootMA ib nc) (idleSA ib 0) = Fl4SpecA64.idleScPtr := if_pos rfl

theorem bootRen {c : Nat} (h0 : 0 < c) (hc : c < nc) : scRenA (bootMA ib nc) (idleSA ib c) = (specPtr (idleSA ib c)) :=
  if_neg fun e => absurd (idleSA_inj hL hc hL.nc0 e) (by omega)

end heap

/-! ## The IRQ node at boot (gen 4) -/

/-- An IRQ-node slot by value, for any 13-bit IRQ (`irqSlotA_val` beyond FL4's 5376). -/
theorem irqSlotA_val13 {kb i : U64} (hf : kb.val + ksSizeA ≤ 2 ^ 64) (hi : i.val < 8192) :
    (irqSlotA kb i).val = kb.val + 43232 + 32 * i.val := by
  unfold irqSlotA
  unfold ksSizeA at hf
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  omega

/-- A spec IRQ as an FL4 IRQ number. -/
theorem irqU_val (i : Fl4SpecA64.Irq) : (⟨BitVec.ofNat 64 i.toNat⟩ : U64).val = i.toNat := by
  show (BitVec.ofNat 64 i.toNat).toNat = i.toNat
  have h := i.isLt
  have e : (2 : Nat) ^ Fl4SpecA64.irqLen = 8192 := rfl
  rw [e] at h
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (by decide))

theorem irqU_lt (i : Fl4SpecA64.Irq) : i.toNat < 8192 := by
  have h := i.isLt
  have e : (2 : Nat) ^ Fl4SpecA64.irqLen = 8192 := rfl
  rwa [e] at h

section irq
variable {kb ib now mt : U64} {nc : Nat} (hL : BootLayA ib nc) (hK : BootKsA kb ib nc)
include hL hK

/-- The boot IRQ node by value (gen 12: of the FL4 pointer it names). -/
theorem irqNodeOfA_val (i : Fl4SpecA64.Irq) : (fl4Ptr (irqNodeOfA kb i)).val = kb.val + 43232 + 32 * i.toNat := by
  unfold irqNodeOfA; rw [fl4Ptr_specPtr]
  have := irqSlotA_val13 (i := ⟨BitVec.ofNat 64 i.toNat⟩) hK.fit (by rw [irqU_val]; exact irqU_lt i)
  rw [irqU_val] at this
  exact this

/-- Every cap of the boot heap is null. -/
theorem bootKA_null {p : Fl4SpecA64.ObjRef} {o : Fl4SpecA64.KernelObject} {b : List Bool} {a : Fl4SpecA64.Cap}
    (h : bootKA kb ib nc now mt p = some o) (hb : Fl4SpecA64.capOf o b = some a) : a = .nullCap := by
  rcases bootKA_cases hL h with ⟨_, _, _, sc, rfl⟩ | ⟨t, rfl⟩ | rfl
  · simp only [Fl4SpecA64.capOf, Fl4SpecA64.tcbCnodeMap, Function.update_apply] at hb
    split_ifs at hb <;> (cases hb <;> simp [idleTcbA, Fl4SpecA64.defaultTcb, Fl4SpecA64.ExtTcb.default])
  · simp [Fl4SpecA64.capOf] at hb
  · simp only [Fl4SpecA64.capOf, Fl4SpecA64.emptyCnode] at hb
    split_ifs at hb <;> cases hb <;> rfl

/-- (gen 4) **`SpecIrqA` at boot**: 5376 empty one-slot CNodes at FL4's IRQ node, none above, every cap null. -/
theorem boot_specIrq : SpecIrqA (bootSA kb ib nc now mt) where
  node := by
    refine ⟨⟨fun i j hi hj e => ?_, fun irq hi => ?_⟩, fun irq hi n hc => ?_⟩
    · have e' : (fl4Ptr (irqNodeOfA kb i)).val = (fl4Ptr (irqNodeOfA kb j)).val :=
        congrArg (fun x => (fl4Ptr x).val) e
      rw [irqNodeOfA_val hL hK, irqNodeOfA_val hL hK] at e'
      exact BitVec.eq_of_toNat_eq (by omega)
    · refine ⟨_, bootKA_irq hL hK ⟨⟨BitVec.ofNat 64 irq.toNat⟩, by rw [irqU_val]; exact hi, rfl⟩, emptyCnode_wf 0⟩
    · obtain ⟨cs, e, -⟩ := hc
      change bootKA kb ib nc now mt (irqNodeOfA kb irq) = _ at e
      unfold bootKA at e
      split_ifs at e with h1 h2 h3 h4
      · cases e
      · cases e
      · cases e
      · obtain ⟨q, ⟨j, hj, rfl⟩, hq⟩ := h4
        have e' : (fl4Ptr (irqNodeOfA kb irq)).val = (irqSlotA kb j).val := by rw [hq, fl4Ptr_specPtr]
        rw [irqNodeOfA_val hL hK, irqSlotA_val hK.fit hj] at e'
        have : Fl4SpecA64.fl4IrqCount = 5376 := rfl
        omega
  slot irq hi o b a ho hb := by
    have e2 : bootKA kb ib nc now mt (irqNodeOfA kb irq) = some (.cnode 0 (Fl4SpecA64.emptyCnode 0)) :=
      bootKA_irq hL hK ⟨⟨BitVec.ofNat 64 irq.toNat⟩, by rw [irqU_val]; exact hi, rfl⟩
    change bootKA kb ib nc now mt (irqNodeOfA kb irq) = some o at ho
    rw [e2] at ho
    cases ho
    exact Or.inl (bootKA_null hL hK e2 hb)
  ref p o b a ho hb := by
    rw [bootKA_null hL hK ho hb]
    rintro ⟨_, _, _, _, e⟩
    cases e

end irq

/-! ## The witness -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {kb ib now mt : U64} {nc : Nat} {s : S}

/-- The boot slots are null: the idle TCBs' and (gen 3) the IRQ node's. -/
theorem boot_null (hL : BootLayA ib nc) (hW : BootWordsA st s kb ib now nc) {y : U64}
    (hy : IsSlotA (bootThA kb ib nc) y) : capAtA (L.mem s) y = .Null := by
  obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
  · rcases bootTh_loc hL hW.ks hr with ⟨-, -, -, -, e, -⟩ | ⟨hn, -, -, -, e, -⟩
    · cases e
    · cases e
      obtain rfl : i = 0 := by simpa using hi
      rw [slotAddrA_zero]
      obtain ⟨j, hj, rfl⟩ := hn
      exact hW.irqNull j hj
  · obtain ⟨c, hc, rfl⟩ := bootThA_tcb hL hW.ks ht
    exact hW.null c hc i hi

/-- **`StateRelA` at boot.** -/
theorem boot_stateRel (hL : BootLayA ib nc) (hW : BootWordsA st s kb ib now nc) :
    StateRelA (bootThA kb ib nc) (L.mem s) (bootSA kb ib nc now mt) where
  cnode p r h := by
    rcases bootTh_loc hL hW.ks h with ⟨-, -, -, -, e, -⟩ | ⟨hn, -, -, -, e, -⟩
    · cases e
    · cases e
      refine ⟨_, bootKA_irq hL hW.ks hn, emptyCnode_wf 0, fun idx hl => ?_⟩
      obtain rfl : idx = [] := List.eq_nil_of_length_eq_zero hl
      refine ⟨.nullCap, by simp [Fl4SpecA64.emptyCnode], ?_⟩
      rw [slotAddrA_nil]
      obtain ⟨j, hj, rfl⟩ := hn
      rw [hW.irqNull j hj]; exact CapRelA.null
  tcb t h := by
    obtain ⟨c, hc, rfl⟩ := bootThA_tcb hL hW.ks h
    refine ⟨_, bootKA_tcb hL hc, fun i hi => ⟨.nullCap, idleTcbA_slot _ hi, ?_⟩⟩
    rw [hW.null c hc i hi]; exact CapRelA.null

/-- **`CdtRelA` at boot** (the empty ghost). -/
theorem boot_cdtRel (hL : BootLayA ib nc) (hW : BootWordsA st s kb ib now nc) :
    CdtRelA st (bootThA kb ib nc) s (bootSA kb ib nc now mt) ⟨[], fun _ => none⟩ := by
  refine CdtRelA.empty (fun y hy => boot_null hL hW hy) (fun _ => rfl) ?_
  rintro ⟨q, idx⟩ ⟨p, e1, hcn | ⟨ht, i, hi, e2⟩⟩
  · rcases bootTh_loc hL hW.ks hcn with ⟨-, -, -, -, e, -⟩ | ⟨hn, -, -, -, e, -⟩
    · cases e
    · have hl : idx.length = 0 := ObjKindA.cnode.inj e
      obtain rfl : idx = [] := List.eq_nil_of_length_eq_zero hl
      simp only at e1
      subst e1
      show false = revA (L.mem s) (slotAddrA (specPtr p) (Fl4SpecA64.ofBl []))
      rw [slotAddrA_nil]
      obtain ⟨j, hj, rfl⟩ := hn
      rw [hW.irqRev j hj]
  · obtain ⟨c, hc, rfl⟩ := bootThA_tcb hL hW.ks ht
    simp only at e1 e2
    subst e1 e2
    show false = revA (L.mem s) (slotAddrA (specPtr (idleTA ib c)) (Fl4SpecA64.ofBl (Fl4SpecA64.tcbCnodeIndex i)))
    rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega), hW.rev c hc i hi]

/-- The current core's node words at boot. -/
theorem boot_node0 (hW : BootWordsA st s kb ib now nc) (off : U64) :
    L.nodeAt s (L.cpu s) off = L.nodeAt s 0#u64 off := by
  rw [hW.cpu]

/-- The boot ghost's current SC of core `c`: its idle SC, renamed. -/
theorem bootZA_curSc (c : Nat) : (bootZA kb ib nc).curScOf c = scRenA (bootMA ib nc) (idleSA ib c) := by
  simp only [bootZA]

/-- **`SchedRelA` at boot.** -/
theorem boot_schedRel (hL : BootLayA ib nc) (hW : BootWordsA st s kb ib now nc) :
    SchedRelA (L := L) (bootTA ib nc) (bootCA ib nc) {c | c.val < nc} (bootZA kb ib nc).curOf (bootZA kb ib nc).curScOf s
      (bootSA kb ib nc now mt) (bootMA ib nc) where
  core := by rw [hW.cpu]; rfl
  cpuCs := by rw [hW.cpu]; exact hL.nc0
  curOfW c hc := by
    show specPtr (idleTA ib c.val) = _
    rw [hW.curT c hc]
  curScOfW c hc := by rw [bootZA_curSc, hW.curS c hc]
  cur := rfl
  csc := by rw [bootZA_curSc]; exact bootRen0 hL
  idle := by
    show specPtr (idleTA ib 0) = specPtr (L.mem s (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD))
    rw [boot_node0 hW, hW.idleT 0#u64 hL.nc0]; rfl
  idleOf c hc := by rw [hW.idleT c hc]; rfl
  idleScOf c hc := by rw [hW.idleS c hc]; rfl
  act := by
    show Fl4SpecA64.SchedulerAction.resumeCurThread = actOfA (L.mem s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    rw [boot_node0 hW, hW.act]; rfl
  time := by
    show now.bv = (L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME)).bv
    rw [boot_node0 hW, hW.time]
  aff t ht := by
    obtain ⟨c, hc, rfl⟩ := ht
    rw [bootMA_aff hL hc, hW.aff c hc]
  affT p c h := by
    simp only [bootMA] at h
    split_ifs at h with hp
    obtain ⟨d, hd, e⟩ := hp
    exact ⟨idleTA ib d, ⟨d, hd, rfl⟩, e.symm⟩
  tcb t ht := by
    obtain ⟨c, hc, rfl⟩ := ht
    refine ⟨_, bootKA_tcb hL hc, by rw [hW.tst c hc]; rfl, ?_⟩
    rw [hW.tsc c hc]
    show some _ = (if idleSA ib c = 0#u64 then none else some _)
    rw [if_neg (idleSA_ne0 hL hc)]
  sc x hx := by
    obtain ⟨c, hc, rfl⟩ := hx
    rw [hW.scTcb c hc]
    have hz : optRefA (idleTA ib c) = some (specPtr (idleTA ib c)) := if_neg (idleTA_ne0 hL hc)
    rw [bootSA_kheap, hz]
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · have e0 : scRenA (bootMA ib nc) (idleSA ib c) = Fl4SpecA64.idleScPtr := by rw [h0]; exact bootRen0 hL
      rw [e0]
      refine ⟨_, _, bootKA_sc0 hL, ?_⟩
      rw [idleScObjA_tcb, h0]
    · rw [bootRen hL h0 hc]
      exact ⟨_, _, bootKA_sc hL h0 hc, idleScObjA_tcb _⟩
  scOff x hx _ := by
    obtain ⟨c, hc, rfl⟩ := hx
    exact idleSA_ne_sc hL hc

/-- **`PlaceA` at boot** (gen 3: with the IRQ node's CNodes inside the block). -/
theorem boot_place (hL : BootLayA ib nc) (hW : BootWordsA st s kb ib now nc) :
    PlaceA (bootThA kb ib nc) (L.ksb s) := by
  rw [hW.ksb]
  have hK := hW.ks
  have hf : ksSizeA = 788736 := rfl
  have hA := hK.apart
  have hF := hK.fit
  have hal := hK.al
  have hl1 := hL.al
  have hl2 := hL.fit
  refine ⟨fun p k h => ?_, fun p k h => ?_, fun p q kp kq hp hq hne => ?_, fun p k h hn => ?_, fun i hi => ?_,
    fun p k h => ?_⟩
  · rcases bootTh_loc hL hK h with ⟨c, hc, -, hv, -, hs⟩ | ⟨-, i, hi, hv, -, hs⟩ <;> rw [hs, hv] <;> omega
  · rcases bootTh_loc hL hK h with ⟨c, hc, -, hv, -, hs⟩ | ⟨-, i, hi, hv, -, hs⟩ <;> rw [hs, hv] <;> omega
  · have hv : p.val ≠ q.val := fun e => hne (UScalar.eq_of_val_eq e)
    rcases bootTh_loc hL hK hp with ⟨c, hc, -, h1, -, s1⟩ | ⟨-, i, hi, h1, -, s1⟩ <;>
      rcases bootTh_loc hL hK hq with ⟨d, hd, -, h2, -, s2⟩ | ⟨-, j, hj, h2, -, s2⟩ <;>
      rw [s1, s2] <;> omega
  · rcases bootTh_loc hL hK h with ⟨c, hc, -, hv, -, hs⟩ | ⟨hn', -⟩
    · rw [hs, hv]; omega
    · exact absurd hn' hn
  · unfold bootThA
    rw [if_neg (irqN_notT hL hK ⟨i, hi, rfl⟩), if_pos ⟨i, hi, rfl⟩]
  · rcases bootTh_loc hL hK h with ⟨c, hc, rfl, -⟩ | ⟨-, i, hi, hv, -⟩
    · exact idleTA_ne0 hL hc
    · intro e
      have h0 : (0#u64 : U64).val = 0 := rfl
      rw [e, h0] at hv
      omega

/-- (gen 3) **`IrqRelA` at boot**: every IRQ inactive, the spec's IRQ node FL4's. -/
theorem boot_irqRel (hW : BootWordsA st s kb ib now nc) : IrqRelA (L.mem s) (L.ksb s) (bootSA kb ib nc now mt) where
  st i hi := by
    rw [hW.ksb, hW.irqSt i hi]
    exact ((irqStOfA_inactive _).2 rfl).symm
  node i hi := by
    rw [hW.ksb]
    show specPtr (irqSlotA kb ⟨BitVec.ofNat 64 (BitVec.ofNat 13 i.val).toNat⟩) = specPtr (irqSlotA kb i)
    have e : (⟨BitVec.ofNat 64 (BitVec.ofNat 13 i.val).toNat⟩ : U64) = i := by
      apply UScalar.eq_of_val_eq
      show (BitVec.ofNat 64 (BitVec.ofNat 13 i.val).toNat).toNat = i.val
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 13), Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64)]
    rw [e]
  nodeHi i _ := by
    rw [hW.ksb]
    rfl

/-- (gen 3) **`SchedRestA` at boot**: empty queues, one domain, FL4's boot words. -/
theorem boot_rest (hL : BootLayA ib nc) (hW : BootWordsA st s kb ib now nc) :
    SchedRestA (L := L) (bootZA kb ib nc) s (bootSA kb ib nc now mt) (bootMA ib nc) where
  rq _ _ := rfl
  rqDom _ _ _ := rfl
  rel := rfl
  consumed := by
    show (0 : BitVec 64) = _
    rw [boot_node0 hW, hW.cons]; rfl
  repr := by
    show true = _
    rw [boot_node0 hW, hW.repr]; decide
  curDom := ⟨rfl, by rw [hW.ksb]; exact hW.curD⟩
  domTime := by
    show 72057594037927935#64 = _
    rw [hW.ksb, hW.domT]; rfl
  prio t ht := by
    obtain ⟨c, hc, rfl⟩ := ht
    exact ⟨_, bootKA_tcb hL hc, rfl, hW.dom c hc, by rw [hW.prio c hc]; rfl⟩
  scMem t ht _ := by
    obtain ⟨c, hc, rfl⟩ := ht
    rw [hW.tsc c hc]; exact ⟨c, hc, rfl⟩
  refillMax x hx := by
    obtain ⟨c, hc, rfl⟩ := hx
    rw [hW.rmax c hc, bootSA_kheap]
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · have e0 : scRenA (bootMA ib nc) (idleSA ib c) = Fl4SpecA64.idleScPtr := by rw [h0]; exact bootRen0 hL
      rw [e0]
      exact ⟨_, _, bootKA_sc0 (kb := kb) hL, rfl⟩
    · rw [bootRen hL h0 hc]
      exact ⟨_, _, bootKA_sc (kb := kb) hL h0 hc, rfl⟩

/-- (gen 12; VS gen 1's `boot_vsRelA`, generalised to any memory with an empty ASID table) **`VsRelA` at boot**: no
pool, table or window; the spec's ASID table is `init_arch_state`'s empty one. -/
theorem boot_vsRelA_of {mem : U64 → U64} (hz : ∀ hi : U64, hi.val < 128 → mem (atAF kb hi) = 0#u64)
    (Lv : U64 → Nat) : VsRelA ∅ ∅ Lv ∅ ∅ mem kb (bootSA kb ib nc now mt) where
  table hi hh := by
    show (none : Option Fl4SpecA64.ObjRef) = _
    rw [hz hi hh]
    unfold optPtrA; rw [if_pos rfl]
  tmem hi hh h0 := absurd (hz hi hh) h0
  asid0 h0 := absurd (hz (0#u64) (by decide)) h0
  pool p hp := by simp at hp
  kind p hp := by simp at hp
  pt p hp := by simp at hp
  high y hy := by simp at hy
  lv p hp := by simp at hp
  al p hp := by simp at hp
  pal p hp := by simp at hp
  yal y hy := by simp at hy
  ytb y hy := by simp at hy

/-- **`JAtZA` at boot.** -/
theorem boot_jAtZA (AR : A → HwRootA → Prop) {a : A} (hL : BootLayA ib nc)
    (hW : BootWordsA st s kb ib now nc) (hAR : AR a (bootZA kb ib nc).hw) :
    JAtZA (L := L) AR (bootZA kb ib nc) s a (bootSA kb ib nc now mt) (bootMA ib nc) where
  st := boot_stateRel hL hW
  cdt := boot_cdtRel hL hW
  sch := boot_schedRel hL hW
  ar := hAR
  place := boot_place hL hW
  irq := boot_irqRel hW
  rest := boot_rest hL hW
  thT t := ⟨fun h => bootThA_tcb hL hW.ks h, fun h => if_pos h⟩
  csN := ⟨nc, hL.nc0, hL.nc128, fun _ => Iff.rfl⟩
  idleT c hc := by rw [hW.idleT c hc]; exact ⟨_, hc, rfl⟩
  idleC c hc := by rw [hW.idleS c hc]; exact ⟨_, hc, rfl⟩
  curT c hc := by rw [hW.curT c hc]; exact ⟨_, hc, rfl⟩
  cscC c hc := by rw [hW.curS c hc]; exact ⟨_, hc, rfl⟩
  ksFit := by rw [hW.ksb]; exact hW.ks.fit
  scOffD p hp _ := by
    rcases hp with hp | hp | hp | hp
    · obtain ⟨k, hk⟩ : ∃ k, bootThA kb ib nc p = some k := by
        cases e : bootThA kb ib nc p with
        | none => exact absurd e hp
        | some k => exact ⟨k, rfl⟩
      rcases bootTh_loc hL hW.ks hk with ⟨c, hc, rfl, -⟩ | ⟨hn, -⟩
      · exact idleTA_ne_sc hL hc
      · exact irqN_ne_sc hW.ks hn
    all_goals exact absurd hp (Set.notMem_empty _)
  cv y hy := by rw [boot_null hL hW hy]; trivial
  pml y hy _ _ _ e := by rw [boot_null hL hW hy] at e; cases e
  vs := by rw [hW.ksb]; exact boot_vsRelA_of (fun hi hh => hW.asid hi hh) _
  ext := ExtVsRelA.empty _ _ _ _ _
  vsu := VsUniqA.ofNoPt (fun y hy ptr asid va mp e => by rw [boot_null hL hW hy] at e; cases e)
    (fun y hy r h => by rw [boot_null hL hW hy] at h; exact NoRootKindA.null r h.kind) VsForestA.empty

/-- **The extension records at boot** (no VCPU, Stage-2 root or high window; every slot null). -/
theorem boot_ext (hL : BootLayA ib nc) (hW : BootWordsA st s kb ib now nc) :
    VcpuCoreA (L := L) (bootZA kb ib nc) s (bootSA kb ib nc now mt) ∧ Stage2CoreA (L := L) (bootZA kb ib nc) s (bootSA kb ib nc now mt) ∧
      HighVSpaceCoreA (L := L) (bootZA kb ib nc) s (bootSA kb ib nc now mt) := by
  refine ⟨⟨fun _ h => absurd h (Set.notMem_empty _), fun p x h => ?_, fun t ht => ?_,
      fun y hy p e => by rw [boot_null hL hW hy] at e; cases e⟩,
    ⟨fun _ h => absurd h (Set.notMem_empty _), fun p es h => ?_,
      fun y hy p l mp asid va e => by rw [boot_null hL hW hy] at e; cases e⟩,
    ⟨fun _ h => absurd h (Set.notMem_empty _), fun p l1 h => ?_,
      fun y hy p mp asid e => by rw [boot_null hL hW hy] at e; cases e⟩⟩
  · rcases bootSA_cases hL h with ⟨_, _, _, _, e⟩ | ⟨_, e⟩ | e <;> cases e
  · obtain ⟨c, hc, rfl⟩ := ht
    refine ⟨_, bootKA_tcb hL hc, ?_, ?_⟩
    · show none = optRefA _; rw [hW.vcpu c hc]; rfl
    · show none = optRefA _; rw [hW.runV c hc]; rfl
  · rcases bootSA_cases hL h with ⟨_, _, _, _, e⟩ | ⟨_, e⟩ | e <;> cases e
  · rcases bootSA_cases hL h with ⟨_, _, _, _, e⟩ | ⟨_, e⟩ | e <;> cases e

/-- **`SInvXA` at boot**, at `nc` cores (gen 4: with the IRQ node, given the block's layout `hK`). -/
theorem boot_sinvXA (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) :
    SInvXA (bootSA kb ib nc now mt) (bootMA ib nc) nc where
  mc := ⟨hL.nc0, fun c d hc hd e => idleTA_inj hL hc hd e, fun c d hc hd e => idleSA_inj hL hc hd e,
    fun t c h => by
      simp only [bootMA] at h
      split_ifs at h with hp
      cases h; exact (Classical.choose_spec hp).1⟩
  view := rfl
  curTcb := ⟨_, bootKA_tcb hL hL.nc0⟩
  idleTcb := ⟨_, bootKA_tcb hL hL.nc0, rfl⟩
  onlyIdle t x h _ := by
    rcases bootSA_cases hL h with ⟨c, hc, e, -⟩ | ⟨_, e⟩ | e
    · exact ⟨c, hc, e⟩
    · cases e
    · cases e
  idleSc := ⟨_, _, _, bootKA_tcb hL hL.nc0, by rw [bootRen0 hL]; rfl, bootKA_sc0 (kb := kb) hL, rfl⟩
  curSc := ⟨_, _, bootKA_sc0 (kb := kb) hL⟩
  ctQ _ _ _ h := by cases h
  idleQ _ _ _ _ h := by cases h
  rq _ _ _ h := by cases h
  rls _ h := by cases h
  rpos p y k h _ := by
    rcases bootSA_cases hL h with ⟨_, _, _, _, e⟩ | ⟨t, e⟩ | e
    · cases e
    · cases e; simp [idleScObjA]
    · cases e
  zc _ _ _ _ h := by cases h
  rlsRun _ h := by cases h
  curScReady hc := absurd rfl hc
  faultSt t x h hf := by
    rcases bootSA_cases hL h with ⟨c, hc, -, sc, e⟩ | ⟨_, e⟩ | e <;> cases e
    exact (hf rfl).elim
  irqN := boot_specIrq hL hK

/-- **The early non-vacuity witness** (module docstring): at FL4's boot words `hW` [J] and layout `hL` [J], with
the arch relation at boot `hAR` [P], `JAtZAX ∧ SInvXA` hold jointly at `nc` cores. -/
theorem jbootA (AR : A → HwRootA → Prop) {a : A} (hL : BootLayA ib nc)
    (hW : BootWordsA st s kb ib now nc) (hAR : AR a (bootZA kb ib nc).hw) :
    JAtZAX (L := L) AR (bootZA kb ib nc) s a (bootSA kb ib nc now mt) (bootMA ib nc) ∧
      SInvXA (bootSA kb ib nc now mt) (bootMA ib nc) nc :=
  ⟨⟨boot_jAtZA AR hL hW hAR, boot_ext hL hW⟩, boot_sinvXA hL hW.ks⟩

end

end

end Fl4ProofsA64.P3
