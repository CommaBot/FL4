/-
FL4 differences (Fl4SpecA64/PORTING.md, "Ext boundary"): **`ARMVCPURun`,
`ARMVCPUReadState` and `ARMVCPUWriteState`**, FL4's VCPU state transfer and
run invocations (`crates/fl4-core/src/arch/aarch64/vcpu.rs`,
`arch/aarch64/syscall.rs`), with no seL4 / l4v counterpart. The modelling
follows the x86 port's `RunningVM` / `Ext/VirtVcpu`: a thread runs a VCPU's
guest in the thread state `TS_RUNNING_VM` (the hook `.ext .runningVM`) until
the guest exits back to it.

**The register file.** FL4's VCPU has 64 registers
(`fl4_abi::consts::vcpu_reg`): 0..24 are upstream's (l4v's `vcpureg`, in
l4v's `vcpu_regs`), `VGIC_HCR` (35), `VGIC_VMCR` (36) and `VGIC_LR0..15`
(48..63) are l4v's `vcpu_vgic` words, the rest FL4's own (`ExtVcpu.regs`).
`fl4VcpuRegGet` / `fl4VcpuRegSet` are that one view, so l4v's VCPU
invocations and FL4's read and write the same state. The 37 user registers
of FL4's TCB layout (`layout.rs` `reg`: X0..X30, SP_EL0, ELR_EL1, SPSR_EL1,
FaultIP, TPIDR_EL0, TPIDRRO_EL0) are l4v's `register`s in their order
(`fl4UserRegs`).

**The state window**: 1024 bytes at a 64-byte aligned offset of a frame,
word `r` the VCPU register `r`, word `64 + i` the bound thread's user
register `i`, word `64 + 37` the vTimer's VPPI mask; the groups of
`vcpu_state_mask` (`EL1_SYSREGS`, `HYP`, `TIMER`, `VGIC`, `GPRS`, `VGIC_LR`)
select which (`fl4ReadStateToFrame`, `fl4WriteStateFromFrame`, FL4
`read_state_to_frame` / `write_state_from_frame`, with FL4's sanitizing of
`HCR_EL2`, the VGIC `HCR` and list registers and a guest's `SPSR_EL1`, and
`sync_vgic_status`, the derived `ELRSR` / `EISR` / `MISR`).

**The invocations** (`fl4DecodeVcpuExt`, `fl4PerformVcpuExt`; FL4 decodes and
performs in one function, every check before the first write, so the split
is exact):

* `ARMVCPUReadState(offset, mask)` / `ARMVCPUWriteState(offset, mask)` with a
  frame cap (`decode_state_transfer`);
* `ARMVCPUReadReg(field)`, `ARMVCPUWriteReg(field, val)`,
  `ARMVCPUInjectIRQ(mr0)` and `ARMVCPUAckVPPI(irq)` (generation 5;
  `decode_read_reg`, `decode_write_reg`, `decode_inject_irq`,
  `decode_ack_vppi`): FL4's decoders in place of l4v's, over FL4's 64
  registers with FL4's checks and sanitizing (PORTING.md, "Remaining");
* `ARMVCPURun(offset, in_mask, out_mask)` (`decode_run`): only by a call;
  the window is in the caller's IPC buffer frame (slot 2); the VCPU is bound
  to another thread (the guest), the caller to none, and no run of the VCPU
  is in flight. The run copies `in_mask` in, links the caller and the VCPU
  (`RUN_CALLER`, `RUN_VCPU`: `ExtVcpu.runCaller`, `ExtTcb.tcbRunVcpu`), puts
  the caller in `TS_RUNNING_VM` and then runs `fl4VcpuCheck` (a pending
  bound-notification signal ends the run at once).

**The end of a run**, `fl4CompleteRun` (`complete_run`): copies `out_mask`
out to the window, unlinks, and replies `(stop, w1, w2, w3)` in MR0..MR3 with
the caller `Running` (`FaultIP := NextIP`). It is reached from
`fl4VcpuCheck` (`vcpu::check`, `stop = INTERRUPT`, the signal's badge), from a
guest exit (`fl4HandleVcpuRunExit`, `syscall::handle_vcpu_run_exit` and
`handle_vcpu_run_vppi`: `VMFAULT`, `VCPUFAULT`, `VGIC_MAINT`, `VPPI`), and
from the ends of a run by a VCPU's unbinding (`fl4VcpuEndRun`,
`vcpu::unbind`), a target's re-binding (`fl4VcpuSetTcbPre`,
`decode_set_tcb`) and a thread's suspension or deletion (`fl4CancelRun`,
`vcpu::cancel_run`, which only unlinks).

Not modelled (no abstract effect, as `Ext/Stage2`): the remote stalls of
SMP (`smp::remote_tcb_stall`), `OWNER_CPU`'s FPU hand-over and the
installation of the guest's Stage-2 root (`set_stage2_root`, `VTTBR_EL2`):
register effects. `Arch::vcpu_flush` / `vcpu_flush_state` (the core holding
the VCPU writes it back) is l4v's `vcpu_flush` when the VCPU is l4v's current
one (`fl4VcpuFlush`).

The ported modules are not changed.
-/
import Fl4SpecA64.Ext.Stage2

namespace Fl4SpecA64

open Fl4Spec

noncomputable section
open Classical

/-! ## Constants -/

/-- `vcpu_state_mask::EL1_SYSREGS`. -/
def smEl1 : Word := 1
/-- `vcpu_state_mask::HYP`. -/
def smHyp : Word := 2
/-- `vcpu_state_mask::TIMER`. -/
def smTimer : Word := 4
/-- `vcpu_state_mask::VGIC`. -/
def smVgic : Word := 8
/-- `vcpu_state_mask::GPRS`. -/
def smGprs : Word := 16
/-- `vcpu_state_mask::VGIC_LR`. -/
def smVgicLr : Word := 32
/-- `vcpu_state_mask::ALL`. -/
def smAll : Word := 63
/-- `vcpu_state_mask::SIZE`: the window's bytes. -/
def smSize : Word := 1024

/-- `vcpu_run_stop`: why a run ended. -/
inductive RunStop where
  | interrupt | vmFault | vcpuFault | vgicMaint | vppi
deriving DecidableEq, Repr, Inhabited

/-- The `stop` word (`vcpu_run_stop::*`). -/
def RunStop.word : RunStop → Word
  | .interrupt => 0
  | .vmFault => 1
  | .vcpuFault => 2
  | .vgicMaint => 3
  | .vppi => 4

/-- FL4's VCPU register numbers used below (`vcpu_reg`). -/
def vrCsselr : Nat := 19
def vrVmpidr : Nat := 15
def vrVdisr : Nat := 20
def vrCntvCtl : Nat := 21
def vrCntkctl : Nat := 24
def vrVpidr : Nat := 25
def vrHcr : Nat := 26
def vrVsesr : Nat := 27
def vrActlr : Nat := 28
def vrMdccint : Nat := 30
def vrFarEl2 : Nat := 31
def vrHpfarEl2 : Nat := 32
def vrEsrEl2 : Nat := 33
def vrVgicVtr : Nat := 34
def vrVgicHcr : Nat := 35
def vrVgicVmcr : Nat := 36
def vrVgicMisr : Nat := 37
def vrVgicEisr : Nat := 38
def vrVgicElrsr : Nat := 39
def vrVgicAp0r0 : Nat := 40
def vrVgicAp0r3 : Nat := 43
def vrVgicAp1r0 : Nat := 44
def vrVgicAp1r3 : Nat := 47
def vrVgicLr0 : Nat := 48
def vrSctlr : Nat := 0
/-- `vcpu_reg::NUM`: FL4's 64 VCPU registers. -/
def vrNum : Nat := 64

/-- `SCTLR_EL1_DEFAULT`. -/
def sctlrEl1Default : Word := 0x30d00800
/-- `VMPIDR_DEFAULT`. -/
def vmpidrDefault : Word := 0x80000000
/-- `HCR_FORCED_1`: VM, SWIO, FMO, IMO, AMO, TSC, TIDCP, TACR, RW, E2H. -/
def hcrForced1 : Word :=
  (1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 3) ||| (1 <<< 4) ||| (1 <<< 5) ||| (1 <<< 19) |||
  (1 <<< 20) ||| (1 <<< 21) ||| (1 <<< 31) ||| (1 <<< 34)
/-- `HCR_VMM_ALLOWED`: VF, VI, VSE, TWI, TWE, TID3, TSW, TPC, TPU, TTLB, TVM, TRVM. -/
def hcrVmmAllowed : Word :=
  (1 <<< 6) ||| (1 <<< 7) ||| (1 <<< 8) ||| (1 <<< 13) ||| (1 <<< 14) ||| (1 <<< 18) |||
  (1 <<< 22) ||| (1 <<< 23) ||| (1 <<< 24) ||| (1 <<< 25) ||| (1 <<< 26) ||| (1 <<< 30)

/-! ## Sanitizing (FL4 `vcpu.rs`, `regs.rs`) -/

/-- **`sanitize_hcr`**. -/
def sanitizeHcr (v : Word) : Word := (v &&& hcrVmmAllowed) ||| hcrForced1

/-- **`sanitize_vgic_hcr`**. -/
def sanitizeVgicHcr (v : Word) (gicV3 : Bool) : Word :=
  if gicV3 then v &&& ((0x1f <<< 27) ||| (1 <<< 14) ||| (1 <<< 12) ||| (1 <<< 11) ||| (1 <<< 10) ||| 0xff)
  else v &&& ((0x1f <<< 27) ||| 0xff)

/-- **`sanitize_vgic_lr`**: `none` for an illegal virtual interrupt ID. -/
def sanitizeVgicLr (v : Word) (gicV3 : Bool) : Option Word :=
  if gicV3 then
    let state := (v >>> 62) &&& 3
    let vintid := v &&& 0xffffffff
    if state ≠ 0 ∧ vintid > 1019 ∧ vintid < 8192 then none
    else some (v &&& ((3 <<< 62) ||| (1 <<< 60) ||| (0xff <<< 48) ||| (1 <<< 41) ||| 0xffffffff))
  else
    let state := (v >>> 28) &&& 3
    let vintid := v &&& 0x3ff
    if state ≠ 0 ∧ vintid > 1019 then none
    else some (v &&& ((1 <<< 30) ||| (3 <<< 28) ||| (0x1f <<< 23) ||| (1 <<< 19) ||| (7 <<< 10) ||| 0x3ff))

/-- **`regs::sanitise_vcpu_spsr`**: EL0t, EL1t or EL1h with the allowed
PSTATE bits; any other mode is EL1h. -/
def sanitiseVcpuSpsr (v : Word) : Word :=
  let allowed : Word := (0xf <<< 28) ||| (1 <<< 25) ||| (1 <<< 24) ||| (1 <<< 23) ||| (1 <<< 22) |||
    (1 <<< 21) ||| (1 <<< 20) ||| (1 <<< 12) ||| (3 <<< 10) ||| (0xf <<< 6)
  let m := v &&& 0x1f
  let mode : Word := if m = 0 ∨ m = 4 ∨ m = 5 then m else 5
  (v &&& allowed) ||| mode

/-- Whether the platform's GIC is a GICv3 (`Arch::vcpu_gic_version`). -/
def fl4GicV3 : Bool := config_ARM_GIC_V3

/-- **`abi_vgic_vtr`**: the hardware `VTR` with `ListRegs` capped at 15. -/
def abiVgicVtr : Word :=
  let vtr := fl4A64Platform.vgicVtr
  let m : Word := if fl4GicV3 then 0x1f else 0x3f
  if vtr = 0 then 0 else if vtr &&& m ≥ 16 then (vtr &&& ~~~m) ||| 15 else vtr

/-- **`num_lrs`**: the list registers in use (at most 16). -/
def fl4NumLrs : Nat :=
  let vtr := fl4A64Platform.vgicVtr
  let m : Word := if fl4GicV3 then 0x1f else 0x3f
  if vtr = 0 then 0 else min ((vtr &&& m).toNat + 1) 16

/-! ## The 64-register view (module docstring) -/

/-- FL4's VCPU register `i` (`VGIC_VMCR` = 36 uses the full 64-bit `vcpuExt.regs`
slot so bits 63:32 are preserved; `vcpuVgic.vgicVmcr` mirrors its low 32 bits). -/
def fl4VcpuRegGet (v : Vcpu) (i : Nat) : Word :=
  if i < 25 then v.vcpuRegs (VCPUReg.toEnum i)
  else if i = vrVgicHcr then ucast 64 v.vcpuVgic.vgicHcr
  else if vrVgicLr0 ≤ i ∧ i < 64 then v.vcpuVgic.vgicLr (i - vrVgicLr0)
  else if h : i < 64 then v.vcpuExt.regs ⟨i, h⟩ else 0

/-- Set FL4's VCPU register `i` (`VGIC_VMCR` = 36 updates both the 64-bit
`vcpuExt.regs` slot and the 32-bit `vcpuVgic.vgicVmcr`). -/
def fl4VcpuRegSet (i : Nat) (w : Word) (v : Vcpu) : Vcpu :=
  if i < 25 then { v with vcpuRegs := Function.update v.vcpuRegs (VCPUReg.toEnum i) w }
  else if i = vrVgicHcr then { v with vcpuVgic := { v.vcpuVgic with vgicHcr := ucast 32 w } }
  else if i = vrVgicVmcr then
    { v with
      vcpuVgic := { v.vcpuVgic with vgicVmcr := ucast 32 w }
      vcpuExt := { v.vcpuExt with regs := Function.update v.vcpuExt.regs ⟨vrVgicVmcr, by decide⟩ w } }
  else if vrVgicLr0 ≤ i ∧ i < 64 then
    { v with vcpuVgic := { v.vcpuVgic with vgicLr := Function.update v.vcpuVgic.vgicLr (i - vrVgicLr0) w } }
  else if h : i < 64 then
    { v with vcpuExt := { v.vcpuExt with regs := Function.update v.vcpuExt.regs ⟨i, h⟩ w } }
  else v

open Register in
/-- FL4's user registers in its TCB layout order (`layout.rs` `reg`), which
is l4v's `register` order. -/
def fl4UserRegs : List Register :=
  [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19,
   x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spEl0, nextIP, spsrEl1, faultIP,
   tpidrEl0, tpidrroEl0]

/-- The state window's word of the vTimer VPPI mask (`64 + 37`). -/
def vppiWord : Nat := 64 + 37

/-- `lr_state`: the state, HW and EOI fields of a list register. -/
def lrFields (lr : Word) (gicV3 : Bool) : Word × Word × Word :=
  if gicV3 then ((lr >>> 62) &&& 3, (lr >>> 61) &&& 1, (lr >>> 41) &&& 1)
  else ((lr >>> 28) &&& 3, (lr >>> 31) &&& 1, (lr >>> 19) &&& 1)

/-- **`sync_vgic_status`**: the derived `ELRSR`, `EISR` and `MISR` of the
VCPU's `HCR`, `VMCR` and first `lrs` list registers. -/
def syncVgicStatus (v : Vcpu) (lrs : Nat) (gicV3 : Bool) : Vcpu :=
  let step := fun (acc : Word × Word × Nat × Bool) (i : Nat) =>
    let (elrsr, eisr, valid, pend) := acc
    let (state, hw, eoi) := lrFields (fl4VcpuRegGet v (vrVgicLr0 + i)) gicV3
    if state = 0 ∧ (hw ≠ 0 ∨ eoi = 0) then (elrsr ||| (1 <<< i), eisr, valid, pend)
    else if state = 0 ∧ hw = 0 ∧ eoi ≠ 0 then (elrsr, eisr ||| (1 <<< i), valid, pend)
    else (elrsr, eisr, valid + 1, pend || decide (state = 1))
  let (elrsr, eisr, valid, pend) := (List.range lrs).foldl step (0, 0, 0, false)
  let hcr := fl4VcpuRegGet v vrVgicHcr
  let vmcr := fl4VcpuRegGet v vrVgicVmcr
  let bit (b : Nat) (c : Bool) : Word := if c then (1 : Word) <<< b else 0
  let misr := bit 0 (eisr ≠ 0) ||| bit 1 (hcr &&& 2 ≠ 0 ∧ valid ≤ 1) |||
    bit 2 (hcr &&& 4 ≠ 0 ∧ (hcr >>> 27) &&& 0x1f ≠ 0) ||| bit 3 (hcr &&& 8 ≠ 0 ∧ ¬pend) |||
    bit 4 (hcr &&& 16 ≠ 0 ∧ vmcr &&& 1 ≠ 0) ||| bit 5 (hcr &&& 32 ≠ 0 ∧ vmcr &&& 1 = 0) |||
    bit 6 (hcr &&& 64 ≠ 0 ∧ vmcr &&& 2 ≠ 0) ||| bit 7 (hcr &&& 128 ≠ 0 ∧ vmcr &&& 2 = 0)
  fl4VcpuRegSet vrVgicMisr misr (fl4VcpuRegSet vrVgicEisr eisr (fl4VcpuRegSet vrVgicElrsr elrsr v))

/-- **`vcpu::init`**'s register defaults on a retyped VCPU (FL4 writes them
after the retype; `Ext/Finalise`'s retype applies this). -/
def fl4VcpuInit (v : Vcpu) : Vcpu :=
  let v := fl4VcpuRegSet vrSctlr sctlrEl1Default v
  let v := fl4VcpuRegSet vrVmpidr vmpidrDefault v
  let v := fl4VcpuRegSet vrVpidr fl4A64Platform.vcpuMidr v
  let v := fl4VcpuRegSet vrHcr hcrForced1 v
  let v := fl4VcpuRegSet vrVgicHcr (1 ||| if fl4GicV3 then (1 <<< 11) else 0) v
  let v := fl4VcpuRegSet vrVgicVtr abiVgicVtr v
  let e : ExtVcpu := { v.vcpuExt with ownerCpu := 0, runCaller := none, runOffset := 0, runOutMask := 0 }
  syncVgicStatus { v with vcpuExt := e } fl4NumLrs fl4GicV3

/-- The indices `a..b`. -/
def idxRange (a b : Nat) : List Nat := List.range' a (b + 1 - a)

section
variable {Z : Type} [StateExt Z]

/-! ## State access -/

/-- `Arch::vcpu_flush` (module docstring). -/
def fl4VcpuFlush (vc : ObjRef) : SMonad Z Unit := do
  let cur ← NonDet.gets fun s : State Z => s.archState.armCurrentVcpu
  NonDet.when (cur.map Prod.fst = some vc) vcpuFlush

/-- `reg_get`. -/
def fl4VcpuGet (vc : ObjRef) (i : Nat) : SMonad Z Word := do
  let v ← getVcpu vc
  return fl4VcpuRegGet v i

/-- `reg_set`. -/
def fl4VcpuSet (vc : ObjRef) (i : Nat) (w : Word) : SMonad Z Unit := do
  let v ← getVcpu vc
  setVcpu vc (fl4VcpuRegSet i w v)

/-- Update a VCPU's FL4 words. -/
def fl4VcpuExtUpdate (vc : ObjRef) (f : ExtVcpu → ExtVcpu) : SMonad Z Unit := do
  let v ← getVcpu vc
  setVcpu vc { v with vcpuExt := f v.vcpuExt }

/-- Set a thread's running VCPU (`tl::RUN_VCPU`). -/
def setRunVcpu (t : ObjRef) (v : Option ObjRef) : SMonad Z Unit :=
  threadSet (fun tcb => { tcb with tcbExt := { tcb.tcbExt with tcbRunVcpu := v } }) t

/-- A thread's running VCPU. -/
def getRunVcpu (t : ObjRef) : SMonad Z (Option ObjRef) := threadGet (fun tcb => tcb.tcbExt.tcbRunVcpu) t

/-- `copy_reg_range_to_frame`. -/
def copyRegsToFrame (vc frame : ObjRef) (rs : List Nat) : SMonad Z Unit :=
  NonDet.mapMx (fun r => do
    let w ← fl4VcpuGet vc r
    storeWordOffs frame r w) rs

/-- `copy_reg_range_from_frame`. -/
def copyRegsFromFrame (vc frame : ObjRef) (rs : List Nat) : SMonad Z Unit :=
  NonDet.mapMx (fun r => do
    let w ← loadWordOffs frame r
    fl4VcpuSet vc r w) rs

/-- **`read_vgic_frame`**: the sanitized `VGIC_HCR` and list registers a
write of `VGIC` or `VGIC_LR` takes from the window (`none` if a list
register is illegal). -/
def readVgicFrame (frame : ObjRef) : SMonad Z (Option (Word × List Word)) := do
  let lrs ← NonDet.mapM (fun i => loadWordOffs frame (vrVgicLr0 + i)) (List.range fl4NumLrs)
  let hcr ← loadWordOffs frame vrVgicHcr
  let san := lrs.map fun w => sanitizeVgicLr w fl4GicV3
  if san.all Option.isSome then
    return some (sanitizeVgicHcr hcr fl4GicV3, san.map fun o => o.getD 0)
  else return none

/-- **`read_state_to_frame`**. -/
def fl4ReadStateToFrame (vc frame : ObjRef) (m : Word) : SMonad Z Unit := do
  NonDet.when (m &&& smEl1 ≠ 0) do
    copyRegsToFrame vc frame (idxRange 0 vrCsselr)
    copyRegsToFrame vc frame (idxRange vrActlr vrMdccint)
  NonDet.when (m &&& smHyp ≠ 0) do
    copyRegsToFrame vc frame [vrVmpidr, vrVdisr]
    copyRegsToFrame vc frame (idxRange vrVpidr vrVsesr)
    copyRegsToFrame vc frame (idxRange vrFarEl2 vrEsrEl2)
  NonDet.when (m &&& smTimer ≠ 0) do
    copyRegsToFrame vc frame (idxRange vrCntvCtl vrCntkctl)
    let v ← getVcpu vc
    storeWordOffs frame vppiWord (if v.vcpuVppiMasked .vppiEventIRQ_VTimer then 1 else 0)
  if m &&& smVgic ≠ 0 then do
    storeWordOffs frame vrVgicVtr abiVgicVtr
    copyRegsToFrame vc frame (idxRange vrVgicHcr vrVgicAp0r3)
    NonDet.mapMx (fun r => do
      let w ← if fl4GicV3 then fl4VcpuGet vc r else pure 0
      storeWordOffs frame r w) (idxRange vrVgicAp1r0 vrVgicAp1r3)
    NonDet.mapMx (fun i => do
      let w ← if i < fl4NumLrs then fl4VcpuGet vc (vrVgicLr0 + i) else pure 0
      storeWordOffs frame (vrVgicLr0 + i) w) (List.range 16)
  else NonDet.when (m &&& smVgicLr ≠ 0) do
    copyRegsToFrame vc frame [vrVgicHcr, vrVgicElrsr]
    NonDet.mapMx (fun i => do
      let w ← if i < fl4NumLrs then fl4VcpuGet vc (vrVgicLr0 + i) else pure 0
      storeWordOffs frame (vrVgicLr0 + i) w) (List.range 16)
  NonDet.when (m &&& smGprs ≠ 0) do
    let v ← getVcpu vc
    NonDet.mapMx (fun (i, r) => do
      let w ← match v.vcpuTcb with
        | some t => asUser t (getRegister r)
        | none => pure 0
      storeWordOffs frame (64 + i) w) (List.range fl4UserRegs.length |>.zip fl4UserRegs)

/-- **`write_state_from_frame`**, with `vgic` from `readVgicFrame`. -/
def fl4WriteStateFromFrame (vc frame : ObjRef) (m : Word) (vgic : Word × List Word) :
    SMonad Z Unit := do
  NonDet.when (m &&& smEl1 ≠ 0) do
    copyRegsFromFrame vc frame (idxRange 0 vrCsselr)
    copyRegsFromFrame vc frame (idxRange vrActlr vrMdccint)
  NonDet.when (m &&& smHyp ≠ 0) do
    NonDet.when (m &&& smEl1 = 0) <| copyRegsFromFrame vc frame [vrVmpidr]
    copyRegsFromFrame vc frame [vrVdisr, vrVpidr]
    let hcr ← loadWordOffs frame vrHcr
    fl4VcpuSet vc vrHcr (sanitizeHcr hcr)
    copyRegsFromFrame vc frame [vrVsesr]
  NonDet.when (m &&& smTimer ≠ 0) do
    copyRegsFromFrame vc frame (idxRange vrCntvCtl vrCntkctl)
    let w ← loadWordOffs frame vppiWord
    let v ← getVcpu vc
    let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer (decide (w &&& 1 ≠ 0))
    setVcpu vc { v with vcpuVppiMasked := mk }
  let setLrs : SMonad Z Unit := do
    fl4VcpuSet vc vrVgicHcr vgic.1
    NonDet.mapMx (fun (i, w) => fl4VcpuSet vc (vrVgicLr0 + i) w)
      ((List.range fl4NumLrs).zip vgic.2)
  if m &&& smVgic ≠ 0 then do
    setLrs
    copyRegsFromFrame vc frame [vrVgicVmcr]
    copyRegsFromFrame vc frame (idxRange vrVgicAp0r0 vrVgicAp0r3)
    NonDet.when fl4GicV3 <| copyRegsFromFrame vc frame (idxRange vrVgicAp1r0 vrVgicAp1r3)
    let v ← getVcpu vc
    setVcpu vc (syncVgicStatus v fl4NumLrs fl4GicV3)
  else NonDet.when (m &&& smVgicLr ≠ 0) do
    setLrs
    let v ← getVcpu vc
    setVcpu vc (syncVgicStatus v fl4NumLrs fl4GicV3)
  NonDet.when (m &&& smGprs ≠ 0) do
    let v ← getVcpu vc
    match v.vcpuTcb with
    | some t => do
      NonDet.mapMx (fun (i, r) => do
        let w ← loadWordOffs frame (64 + i)
        asUser t (setRegister r (if r = .spsrEl1 then sanitiseVcpuSpsr w else w)))
        (List.range fl4UserRegs.length |>.zip fl4UserRegs)
      asUser t do
        let pc ← getRegister nextInstructionRegister
        setRegister faultRegister pc
    | none => pure ()

/-! ## Windows -/

/-- The state window of a frame cap at `offset` (`decode_state_transfer`'s
and `decode_run`'s checks): `none` if the cap is not a frame, `some none`
if the offset is not a window of it, else its address. -/
def stateWindow (cap : Cap) (offset : Word) : Option (Option ObjRef) :=
  match cap with
  | .archObjectCap (.frameCap p _ sz _ _) =>
    let size : Word := (1 : Word) <<< pageBitsForSize sz
    if offset &&& 63 ≠ 0 ∨ offset ≥ size ∨ size - offset < smSize then some none
    else some (some (p + offset))
  | _ => none

/-- The frame cap's rights and device flag. -/
def frameRightsDev (cap : Cap) : Option (VMRights × Bool) :=
  match cap with
  | .archObjectCap (.frameCap _ R _ dev _) => some (R, dev)
  | _ => none

/-! ## The end of a run -/

/-- **`complete_run`** (module docstring). -/
def fl4CompleteRun (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) : SMonad Z Unit := do
  let vcOpt ← getRunVcpu ct
  match vcOpt with
  | none => pure ()
  | some vc => do
    fl4VcpuFlush vc
    let v ← getVcpu vc
    let offset := v.vcpuExt.runOffset
    let outMask := v.vcpuExt.runOutMask
    NonDet.when (outMask ≠ 0) do
      let buf ← getCap (ct, tcbCnodeIndex 2)
      match frameRightsDev buf, stateWindow buf offset with
      | some (R, false), some (some frame) =>
        NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame vc frame outMask
      | _, _ => pure ()
    fl4VcpuExtUpdate vc fun e => { e with runCaller := none }
    setRunVcpu ct none
    asUser ct (setRegister badge_register 0)
    asUser ct do
      setRegister .x2 stop.word
      setRegister .x3 w1
      setRegister .x4 w2
      setRegister .x5 w3
    setMessageInfo ct ⟨4, 0, 0, 0⟩
    asUser ct do
      let ip ← getRegister nextInstructionRegister
      setRegister faultRegister ip
    setThreadState ct .running
    -- Hardware address-space root restoration on `ct = curThread` (`vspace::set_vm_root`)
    -- is tracked at the `Z.hw` / `ScArchSwA` boundary (as in `Ext/SchedTail.fl4SwitchToThread`).

/-- **`vcpu::check`**: a thread in `TS_RUNNING_VM` with a pending signal on
its bound notification ends its run (`INTERRUPT`, the badge); one with no
VCPU left returns to `Running` past the call. -/
def fl4VcpuCheck (t : ObjRef) : SMonad Z Unit := do
  let st ← getThreadState t
  NonDet.when (st = .ext .runningVM) do
    let vcOpt ← getRunVcpu t
    match vcOpt with
    | none => do
      asUser t do
        let ip ← getRegister nextInstructionRegister
        setRegister faultRegister ip
      setThreadState t .running
    | some _ => do
      let nOpt ← getTcbObjRef Tcb.tcbBoundNotification t
      match nOpt with
      | some n => do
        let ntfn ← getNotification n
        match ntfn.ntfnObj with
        | .activeNtfn badge => do
          setNotification n { ntfn with ntfnObj := .idleNtfn }
          fl4CompleteRun t .interrupt badge 0 0
        | _ => pure ()
      | none => pure ()

/-- **`vcpu::cancel_run`**: unlink a thread's run (its suspension or
deletion). -/
def fl4CancelRun (t : ObjRef) : SMonad Z Unit := do
  let vcOpt ← getRunVcpu t
  match vcOpt with
  | some vc => do
    fl4VcpuExtUpdate vc fun e => { e with runCaller := none }
    setRunVcpu t none
  | none => pure ()

/-- `vcpu::unbind`'s end of the VCPU's run: the caller in `TS_RUNNING_VM`
gets its `INTERRUPT` reply, a stale link is cleared. -/
def fl4VcpuEndRun (vc : ObjRef) : SMonad Z Unit := do
  let v ← getVcpu vc
  match v.vcpuExt.runCaller with
  | some c => do
    let st ← getThreadState c
    if st = .ext .runningVM then fl4CompleteRun c .interrupt 0 0 0
    else do
      fl4VcpuExtUpdate vc fun e => { e with runCaller := none }
      setRunVcpu c none
  | none => pure ()

/-- **`decode_set_tcb`'s run handling** before l4v's `associate_vcpu_tcb`:
the VCPU's own run ends, and so does the target's (a thread in an
`ARMVCPURun` is never also bound). -/
def fl4VcpuSetTcbPre (vc t : ObjRef) : SMonad Z Unit := do
  fl4VcpuEndRun vc
  let tv ← archThreadGet ArchTcb.tcbVcpu t
  match tv with
  | some old => fl4VcpuEndRun old
  | none => pure ()
  let rv ← getRunVcpu t
  NonDet.when (rv ≠ none) do
    let st ← getThreadState t
    if st = .ext .runningVM then fl4CompleteRun t .interrupt 0 0 0 else fl4CancelRun t

/-- FL4 `vcpu::unbind`'s dissociation half: ported `dissociateVcpuTcb` plus
resetting `OWNER_CPU` to 0. -/
def fl4DissociateVcpuTcb (vr t : ObjRef) : SMonad Z Unit := do
  dissociateVcpuTcb vr t
  fl4VcpuExtUpdate vr fun e => { e with ownerCpu := 0 }

/-- FL4 `decode_set_tcb`'s association half: ported `associateVcpuTcb` without
the eager `vcpuSwitch` when `t = curThread` (FL4 switches VCPU sysregs lazily
at kernel exit and tracks `vspace::set_vm_root` at the `Z.hw` boundary). -/
def fl4AssociateVcpuTcb (vcpuPtr t : ObjRef) : SMonad Z Unit := do
  let tVcpu ← archThreadGet ArchTcb.tcbVcpu t
  match tVcpu with
  | some p => fl4DissociateVcpuTcb p t
  | none => pure ()
  let v ← getVcpu vcpuPtr
  match v.vcpuTcb with
  | some p => fl4DissociateVcpuTcb vcpuPtr p
  | none => pure ()
  archThreadSet (fun atcb => { atcb with tcbVcpu := some vcpuPtr }) t
  vcpuUpdate vcpuPtr fun v => { v with vcpuTcb := some t }

/-! ## The invocations -/

/-- FL4's VCPU invocations. -/
inductive Fl4VcpuInvocation where
  | stateTransfer (vc frame : ObjRef) (mask : Word) (toFrame : Bool) (vgic : Word × List Word)
  | run (vc caller frame : ObjRef) (offset inMask outMask : Word) (vgic : Word × List Word)
  | setTcb (vc t : ObjRef)
  /-- `ARMVCPUReadReg` of FL4's register `field` (< 64) -/
  | readReg (vc : ObjRef) (field : Nat)
  /-- `ARMVCPUWriteReg` of FL4's register `field` (< 64, writable), `val`
  already sanitized -/
  | writeReg (vc : ObjRef) (field : Nat) (val : Word)
  /-- `ARMVCPUInjectIRQ`: list register `index` (< `num_lrs`, empty) gets `lr` -/
  | injectIrq (vc : ObjRef) (index : Nat) (lr : Word)
  /-- `ARMVCPUAckVPPI` of the vTimer's VPPI (`irq::TIMER_ID`, 27) -/
  | ackVppi (vc : ObjRef)
deriving Inhabited

/-! ### FL4's register invocations (`vcpu.rs` `decode_read_reg`,
`decode_write_reg`, `decode_inject_irq`, `decode_ack_vppi`)

They replace l4v's `decode_vcpu_read_register`, `decode_vcpu_write_register`,
`decode_vcpu_inject_irq` and `decode_vcpu_ack_vppi` (AARCH64/Arch) on FL4's
labels. FL4 reads and writes its 64-register view (`fl4VcpuRegGet` /
`fl4VcpuRegSet`) after `stall_vcpu` (`Arch::vcpu_flush`, here
`fl4VcpuFlush`; the SMP stalls are not modelled), not l4v's hardware
registers of the current VCPU. -/

/-- **`is_readonly_reg`**: FL4's VCPU registers `WriteReg` refuses. -/
def fl4VcpuRegReadOnly (r : Nat) : Bool :=
  r = vrFarEl2 ∨ r = vrHpfarEl2 ∨ r = vrEsrEl2 ∨ r = vrVgicVtr ∨ r = vrVgicMisr ∨
    r = vrVgicEisr ∨ r = vrVgicElrsr

/-- **`is_vgic_ap1r`**: GICv3's `ICH_AP1R<n>_EL2`, which a GICv2 VCPU does not have. -/
def fl4IsVgicAp1r (r : Nat) : Bool := vrVgicAp1r0 ≤ r ∧ r ≤ vrVgicAp1r3

/-- **`lr_is_empty`**: `State == 0` and (`HW == 1` or `EOI == 0`). -/
def lrIsEmpty (lr : Word) (gicV3 : Bool) : Bool :=
  let (state, hw, eoi) := lrFields lr gicV3
  state = 0 ∧ (hw ≠ 0 ∨ eoi = 0)

/-- `decode_inject_irq`'s list register value: pending, `EOI` = 1, `HW` = 0. -/
def fl4InjectLr (virq priority group : Word) (gicV3 : Bool) : Word :=
  if gicV3 then
    ((1 : Word) <<< 62) ||| ((group &&& 1) <<< 60) ||| ((priority &&& 0xff) <<< 48) |||
      ((1 : Word) <<< 41) ||| virq
  else
    ((group &&& 1) <<< 30) ||| ((1 : Word) <<< 28) ||| ((priority &&& 0x1f) <<< 23) |||
      ((1 : Word) <<< 19) ||| (virq &&& 0x3ff)

/-- **`decode_read_reg`**: `field` below 64, and an LR only below
`num_lrs`. -/
def decodeFl4VcpuReadReg (vc : ObjRef) (args : List Data) : SEMonad Z Fl4VcpuInvocation := do
  NonDetE.whenE (args.length < 1) <| NonDetE.throwError .truncatedMessage
  let field := (the args[0]?).toNat
  NonDetE.whenE (field ≥ vrNum) <| NonDetE.throwError (.invalidArgument 0)
  NonDetE.whenE (field ≥ vrVgicLr0 ∧ field - vrVgicLr0 ≥ fl4NumLrs) <|
    NonDetE.throwError (.invalidArgument 0)
  NonDetE.returnOk (.readReg vc field)

/-- **`decode_write_reg`**: `field` below 64 and not read-only, an LR only
below `num_lrs` and with a legal virtual INTID (`sanitize_vgic_lr`); the
value sanitized as FL4 does (`HCR_EL2`, the VGIC `HCR`, an LR). -/
def decodeFl4VcpuWriteReg (vc : ObjRef) (args : List Data) : SEMonad Z Fl4VcpuInvocation := do
  NonDetE.whenE (args.length < 2) <| NonDetE.throwError .truncatedMessage
  let field := (the args[0]?).toNat
  let val := the args[1]?
  NonDetE.whenE (field ≥ vrNum ∨ fl4VcpuRegReadOnly field) <|
    NonDetE.throwError (.invalidArgument 0)
  if field ≥ vrVgicLr0 then do
    NonDetE.whenE (field - vrVgicLr0 ≥ fl4NumLrs) <| NonDetE.throwError (.invalidArgument 0)
    match sanitizeVgicLr val fl4GicV3 with
    | none => NonDetE.throwError (.invalidArgument 1)
    | some san => NonDetE.returnOk (.writeReg vc field san)
  else
    let v := if field = vrHcr then sanitizeHcr val
      else if field = vrVgicHcr then sanitizeVgicHcr val fl4GicV3 else val
    NonDetE.returnOk (.writeReg vc field v)

/-- **`decode_inject_irq`**: `MR0` = `virq | priority << 16 | group << 24 |
index << 32`; `index` below `num_lrs`, `group` at most 1, `virq` at most
1019 (or an LPI, at least 8192, on a GICv3); the list register must be
empty. FL4 checks emptiness after `stall_vcpu`, so the flush happens here,
before that last check (it also happens on its `DeleteFirst`). -/
def decodeFl4VcpuInjectIrq (vc : ObjRef) (args : List Data) : SEMonad Z Fl4VcpuInvocation := do
  NonDetE.whenE (args.length < 1) <| NonDetE.throwError .truncatedMessage
  let mr0 := the args[0]?
  let virq := mr0 &&& 0xffff
  let priority := (mr0 >>> 16) &&& 0xff
  let group := (mr0 >>> 24) &&& 0xff
  let index := ((mr0 >>> 32) &&& 0xff).toNat
  let lrs := fl4NumLrs
  NonDetE.whenE (index ≥ lrs) <| NonDetE.throwError (.rangeError 0 (BitVec.ofNat 64 (lrs - 1)))
  NonDetE.whenE (group > 1) <| NonDetE.throwError (.rangeError 0 1)
  NonDetE.whenE (virq > 1019 ∧ ¬(fl4GicV3 ∧ virq ≥ 8192)) <|
    NonDetE.throwError (.rangeError 0 1019)
  NonDetE.liftE <| fl4VcpuFlush vc
  let cur ← NonDetE.liftE <| fl4VcpuGet vc (vrVgicLr0 + index)
  NonDetE.unlessE (lrIsEmpty cur fl4GicV3) <| NonDetE.throwError .deleteFirst
  NonDetE.returnOk (.injectIrq vc index (fl4InjectLr virq priority group fl4GicV3))

/-- **`decode_ack_vppi`**: only the vTimer's VPPI (`irq::TIMER_ID`, 27). -/
def decodeFl4VcpuAckVppi (vc : ObjRef) (args : List Data) : SEMonad Z Fl4VcpuInvocation := do
  NonDetE.whenE (args.length < 1) <| NonDetE.throwError .truncatedMessage
  NonDetE.whenE (the args[0]? ≠ 27) <| NonDetE.throwError (.invalidArgument 0)
  NonDetE.returnOk (.ackVppi vc)

/-- **`decode_state_transfer`** (`toFrame`: ReadState). -/
def decodeVcpuStateTransfer (vc : ObjRef) (args : List Data) (excaps : List (Cap × CslotPtr))
    (toFrame : Bool) : SEMonad Z Fl4VcpuInvocation := do
  NonDetE.whenE (args.length < 2 ∨ excaps = []) <| NonDetE.throwError .truncatedMessage
  let offset := the args[0]?
  let m := the args[1]?
  NonDetE.whenE (m &&& ~~~smAll ≠ 0) <| NonDetE.throwError (.invalidArgument 1)
  let cap := (the excaps[0]?).1
  match frameRightsDev cap, stateWindow cap offset with
  | some (R, dev), some w => do
    NonDetE.whenE (dev ∨ R = vmKernelOnly ∨ (toFrame ∧ R ≠ vmReadWrite)) <|
      NonDetE.throwError (.invalidCapability 1)
    match w with
    | none => NonDetE.throwError (.invalidArgument 0)
    | some frame => do
      if ¬toFrame ∧ m &&& (smVgic ||| smVgicLr) ≠ 0 then do
        let vg ← NonDetE.liftE <| readVgicFrame frame
        match vg with
        | some vg => NonDetE.returnOk (.stateTransfer vc frame m toFrame vg)
        | none => NonDetE.throwError (.invalidArgument 1)
      else NonDetE.returnOk (.stateTransfer vc frame m toFrame (0, []))
  | _, _ => NonDetE.throwError (.invalidCapability 1)

/-- **`decode_run`** (module docstring). -/
def decodeVcpuRun (vc : ObjRef) (args : List Data) (calling : Bool) :
    SEMonad Z Fl4VcpuInvocation := do
  NonDetE.unlessE calling <| NonDetE.throwError .illegalOperation
  NonDetE.whenE (args.length < 3) <| NonDetE.throwError .truncatedMessage
  let ct ← NonDetE.liftE <| NonDet.gets fun s : State Z => s.curThread
  let offset := the args[0]?
  let inMask := the args[1]?
  let outMask := the args[2]?
  NonDetE.whenE (inMask &&& ~~~smAll ≠ 0) <| NonDetE.throwError (.invalidArgument 1)
  NonDetE.whenE (outMask &&& ~~~smAll ≠ 0) <| NonDetE.throwError (.invalidArgument 2)
  let buf ← NonDetE.liftE <| getCap (ct, tcbCnodeIndex 2)
  match frameRightsDev buf, stateWindow buf offset with
  | some (R, dev), some w => do
    NonDetE.whenE (dev ∨ R ≠ vmReadWrite) <| NonDetE.throwError .illegalOperation
    match w with
    | none => NonDetE.throwError (.invalidArgument 0)
    | some frame => do
      let v ← NonDetE.liftE <| getVcpu vc
      let ctVcpu ← NonDetE.liftE <| archThreadGet ArchTcb.tcbVcpu ct
      NonDetE.whenE (v.vcpuTcb = none ∨ v.vcpuTcb = some ct ∨ ctVcpu ≠ none) <|
        NonDetE.throwError .illegalOperation
      NonDetE.whenE (v.vcpuExt.runCaller ≠ none) <| NonDetE.throwError .deleteFirst
      if inMask &&& (smVgic ||| smVgicLr) ≠ 0 then do
        let vg ← NonDetE.liftE <| readVgicFrame frame
        match vg with
        | some vg => NonDetE.returnOk (.run vc ct frame offset inMask outMask vg)
        | none => NonDetE.throwError (.invalidArgument 1)
      else NonDetE.returnOk (.run vc ct frame offset inMask outMask (0, []))
  | _, _ => NonDetE.throwError .illegalOperation

/-- **FL4's VCPU invocations' effects** (`[]`: the caller's `Restart`
reply; a run leaves its caller in `TS_RUNNING_VM`, or `Running` with the
reply of `fl4CompleteRun`). -/
def fl4PerformVcpuInv (i : Fl4VcpuInvocation) : SMonad Z (List Data) :=
  match i with
  | .stateTransfer vc frame m toFrame vg => do
    fl4VcpuFlush vc
    if toFrame then fl4ReadStateToFrame vc frame m else fl4WriteStateFromFrame vc frame m vg
    return []
  | .run vc ct frame offset inMask outMask vg => do
    fl4VcpuFlush vc
    fl4WriteStateFromFrame vc frame inMask vg
    fl4VcpuExtUpdate vc fun e => { e with runCaller := some ct, runOffset := offset, runOutMask := outMask }
    setRunVcpu ct (some vc)
    setThreadState ct (.ext .runningVM)
    fl4VcpuCheck ct
    return []
  | .setTcb vc t => do
    fl4VcpuSetTcbPre vc t
    fl4AssociateVcpuTcb vc t
    return []
  | .readReg vc field => do
    -- `decode_read_reg`: the reply's MR0 (`reply1`)
    fl4VcpuFlush vc
    let val ← if field = vrVgicVtr then pure abiVgicVtr
      else if ¬fl4GicV3 ∧ fl4IsVgicAp1r field then pure 0
      else fl4VcpuGet vc field
    return [val]
  | .writeReg vc field val => do
    -- `decode_write_reg`'s writes
    fl4VcpuFlush vc
    NonDet.when (¬(¬fl4GicV3 ∧ fl4IsVgicAp1r field)) do
      fl4VcpuSet vc field val
      NonDet.when (field ≥ vrVgicLr0 ∨ field = vrVgicHcr ∨ field = vrVgicVmcr) do
        vcpuUpdate vc fun v => syncVgicStatus v fl4NumLrs fl4GicV3
    return []
  | .injectIrq vc index lr => do
    -- `decode_inject_irq`'s writes (the flush was in the decode)
    fl4VcpuSet vc (vrVgicLr0 + index) lr
    vcpuUpdate vc fun v => syncVgicStatus v fl4NumLrs fl4GicV3
    return []
  | .ackVppi vc => do
    -- `decode_ack_vppi`: `VPPI_MASKED` bit 0 is l4v's vTimer mask
    fl4VcpuFlush vc
    vcpuUpdate vc fun v =>
      { v with vcpuVppiMasked := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer false }
    return []

/-! ## Guest exits -/

/-- A guest exit of an `ARMVCPURun` (FL4's AArch64 entry,
`fl4-kernel-aarch64/src/entry.rs`): the stop reason and its three words. -/
structure RunExit where
  stop : RunStop
  w1 : Word
  w2 : Word
  w3 : Word
deriving Inhabited

/-- **`handle_vcpu_run_exit`** / **`handle_vcpu_run_vppi`** before the
scheduler: the time stamp, the end of the current thread's run (for a
vTimer VPPI first its mask, and the IRQ masked), the budget check. -/
def fl4HandleVcpuRunExit (e : RunExit) : SMonad Z Unit := do
  updateTimeStamp
  let ct ← NonDet.gets fun s : State Z => s.curThread
  NonDet.when (e.stop = .vppi) do
    let vcOpt ← getRunVcpu ct
    match vcOpt with
    | some vc => NonDet.when (e.w1 = 27) do -- `irq::TIMER_ID`
        let v ← getVcpu vc
        let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
        setVcpu vc { v with vcpuVppiMasked := mk }
    | none => pure ()
    -- `mask_irq(irq::of(irq_id, cpu))`: this core's banked PPI, in the
    -- one-core view l4v's IRQ of the INTID
    doMachineOp (maskInterrupt true (ucast irqLen e.w1))
  fl4CompleteRun ct e.stop e.w1 e.w2 e.w3
  let _ ← checkBudget
  return ()

end

end

end Fl4SpecA64
