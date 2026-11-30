/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **TCB extensions on
AArch64**, the TCB invocations of FL4 that l4v's `decode_tcb_invocation`
does not have, modelled on FL4's Rust (`crates/fl4-core/src/tcb.rs`,
`crates/fl4-core/src/arch/aarch64/tcb.rs`). The x86 port's
`Fl4Spec/Ext/Tcb` with the AArch64 differences: no debug API (FL4's AArch64
build has no `HARDWARE_DEBUG_API`), a 520-byte FPU image, l4v's AArch64
FPU state, and the AArch64 labels `TCBSetPACKeys` and `TCBSetHighVSpace`.

1. l4h 0002: `TCBReadFPU` (to a frame) and `TCBWriteFPU` (from a frame):
   the first extra cap, a non-device frame cap that is not kernel-only (and
   read-write for ReadFPU), and an offset in it, 64-byte aligned, with room
   for the FPU image (`FPU_STATE_SIZE`, `64 * 8 + 8` = 520 bytes: V0..V31,
   FPSR, FPCR). FL4 first saves the target's live FPU registers into its TCB
   (`Arch::fpu_flush`; the registers and the owner are left as they were),
   which is l4v's `save_fpu_state` when the target is the FPU owner. ReadFPU
   then writes the 520 bytes at the frame offset (`fl4FpuToFrame`: only those
   bytes change, their values are left open, since the byte layout of l4v's
   `fpu_state` is not modelled). WriteFPU sets the target's saved FPU state
   (l4v's `user_context` keeps it) to the frame's image (any value here, the
   decoding is not modelled), and reloads the registers when the target owns
   the FPU (`fpu_reload`, l4v's `load_fpu_state`).
2. l4h 0003: `TCBSetTimer` (two arguments): a deadline and a badge for the
   thread's TCB timer (`Ext/Timer`; the timer queue is not modelled: the
   invocation may set `reprogram_timer`, never clears it).
3. FL4's `TCBSetFlags`: l4v's, except that the flags word is FL4's (the
   `TRAP_SYSCALLS` bit of l4h 0001 is not one of l4v's `TcbFlag`s, so it is
   not kept, and the reply's word is any word of the new flags), and FL4
   does not restore the FPU lazily when the FPU is enabled
   (`arch_post_set_flags`'s `lazy_fpu_restore`).
4. FL4 AArch64: `TCBSetPACKeys(flags, ten key words)`: eleven words
   (`TruncatedMessage`); flags within `pac_flag::MASK` (`InvalidArgument
   0`); non-zero flags only with pointer authentication
   (`Fl4A64Platform.hasPauth`, else `IllegalOperation`). The keys, the
   enables and the key epoch are TCB state that l4v's `arch_tcb` does not
   have: the invocation changes no modelled state.
5. FL4 AArch64: `TCBSetHighVSpace` binds an `ArmHighVSpace` cap in the
   seventh TCB slot (6): `Ext/ArmHighVSpace` (generation 4); the
   dispatcher does not route it here.

The ported modules are not changed.
-/
import Fl4SpecA64.Decode
import Fl4SpecA64.Ext.Platform
import Fl4SpecA64.Ext.Label

namespace Fl4SpecA64

open Fl4Spec

noncomputable section
open Classical

/-- FL4's AArch64 TCB invocations that l4v does not have. -/
inductive Fl4TcbInvocation where
  | fpuTransfer (t : ObjRef) (toFrame : Bool) (frame : ObjRef)
  | setTimer (t : ObjRef) (deadline badge : Data)
  | setFlags (t : ObjRef) (clearFlags setFlags : Data)
  | setPacKeys (t : ObjRef) (flags : Data) (keys : List Data)
deriving Inhabited

/-- `fl4_abi::consts::FPU_STATE_SIZE` on AArch64, in bytes. -/
def fl4FpuStateSize : Nat := 64 * 8 + 8

/-- `fl4_abi::consts::pac_flag::MASK`. -/
def fl4PacFlagMask : Data := 0xf

/-- **FL4's ReadFPU write of the FPU image into the user frame**: only
`underlyingMemory` changes, at the addresses whose offset from `frame`
(modulo `2^64`) is below `fl4FpuStateSize`; the values are left open. -/
def fl4FpuToFrame (frame : Word) : MachineMonad Unit := do
  let um ← NonDet.gets MachineState.underlyingMemory
  let um' ← NonDet.select
    {um' : Word → Word8 | ∀ a : Word, fl4FpuStateSize ≤ (a - frame).toNat → um' a = um a}
  NonDet.modify fun ms => { ms with underlyingMemory := um' }

section
variable {Z : Type} [StateExt Z]

/-- FL4's `syscall_arg`: message register `i` of thread `t` (a CPU message
register, else word `i + 1` of the IPC buffer, else 0). -/
def fl4GetMr (t : ObjRef) (buf : Option ObjRef) (i : Nat) : SMonad Z Data := do
  let context ← threadGet (archTcbGetRegisters ∘ Tcb.tcbArch) t
  if h : i < msgRegisters.length then return context (msgRegisters[i]'h)
  else match buf with
    | none => return 0
    | some p => loadWordOffs p (i + 1)

/-- The caller's argument `i`. -/
def fl4Arg (buf : Option ObjRef) (i : Nat) : SEMonad Z Data := do
  let caller ← NonDetE.liftE <| NonDet.gets fun s : State Z => s.curThread
  NonDetE.liftE <| fl4GetMr caller buf i

/-- FL4's `fpu_transfer` checks (l4h 0002): `toFrame` for ReadFPU. -/
def decodeFl4FpuTransfer (toFrame : Bool) (args : List Data) (t : ObjRef)
    (excaps : List (Cap × CslotPtr)) : SEMonad Z Fl4TcbInvocation := do
  NonDetE.whenE (excaps = [] ∨ args.length < 1) <| NonDetE.throwError .truncatedMessage
  let offset ← NonDetE.returnOk <| the args[0]?
  match (the excaps[0]?).1 with
  | .archObjectCap (.frameCap base rights sz dev _) =>
    if dev ∨ rights = vmKernelOnly ∨ (toFrame ∧ rights ≠ vmReadWrite)
    then NonDetE.throwError (.invalidCapability 1)
    else do
      let size := 2 ^ pageBitsForSize sz
      NonDetE.whenE (offset.toNat % 64 ≠ 0 ∨ offset.toNat ≥ size ∨ size - offset.toNat < fl4FpuStateSize) <|
        NonDetE.throwError (.invalidArgument 0)
      NonDetE.returnOk (.fpuTransfer t toFrame (base + offset))
  | _ => NonDetE.throwError (.invalidCapability 1)

/-- FL4's `TCBSetTimer` (l4h 0003). -/
def decodeFl4SetTimer (args : List Data) (t : ObjRef) : SEMonad Z Fl4TcbInvocation := do
  NonDetE.whenE (args.length < 2) <| NonDetE.throwError .truncatedMessage
  NonDetE.returnOk (.setTimer t (the args[0]?) (the args[1]?))

/-- FL4's `decode_set_flags`. -/
def decodeFl4SetFlags (args : List Data) (t : ObjRef) : SEMonad Z Fl4TcbInvocation := do
  NonDetE.whenE (args.length < 2) <| NonDetE.throwError .truncatedMessage
  NonDetE.returnOk (.setFlags t (the args[0]?) (the args[1]?))

/-- FL4's `decode_set_pac_keys` (AArch64). -/
def decodeFl4SetPacKeys (args : List Data) (buf : Option ObjRef) (t : ObjRef) :
    SEMonad Z Fl4TcbInvocation := do
  NonDetE.whenE (args.length < 11) <| NonDetE.throwError .truncatedMessage
  let flags ← fl4Arg buf 0
  NonDetE.whenE (flags &&& ~~~fl4PacFlagMask ≠ 0) <| NonDetE.throwError (.invalidArgument 0)
  NonDetE.whenE (flags ≠ 0 ∧ fl4A64Platform.hasPauth = false) <| NonDetE.throwError .illegalOperation
  let keys ← NonDetE.mapME (fl4Arg buf) (List.range' 1 10)
  NonDetE.returnOk (.setPacKeys t flags keys)

/-- The decoder of an FL4 TCB label (`none` for the labels this module does
not decode). -/
def decodeFl4TcbExt? (l : Fl4ExtLabel) (args : List Data) (t : ObjRef)
    (excaps : List (Cap × CslotPtr)) (buf : Option ObjRef) : Option (SEMonad Z Fl4TcbInvocation) :=
  match l with
  | .tcbReadFpu => some (decodeFl4FpuTransfer true args t excaps)
  | .tcbWriteFpu => some (decodeFl4FpuTransfer false args t excaps)
  | .tcbSetTimer => some (decodeFl4SetTimer args t)
  | .tcbSetPACKeys => some (decodeFl4SetPacKeys args buf t)
  | _ => none

/-- FL4's `Arch::fpu_flush` of a thread: its live FPU registers saved into
its TCB if it owns the FPU. -/
def fl4FpuFlush (t : ObjRef) : SMonad Z Unit := do
  let owner ← NonDet.gets fun s : State Z => s.archState.armCurrentFpuOwner
  NonDet.when (owner = some t) (saveFpuState t)

/-- The invocations (the module docstring). -/
def invokeFl4Tcb : Fl4TcbInvocation → PMonad Z (List Data)
  | .fpuTransfer t toFrame frame => NonDetE.liftE <| do
    fl4FpuFlush t
    if toFrame then
      doMachineOp (fl4FpuToFrame frame)
    else do
      let v ← NonDet.select (Set.univ : Set FpuState)
      asUser t (NonDet.modify fun uc => { uc with userFpuState := v })
      let owner ← NonDet.gets fun s : State Z => s.archState.armCurrentFpuOwner
      NonDet.when (owner = some t) (loadFpuState t)
    return []
  | .setTimer .. => NonDetE.liftE <| do
    let b ← NonDet.select (Set.univ : Set Bool)
    NonDet.modify fun σ => { σ with reprogramTimer := σ.reprogramTimer || b }
    return []
  | .setFlags t clearFlags setFlags' => NonDetE.liftE <| do
    let flags ← threadGet Tcb.tcbFlags t
    let newFlags ← pure (flags \ wordToTcbFlags clearFlags ∪ wordToTcbFlags setFlags')
    Fl4SpecA64.setFlags t newFlags
    NonDet.when (TcbFlag.fpuDisabled ∈ newFlags) (fpuRelease t)
    let w ← NonDet.select {w | wordToTcbFlags w = newFlags}
    return [w]
  | .setPacKeys .. => NonDetE.returnOk []

end

end

end Fl4SpecA64
