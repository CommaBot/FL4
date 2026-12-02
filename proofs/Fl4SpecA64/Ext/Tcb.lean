/-
FL4's AArch64 TCB invocation extensions. See PORTING.md for the comparison
with the ported TCB operations and seL4. These definitions use the existing
architecture cap, FPU state, timer, and MCS budget types.
-/
import Fl4SpecA64.Decode
import Fl4SpecA64.Ext.Platform
import Fl4SpecA64.Ext.Label
import Fl4SpecA64.Ext.SchedControl
import Fl4SpecA64.Ext.Timer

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

/-- A native or Stage-2 frame has the same object, geometry, and rights for
TCB operations. Mapping metadata does not participate. -/
def fl4TcbFrame : Cap → Option (ObjRef × CapRights × VMPageSize × Bool)
  | .archObjectCap c =>
      if c.isFrameCap then some (c.acapObj, c.acapRights, c.acapFsize, archCapIsDevice c) else none
  | _ => none

/-- The slot replacement frame test uses exact object identity in either
mapping kind. For other cap families it uses the existing object test. -/
def fl4TcbSameObject (cap live : Cap) : Prop :=
  match fl4TcbFrame cap, fl4TcbFrame live with
  | some (p, _, sz, dev), some (q, _, sz', dev') => p = q ∧ sz = sz' ∧ dev = dev'
  | some _, none => False
  | none, _ => sameObjectAs cap live

/-- FL4's guest mask and illegal-mode fallback from AArch64 `regs.rs`. -/
def fl4SanitiseRegister (guest : Bool) (r : Register) (v : Word) : Word :=
  match r with
  | .spsrEl1 =>
    if guest then
      let mode := v &&& 0x1f
      (v &&& 0x00000000f3f01fc0) |||
        (if mode = 0 ∨ mode = 4 ∨ mode = 5 then mode else 5)
    else sanitiseRegister false r v
  | _ => v

theorem fl4SanitiseRegister_native (r : Register) (v : Word) :
    fl4SanitiseRegister false r v = sanitiseRegister false r v := by
  cases r <;> rfl

theorem fl4SanitiseRegister_guest_agrees (v : Word)
    (hmode : v &&& 0x1f = 0 ∨ v &&& 0x1f = 4 ∨ v &&& 0x1f = 5)
    (hbits : (v &&& 0x00000000f3f01fc0) ||| (v &&& 0x1f) = v) :
    fl4SanitiseRegister true .spsrEl1 v = sanitiseRegister true .spsrEl1 v := by
  simp only [fl4SanitiseRegister, sanitiseRegister, if_true, true_and, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rw [if_pos hmode, if_pos hmode]
  exact hbits

/-- AArch64 saves 64 little-endian vector words followed by FPSR/FPCR. -/
def fl4FpuToFrame (frame : Word) (image : FpuState) : MachineMonad Unit := do
  NonDet.mapMx (fun i : Fin fpuRegsLen =>
    storeWord (frame + BitVec.ofNat 64 (8 * i.val)) (image.fpuRegs i)) (List.finRange fpuRegsLen)
  storeWord (frame + 512)
    (BitVec.ofNat 64 (image.fpuSr.toNat + image.fpuCr.toNat * 2 ^ 32))

/-- FL4 sanitises the two 32-bit control words of the user-written image. -/
def fl4FpuFromFrame (frame : Word) : MachineMonad FpuState := do
  let words ← NonDet.mapM (fun i => loadWord (frame + BitVec.ofNat 64 (8 * i))) (List.range fpuRegsLen)
  let control ← loadWord (frame + 512)
  return ⟨fun i => words.getD i.val 0,
    BitVec.ofNat 32 control.toNat &&& 0xf800009f,
    BitVec.ofNat 32 (control.toNat / 2 ^ 32) &&& 0x07ff9f07⟩

/-- FL4's raw flags word. Its ported projection forgets TRAP_SYSCALLS. -/
def fl4TcbFlagsWord (old clear set : Word) : Word := (old &&& ~~~clear) ||| (set &&& 3)

/-- The local per-core deadline queue. The order among existing equal deadlines
is retained. FL4 removes the old target entry first, then inserts after all
existing entries with deadline ≤ the supplied deadline. -/
def fl4SetTcbTimer (queue : List (ObjRef × Fl4TcbTimer)) (target : ObjRef)
    (deadline : Time) (badge : Data) : List (ObjRef × Fl4TcbTimer) × Bool :=
  let rest := queue.filter fun e => e.1 != target
  if deadline = 0 then (rest, false)
  else
    let before := fun e : ObjRef × Fl4TcbTimer => decide (e.2.deadline ≤ deadline)
    let earlier := rest.takeWhile before
    (earlier ++ [(target, ⟨deadline, badge⟩)] ++ rest.dropWhile before, earlier.isEmpty)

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
  match fl4TcbFrame (the excaps[0]?).1 with
  | some (base, rights, sz, dev) =>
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

/-- FL4 accepts mapped Stage-2 VSpace roots in the ordinary VTable slot. -/
def fl4MappedStage2Root : Cap → Bool
  | .archObjectCap (.ext (.stage2VSpaceCap _ (some _))) => true
  | _ => false

/-- The common CSpace/VSpace decode, extending the derived root check. -/
def fl4DecodeCvSpace (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) : SEMonad Z TcbInvocation := do
  NonDetE.whenE (args.length < 2 ∨ excaps.length < 2) <| NonDetE.throwError .truncatedMessage
  let crootData := the args[0]?
  let vrootData := the args[1]?
  let (crootCap, crootSlot) := the excaps[0]?
  let (vrootCap, vrootSlot) := the excaps[1]?
  let canChgCr ← NonDetE.liftE <| NonDet.liftM not <| slotCapLongRunningDelete <|
    getTcbCtablePtr (objRefOf cap)
  let canChgVr ← NonDetE.liftE <| NonDet.liftM not <| slotCapLongRunningDelete <|
    getTcbVtablePtr (objRefOf cap)
  NonDetE.unlessE (canChgCr ∧ canChgVr) <| NonDetE.throwError .illegalOperation
  let croot ← deriveCap crootSlot <|
    (if crootData = 0 then id else updateCapData false crootData) crootCap
  NonDetE.unlessE (isCnodeCap croot) <| NonDetE.throwError .illegalOperation
  let vroot ← deriveCap vrootSlot <|
    (if vrootData = 0 then id else updateCapData false vrootData) vrootCap
  NonDetE.unlessE (isValidVtableRoot vroot ∨ fl4MappedStage2Root vroot) <|
    NonDetE.throwError .illegalOperation
  NonDetE.returnOk <| .threadControlCaps (objRefOf cap) slot none none
    (some (croot, crootSlot)) (some (vroot, vrootSlot)) none

/-- The native and unmatched-cap cases run the ported decode directly,
including its derivation and error order. Inspecting the Stage-2 variant
does not perform a lookup or a failing state action. -/
def fl4DecodeTcbConfigure (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) : SEMonad Z TcbInvocation :=
  if fl4MappedStage2Root (the excaps[1]?).1 then do
    NonDetE.whenE (args.length < 3) <| NonDetE.throwError .truncatedMessage
    NonDetE.whenE (excaps.length < 3) <| NonDetE.throwError .truncatedMessage
    let buffer ← decodeSetIpcBuffer [the args[2]?] cap slot [the excaps[2]?]
    let space ← fl4DecodeCvSpace (args.take 2) cap slot (excaps.take 2)
    NonDetE.returnOk <| .threadControlCaps (objRefOf cap) slot none none
      space.tcNewCroot space.tcNewVroot buffer.tcNewBuffer
  else decodeTcbConfigure args cap slot excaps

def fl4DecodeSetSpace (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) : SEMonad Z TcbInvocation :=
  if fl4MappedStage2Root (the excaps[2]?).1 then do
    NonDetE.whenE (args.length < 2 ∨ excaps.length < 3) <| NonDetE.throwError .truncatedMessage
    let space ← fl4DecodeCvSpace (args.take 2) cap slot ((excaps.drop 1).take 2)
    let faultHandler ← checkHandlerEp 1 (the excaps[0]?)
    NonDetE.returnOk <| .threadControlCaps (objRefOf cap) slot (some faultHandler) none
      space.tcNewCroot space.tcNewVroot none
  else decodeSetSpace args cap slot excaps

theorem fl4DecodeTcbConfigure_eq_l4v (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) (h : fl4MappedStage2Root (the excaps[1]?).1 = false) :
    fl4DecodeTcbConfigure (Z := Z) args cap slot excaps = decodeTcbConfigure args cap slot excaps := by
  simp [fl4DecodeTcbConfigure, h]

theorem fl4DecodeSetSpace_eq_l4v (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) (h : fl4MappedStage2Root (the excaps[2]?).1 = false) :
    fl4DecodeSetSpace (Z := Z) args cap slot excaps = decodeSetSpace args cap slot excaps := by
  simp [fl4DecodeSetSpace, h]

/-- Temporary TCB-local spelling of MCS-18's `fl4SchedContextResume`.
At the Stage-3 merge, import `Ext.SchedBudget` and use its definition.
Both callers enter this operation with the SC bound to the target. -/
def fl4TcbResumeScBeforeJoin (scPtr : ObjRef) : SMonad Z Unit := do
  let sc ← getSchedContext scPtr
  let tptr ← NonDet.assertOpt sc.scTcb
  let sched ← NonDet.gets (schedulable tptr)
  NonDet.when sched <| do
    let ts ← threadGet Tcb.tcbState tptr
    let ready ← getScRefillReady scPtr
    let sufficient : Bool ← NonDet.getsThe fun s => (do
      let head ← readRefillHead scPtr
      Lookup.oreturn (fl4RefillSufficient 0 head)) s
    NonDet.when (runnable ts ∧ scActive sc ∧ ¬(ready ∧ sufficient)) <| do
      let d ← threadGet Tcb.tcbDomain tptr
      let prio ← threadGet Tcb.tcbPriority tptr
      let queue ← getTcbQueue d prio
      NonDet.assert (¬(tptr ∈ queue))
      postpone scPtr

/-- FL4 re-reads the SC after IPC cancellation and the Restart write. -/
def fl4TcbRestart (t : ObjRef) : SMonad Z Unit := do
  let state ← getThreadState t
  NonDet.when (¬runnable state ∧ ¬idle state) <| do
    cancelIpc t
    setThreadState t .restart
    let sc ← getTcbObjRef Tcb.tcbSchedContext t
    ifSporadicCurScTestRefillUnblockCheck sc
    NonDet.maybeM fl4TcbResumeScBeforeJoin sc
    testPossibleSwitchTo t

/-- Binding a TCB to an SC in the local view, where migration is identity. -/
def fl4TcbBindSc (sc t : ObjRef) : SMonad Z Unit := do
  setTcbObjRef tcbSchedContextUpdate t (some sc)
  setScObjRef scTcbUpdate sc (some t)
  ifSporadicActiveCurScTestRefillUnblockCheck (some sc)
  fl4TcbResumeScBeforeJoin sc
  let eligible ← NonDet.gets (schedulable t)
  NonDet.when eligible <| do
    tcbSchedAction tcbSchedEnqueue t
    rescheduleRequired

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
      let image ← asUser t getFPUState
      doMachineOp (fl4FpuToFrame frame image)
    else do
      let image ← doMachineOp (fl4FpuFromFrame frame)
      asUser t (setFPUState image)
      let owner ← NonDet.gets fun s : State Z => s.archState.armCurrentFpuOwner
      NonDet.when (owner = some t) (setArmCurrentFpuOwner none)
    return []
  | .setTimer target deadline badge => NonDetE.liftE <| do
    -- The per-core timer footprint is related outside the ported state.
    let queue ← NonDet.select (Set.univ : Set (List (ObjRef × Fl4TcbTimer)))
    let (_, earliest) := fl4SetTcbTimer queue target deadline badge
    NonDet.modify fun σ => { σ with reprogramTimer := σ.reprogramTimer || earliest }
    return []
  | .setFlags t clearFlags setFlags' => NonDetE.liftE <| do
    let flags ← threadGet Tcb.tcbFlags t
    let old ← NonDet.select {old : Word | wordToTcbFlags old = flags}
    let newWord := fl4TcbFlagsWord old clearFlags setFlags'
    Fl4SpecA64.setFlags t (wordToTcbFlags newWord)
    NonDet.when (newWord &&& 1 ≠ 0) (fpuRelease t)
    return [newWord]
  | .setPacKeys .. => NonDetE.returnOk []

end

end

end Fl4SpecA64
