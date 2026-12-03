/-
FL4 differences (Fl4SpecA64/PORTING.md, "Ext boundary"): **finalisation,
suspension and retype with FL4's AArch64 objects**, the layout of the x86
port's `Fl4Spec/Ext/VirtFinalise.lean`.

Finalisation (FL4 `objects.rs` `finalise_cap_object`): `fl4FinaliseCap` is
l4v's `finalise_cap` (CSpace_A, ported unchanged as `finaliseCap`) with these
hooks, the ported behaviour otherwise:

* (generation 6, by the cap's kind as FL4's `is_ept`) a Stage-2 frame cap
  (`stage2FrameCap`, final or not): `extUnmapPage .stage2` of its entry
  (FL4 `ept::unmap`, a no-op unless its ASID still names a Stage-2 root); a
  plain frame cap whose ASID names an `ArmHighVSpace`: `extUnmapPage .high`
  (FL4 `unmap_page`'s `ROOT_HIGH` walk), one whose ASID names a Stage-2
  root: nothing (FL4 `unmap_page`'s `unmap_root` finds no Stage-1 or high
  root); otherwise l4v's (the ported `unmap_page` walks only l4v's page
  tables);
* a final page table cap mapped in one: `extUnmapTable` (FL4
  `vspace::unmap_page_table`, which dispatches on the root's kind);
* a final assigned Stage-2 VSpace or `ArmHighVSpace` cap: l4v's
  `delete_asid` of its ASID and root (FL4 `vspace::delete_asid`, whose tag
  check is the kind of the object the entry names);
* a final VCPU cap: the end of its run (`fl4VcpuEndRun`, FL4
  `vcpu::unbind`'s first half), then l4v's (`vcpu_finalise`, the rest of
  the unbinding);
* a final thread cap: `fl4CancelRun` and, if bound to a VCPU `v`,
  `fl4VcpuEndRun v` (FL4 `vcpu::detach`, `vcpu.rs:324-330`; a no-op when
  `runCaller = none`), then l4v's (`prepare_thread_delete` dissociates the
  bound VCPU).

l4v's recursive delete and revoke call `finalise_cap` directly, so this
module has their copies with `fl4FinaliseCap` for `finaliseCap`, as the x86
module: `fl4RecDelF` / `fl4RecDel` (`rec_del`), `fl4CapDelete`,
`fl4CapRevokeF` / `fl4CapRevoke`, `fl4InvokeCnode` (`invoke_cnode`),
`fl4InstallTcbCap`, `fl4InstallTcbFrameCap` and `fl4InvokeTcb`
(`invoke_tcb`), whose `Suspend` and `CopyRegisters` with `suspend_source`
first `fl4CancelRun` (FL4's `sched::suspend` starts with
`vcpu::cancel_run`).

Retype (`fl4InvokeUntypedA64`): FL4's `fl4InvokeUntyped` followed by
`vcpu::init` (`fl4VcpuInit`) on each new VCPU, as the x86 module's.

The ported modules are not changed.
-/
import Fl4SpecA64.Ext.ARMVCPURun
import Fl4SpecA64.Ext.TcbSize
import Fl4SpecA64.Ext.Tcb

namespace Fl4SpecA64

open Fl4Spec

noncomputable section
open Classical

section
variable {Z : Type} [StateExt Z]

/-! ## Finalisation -/

/-- The kind of FL4 root an ASID names, if an FL4 root. -/
def extKindOfAsid (asid : Asid) : SMonad Z (Option ExtRootKind) := do
  let k ← NonDet.gets fun s : State Z => asidRootKind s asid
  return match k with
    | some .stage1 => none
    | k => k

/-- **`finalise_cap` with FL4's AArch64 hooks** (module docstring). -/
def fl4FinaliseCap (cap : Cap) (final : Bool) : SMonad Z (Cap × Cap) :=
  match cap with
  | .archObjectCap (.frameCap p _ sz _ (some (asid, va))) => do
    let k ← extKindOfAsid asid
    match k with
    | some .high => do
      extUnmapPage .high sz asid va p
      return (.nullCap, .nullCap)
    | some _ => return (.nullCap, .nullCap)
    | none => finaliseCap cap final
  | .archObjectCap (.ext (.stage2FrameCap p _ sz _ (some (asid, va)))) => do
    extUnmapPage .stage2 sz asid va p
    return (.nullCap, .nullCap)
  | .archObjectCap (.pageTableCap p .normalPtT (some (asid, va))) => do
    let k ← extKindOfAsid asid
    match k with
    | some k =>
      if final then do
        extUnmapTable k asid va p
        return (.nullCap, .nullCap)
      else return (.nullCap, .nullCap)
    | none => finaliseCap cap final
  | .archObjectCap (.ext c) =>
    match c.mapData with
    | some asid =>
      if final then do
        deleteAsid asid c.objRef
        return (.nullCap, .nullCap)
      else return (.nullCap, .nullCap)
    | none => return (.nullCap, .nullCap)
  | .archObjectCap (.vcpuCap v) => do
    NonDet.when final <| fl4VcpuEndRun v
    finaliseCap cap final
  | .threadCap t => do
    NonDet.when final <| do
      fl4CancelRun t
      let vOpt ← archThreadGet ArchTcb.tcbVcpu t
      match vOpt with
      | some v => fl4VcpuEndRun v
      | none => pure ()
    finaliseCap cap final
  | _ => finaliseCap cap final

/-- l4v `CSpace_A.rec_del`'s equations (`recDelF`) with `fl4FinaliseCap`. -/
def fl4RecDelF (recDel : RecDelCall → PMonad Z (Bool × Cap)) : RecDelCall → PMonad Z (Bool × Cap)
  | .cTEDeleteCall slot exposed => do
      let (success, cleanupInfo) ← recDel (.finaliseSlotCall slot exposed)
      withoutPreemption <| NonDet.when (exposed ∨ success) <| emptySlot slot cleanupInfo
      NonDetE.returnOk undefined
  | .finaliseSlotCall slot exposed => do
      let cap ← withoutPreemption <| getCap slot
      if cap = .nullCap
      then NonDetE.returnOk (true, .nullCap)
      else do
        let isFinal ← withoutPreemption <| isFinalCap cap
        let (remainder, cleanupInfo) ← withoutPreemption <| fl4FinaliseCap cap isFinal
        if capRemoveable remainder slot
        then NonDetE.returnOk (true, cleanupInfo)
        else if capCyclicZombie remainder slot ∧ ¬exposed
        then do
          withoutPreemption <| setCap remainder slot
          NonDetE.returnOk (false, .nullCap)
        else do
          withoutPreemption <| setCap remainder slot
          let _ ← recDel (.reduceZombieCall remainder slot exposed)
          preemptionPoint
          recDel (.finaliseSlotCall slot exposed)
  | .reduceZombieCall (.zombie ptr bits (n + 1)) slot false => do
      let cn ← NonDetE.returnOk (firstCslotOf (.zombie ptr bits (n + 1)))
      NonDetE.assertE (cn ≠ slot)
      withoutPreemption <| capSwapForDelete cn slot
      NonDetE.returnOk undefined
  | .reduceZombieCall (.zombie ptr bits (n + 1)) slot true => do
      let endSlot ← NonDetE.returnOk (ptr, natToCref (zombieCteBits bits) n)
      let _ ← recDel (.cTEDeleteCall endSlot false)
      let newCap ← withoutPreemption <| getCap slot
      if newCap = .zombie ptr bits (n + 1)
      then withoutPreemption <| setCap (.zombie ptr bits n) slot
      else NonDetE.assertE (newCap = .nullCap ∨
                            isZombie newCap ∧ firstCslotOf newCap = slot
                              ∧ firstCslotOf (.zombie ptr bits (n + 1)) ≠ slot)
      NonDetE.returnOk undefined
  | .reduceZombieCall _ _ _ => NonDetE.liftE NonDet.fail

/-- l4v `rec_del` with `fl4FinaliseCap` (the least fixed point, as `recDel`). -/
def fl4RecDel : RecDelCall → PMonad Z (Bool × Cap) :=
  NonDet.lfp (σ := State Z) (α := Except Unit (Bool × Cap)) fun r c => fl4RecDelF r c

/-- l4v `cap_delete` with `fl4RecDel`. -/
def fl4CapDelete (slot : CslotPtr) : PMonad Z Unit := do
  let _ ← fl4RecDel (.cTEDeleteCall slot true)
  NonDetE.returnOk ()

/-- l4v `cap_revoke`'s equation (`capRevokeF`) with `fl4CapDelete`. -/
def fl4CapRevokeF (capRevoke : CslotPtr → PMonad Z Unit) (slot : CslotPtr) : PMonad Z Unit := do
  let cap ← withoutPreemption <| getCap slot
  let cdt ← withoutPreemption <| NonDet.gets fun s : State Z => s.cdt
  let descendants ← NonDetE.returnOk (descendantsOf slot cdt)
  NonDetE.whenE (cap ≠ .nullCap ∧ descendants ≠ ∅) (do
    let child ← withoutPreemption <| selectExt (nextRevokeCap slot) descendants
    let cap ← withoutPreemption <| getCap child
    NonDetE.assertE (cap ≠ .nullCap)
    fl4CapDelete child
    preemptionPoint
    capRevoke slot)

/-- l4v `cap_revoke` with `fl4CapDelete`. -/
def fl4CapRevoke : CslotPtr → PMonad Z Unit :=
  NonDet.lfp (σ := State Z) (α := Except Unit Unit) fun r c => fl4CapRevokeF r c

/-- l4v `invoke_cnode` with `fl4CapRevoke` / `fl4CapDelete`. -/
def fl4InvokeCnode (i : CnodeInvocation) : PMonad Z Unit :=
  match i with
  | .revokeCall destSlot => fl4CapRevoke destSlot
  | .deleteCall destSlot => fl4CapDelete destSlot
  | i => invokeCnode i

/-- Read the live cap after deletion and apply FL4's object test. -/
private def fl4CheckTcbCapAt (cap : Cap) (slot : CslotPtr) (body : SMonad Z Unit) : SMonad Z Unit := do
  let live ← getCap slot
  NonDet.when (fl4TcbSameObject cap live) body

/-- l4v `Tcb_A.install_tcb_cap` with `fl4CapDelete`. -/
def fl4InstallTcbCap (target : ObjRef) (slot : CslotPtr) (n : Nat)
    (slotOpt : Option (Cap × CslotPtr)) : PMonad Z Unit :=
  match slotOpt with
  | none => NonDetE.returnOk ()
  | some (newCap, srcSlot) => do
    fl4CapDelete (target, tcbCnodeIndex n)
    NonDetE.unlessE (newCap = .nullCap) <|
      NonDetE.liftE <| fl4CheckTcbCapAt newCap srcSlot
        <| fl4CheckTcbCapAt (.threadCap target) slot
        <| capInsert newCap srcSlot (target, tcbCnodeIndex n)

/-- l4v `Tcb_A.install_tcb_frame_cap` with `fl4CapDelete`. -/
def fl4InstallTcbFrameCap (target : ObjRef) (slot : CslotPtr)
    (buffer : Option (VSpaceRef × Option (Cap × CslotPtr))) : PMonad Z Unit :=
  match buffer with
  | none => NonDetE.returnOk ()
  | some (ptr, frame) => do
    fl4CapDelete (target, tcbCnodeIndex 2)
    NonDetE.liftE <| threadSet (fun t => { t with tcbIpcBuffer := ptr }) target
    NonDetE.liftE <| match frame with
      | none => pure ()
      | some (newCap, srcSlot) =>
          fl4CheckTcbCapAt newCap srcSlot
            <| fl4CheckTcbCapAt (.threadCap target) slot
            <| capInsert newCap srcSlot (target, tcbCnodeIndex 2)
    let cur ← NonDetE.liftE <| NonDet.gets fun s : State Z => s.curThread
    NonDetE.liftE <| NonDet.when (target = cur) rescheduleRequired

/-- l4v `Tcb_A.invoke_tcb` with `fl4InstallTcbCap` / `fl4InstallTcbFrameCap`
for slot replacement, `fl4CancelRun` on suspension, and the FL4
register and shared budget operations. -/
def fl4InvokeTcb : TcbInvocation → PMonad Z (List Data)
  | .suspend thread => do
      NonDetE.liftE <| fl4CancelRun thread
      invokeTcb (.suspend thread)
  | .threadControlCaps target slot faultHandler timeoutHandler croot vroot buffer => do
      fl4InstallTcbCap target slot 3 faultHandler
      fl4InstallTcbCap target slot 4 timeoutHandler
      fl4InstallTcbCap target slot 0 croot
      fl4InstallTcbCap target slot 1 vroot
      fl4InstallTcbFrameCap target slot buffer
      NonDetE.returnOk []
  | .threadControlSched target slot faultHandler mcp priority sc => do
      fl4InstallTcbCap target slot 3 faultHandler
      NonDetE.liftE <| NonDet.maybeM (fun (newmcp, _) => setMcpriority target newmcp) mcp
      NonDetE.liftE <| NonDet.maybeM (fun (prio, _) => setPriority target prio) priority
      NonDetE.liftE <| NonDet.maybeM (fun scopt =>
          match scopt with
          | none => do
              let scPtrOpt ← getTcbObjRef Tcb.tcbSchedContext target
              NonDet.maybeM schedContextUnbindTcb scPtrOpt
          | some scPtr => fl4TcbBindSc scPtr target) sc
      NonDetE.returnOk []
  | .resume t => NonDetE.liftE (do fl4TcbRestart t; return [])
  | i@(.readRegisters src suspendSource _ _) => do
      NonDetE.liftE <| NonDet.when suspendSource (fl4CancelRun src)
      invokeTcb i
  | .copyRegisters dest src suspendSource resumeTarget transferFrame transferInteger _ =>
      NonDetE.liftE <| do
        NonDet.when suspendSource <| do
          fl4CancelRun src
          suspend src
        NonDet.when resumeTarget (fl4TcbRestart dest)
        let guest ← archGetSanitiseRegisterInfo dest
        let copy := fun r => do
          let v ← asUser src (getRegister r)
          asUser dest (setRegister r (fl4SanitiseRegister guest r v))
        NonDet.when transferFrame <| do
          NonDet.mapMx copy frameRegisters
          let pc ← asUser dest getRestartPC
          asUser dest (setNextPC pc)
        NonDet.when transferInteger (NonDet.mapMx copy gpRegisters)
        let cur ← NonDet.gets fun s : State Z => s.curThread
        archPostModifyRegisters cur dest
        NonDet.when (dest = cur) rescheduleRequired
        return []
  | .writeRegisters dest resumeTarget values _ =>
      NonDetE.liftE <| do
        let cur ← NonDet.gets fun s : State Z => s.curThread
        let guest ← archGetSanitiseRegisterInfo dest
        asUser dest <| do
          let _ ← NonDet.zipWithM (fun r v => setRegister r (fl4SanitiseRegister guest r v))
            (frameRegisters ++ gpRegisters) values
          let pc ← getRestartPC
          setNextPC pc
        archPostModifyRegisters cur dest
        NonDet.when resumeTarget (fl4TcbRestart dest)
        NonDet.when (dest = cur) rescheduleRequired
        return []
  | i => invokeTcb i

/-! ## Retype -/

/-- The objects a retype creates (`retypeRegionWith`'s addresses). -/
def fl4RetypeAddrs (bitsApi : ApiObjectType → Nat → Nat) (ptr : ObjRef) (n : Nat) (oBits : Nat)
    (type : ApiObjectType) : List ObjRef :=
  (List.range n).map fun p => ptrAdd ptr (p * 2 ^ bitsApi type oBits)

/-- **FL4's untyped invocation with `vcpu::init`** (module docstring). -/
def fl4InvokeUntypedA64 (ui : UntypedInvocation) : PMonad Z Unit := do
  fl4InvokeUntyped ui
  match ui with
  | .retype _ _ _ retypeBase newType objSz slots _ =>
    NonDetE.liftE <| NonDet.when (newType = .archObject .vcpuObj) <|
      NonDet.mapMx (fun v => do
          let vcpu ← getVcpu v
          setVcpu v (fl4VcpuInit vcpu))
        (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz newType)

end

end

end Fl4SpecA64
