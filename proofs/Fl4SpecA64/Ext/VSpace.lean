/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **frame extensions
on AArch64** (l4h patches), the AArch64 counterparts of the x86 port's
`Fl4Spec/Ext/VSpace` frame invocations, modelled on FL4's
`crates/fl4-core/src/arch/aarch64/vspace.rs` (`decode_frame`).

1. l4h 0023/0029: `ARMPageTestAndClearAccessed`, on a mapped 4 KiB or 2 MiB
   frame cap: if the cap's mapping is still in place, report whether the
   page was accessed and clear the descriptor's access flag (an atomic
   `fetch_and`: with `TCR_EL1.HA` the MMU sets AF at any time). Huge frames,
   unmapped caps (or ASID 0) and CPUs without hardware access-flag updates
   (`Fl4A64Platform.hwAccessFlag`) are `IllegalOperation`; a cap whose ASID
   no longer names a VSpace, or whose recorded address no longer maps this
   frame at its size, is `InvalidCapability 0` (`frame_root`,
   `mapped_entry`). The access flag is hardware state that l4v's AArch64
   `pte` does not keep, so the reply is either value and the abstract state
   does not change. This decode walks l4v's tables only; the dispatcher
   (`Ext/Invocation`) sends a frame mapped in an `ArmHighVSpace` or a
   Stage-2 VSpace to `Ext/Stage2`'s `decodeExtTestAndClearAccessed`
   (generation 5).
2. l4h 0029: `ARMPageDeriveSubframe`, on a RAM-backed 2 MiB frame cap: 4 KiB
   frame caps for `count` consecutive pages from `offset`, inserted with
   `cap_insert` from the large frame cap's slot into `count` empty slots of
   a CNode from `node_offset`. The checks, in FL4's order (`derive_subframe`):
   the extra cap and six arguments (`TruncatedMessage`); a non-device large
   frame cap (`IllegalOperation`); `offset` 4K-aligned below 2 MiB
   (`InvalidArgument 3`); `1 ≤ count ≤ (2 MiB - offset) / 4K` (`RangeError 1
   max`); the CNode (the extra cap, or the slot it reaches with
   `lookup_target_slot` for a non-zero depth; not a CNode: `FailedLookup
   (MissingCapability depth)`); `node_offset` in it (`RangeError 0 (size -
   1)`) and the run fitting (`RangeError 1 (size - node_offset)`); the slots
   empty (`DeleteFirst`). The rights are the frame's masked with the sixth
   argument. The same as x86's, with l4v's AArch64 frame caps.

The ported modules are not changed.
-/
import Fl4SpecA64.Decode
import Fl4SpecA64.Ext.Platform

namespace Fl4SpecA64

open Fl4Spec

noncomputable section
open Classical

section
variable {Z : Type} [StateExt Z]

/-- l4h 0023/0029: the decode of `ARMPageTestAndClearAccessed`: the checks
(the module docstring); the result is the frame's object. -/
def decodeTestAndClearAccessed (cap : ArchCap) : SEMonad Z ObjRef :=
  match cap with
  | .frameCap p _ sz _ mapped =>
    match mapped with
    | none => NonDetE.throwError .illegalOperation
    | some (asid, vaddr) =>
      if sz = .armHugePage ∨ asid = 0 ∨ fl4A64Platform.hwAccessFlag = false
      then NonDetE.throwError .illegalOperation
      else do
        let vs ← NonDetE.handleE (findVspaceForAsid asid) fun _ => NonDetE.throwError (.invalidCapability 0)
        let fi ← NonDetE.liftE (NonDet.gets fun s : State Z => lookupFrame vs vaddr (ptesOf s))
        match fi with
        | some (sz', pa) =>
          if sz' = sz ∧ pa = addrFromPPtr p then NonDetE.returnOk p
          else NonDetE.throwError (.invalidCapability 0)
        | none => NonDetE.throwError (.invalidCapability 0)
  | _ => NonDetE.throwError .illegalOperation

/-- l4h 0023/0029: the invocation: whether the page was accessed (either
answer: the model does not keep the access flag). -/
def performTestAndClearAccessed (_frame : ObjRef) : SMonad Z (List Data) :=
  NonDet.select {[0], [1]}

end

/-- l4h 0029: a `DeriveSubframe` invocation: the large frame cap's slot, the
first page, the rights, and the destination slots. -/
structure Fl4SubframeInvocation where
  src : CslotPtr
  base : ObjRef
  rights : VMRights
  dests : List CslotPtr

section
variable {Z : Type} [StateExt Z]

/-- l4h 0029: the CNode cap the subframe caps go in. -/
def subframeNode (nodeCap : Cap) (index depth : Data) : SEMonad Z Cap :=
  if depth = 0 then NonDetE.returnOk nodeCap
  else do
    let slot ← lookupTargetSlot nodeCap (toBl index) (unat depth)
    NonDetE.liftE (getCap slot)

/-- l4h 0029: the decode of `ARMPageDeriveSubframe`. -/
def decodeDeriveSubframe (args : List Data) (cte : CslotPtr) (cap : ArchCap)
    (excaps : List (Cap × CslotPtr)) : SEMonad Z Fl4SubframeInvocation :=
  if excaps.length = 0 ∨ args.length < 6 then NonDetE.throwError .truncatedMessage
  else match cap with
    | .frameCap p r .armLargePage false _ => do
        let index := the args[0]?
        let depth := the args[1]?
        let nOff := the args[2]?
        let off := the args[3]?
        let count := the args[4]?
        NonDetE.whenE (2 ^ 21 ≤ unat off ∨ unat off % 4096 ≠ 0) <| NonDetE.throwError (.invalidArgument 3)
        let mx := (2 ^ 21 - unat off) / 4096
        NonDetE.whenE (unat count < 1 ∨ mx < unat count) <|
          NonDetE.throwError (.rangeError 1 (BitVec.ofNat 64 mx))
        let nc ← subframeNode (the excaps[0]?).1 index depth
        match nc with
        | .cnodeCap ptr bits _ => do
            let size := 2 ^ bits
            NonDetE.whenE (size - 1 < unat nOff) <|
              NonDetE.throwError (.rangeError 0 (BitVec.ofNat 64 (size - 1)))
            NonDetE.whenE (size - unat nOff < unat count) <|
              NonDetE.throwError (.rangeError 1 (BitVec.ofNat 64 (size - unat nOff)))
            let dests := (List.range' (unat nOff) (unat count)).map fun i => (ptr, natToCref bits i)
            NonDetE.mapMEx ensureEmpty dests
            NonDetE.returnOk ⟨cte, p + off, maskVmRights r (dataToRights (the args[5]?)), dests⟩
        | _ => NonDetE.throwError (.failedLookup false (.missingCapability (unat depth)))
    | _ => NonDetE.throwError .illegalOperation

/-- l4h 0029: the invocation: `cap_insert` of the `i`-th 4 KiB frame cap into
the `i`-th destination slot. -/
def performDeriveSubframe (iv : Fl4SubframeInvocation) : SMonad Z Unit :=
  NonDet.mapMx (fun d : Nat × CslotPtr =>
      capInsert (.archObjectCap (.frameCap (iv.base + BitVec.ofNat 64 (d.1 * 4096)) iv.rights .armSmallPage
        false none)) iv.src d.2)
    ((List.range iv.dests.length).zip iv.dests)

end

end

end Fl4SpecA64
