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
3. (P3 S3 gen 33, Architect ruling 02:15Z) **The EL1 cache-maintenance
   decoders** `decodeFl4VsInvFlush` (`ARMVSpaceClean_Data` …
   `ARMVSpaceUnify_Instruction`) and `decodeFl4FrInvFlush` (`ARMPageClean_Data`
   … `ARMPageUnify_Instruction` of a frame in l4v's tables). l4v's AARCH64
   `decode_vs_inv_flush` / `decode_fr_inv_flush` (`Decode.lean`
   `decodeVsInvFlush` / `decodeFrInvFlush`, unchanged) are seL4's
   `CONFIG_ARM_HYPERVISOR_SUPPORT` (EL2) path, which flushes through the kernel
   window and so rejects `pstart` outside it. FL4 runs its kernel at EL1:
   `mmu::cache_op` (`crates/fl4-arch-aarch64/src/mmu.rs` 639–659) flushes through
   the kernel window when the range is inside it and otherwise borrows the user
   page table (`CacheVia::Borrow`, switching `TTBR0`), as seL4's EL1 `#else`
   branch (`src/arch/arm/64/kernel/vspace.c` at c98d70ad, 1499–1506 and
   1779–1807). So FL4's decoders (`crates/fl4-core/src/arch/aarch64/vspace.rs`
   `decode_vspace_flush` 923–966, `decode_page_flush` 884–921) have no window
   check, need a read-write mapping for the `Invalidate_Data` labels
   (`IllegalOperation`), and the frame decoder rejects a cap whose recorded
   mapping is stale (`mapped_entry`: the descriptor at the cap's address is no
   page of the cap's size naming the frame; `InvalidCapability 0`). The frame
   decoder's checks run in FL4's order: the message length, ASID 0 (or an
   unmapped cap), `end <= start` and the page-size bounds before the ASID's
   root. Both return l4v's `.invokeVSpace` / `.invokePage` invocations, so
   `perform_vspace_invocation` / `perform_page_invocation` are l4v's. The
   descriptor's rights are read by `lookupFramePte` (l4v's `lookup_frame`
   returning the page PTE in place of its address).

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

/-- (P3 S3 gen 33) **l4v's `lookup_frame` with the descriptor** (module docstring, item 3): `lookupFrame`
returning the page PTE itself (FL4 reads its rights, `vspace.rs` 912 and 957, seL4 `vmRightsFromPTE(pte)`). -/
def lookupFramePte (vspace : ObjRef) (vaddr : VSpaceRef) : Lookup PtesOf (VMPageSize × PTE) := do
  let (level, slot) ← ptLookupSlot vspace vaddr
  let pte ← oapply2 (levelType level) slot
  Lookup.oassert (pte.isPagePTE = true)
  Lookup.oassert (level ≤ 2)
  Lookup.oreturn (vmsizeOfLevel level, pte)

section
variable {Z : Type} [StateExt Z]

/-- (P3 S3 gen 33) The tail of `decodeFl4VsInvFlush` on the frame looked up at `start` (FL4 `vspace.rs` 942–965;
seL4 `vspace.c` 1478–1520, EL1): no page, nothing to flush (the caller restarts); a range crossing the page,
`RangeError`; `Invalidate_Data` on a mapping without write rights, `IllegalOperation` (EL1, 1499–1506); else the
flush of l4v's `vspace_flush`. -/
def fl4VsFlushFrame (label start «end» : Data) (vspace : ObjRef) (asid : Asid) :
    Option (VMPageSize × PTE) → SEMonad Z ArchInvocation
  | none => NonDetE.returnOk <| .invokeVSpace .vspaceNothing
  | some (pgsz, pte) =>
    let bitsLeft := ptBitsLeft (levelOfVmsize pgsz)
    let baseStart := pageBase start pgsz
    let baseEnd := pageBase («end» - 1) pgsz
    if baseStart ≠ baseEnd then NonDetE.throwError (.rangeError start (baseStart + mask bitsLeft))
    else if labelToFlushType label = .invalidate ∧ pte.pteRights ≠ vmReadWrite then
      NonDetE.throwError .illegalOperation
    else NonDetE.returnOk <| .invokeVSpace <|
      .vspaceFlush (labelToFlushType label) start («end» - 1) (pteBaseAddr pte + (start &&& mask bitsLeft)) vspace
        asid

/-- (P3 S3 gen 33) **FL4's VSpace cache-maintenance decoder** (module docstring, item 3): l4v's
`decode_vs_inv_flush` (ArchDecode_A.AARCH64_A) on seL4's EL1 path, as FL4's `decode_vspace_flush`
(`crates/fl4-core/src/arch/aarch64/vspace.rs` 923–966; seL4 `src/arch/arm/64/kernel/vspace.c` at c98d70ad,
`decodeARMVSpaceRootInvocation`, `#ifndef CONFIG_ARM_HYPERVISOR_SUPPORT`): no kernel-window check, write rights
for `Invalidate_Data`. The checks up to the root are l4v's (with `userVtop`, FL4's `USER_TOP`). -/
def decodeFl4VsInvFlush : ArchDecoder Z := fun label args _cte cap _extraCaps =>
  match cap with
  | .pageTableCap _ .vsRootPtT _ =>
      if args.length > 1 then
        let start := the args[0]?
        let «end» := the args[1]?
        do
          NonDetE.whenE («end» ≤ start) <| NonDetE.throwError (.invalidArgument 1)
          NonDetE.whenE («end» > userVtop) <| NonDetE.throwError .illegalOperation
          let (vspace, asid) ← checkVspaceRoot (.archObjectCap cap) 0
          let vspace' ← lookupErrorOnFailure false <| findVspaceForAsid asid
          NonDetE.whenE (vspace' ≠ vspace) <| NonDetE.throwError (.invalidCapability 0)
          let frameInfo ← NonDetE.liftE
            (NonDet.gets fun s : State Z => lookupFramePte vspace start (ptesOf s))
          fl4VsFlushFrame label start «end» vspace asid frameInfo
      else NonDetE.throwError .truncatedMessage
  | _ => NonDetE.liftE NonDet.fail

/-- (P3 S3 gen 33) The tail of `decodeFl4FrInvFlush` at the frame's root (FL4 `vspace.rs` 908–920; seL4 `vspace.c`
1790–1807, EL1): the descriptor at the cap's address must be a page of the cap's size naming the frame
(`mapped_entry`; else `InvalidCapability 0`), with write rights for `Invalidate_Data`; then l4v's `page_flush`. -/
def fl4FrFlushFrame (label start «end» : Data) (p : ObjRef) (pgsz : VMPageSize) (vaddr : VSpaceRef)
    (vspace : ObjRef) (asid : Asid) : Option (VMPageSize × PTE) → SEMonad Z ArchInvocation
  | some (sz, pte) =>
    if sz = pgsz ∧ pteBaseAddr pte = addrFromPPtr p then
      if labelToFlushType label = .invalidate ∧ pte.pteRights ≠ vmReadWrite then
        NonDetE.throwError .illegalOperation
      else NonDetE.returnOk <| .invokePage <|
        .pageFlush (labelToFlushType label) (vaddr + start) (vaddr + «end» - 1) (addrFromPPtr p + start) vspace asid
    else NonDetE.throwError (.invalidCapability 0)
  | none => NonDetE.throwError (.invalidCapability 0)

/-- (P3 S3 gen 33) **FL4's frame cache-maintenance decoder** (module docstring, item 3): l4v's
`decode_fr_inv_flush` (ArchDecode_A.AARCH64_A) on seL4's EL1 path, as FL4's `decode_page_flush` for a frame in l4v's
tables (`crates/fl4-core/src/arch/aarch64/vspace.rs` 884–921, `frame_root` / `mapped_entry`; seL4
`src/arch/arm/64/kernel/vspace.c` at c98d70ad, `decodeARMFrameInvocation`, 1779–1807): FL4's order (the length, ASID
0, `end <= start`, the page-size bounds, then the ASID's root), the stale-mapping and rights checks, no kernel-window
check. -/
def decodeFl4FrInvFlush : ArchDecoder Z := fun label args _cte cap _extraCaps =>
  match cap with
  | .frameCap p _ pgsz _ mappedAddress =>
      if args.length > 1 then
        let start := the args[0]?
        let «end» := the args[1]?
        do
          let (asid, vaddr) ← match mappedAddress with
            | some (asid, vaddr) =>
              if asid = 0 then NonDetE.throwError .illegalOperation else NonDetE.returnOk (asid, vaddr)
            | none => NonDetE.throwError .illegalOperation
          NonDetE.whenE («end» ≤ start) <| NonDetE.throwError (.invalidArgument 1)
          let pageSize : Word := (1 : Word) <<< pageBitsForSize pgsz
          NonDetE.whenE (start ≥ pageSize ∨ «end» > pageSize) <| NonDetE.throwError (.invalidArgument 0)
          let vspace ← lookupErrorOnFailure false <| findVspaceForAsid asid
          let frameInfo ← NonDetE.liftE
            (NonDet.gets fun s : State Z => lookupFramePte vspace vaddr (ptesOf s))
          fl4FrFlushFrame label start «end» p pgsz vaddr vspace asid frameInfo
      else NonDetE.throwError .truncatedMessage
  | _ => NonDetE.liftE NonDet.fail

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
