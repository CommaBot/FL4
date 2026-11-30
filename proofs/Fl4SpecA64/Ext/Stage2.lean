/-
FL4 differences (Fl4SpecA64/PORTING.md, "Ext boundary"): **the tables of
FL4's own roots, and Stage-2 VSpaces** (FL4's object type 13,
`crates/fl4-core/src/arch/aarch64/ept.rs`).

**FL4's roots.** An ASID pool entry of FL4's AArch64 kernel names a Stage-1
VSpace (l4v's `VSRootPT_T` page table), a Stage-2 root or an `ArmHighVSpace`
(`vspace.rs` `ROOT_S1` / `ROOT_S2` / `ROOT_HIGH`, a tag in the entry's low
bits). Here the entry is l4v's `asid_pool_entry`, and the tag is the kind of
object it names (`rootKindAt`): the two FL4 roots are the `ext` objects of
`Ext/ArchTypes`. Below a root, FL4's tables are the port's own `PageTable`
objects (FL4 maps a `Cap::PageTable` into either), their entries the port's
`PTE`s: a table descriptor is `PageTablePTE`, a page or block descriptor
`PagePTE` (`ept.rs` `make_s2_table` / `make_s2_leaf`, `vspace.rs`
`make_user_table` / `make_user_page`: FL4's bit encodings of the same
contents are P3's).

* `ExtGeom` and `extLookupSlot`: FL4's walk (`ept.rs` `lookup_slot`,
  `vspace.rs` `lookup_pt_slot`) from a root's top table, down while the
  entry is a table descriptor above the page level, to the slot it stops
  at and that slot's shift; `extFindTableSlot` the walk to the slot that
  points to a given table (`unmap_table`, `unmap_page_table`);
* `findExtRoot`: FL4's `ept::find` / `vspace::find_high_asid` (the ASID's
  root, of the given kind, else `InvalidRoot`), and `checkExtRoot` the
  cap checks `ept::root` / `vspace::check_high_vspace`;
* `extUnmapPage`, `extUnmapTable`: `ept::unmap` / `ept::unmap_table` and the
  high-window cases of `vspace::unmap_page` / `unmap_page_table`.

**Stage-2 VSpaces** (`s2Geom`, FL4's `ept::geom` of the platform's IPA
size: 40 bits a 3-level walk from a 1024-entry concatenated root, 44 or 48
bits a 4-level walk from the first 32 or all 512 entries):

* `decodeS2PageMap`: `ARMPageMap` of a frame into a Stage-2 VSpace
  (`ept::map_frame`; no rights is no mapping, the cap left unmapped);
* `decodeS2PageTableMap`: `ARMPageTableMap` of a page table into one
  (`ept::map_table`);
* `decodeS2Flush`: the VSpace cache invocations on a Stage-2 VSpace cap
  (`ept::decode`), performed as l4v's `perform_flush`.

**Frames in FL4's roots** (generation 5): `decodeExtPageFlush`, the frame
cache invocations of a frame mapped in a Stage-2 VSpace (`ept::flush_frame`)
or an `ArmHighVSpace` (`decode_page_flush`), with FL4's "still mapped" and
`Invalidate` rights checks (`extMappedEntry`, FL4 `mapped_entry`); and
`decodeExtTestAndClearAccessed`, `ARMPageTestAndClearAccessed` of such a
frame (a Stage-2 one is `IllegalOperation`, a high-window one walks the
window's tables).

**Stage-2 frame caps** (generation 6, Architect's ruling (b′)): a frame
mapped by `decodeS2PageMap` is the cap `stage2FrameCap` (FL4's
`Cap::Frame { is_ept: true }`); the frame invocations, `ARMPageUnmap` and
finalisation dispatch on it as FL4 on `is_ept` (`decodeExtPageFlush`,
`decodeExtTestAndClearAccessed`, `performExtVSpace`, `Ext/Finalise`). A
plain frame cap whose ASID names a Stage-2 root is no Stage-2 mapping (FL4
`unmap_page` / `frame_root` find no root for it). In a high window a frame's
address outside `HIGH_L0_INDEX` maps nothing (`extVaOk`).

The invocations decode into `ExtVSpaceInvocation` (`performExtVSpace`).

Not modelled (no abstract effect): the TLB invalidations by VMID and the
cache maintenance of a frame newly mapped non-cacheable (machine effects,
as the TLB is in l4v's machine model only through underspecified
operations), and break-before-make (an ordering of the same writes).

The ported modules are not changed.
-/
import Fl4SpecA64.Decode
import Fl4SpecA64.Ext.Platform

namespace Fl4SpecA64

open Fl4Spec

noncomputable section
open Classical

/-! ## FL4's roots -/

/-- The kind of root an ASID pool entry names (`ROOT_S1` / `ROOT_S2` /
`ROOT_HIGH`). -/
inductive ExtRootKind where
  | stage1
  | stage2
  | high
deriving DecidableEq, Repr, Inhabited

/-- The FL4 object at `r`, if any. -/
def extObjAt {Z : Type} (s : State Z) (r : ObjRef) : Option (ExtArchObj PTE) :=
  match s.kheap r with
  | some (.archObj (.ext o)) => some o
  | _ => none

/-- The kind of root at `r`: an FL4 root, or (anything else) Stage-1. -/
def rootKindAt {Z : Type} (s : State Z) (r : ObjRef) : ExtRootKind :=
  match extObjAt s r with
  | some (.stage2Root _) => .stage2
  | some (.highVSpace _) => .high
  | none => .stage1

/-- The kind of root the ASID's pool entry names, if it names one. -/
def asidRootKind {Z : Type} (s : State Z) (asid : Asid) : Option ExtRootKind :=
  (vspaceForAsid asid s).map (rootKindAt s)

/-- Entry `i` of an FL4 root's top table (invalid past it). -/
def ExtArchObj.entry (o : ExtArchObj PTE) (i : Nat) : PTE :=
  match o with
  | .stage2Root e => if h : i < 1024 then e ⟨i, h⟩ else .invalidPTE
  | .highVSpace e => if h : i < 512 then e ⟨i, h⟩ else .invalidPTE

/-- The FL4 root with entry `i` of its top table replaced. -/
def ExtArchObj.setEntry (o : ExtArchObj PTE) (i : Nat) (pte : PTE) : ExtArchObj PTE :=
  match o with
  | .stage2Root e => .stage2Root fun j => if j.val = i then pte else e j
  | .highVSpace e => .highVSpace fun j => if j.val = i then pte else e j

/-! ## Walks -/

/-- A slot of FL4's tables: entry `i` of a root's top table, or the PTE at
`p` in a `PageTable` (as l4v's PTE pointers). -/
inductive ExtSlot where
  | root (r : ObjRef) (i : Nat)
  | pt (p : ObjRef)
deriving DecidableEq, Inhabited

/-- The entry in a slot (invalid where there is none). -/
def ExtSlot.read {Z : Type} (s : State Z) : ExtSlot → PTE
  | .root r i => ((extObjAt s r).map (·.entry i)).getD .invalidPTE
  | .pt p => (ptesOf s .normalPtT p).getD .invalidPTE

/-- A walk's position: a slot and the shift of the addresses it maps. -/
structure ExtPos where
  slot : ExtSlot
  shift : Nat
deriving Inhabited

/-- A walk geometry: the top table's shift and index mask and the number of
levels (FL4 `ept::S2Geom`). -/
structure ExtGeom where
  topShift : Nat
  topMask : Nat
  levels : Nat
deriving Inhabited

/-- Whether `pte`, at a slot of shift `shift`, is a table descriptor
(`is_table`: above the page level). -/
def extIsTable (pte : PTE) (shift : Nat) : Bool := decide (pageBits < shift) && pte.isPageTablePTE

/-- The slot of `va` in the table `pte` points to, one level below `shift`. -/
def extNextSlot (va : Word) (pte : PTE) (shift : Nat) : ExtSlot :=
  .pt (pptrFromPte pte + (((va >>> (shift - ptTranslationBits .normalPtT)) &&& mask 9) <<< pteBits))

/-- The walk from a position, at most `n` levels down. -/
def extWalkN {Z : Type} (s : State Z) (va : Word) : Nat → ExtPos → ExtPos
  | 0, p => p
  | n + 1, p =>
    let e := p.slot.read s
    if extIsTable e p.shift then
      extWalkN s va n ⟨extNextSlot va e p.shift, p.shift - ptTranslationBits .normalPtT⟩
    else p

/-- The top slot of `va` in the root `r`. -/
def extTopPos (g : ExtGeom) (r : ObjRef) (va : Word) : ExtPos :=
  ⟨.root r ((va.toNat >>> g.topShift) % (g.topMask + 1)), g.topShift⟩

/-- **FL4's lookup** (`lookup_slot` / `lookup_pt_slot`): the slot the walk
to `va` stops at. -/
def extLookupSlot {Z : Type} (s : State Z) (g : ExtGeom) (r : ObjRef) (va : Word) : ExtPos :=
  extWalkN s va (g.levels - 1) (extTopPos g r va)

/-- The slot on the walk to `va` that points to the table `pt`, if the walk
reaches one before an entry that is not a table descriptor. -/
def extFindTableN {Z : Type} (s : State Z) (va pt : Word) : Nat → ExtPos → Option ExtSlot
  | 0, _ => none
  | n + 1, p =>
    let e := p.slot.read s
    if ¬extIsTable e p.shift then none
    else if pptrFromPte e = pt then some p.slot
    else extFindTableN s va pt n ⟨extNextSlot va e p.shift, p.shift - ptTranslationBits .normalPtT⟩

/-- `unmap_table` / `unmap_page_table`'s search, from the root. -/
def extFindTableSlot {Z : Type} (s : State Z) (g : ExtGeom) (r : ObjRef) (va pt : Word) :
    Option ExtSlot :=
  extFindTableN s va pt (g.levels - 1) (extTopPos g r va)

/-- The mask of the addresses a slot of shift `shift` maps. -/
def extOffsetMask (shift : Nat) : Word := mask shift

section
variable {Z : Type} [StateExt Z]

/-- Write a slot of FL4's tables (the port's `store_pte` for a page table). -/
def storeExtSlot (sl : ExtSlot) (pte : PTE) : SMonad Z Unit :=
  match sl with
  | .root r i => do
    let o ← NonDet.getsThe fun s : State Z => extObjAt s r
    setObject r (.archObj (.ext (o.setEntry i pte)))
  | .pt p => storePte .normalPtT p pte

/-- The root the ASID's pool entry names, of any kind (`InvalidRoot` if
none): l4v's `find_vspace_for_asid` without the generation-7 hook, which
hides FL4's roots from l4v's Stage-1 code (`AARCH64/VSpace`); FL4's
`find_asid_raw`. -/
def findAnyRootForAsid (asid : Asid) : LFMonad Z ObjRef := do
  let vspaceOpt ← NonDetE.liftE (NonDet.gets (vspaceForAsid asid))
  NonDetE.throwOpt .invalidRoot vspaceOpt

/-- **`ept::find` / `find_high_asid`**: the root of kind `k` the ASID
names. -/
def findExtRoot (k : ExtRootKind) (asid : Asid) : LFMonad Z ObjRef := do
  let r ← findAnyRootForAsid asid
  let kind ← NonDetE.liftE <| NonDet.gets fun s : State Z => rootKindAt s r
  NonDetE.unlessE (kind = k) <| NonDetE.throwError .invalidRoot
  NonDetE.returnOk r

/-- The kind of root an FL4 cap is. -/
def ExtArchCap.rootKind : ExtArchCap → ExtRootKind
  | .stage2VSpaceCap _ _ => .stage2
  | .highVSpaceCap _ _ => .high
  | .stage2FrameCap _ _ _ _ _ => .stage2

/-- **`ept::root` / `check_high_vspace`**: an assigned FL4 root cap whose ASID
still names it (`InvalidCapability argNo` otherwise; a failed ASID lookup
is `FailedLookup`). -/
def checkExtRoot (k : ExtRootKind) (cap : Cap) (argNo : Nat) : SEMonad Z (ObjRef × Asid) :=
  match cap with
  | .archObjectCap (.ext c) =>
    match c.mapData with
    | some asid =>
      if c.rootKind = k then do
        let r ← lookupErrorOnFailure false <| findExtRoot k asid
        NonDetE.whenE (r ≠ c.objRef) <| NonDetE.throwError (.invalidCapability argNo)
        NonDetE.returnOk (c.objRef, asid)
      else NonDetE.throwError (.invalidCapability argNo)
    | none => NonDetE.throwError (.invalidCapability argNo)
  | _ => NonDetE.throwError (.invalidCapability argNo)

end

/-! ## Stage-2 geometry -/

/-- **FL4 `ept::geom`** of an IPA size. -/
def s2GeomOf (ipaBits : Nat) : ExtGeom :=
  if ipaBits ≤ 42 then ⟨30, 1023, 3⟩
  else if ipaBits = 44 then ⟨39, 31, 4⟩
  else ⟨39, 511, 4⟩

/-- The IPA size `ept::geom` selects (40, 44 or 48 bits). -/
def s2IpaBitsOf (ipaBits : Nat) : Nat :=
  if ipaBits ≤ 42 then 40 else if ipaBits = 44 then 44 else 48

/-- FL4's Stage-2 geometry on this platform. -/
def s2Geom : ExtGeom := s2GeomOf fl4A64Platform.s2IpaBits

/-- **`ept::ipa_limit`**: the highest IPA. -/
def s2IpaLimit : Word := ((1 : Word) <<< s2IpaBitsOf fl4A64Platform.s2IpaBits) - 1

/-- The walk geometry of an FL4 root kind (`Ext/ArmHighVSpace` gives the
high window's, `highGeom`; Stage-1 is l4v's own walk). -/
def ExtRootKind.geom (k : ExtRootKind) : ExtGeom :=
  match k with
  | .high => ⟨30, 511, 3⟩
  | _ => s2Geom

/-! ## Unmapping -/

/-- FL4: the level-0 index of the high window (`vspace.rs` `HIGH_L0_INDEX`). -/
def highL0Index : Nat := 511

/-- **The high-window address guard** (generation 6): FL4 walks a frame's
address in an `ArmHighVSpace` from the window's level-0 table, whose only
entry not the kernel's is `HIGH_L0_INDEX` (`init_high_vspace`); the model's
walk starts at the level-1 table (`ExtRootKind.high.geom`, which reads
only bits 12..38). An address of another level-0 index maps nothing of the
window: the model's high-window lookups of a frame (`extUnmapPage`,
`decodeExtPageFlush`, `decodeExtTestAndClearAccessed`) find nothing there.
A Stage-2 walk reads the whole IPA, so no guard. -/
def extVaOk (k : ExtRootKind) (va : Word) : Prop :=
  k ≠ .high ∨ (va.toNat >>> 39) % 512 = highL0Index

section
variable {Z : Type} [StateExt Z]

/-- **`ept::unmap` / `unmap_page` in a high window**: clear the page or
block descriptor of `pptr` at `va` in the FL4 root the ASID names, if it
still maps it (otherwise nothing; in a high window, nothing outside
`HIGH_L0_INDEX`, `extVaOk`). -/
def extUnmapPage (k : ExtRootKind) (pgsz : VMPageSize) (asid : Asid) (va : VSpaceRef)
    (pptr : ObjRef) : SMonad Z Unit :=
  NonDetE.catch (do
      NonDetE.unlessE (extVaOk k va) <| NonDetE.throwError .invalidRoot
      let r ← findExtRoot k asid
      let pos ← NonDetE.liftE <| NonDet.gets fun s : State Z => extLookupSlot s k.geom r va
      NonDetE.unlessE (pos.shift = pageBitsForSize pgsz) <| NonDetE.throwError .invalidRoot
      let pte ← NonDetE.liftE <| NonDet.gets fun s : State Z => pos.slot.read s
      NonDetE.unlessE (pte.isPagePTE = true ∧ pptrFromPte pte = pptr) <|
        NonDetE.throwError .invalidRoot
      NonDetE.liftE <| storeExtSlot pos.slot .invalidPTE)
    (fun _ => pure ())

/-- **`ept::unmap_table` / `unmap_page_table` in a high window**: clear the
table descriptor that points to `pt` on the walk to `va`, if any. -/
def extUnmapTable (k : ExtRootKind) (asid : Asid) (va : VSpaceRef) (pt : ObjRef) :
    SMonad Z Unit :=
  NonDetE.catch (do
      let r ← findExtRoot k asid
      let sl ← NonDetE.liftE <| NonDet.gets fun s : State Z => extFindTableSlot s k.geom r va pt
      match sl with
      | some sl => NonDetE.liftE <| storeExtSlot sl .invalidPTE
      | none => NonDetE.returnOk ())
    (fun _ => pure ())

end

/-! ## Invocations on FL4's roots -/

/-- The invocations of `Ext/Stage2` and `Ext/ArmHighVSpace`. -/
inductive ExtVSpaceInvocation where
  /-- map a frame or a table: the new cap of `slot`, the descriptor and where -/
  | map (cap : ArchCap) (slot : CslotPtr) (pte : PTE) (at_ : ExtSlot)
  /-- `ARMPageUnmap` of a frame mapped in an FL4 root -/
  | pageUnmap (k : ExtRootKind) (cap : ArchCap) (slot : CslotPtr)
  /-- `ARMPageTableUnmap` of a table mapped in an FL4 root -/
  | tableUnmap (k : ExtRootKind) (cap : ArchCap) (slot : CslotPtr)
  /-- `ARMASIDPoolAssign` of an FL4 root -/
  | assign (asid : Asid) (pool : ObjRef) (slot : CslotPtr)
  /-- a cache invocation (l4v's VSpace invocation) -/
  | flush (i : VSpaceInvocation)
deriving Inhabited

section
variable {Z : Type} [StateExt Z]

/-- **`ept::decode`**: the VSpace cache invocations on a Stage-2 VSpace cap
(`label` is l4v's flush label). -/
def decodeS2Flush (label : Data) (args : List Data) (cap : Cap) :
    SEMonad Z ExtVSpaceInvocation := do
  NonDetE.unlessE (isVSpaceFlushLabel (invocationType label)) <|
    NonDetE.throwError .illegalOperation
  NonDetE.whenE (args.length < 2) <| NonDetE.throwError .truncatedMessage
  let start := the args[0]?
  let «end» := the args[1]?
  NonDetE.whenE («end» ≤ start) <| NonDetE.throwError (.invalidArgument 1)
  NonDetE.whenE («end» - 1 > s2IpaLimit) <| NonDetE.throwError .illegalOperation
  let (r, asid) ← checkExtRoot .stage2 cap 0
  let pos ← NonDetE.liftE <| NonDet.gets fun s : State Z => extLookupSlot s s2Geom r start
  let pte ← NonDetE.liftE <| NonDet.gets fun s : State Z => pos.slot.read s
  if pte.isPagePTE then do
    let m := extOffsetMask pos.shift
    NonDetE.whenE (start &&& ~~~m ≠ («end» - 1) &&& ~~~m) <|
      NonDetE.throwError (.rangeError start ((start &&& ~~~m) + m))
    NonDetE.whenE (labelToFlushType label = .invalidate ∧ pte.pteRights ≠ vmReadWrite) <|
      NonDetE.throwError .illegalOperation
    let pstart := (pteBaseAddr pte &&& ~~~m) + (start &&& m)
    NonDetE.returnOk <| .flush <|
      .vspaceFlush (labelToFlushType label) start («end» - 1) pstart r asid
  else NonDetE.returnOk (.flush .vspaceNothing)

/-- **`mapped_entry` in an FL4 root**: the slot of the page or block
descriptor that maps the frame `p` of size `sz` at `va` in the root `r` of
kind `k`, if it still does (FL4 `vspace.rs` `mapped_entry`, `ept.rs`
`flush_frame`'s check). -/
def extMappedEntry {Z : Type} (s : State Z) (k : ExtRootKind) (r : ObjRef) (p : ObjRef)
    (sz : VMPageSize) (va : Word) : Option (ExtPos × PTE) :=
  let pos := extLookupSlot s k.geom r va
  let pte := pos.slot.read s
  if pos.shift = pageBitsForSize sz ∧ pte.isPagePTE = true ∧ pptrFromPte pte = p then some (pos, pte)
  else none

/-- **The frame cache invocations of a frame mapped in an FL4 root of kind
`k`** (FL4 `vspace.rs` `decode_page_flush`: for a Stage-2 frame,
`ept::flush_frame`; for a high-window frame, its `frame_root` path), in
place of l4v's `decode_fr_inv_flush`: the arguments (`TruncatedMessage`),
an assigned cap (`IllegalOperation`), `start < end` (`InvalidArgument 1`)
within the frame (`InvalidArgument 0`); the ASID's root (`FailedLookup`);
the mapping still in place at the cap's size (`InvalidCapability 0`; none
in a high window outside `HIGH_L0_INDEX`, `extVaOk`); for `Invalidate`,
writable (`IllegalOperation`). The flush is l4v's `perform_flush` over the
frame's range; FL4 does no cache maintenance on a device frame in a
Stage-2 VSpace. `label` is l4v's flush label. -/
def decodeExtPageFlushAt (k : ExtRootKind) (label : Data) (args : List Data) (p : ObjRef)
    (sz : VMPageSize) (dev : Bool) (mapped : Option (Asid × VSpaceRef)) :
    SEMonad Z ExtVSpaceInvocation := do
  NonDetE.whenE (args.length < 2) <| NonDetE.throwError .truncatedMessage
  let (asid, va) ← match mapped with
    | some (asid, va) => if asid = 0 then NonDetE.throwError .illegalOperation else NonDetE.returnOk (asid, va)
    | none => NonDetE.throwError .illegalOperation
  let start := the args[0]?
  let «end» := the args[1]?
  NonDetE.whenE («end» ≤ start) <| NonDetE.throwError (.invalidArgument 1)
  let size : Word := (1 : Word) <<< pageBitsForSize sz
  NonDetE.whenE (start ≥ size ∨ «end» > size) <| NonDetE.throwError (.invalidArgument 0)
  let r ← lookupErrorOnFailure false <| findExtRoot k asid
  let me ← NonDetE.liftE <| NonDet.gets fun s : State Z =>
    if extVaOk k va then extMappedEntry s k r p sz va else none
  match me with
  | none => NonDetE.throwError (.invalidCapability 0)
  | some (_, pte) => do
    NonDetE.whenE (labelToFlushType label = .invalidate ∧ pte.pteRights ≠ vmReadWrite) <|
      NonDetE.throwError .illegalOperation
    if k = .stage2 ∧ dev then NonDetE.returnOk (.flush .vspaceNothing)
    else NonDetE.returnOk <| .flush <|
      .vspaceFlush (labelToFlushType label) (va + start) (va + «end» - 1) (addrFromPPtr p + start) r asid

/-- **The frame cache invocations of a frame whose ASID names an FL4 root**
(generation 6: by the cap's kind, FL4's `is_ept`): a Stage-2 frame cap is
`ept::flush_frame` (`decodeExtPageFlushAt .stage2`); a plain frame cap is
the `frame_root` path, whose root must be a high window (a Stage-2 root is
`FailedLookup` `InvalidRoot`, as `findExtRoot .high` gives it). -/
def decodeExtPageFlush (label : Data) (args : List Data) (cap : ArchCap) :
    SEMonad Z ExtVSpaceInvocation :=
  match cap with
  | .ext (.stage2FrameCap p _ sz dev mapped) => decodeExtPageFlushAt .stage2 label args p sz dev mapped
  | .frameCap p _ sz dev mapped => decodeExtPageFlushAt .high label args p sz dev mapped
  | _ => NonDetE.liftE NonDet.fail

/-- **`ARMPageTestAndClearAccessed` of a frame whose ASID names an FL4 root**
(FL4 `vspace.rs` `decode_test_and_clear_accessed`), in place of
`Ext/VSpace`'s l4v-table walk: a Stage-2 frame cap (`f.is_ept`), an
unmapped one, a huge frame, ASID 0 or no hardware access-flag updates is
`IllegalOperation`; then the root (`frame_root`: a high window, else
`InvalidCapability 0`) and the mapping still in place (`mapped_entry`; none
outside `HIGH_L0_INDEX`), else `InvalidCapability 0`. The result is the
frame (`performTestAndClearAccessed`: either answer). -/
def decodeExtTestAndClearAccessed (cap : ArchCap) : SEMonad Z ObjRef :=
  match cap with
  | .frameCap p _ sz _ (some (asid, va)) =>
    if sz = .armHugePage ∨ asid = 0 ∨ fl4A64Platform.hwAccessFlag = false
    then NonDetE.throwError .illegalOperation
    else do
      let r ← NonDetE.handleE (findExtRoot .high asid) fun _ => NonDetE.throwError (.invalidCapability 0)
      let me ← NonDetE.liftE <| NonDet.gets fun s : State Z =>
        if extVaOk .high va then extMappedEntry s .high r p sz va else none
      match me with
      | some _ => NonDetE.returnOk p
      | none => NonDetE.throwError (.invalidCapability 0)
  | _ => NonDetE.throwError .illegalOperation

/-- **`ept::map_frame`**'s checks and result for the frame `p` (rights
`R`, size `pgsz`, device `dev`, current mapping `mapped`) into the Stage-2
root `r` of ASID `asid` at the IPA `vaddr`: an unmapped frame comes out a
plain frame cap when the rights mask leaves no rights (FL4 `e == 0`:
`mapped: false, is_ept: false`), else a Stage-2 frame cap (`is_ept: true`). -/
def decodeS2PageMapAt (cte : CslotPtr) (p : ObjRef) (R : CapRights) (pgsz : VMPageSize) (dev : Bool)
    (mapped : Option (Asid × VSpaceRef)) (r : ObjRef) (asid : Asid) (vaddr rightsMask attr : Data) :
    SEMonad Z ExtVSpaceInvocation := do
  checkVpAlignment pgsz vaddr
  let shift := pageBitsForSize pgsz
  match mapped with
  | some (asid', vaddr') => do
    NonDetE.whenE (asid' ≠ asid) <| NonDetE.throwError (.invalidCapability 1)
    NonDetE.whenE (vaddr' ≠ vaddr) <| NonDetE.throwError (.invalidArgument 0)
  | none => do
    let last := vaddr + mask shift
    NonDetE.whenE (last > s2IpaLimit ∨ last < vaddr) <| NonDetE.throwError (.invalidArgument 0)
  let pos ← NonDetE.liftE <| NonDet.gets fun s : State Z => extLookupSlot s s2Geom r vaddr
  NonDetE.unlessE (pos.shift = shift) <|
    NonDetE.throwError (.failedLookup false (.missingCapability pos.shift))
  let vm := maskVmRights R (dataToRights rightsMask)
  if vm = ∅ then
    NonDetE.returnOk <| .map (.frameCap p R pgsz dev none) cte .invalidPTE pos.slot
  else
    NonDetE.returnOk <| .map (.ext (.stage2FrameCap p R pgsz dev (some (asid, vaddr)))) cte
      (makeUserPte (addrFromPPtr p) (attribsFromWord attr) vm R pgsz) pos.slot

/-- **`ept::map_frame`** (`ARMPageMap` into a Stage-2 VSpace): `vcap` is the
extra cap, `vaddr` the IPA. A plain frame cap mapped elsewhere is
`InvalidCapability 1` (FL4 `decode_page_map`: `f.asid != 0 && !f.is_ept`);
a Stage-2 frame cap may be remapped at its own ASID and IPA. -/
def decodeS2PageMap (cte : CslotPtr) (frame : ArchCap) (vcap : Cap) (vaddr rightsMask attr : Data) :
    SEMonad Z ExtVSpaceInvocation :=
  match frame with
  | .frameCap p R pgsz dev mapped => do
    let (r, asid) ← checkExtRoot .stage2 vcap 1
    NonDetE.whenE (mapped ≠ none) <| NonDetE.throwError (.invalidCapability 1)
    decodeS2PageMapAt cte p R pgsz dev none r asid vaddr rightsMask attr
  | .ext (.stage2FrameCap p R pgsz dev mapped) => do
    let (r, asid) ← checkExtRoot .stage2 vcap 1
    decodeS2PageMapAt cte p R pgsz dev mapped r asid vaddr rightsMask attr
  | _ => NonDetE.liftE NonDet.fail

/-- **`ept::map_table`** (`ARMPageTableMap` into a Stage-2 VSpace; the
table cap's own checks, done by the caller, come first). -/
def decodeS2PageTableMap (cte : CslotPtr) (ptCap : ArchCap) (vcap : Cap) (vaddr : Data) :
    SEMonad Z ExtVSpaceInvocation :=
  match ptCap with
  | .pageTableCap p t _ => do
    let (r, asid) ← checkExtRoot .stage2 vcap 1
    NonDetE.whenE (vaddr > s2IpaLimit) <| NonDetE.throwError (.invalidArgument 0)
    let pos ← NonDetE.liftE <| NonDet.gets fun s : State Z => extLookupSlot s s2Geom r vaddr
    let old ← NonDetE.liftE <| NonDet.gets fun s : State Z => pos.slot.read s
    NonDetE.whenE (pos.shift = pageBits ∨ old ≠ .invalidPTE) <| NonDetE.throwError .deleteFirst
    NonDetE.returnOk <| .map (.pageTableCap p t (some (asid, vaddr &&& ~~~(mask pos.shift)))) cte
      (.pageTablePTE (ppnFromPptr p)) pos.slot
  | _ => NonDetE.liftE NonDet.fail

/-- **FL4's `ARMASIDPoolAssign` of an FL4 root** (`vspace.rs` `decode`,
`Cap::AsidPool`): l4v's `decode_asid_pool_invocation` for an unassigned
Stage-2 VSpace or `ArmHighVSpace` cap. -/
def decodeExtAsidPoolAssign (pool : ArchCap) (extraCaps : List (Cap × CslotPtr)) :
    SEMonad Z ExtVSpaceInvocation :=
  match extraCaps with
  | [] => NonDetE.throwError .truncatedMessage
  | (vcap, vslot) :: _ =>
    match vcap with
    | .archObjectCap (.ext c) =>
      if c.isRoot ∧ c.mapData = none then do
        let p := pool.acapObj
        let base := pool.acapAsidBase
        let asidTable ← NonDetE.liftE <| NonDet.gets fun s : State Z => asidTable s
        let poolPtr := asidTable (asidHighBitsOf base)
        NonDetE.whenE (poolPtr = none) <| NonDetE.throwError (.failedLookup false .invalidRoot)
        NonDetE.whenE (p ≠ the poolPtr) <| NonDetE.throwError (.invalidCapability 0)
        let pool ← NonDetE.liftE <| getAsidPool p
        let freeSet := (dom pool)ᶜ ∩ {x | (ucast asidRepLen x : Asid) + base ≠ 0}
        NonDetE.whenE (freeSet = ∅) <| NonDetE.throwError .deleteFirst
        let offset ← NonDetE.liftE <| selectExt (fun _ => freeAsidPoolSelect pool base) freeSet
        NonDetE.returnOk <| .assign ((ucast asidRepLen offset : Asid) + base) p vslot
      else NonDetE.throwError (.invalidCapability 1)
    | _ => NonDetE.throwError (.invalidCapability 1)

/-- FL4 `unmapped_frame`: the cap of an unmapped plain frame (`mapped:
false, is_ept: false`). -/
def extUnmappedFrame : ArchCap → ArchCap
  | .ext (.stage2FrameCap p R sz d _) => .frameCap p R sz d none
  | c => updateMapData c none

/-- **The effects** (FL4's `slot.set_cap` then the descriptor write; the
unmaps of `ARMPageUnmap` (by the cap's kind: a Stage-2 frame cap in its
Stage-2 root, a plain one only in a high window; the cap left an unmapped
plain frame, `unmapped_frame`) / `ARMPageTableUnmap`, the latter clearing the
table, FL4 `s.zero(ptr, 4096)`; FL4's ASID assignment, the pool entry
naming the root). -/
def performExtVSpace (i : ExtVSpaceInvocation) : SMonad Z (List Data) :=
  match i with
  | .map cap slot pte at_ => do
    setCap (.archObjectCap cap) slot
    storeExtSlot at_ pte
    return []
  | .pageUnmap k cap slot => do
    match cap with
    | .ext (.stage2FrameCap p _ sz _ (some (asid, va))) => extUnmapPage .stage2 sz asid va p
    | .frameCap p _ sz _ (some (asid, va)) => NonDet.when (k = .high) <| extUnmapPage .high sz asid va p
    | _ => pure ()
    setCap (.archObjectCap (extUnmappedFrame cap)) slot
    return []
  | .tableUnmap k cap slot => do
    match cap with
    | .pageTableCap p t (some (asid, va)) => do
      extUnmapTable k asid va p
      let slots := uptoEnumStep p (p + ((1 : Word) <<< pteBits)) (p + mask (ptBits t))
      NonDet.mapMx (fun sl => storePte t sl .invalidPTE) slots
    | _ => pure ()
    setCap (.archObjectCap (updateMapData cap none)) slot
    return []
  | .assign asid pool slot => do
    let cap ← getCap slot
    match cap with
    | .archObjectCap (.ext c) => do
      setCap (.archObjectCap (.ext (c.withMapData (some asid)))) slot
      storeAsidPoolEntry pool asid (some (.asidPoolVSpace c.objRef))
    | _ => NonDet.fail
    return []
  | .flush i => do
    performVspaceInvocation i
    return []

end

end

end Fl4SpecA64
