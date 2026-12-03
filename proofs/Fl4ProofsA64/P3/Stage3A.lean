/-
P3 (aarch64, A64-P3 Stage-3 integration step 1; Architect 21:51Z D6, `a64p3untyped-contract.md` §5/§8): **the unified
Stage-3 record**: S3's entry relation `JEntA` (which carries J1, `ObjAllocA` / `IdleAnchorOffA`), the IPC / MCS
relations at the same `σ`, `m` and ghosts, and the Untyped line's J fields.

* **`JStage3A`** extends `JEntA` with `SchedSRA` (at the core map `κ`), `ScCovA`, `EpStateRel` / `NtfnStateRel` /
  `ReplyStackRelA` over the ghosts `N E Rp Bf stack`, `BufCover`, `BufNativeA`, `IPlacedA`, `IpcSchedPlacementA`,
  `IdleNoFaultA`, `McpRelA`, `YieldRelA`, `SInvXA`, and:
  * **J2** [J] **`SetsInHA`** (every page of `Pp S1 T2 V` and every 8 KiB root of `X Y` lies in an object of `H`) and
    **`DeadExtA`** (an object that no `OS` cap names, `DeadA`, has no VCPU binding, is in no reply stack and is no
    ASID-table entry).
  * **J3** [J] **`SpecFreeA`**: no spec `kheap` object, `cdt` edge end or `is_original_cap` flag in the free part of
    an untyped (`UtFreeA`).
  * **J4** [J] **`UtBlk39A`**: every untyped cap of `OS` has `size_bits ≤ 39` ([P] boot bound 2^39).
  * **J9** [J] **`UnmPtSpecA`** (an unmapped PageTable / VSpace cap's table has no valid descriptor, an all-invalid
    spec table and `TabOffA`), `TabOffA` of the tables of `S1`, `ExtTabOffA`.
  * **`UtIpcHeapA`** [J] (`P3/UtIpcHeapA`): `N`, `E`, `Rp` are heap notifications, endpoints and replies.
  * **J10** [J] **`SpecZeroFreeA`**: spec user memory is zero in the free part of a RAM untyped.
  * **J5** (P1-MDB), **J7** (S1A close: `S1aR2` / `S1aKtUt`): the modular slots `J5`, `J7`. J8 `PPHypUtA` is a loop
    hook and not a field.
* **`JStage3EntryA`**: with the entry-phase facts `CurInvA`, `OffOKA`, `OffReadyA`, `ActIdleA`,
  `curScNotIdle` and `validTime`.

Premises: the J fields above are [J]; boot witnesses are in `P3/Stage3BootA`. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.JEntW1A
import Fl4ProofsA64.P3.UtIpcHeapA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.IpcScBootA
import Fl4ProofsA64.P3.ScYieldRelA
import Fl4ProofsA64.P3.BufNativeFrA
import Fl4ProofsA64.P3.ScCfgEntryA
import Fl4ProofsA64.P3.IpcCancelA
import Fl4ProofsA64.P3.EpReplyStackA
import Fl4ProofsA64.P3.FinVsXA
import Fl4ProofsA64.P3.ScTimeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The free part of an `OS` untyped** holds the FL4 address `a`. -/
def UtFreeA (OS : Set U64) (s : S) (dev : Bool → Prop) (a : Nat) : Prop :=
  ∃ u ∈ OS, ∃ q b fi d, capA st s u = .Untyped q b fi d ∧ dev d ∧ q.val + fi.val ≤ a ∧ a < q.val + 2 ^ b.val

/-- No `OS` cap names the object at `p`. -/
def DeadA (OS : Set U64) (s : S) (p : U64) : Prop :=
  ∀ u ∈ OS, physA (capA st s u) = true → ptrA (capA st s u) ≠ p

/-- **J2, the covering half** (module docstring). -/
structure SetsInHA (Z : XSetsA) (H : Heap) : Prop where
  pages : PtHA H (Z.Pp ∪ Z.S1 ∪ Z.T2 ∪ Z.V)
  roots : ∀ p ∈ Z.X ∪ Z.Y, ∃ q z, H q = some (.other z) ∧ q.val ≤ p.val ∧ p.val + 8192 ≤ q.val + 2 ^ z

/-- **J2, the reference half** (module docstring). -/
structure DeadExtA (Z : XSetsA) (OS Rp : Set U64) (stack : U64 → List U64) (s : S)
    (σ : Fl4SpecA64.State Unit) : Prop where
  vcpu : ∀ v ∈ Z.V, DeadA st OS s v → ∀ x, σ.kheap (specPtr v) = some (.archObj (.vcpu x)) → x.vcpuTcb = none
  reply : ∀ r ∈ Rp, DeadA st OS s r → ∀ c ∈ Z.C, r ∉ stack c
  asid : ∀ i p, σ.archState.armAsidTable i = some (specPtr p) → ¬ DeadA st OS s p

/-- **J3** (module docstring). -/
structure SpecFreeA (OS : Set U64) (s : S) (σ : Fl4SpecA64.State Unit) : Prop where
  heap : ∀ p : U64, UtFreeA st OS s (fun _ => True) p.val → σ.kheap (specPtr p) = none
  cdt : ∀ x y, σ.cdt x = some y → ∀ p : U64, UtFreeA st OS s (fun _ => True) p.val →
    x.1 ≠ specPtr p ∧ y.1 ≠ specPtr p
  orig : ∀ x, σ.isOriginalCap x = true → ∀ p : U64, UtFreeA st OS s (fun _ => True) p.val → x.1 ≠ specPtr p

/-- **J4** (module docstring). -/
def UtBlk39A (OS : Set U64) (s : S) : Prop :=
  ∀ u ∈ OS, ∀ q b fi d, capA st s u = .Untyped q b fi d → b.val ≤ 39

/-- A page table that is mapped nowhere: no valid descriptor, an all-invalid spec table of type `ty`, off the
relation's footprint. -/
structure UnmTabA (Z : XSetsA) (m : Fl4SpecA64.McState) (s : S) (σ : Fl4SpecA64.State Unit)
    (ty : Fl4SpecA64.PtType) (p : U64) : Prop where
  inv : ∀ i : U64, i.val < 512 → dBitA (L.mem s (peAF p i)) 0 = false
  spec : ∃ t, σ.kheap (specPtr p) = some (.archObj (.pageTable t)) ∧ Fl4SpecA64.ptType t = ty ∧
    ∀ i : U64, i.val < 512 → Fl4SpecA64.ptApply t i.bv = .invalidPTE
  off : TabOffA (L := L) Z m s p

/-- **J9, at the caps** (module docstring). -/
structure UnmPtSpecA (Z : XSetsA) (m : Fl4SpecA64.McState) (OS : Set U64) (s : S)
    (σ : Fl4SpecA64.State Unit) : Prop where
  pt : ∀ u ∈ OS, ∀ p asid va, capA st s u = .PageTable p false asid va → UnmTabA st Z m s σ .normalPtT p
  vs : ∀ u ∈ OS, ∀ p asid, capA st s u = .Pml4 p false asid → UnmTabA st Z m s σ .vsRootPtT p

/-- **J10** (module docstring). -/
def SpecZeroFreeA (OS : Set U64) (s : S) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ a : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr a).val →
    σ.machineState.underlyingMemory a = 0

/-- A modular slot of the unified record (J5, J7). -/
abbrev JSlotA (S : Type) : Type :=
  XSetsA → Heap → Set U64 → S → Fl4SpecA64.State Unit → Fl4SpecA64.McState → Prop

/-- **The unified Stage-3 record** (module docstring). -/
structure JStage3A (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64)
    (n : Nat) (J5 J7 : JSlotA S) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop
    extends JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m where
  sr : SchedSRA st Z m κ s σ
  scCov : ScCovA Z.C m σ
  /-- (Architect ruling, 2026-12-03) [J] Every related spec SC object lies inside its heap object (kept by `SSzA`;
  Retype preservation is the Untyped line's). -/
  scSize : ∀ c ∈ Z.C, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) →
    n + Fl4SpecA64.minSchedContextBits ≤ H.scBits c
  ep : EpStateRel Z.T E Rp Bf (L.mem s) σ
  ntfn : NtfnStateRel N Z.T (L.mem s) σ
  reply : ReplyStackRelA (L.mem s) Rp Z.C σ (scNameA m) stack
  bufCover : BufCover st Z.T Bf s σ
  bufNative : BufNativeA Z.T (L.mem s)
  iplaced : IPlacedA N Z.T E Rp Bf
  ipcPlace : IpcSchedPlacementA Z.th N E Rp Bf
  idleNoFault : IdleNoFaultA m σ
  mcp : McpRelA Z.T (L.mem s) σ
  yieldRel : YieldRelA Z.T Z.C m (L.mem s) σ
  sinv : SInvXA σ m n
  setsInH : SetsInHA Z H
  /-- (Architect 00:54Z) [J] The IPC ghosts' notifications, endpoints and replies are heap objects of those kinds. -/
  utIpc : UtIpcHeapA H N E Rp
  deadExt : DeadExtA st Z OS Rp stack s σ
  specFree : SpecFreeA st OS s σ
  utBlk : UtBlk39A st OS s
  unmPt : UnmPtSpecA st Z m OS s σ
  tabS1 : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q
  tabExt : ExtTabOffA (L := L) Z m s
  specZero : SpecZeroFreeA st OS s σ
  j5 : J5 Z H OS s σ m
  j7 : J7 Z H OS s σ m

/-- **The unified record at a kernel entry** (module docstring). -/
structure JStage3EntryA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64)
    (κ : U64 → U64) (n : Nat) (J5 J7 : JSlotA S) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (m : Fl4SpecA64.McState) : Prop
    extends JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m where
  curInv : CurInvA σ
  offOK : OffOKA σ
  offReady : OffReadyA σ
  actIdle : ActIdleA σ
  /-- [J] (Architect R1) A non-idle current SC is no core's idle SC. -/
  curScNotIdle : σ.curSc ≠ Fl4SpecA64.idleScPtr → Sched.NotIdleScA m σ.curSc
  /-- [J] (Architect R1) The current time is bounded by the last counter observation. -/
  validTime : Sched.ValidMachineTimeA σ

end

end

end Fl4ProofsA64.P3
