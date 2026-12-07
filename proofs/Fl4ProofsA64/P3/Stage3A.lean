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
  * **J11** [J] **`origLive`** (Architect 03:22Z): every `is_original_cap` slot is a slot of `th` (x86 `JKern.orig`).
  * **J12** [J] **`nullOrig`** (Architect 03:29Z; l4v `valid_nullcaps`): a spec slot holding the null cap is not original
    (`specCapAtA`); **`thPos`** (closure D): every `other` object of `th` is nonempty; **`DeadExtA.tvcpu`** (closure E): a
    dead TCB has no VCPU word.
  * **D1** (`P3/Stage3FieldsA`): `frBase`, `devFr`, `finCov`, `idleAll`, `ipcHeapCov`, `zombieNoVcpu`, `zombieTcb`,
    `bufOff`.
  * **D1b**: `vsOk`, `bufAl`, `zombieBnd`, `devUtOff`.
  * **F3–F6** (`SIdleA`): the idle objects of all cores (thread states, idle SC's replies and binding, no cap to them).
  * **J5** (P1-MDB), **J7** (S1A close: `S1aR2` / `S1aKtUt`): the modular slots `J5`, `J7`. J8 `PPHypUtA` is a loop
    hook and not a field.
* **`JStage3EntryA`**: with the entry-phase facts `CurInvA`, `OffOKA`, `OffReadyA`, `ActIdleA`,
  `curScNotIdle`, `validTime` and **F1–F2** (`SActA`: pending `switchThread` target, current thread's state).

Premises: the J fields above are [J]; boot witnesses are in `P3/Stage3BootA`. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.JEntW1A
import Fl4ProofsA64.P3.UtIpcHeapA
import Fl4ProofsA64.P3.Stage3FieldsA
import Fl4ProofsA64.P3.Stage3SortA
import Fl4ProofsA64.P3.Stage3Rec5A
import Fl4ProofsA64.P3.Stage3SchedValidA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.IpcScBootA
import Fl4ProofsA64.P3.ScYieldRelA
import Fl4ProofsA64.P3.BufNativeFrA
import Fl4ProofsA64.P3.ScCfgEntryA
import Fl4ProofsA64.P3.IpcCancelA
import Fl4ProofsA64.P3.EpReplyStackA
import Fl4ProofsA64.P3.FinVsXA
import Fl4ProofsA64.P3.ScTimeA
import Fl4ProofsA64.P1.S1aR2Contract
import Fl4ProofsA64.P3.ScDomainA
import Fl4ProofsA64.P3.Stage3IpiKeepA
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

/-- The kind of object a `DeadExtA` clause speaks of. -/
inductive DKindA
  | vcpu
  | reply
  | pool
  | tcb

/-- **The typed namers** (Architect ruling 2026-12-03, contract §35): the caps that name the object at `p` as a
VCPU, a reply object, an ASID pool, or a TCB (a Thread cap or a TCB zombie). -/
def NamesDA : DKindA → U64 → capability.Cap → Prop
  | .vcpu, p, c => c = .Vcpu p
  | .reply, p, c => ∃ g, c = .Reply p g
  | .pool, p, c => ∃ b, c = .AsidPool p b
  | .tcb, p, c => c = .Thread p ∨ ∃ n, c = .Zombie p capability.ZOMBIE_TCB n

theorem not_namesD_nullA (k : DKindA) (p : U64) : ¬ NamesDA k p .Null := by
  cases k
  · intro h; cases (show capability.Cap.Null = .Vcpu p from h)
  · rintro ⟨_, h⟩; cases h
  · rintro ⟨_, h⟩; cases h
  · rintro (h | ⟨_, h⟩) <;> cases h

theorem not_namesD_untypedA (k : DKindA) (p q b i : U64) (d : Bool) : ¬ NamesDA k p (.Untyped q b i d) := by
  cases k
  · intro h; cases (show capability.Cap.Untyped q b i d = .Vcpu p from h)
  · rintro ⟨_, h⟩; cases h
  · rintro ⟨_, h⟩; cases h
  · rintro (h | ⟨_, h⟩) <;> cases h

/-- No `OS` cap names the object at `p` as an object of kind `k`. -/
def DeadA (OS : Set U64) (k : DKindA) (s : S) (p : U64) : Prop :=
  ∀ u ∈ OS, ¬ NamesDA k p (capA st s u)

/-- **J2, the covering half** (module docstring). -/
structure SetsInHA (Z : XSetsA) (H : Heap) : Prop where
  pages : PtHA H (Z.Pp ∪ Z.S1 ∪ Z.T2 ∪ Z.V)
  roots : ∀ p ∈ Z.X ∪ Z.Y, ∃ q z, H q = some (.other z) ∧ q.val ≤ p.val ∧ p.val + 8192 ≤ q.val + 2 ^ z

open Classical in
/-- **The cap a spec slot holds, as a pure function of the heap** (CNode slot of a well-formed CNode, or TCB slot; `none`
elsewhere): l4v `get_cap` without the monad. -/
noncomputable def specCapAtA (σ : Fl4SpecA64.State Unit) (sl : Fl4SpecA64.CslotPtr) : Option Fl4SpecA64.Cap :=
  match σ.kheap sl.1 with
  | some (.cnode sz cn) => if Fl4SpecA64.wellFormedCnodeN sz cn then cn sl.2 else none
  | some (.tcb t) => Fl4SpecA64.tcbCnodeMap t sl.2
  | _ => none

/-- **J2, the reference half** (module docstring). -/
structure DeadExtA (Z : XSetsA) (OS Rp : Set U64) (stack : U64 → List U64) (s : S)
    (σ : Fl4SpecA64.State Unit) : Prop where
  vcpu : ∀ v ∈ Z.V, DeadA st OS .vcpu s v → ∀ x, σ.kheap (specPtr v) = some (.archObj (.vcpu x)) → x.vcpuTcb = none
  reply : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ c ∈ Z.C, r ∉ stack c
  asid : ∀ i p, σ.archState.armAsidTable i = some (specPtr p) → ¬ DeadA st OS .pool s p
  /-- (Architect 00:06Z, closure E) a dead TCB has no VCPU (its VCPU word is 0). -/
  tvcpu : ∀ t ∈ Z.T, DeadA st OS .tcb s t → L.mem s (core.num.U64.wrapping_add t 3664#u64) = 0#u64
  /-- (record edit #6) A dead VCPU has no runner (its `RUN_CALLER` word is 0). -/
  vcDeadRun : ∀ v ∈ Z.V, DeadA st OS .vcpu s v → L.mem s (core.num.U64.wrapping_add v 24#u64) = 0#u64
  /-- (record edit #8) A dead reply object has no caller. -/
  replyTcb : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ x, σ.kheap (specPtr r) = some (.reply x) → x.replyTcb = none

/-- (record edit #6) Every RAM untyped of `OS` lies in the kernel window `[PPTR_BASE, PPTR_BASE + 2^44)`. -/
def UtWinCapA (OS : Set U64) (s : S) : Prop :=
  ∀ u ∈ OS, ∀ p sb fi, capA st s u = .Untyped p sb fi false →
    layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ sb.val ≤ layout.PPTR_BASE.val + 2 ^ 44

/-- (record edit #8b-C, item 14) Every device `Untyped` and every device `Frame` cap of `OS` lies in the kernel window `[PPTR_BASE, PPTR_BASE + 2^44)`: the device twin of `UtWinCapA`. (Stage 6 `bk`: the
Frame clause was the absolute bound `p + 2^bits ≤ 2^44`, which no frame cap holds, since a frame cap holds a `pptr`
(`layout::paddr f.ptr` in `vspace.rs`); it is now the `pptr` window, so `JSyscallA.frPlA`'s `hdev` follows. Stage 6 `dev`:
the Untyped clause had the same bug: a device Untyped's pointer is `layout::pptr(start)` (`boot.rs` `provide_untyped`), so
the absolute bound `p + 2^sb ≤ 2^44` was unsatisfiable and a device Untyped retype was vacuously excluded.) -/
def DevWinCapA (OS : Set U64) (s : S) : Prop :=
  ∀ u ∈ OS, (∀ p sb fi, capA st s u = .Untyped p sb fi true →
      layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ sb.val ≤ layout.PPTR_BASE.val + 2 ^ 44) ∧
    ∀ p sz r m e a v, capA st s u = .Frame p sz r true m e a v →
      ∀ bits : U64, sz.bits = ok bits →
        layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ bits.val ≤ layout.PPTR_BASE.val + 2 ^ 44

/-- (record edit #6) Narrow VCPU state snapshot read by `vcpu::complete_run`'s `read_state_to_frame`
(`out_mask ≠ 0`): the 64 VCPU register words, `VPPI_MASKED` (exact `0`/`1`), `RUN_OFFSET`,
and `RUN_OUT_MASK`. Vacuous at boot (`V = ∅`), zeroed by Untyped (`vcpu::init`), framed in
one line by non-VCPU ops, and preserved by S4 VCPU. -/
structure VcpuStateSnapA (V : Set U64) (m : U64 → U64) (σ : Fl4SpecA64.State Unit) : Prop where
  snap : ∀ v ∈ V, ∀ x, σ.kheap (specPtr v) = some (.archObj (.vcpu x)) →
    (∀ i < 64, (m (core.num.U64.wrapping_add v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩)).bv =
      Fl4SpecA64.fl4VcpuRegGet x i) ∧
    m (core.num.U64.wrapping_add v 16#u64) =
      (if x.vcpuVppiMasked .vppiEventIRQ_VTimer then 1#u64 else 0#u64) ∧
    (m (core.num.U64.wrapping_add v 32#u64)).bv = x.vcpuExt.runOffset ∧
    (m (core.num.U64.wrapping_add v 40#u64)).bv = x.vcpuExt.runOutMask ∧
    (m (core.num.U64.wrapping_add v 8#u64)).val ≤ 128
  /-- (record edit #8b-C, item 17) The run-out mask is within `vcpu_state_mask::ALL`. -/
  mask : ∀ v ∈ V, ∀ x, σ.kheap (specPtr v) = some (.archObj (.vcpu x)) →
    x.vcpuExt.runOutMask &&& ~~~Fl4SpecA64.smAll = 0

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

/-- An unmapped Stage-2 VSpace root: no valid descriptor across its 1024 slots, and an all-invalid spec `stage2Root`. -/
structure UnmS2RootA (s : S) (σ : Fl4SpecA64.State Unit) (r : U64) : Prop where
  inv : ∀ i : U64, i.val < 1024 → dBitA (L.mem s (peAF r i)) 0 = false
  spec : ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) ∧
    ∀ i : Fin 1024, es i = .invalidPTE

/-- An unmapped `ArmHighVSpace` window: no valid descriptor in its private L1 table `y + 4096`, and an all-invalid
spec `highVSpace` object. -/
structure UnmHiRootA (s : S) (σ : Fl4SpecA64.State Unit) (y : U64) : Prop where
  inv : ∀ i : U64, i.val < 512 → dBitA (L.mem s (peAF (core.num.U64.wrapping_add y 4096#u64) i)) 0 = false
  spec : ∃ l1, σ.kheap (specPtr y) = some (.archObj (.ext (.highVSpace l1))) ∧
    ∀ i : Fin 512, l1 i = .invalidPTE

/-- **J9, at the caps** (module docstring). -/
structure UnmPtSpecA (Z : XSetsA) (m : Fl4SpecA64.McState) (OS : Set U64) (s : S)
    (σ : Fl4SpecA64.State Unit) : Prop where
  pt : ∀ u ∈ OS, ∀ p asid va, capA st s u = .PageTable p false asid va → UnmTabA st Z m s σ .normalPtT p
  vs : ∀ u ∈ OS, ∀ p asid, capA st s u = .Pml4 p false asid → UnmTabA st Z m s σ .vsRootPtT p
  s2 : ∀ u ∈ OS, ∀ p asid va, capA st s u = .Ept p 0#u64 false asid va → UnmS2RootA st s σ p
  hv : ∀ u ∈ OS, ∀ p asid, capA st s u = .HighVSpace p false asid → UnmHiRootA st s σ p

/-- **J10** (module docstring). -/
def SpecZeroFreeA (OS : Set U64) (s : S) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ a : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr a).val →
    σ.machineState.underlyingMemory a = 0

/-- The typed-heap sizes of the IPC ghost objects (`ipcTh`). -/
def IpcThA (th : TypedHeapA) (N E Rp : Set U64) : Prop :=
  (∀ n ∈ N, th n = some (.other 64)) ∧ (∀ e ∈ E, th e = some (.other 16)) ∧ (∀ r ∈ Rp, th r = some (.other 32))

/-- (record edit #8b-C2, item 13) A spec cap that is no mapped Stage-1 page-table cap whose address lies in the
Stage-2 window `[2^47, 2^48)` (the only values where `CapEqA`'s second disjunct, `unpack48A`, differs from the plain one). -/
def NoHiPtV (a : Fl4SpecA64.Cap) : Prop :=
  ∀ p asid' va', a = .archObjectCap (.pageTableCap p .normalPtT (some (asid', va'))) →
    ¬ (2 ^ 47 ≤ va'.toNat ∧ va'.toNat < 2 ^ 48)

/-- **F6** (Architect 15:06Z; delete-hooks contract §47): no spec cap is a thread cap to one of the `n` cores' idle threads
or an SC cap to `idle_sc_ptr` (`SysL.ci` covers only the current core's idle word). -/
def NoIdleCapA (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) (n : Nat) : Prop :=
  ∀ sl, (∀ c < n, specCapAtA σ sl ≠ some (.threadCap (m.idleThreadOf c))) ∧
    (∀ b, specCapAtA σ sl ≠ some (.schedContextCap Fl4SpecA64.idleScPtr b)) ∧
    ∀ a, specCapAtA σ sl = some a → NoHiPtV a

/-- A spec cap that is no idle-thread cap and no idle-SC cap (what a cap-writing arm owes for the cap it installs),
and no mapped page-table cap in the window `[2^47, 2^48)` (`NoHiPtV`). -/
def NoIdleCapV (m : Fl4SpecA64.McState) (n : Nat) (a : Fl4SpecA64.Cap) : Prop :=
  (∀ c < n, a ≠ .threadCap (m.idleThreadOf c)) ∧ (∀ b, a ≠ .schedContextCap Fl4SpecA64.idleScPtr b) ∧ NoHiPtV a

/-- A spec step that keeps every `SIdleA` cap fact. -/
theorem NoIdleCapA.of_eq {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat}
    (h : NoIdleCapA σ m n) (e : ∀ sl, specCapAtA σ' sl = specCapAtA σ sl) : NoIdleCapA σ' m n :=
  fun sl => by rw [e sl]; exact h sl

/-- A spec step whose every new cap is an old one or a non-idle cap. -/
theorem NoIdleCapA.of_new {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat}
    (h : NoIdleCapA σ m n)
    (hc : ∀ sl a, specCapAtA σ' sl = some a → specCapAtA σ sl = some a ∨ NoIdleCapV m n a) : NoIdleCapA σ' m n :=
  fun sl => ⟨fun c hc' e => by
      rcases hc sl _ e with e0 | ⟨hh, -⟩
      · exact (h sl).1 c hc' e0
      · exact hh c hc' rfl,
    fun b e => by
      rcases hc sl _ e with e0 | ⟨-, hh, -⟩
      · exact (h sl).2.1 b e0
      · exact hh b rfl,
    fun a e => by
      rcases hc sl _ e with e0 | ⟨-, -, hh⟩
      · exact (h sl).2.2 a e0
      · exact hh⟩

/-- **`PtCanonA`** (record edit #8b-C2, item 13; Architect ruling 13'): a mapped Stage-1 page-table cap whose abstract
cap is `NoHiPtV` has `CapEqA`'s plain address (the `unpack48A` disjunct needs the address in `[2^47, 2^48)`). -/
theorem NoHiPtV.canonA {p asid va : U64} {p' : Fl4SpecA64.ObjRef} {asid' : Fl4SpecA64.Asid}
    {va' : Fl4SpecA64.VSpaceRef}
    (hn : NoHiPtV (.archObjectCap (.pageTableCap p' .normalPtT (some (asid', va')))))
    (h : CapEqA (.PageTable p true asid va) (.archObjectCap (.pageTableCap p' .normalPtT (some (asid', va'))))) :
    va.bv = va' := by
  by_cases h47 : va'.toNat < 2 ^ 47
  · exact CapEqA.pt_va_eq_of_lt47 h h47
  · rcases h.2.2 with hv | ⟨_, h48⟩
    · exact hv
    · exact absurd ⟨by omega, h48⟩ (hn _ _ _ rfl)

/-- **`PtCanonA`, in the joint relation's vocabulary**: a slot related by `SlotRelA` whose concrete cap is a mapped
`PageTable` and whose spec cap is a mapped Stage-1 page-table cap in a `NoIdleCapA` state has `va.bv = va'`. -/
theorem NoIdleCapA.ptCanonA {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} (h : NoIdleCapA σ m n)
    {sl : Fl4SpecA64.CslotPtr} {mem : U64 → U64} {u ptr asid va : U64} {p' : Fl4SpecA64.ObjRef}
    {asid' : Fl4SpecA64.Asid} {va' : Fl4SpecA64.VSpaceRef}
    (hr : SlotRelA mem u (specCapAtA σ sl)) (hc : capAtA mem u = .PageTable ptr true asid va)
    (hs : specCapAtA σ sl = some (.archObjectCap (.pageTableCap p' .normalPtT (some (asid', va'))))) :
    va.bv = va' := by
  obtain ⟨ac, e, hrel⟩ := hr
  rw [hs] at e
  cases e
  rw [hc] at hrel
  exact (h sl).2.2 _ hs |> fun hn => NoHiPtV.canonA hn hrel.2

/-- **F3–F6** [J] (Architect 15:06Z, delete-hooks contract §47; the idle objects of all `n` cores): every core's idle
thread is a TCB in `idleThreadState` (F3), `idle_sc_ptr`'s SC has no replies (F4), an SC bound to the current idle
thread is `idle_sc_ptr` (F5), and no cap names an idle thread or the idle SC (F6, `NoIdleCapA`). Not derivable from
`SInvXA` / `SysL` (current core only). -/
structure SIdleA (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) (n : Nat) : Prop where
  f3 : ∀ c < n, ∃ x, σ.kheap (m.idleThreadOf c) = some (.tcb x) ∧ x.tcbState = .idleThreadState
  f4 : ∀ y k, σ.kheap Fl4SpecA64.idleScPtr = some (.schedContext y k) → y.scReplies = []
  f5 : ∀ p y k, σ.kheap p = some (.schedContext y k) → y.scTcb = some σ.idleThread → p = Fl4SpecA64.idleScPtr
  f6 : NoIdleCapA σ m n
  /-- (record edit #8b) [J] `idle_sc_ptr`'s SC is active and its head refill is ready. -/
  f7 : ∀ y k, σ.kheap Fl4SpecA64.idleScPtr = some (.schedContext y k) →
    Fl4SpecA64.scActive y = true ∧ (Fl4SpecA64.refillHd y).rTime ≤ σ.curTime
  /-- (record edit #8b) [J] Every core's idle thread has the null cap in slot 1 (`tcb_vtable`). -/
  idleSlot : ∀ c < n, vtCapA σ (m.idleThreadOf c) = some .nullCap
  /-- (record edit #8b) [J] Every core's idle thread has no VCPU. -/
  idleBound : ∀ c < n, vcpuOfA σ (m.idleThreadOf c) = none

/-- **F1–F2** [J] (Architect 15:06Z, widened; delete-hooks contract §47): a pending `switchThread u` names neither the
current nor the idle thread (F1), and the current thread is a TCB running, restarting, inactive or idle (F2).
A field of the entry record and the deletion loop's, not of `JStage3A` (a blocking IPC leaves the current thread
blocked until `schedule`). -/
structure SActA (σ : Fl4SpecA64.State Unit) : Prop where
  f1 : ∀ u, σ.schedulerAction = .switchThread u → u ≠ σ.curThread ∧ u ≠ σ.idleThread
  f2 : ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
    (x.tcbState = .running ∨ x.tcbState = .restart ∨ x.tcbState = .inactive ∨ x.tcbState = .idleThreadState)

theorem vtCapA_tcbI {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (h : σ.kheap t = some (.tcb x)) : vtCapA σ t = some x.tcbVtable := by
  unfold vtCapA; rw [h]; rfl

theorem vcpuOfA_tcbI {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (h : σ.kheap t = some (.tcb x)) : vcpuOfA σ t = x.tcbArch.tcbVcpu := by
  unfold vcpuOfA; rw [h]

/-- (record edit #8b) The idle slot-1 / VCPU facts of one thread across a step that keeps its vtable cap and VCPU. -/
theorem idleVtKeepA {σ σ' : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {x y : Fl4SpecA64.Tcb}
    (hx : σ.kheap t = some (.tcb x)) (hy : σ'.kheap t = some (.tcb y)) (ev : y.tcbVtable = x.tcbVtable)
    (ec : y.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu) (h : vtCapA σ t = some .nullCap) (b : vcpuOfA σ t = none) :
    vtCapA σ' t = some .nullCap ∧ vcpuOfA σ' t = none := by
  rw [vtCapA_tcbI hx] at h; rw [vcpuOfA_tcbI hx] at b
  rw [vtCapA_tcbI hy, vcpuOfA_tcbI hy, ev, ec]
  exact ⟨h, b⟩

/-- (record edit #8b) The same for a thread whose heap object is unchanged. -/
theorem idleVtSameA {σ σ' : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} (e : σ'.kheap t = σ.kheap t)
    (h : vtCapA σ t = some .nullCap) (b : vcpuOfA σ t = none) :
    vtCapA σ' t = some .nullCap ∧ vcpuOfA σ' t = none := by
  unfold vtCapA vcpuOfA at *; rw [e]; exact ⟨h, b⟩

/-- `SIdleA` depends on the heap and the idle thread only, and on a current time that does not go back. -/
theorem SIdleA.congr {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} (h : SIdleA σ m n)
    (hk : σ'.kheap = σ.kheap) (hi : σ'.idleThread = σ.idleThread) (ht : σ.curTime ≤ σ'.curTime) :
    SIdleA σ' m n where
  f3 := fun c hc => by rw [hk]; exact h.f3 c hc
  f4 := fun y k hy => h.f4 y k (by rw [← hk]; exact hy)
  f5 := fun p y k hy he => h.f5 p y k (by rw [← hk]; exact hy) (by rw [← hi]; exact he)
  f6 := h.f6.of_eq fun sl => by unfold specCapAtA; rw [hk]
  f7 := fun y k hy => by
    obtain ⟨a, b⟩ := h.f7 y k (by rw [← hk]; exact hy)
    exact ⟨a, BitVec.le_trans b ht⟩
  idleSlot := fun c hc => (idleVtSameA (by rw [hk]) (h.idleSlot c hc) (h.idleBound c hc)).1
  idleBound := fun c hc => (idleVtSameA (by rw [hk]) (h.idleSlot c hc) (h.idleBound c hc)).2

/-- `SActA` depends on the heap, the action and the two threads only. -/
theorem SActA.congr {σ σ' : Fl4SpecA64.State Unit} (h : SActA σ) (hk : σ'.kheap = σ.kheap)
    (ha : σ'.schedulerAction = σ.schedulerAction) (hc : σ'.curThread = σ.curThread)
    (hi : σ'.idleThread = σ.idleThread) : SActA σ' where
  f1 := fun u e => by rw [ha] at e; rw [hc, hi]; exact h.f1 u e
  f2 := by rw [hk, hc]; exact h.f2

/-- A modular slot of the unified record (J5, J7). -/
abbrev JSlotA (S : Type) : Type :=
  XSetsA → Heap → Set U64 → S → Fl4SpecA64.State Unit → Fl4SpecA64.McState → Prop

variable {st} in
/-- (record edit #8) **`bufVs` across a step that shrinks the reachable set.** -/
theorem bufVs_subA {Bf : Set (U64 × Fl4SpecA64.Word)} {Pp Tb Pp' Tb' : Set U64} {Lv Lv' : U64 → Nat} {s s' : S}
    (h : ∀ b, BufW Bf b → ¬ VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b) (hk : L.ksb s' = L.ksb s)
    (sub : utVsPtA st Pp' Tb' Lv' s' ⊆ utVsPtA st Pp Tb Lv s) :
    ∀ b, BufW Bf b → ¬ VsR (L.ksb s') (utVsPtA st Pp' Tb' Lv' s') b := fun b hb hv => by
  rw [hk] at hv
  rcases hv with ⟨p, hp, o⟩ | hv
  · exact h b hb (Or.inl ⟨p, sub hp, o⟩)
  · exact h b hb (Or.inr hv)

variable {st} in
/-- (record edit #8) **`bufVs` across a step whose new reachable pages are scheduler pages** (`BufOffA.page` keeps the
buffers off them): a pool assign's root, a page-table map's table. -/
theorem bufVs_growA {Z : XSetsA} {OS : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {Pp Tb Pp' Tb' : Set U64}
    {Lv Lv' : U64 → Nat} {s s' : S} (B : BufOffA st Z OS s Bf)
    (h : ∀ b, BufW Bf b → ¬ VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b) (hk : L.ksb s' = L.ksb s)
    (grow : ∀ p ∈ utVsPtA st Pp' Tb' Lv' s', p ∈ utVsPtA st Pp Tb Lv s ∨ SchedPageA st Z OS s p) :
    ∀ b, BufW Bf b → ¬ VsR (L.ksb s') (utVsPtA st Pp' Tb' Lv' s') b := fun b hb hv => by
  rw [hk] at hv
  rcases hv with ⟨p, hp, o, h1, h2, e⟩ | hv
  · rcases grow p hp with g | g
    · exact h b hb (Or.inl ⟨p, g, o, h1, h2, e⟩)
    · exact B.page b hb p g o h1 h2 e
  · exact h b hb (Or.inr hv)

/-- **The unified Stage-3 record** (module docstring). -/
structure JStage3A (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64)
    (n : Nat) (J5 J7 : JSlotA S) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop
    extends JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m where
  sr : SchedSRA st Z m κ s σ
  scCov : ScCovA Z.C m σ
  /-- (Architect ruling, 2026-12-03) [J] Every related spec SC object lies inside its heap object (kept by `SSzA`;
  Retype preservation is the Untyped line's); (record edit #8b-D, Architect 11:22Z) a non-idle one fills it exactly
  (idle SCs are 256 B with size exponent 0, so not unconditional). -/
  scSize : ∀ c ∈ Z.C, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) →
    n + Fl4SpecA64.minSchedContextBits ≤ H.scBits c ∧
      (Sched.NotIdleScA m (scNameA m c) → n + Fl4SpecA64.minSchedContextBits = H.scBits c)
  ep : EpStateRel Z.T E Rp Bf (L.mem s) σ
  ntfn : NtfnStateRel N Z.T (L.mem s) σ
  reply : ReplyStackRelA (L.mem s) Rp Z.C σ (scNameA m) stack
  bufCover : BufCover st Z.T Bf s σ
  bufNative : BufNativeA Z.T (L.mem s)
  iplaced : IPlacedA N Z.T E Rp Bf
  ipcPlace : IpcSchedPlacementA Z.th N E Rp Bf
  idleNoFault : IdleNoFaultA m σ
  mcp : McpRelA Z.T m (L.mem s) σ
  yieldRel : YieldRelA Z.T Z.C m (L.mem s) σ
  sinv : SInvXA σ m n
  setsInH : SetsInHA Z H
  /-- (Architect 00:54Z) [J] The IPC ghosts' notifications, endpoints and replies are heap objects of those kinds. -/
  utIpc : UtIpcHeapA H N E Rp
  /-- (Architect 13:12Z) [J] The IPC ghosts' typed-heap sizes: notifications `.other 64`, endpoints `.other 16`,
  replies `.other 32` (Untyped owes preservation). -/
  ipcTh : IpcThA Z.th N E Rp
  deadExt : DeadExtA st Z OS Rp stack s σ
  specFree : SpecFreeA st OS s σ
  utBlk : UtBlk39A st OS s
  unmPt : UnmPtSpecA st Z m OS s σ
  tabS1 : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q
  tabExt : ExtTabOffA (L := L) Z m s
  specZero : SpecZeroFreeA st OS s σ
  /-- (Architect 03:22Z) [J] **`OrigLiveA`**: every original cap's slot is a slot of `th` (x86 `JKern.orig`). -/
  origLive : ∀ sl, σ.isOriginalCap sl = true → AbsSlotA Z.th sl
  /-- (Architect 03:29Z) [J] **`nullOrig`** (l4v `valid_nullcaps`): a null slot is not original. -/
  nullOrig : ∀ sl, specCapAtA σ sl = some .nullCap → σ.isOriginalCap sl = false
  /-- (Architect 00:06Z, closure D) [J] every `other` object of `th` is nonempty. -/
  thPos : ∀ p z, Z.th p = some (.other z) → 0 < z
  /-- [J] (D1) No `OS` frame cap shares its base with a range key cap (`P3/CnodeFinalA`). -/
  frBase : FrBaseApartA st OS s
  /-- [J] (D1) A device frame cap names no non-data-page object (`P3/DevFrDisjA`). -/
  devFr : DevFrDisjA st H OS s σ
  /-- [J] (D1) Every spec CNode and TCB is in the typed heap (`P3/CnodeFinalA`). -/
  finCov : FinCovA Z.th σ
  /-- [J] (D1, J13) Every core's idle objects lie in the idle area. -/
  idleAll : IdleAllA st ia ie Z.Cs m s
  /-- [J] (D1, N1) The converse of `utIpc`. -/
  ipcHeapCov : IpcHeapCovA H N E Rp
  /-- [J] (D1, N2) A TCB under a TCB zombie has no VCPU. -/
  zombieNoVcpu : ZombieTcbNoVcpuA st OS s
  /-- [J] (D1) An `OS` TCB zombie's base is a heap TCB. -/
  zombieTcb : ZombieTcbTA st H OS s
  /-- [J] (D1) The tracked buffer words are off the `OS` slots, VSpace words, table pages and VCPU words. -/
  bufOff : BufOffA st Z OS s Bf
  /-- [J] (D1b) The installed pools' and reachable tables' words are placed (`P3/Stage3D1bA`). -/
  vsOk : UtVsOkA st H OS Z.V Pp Tb Lv s
  /-- [J] (D1b) Every TCB's IPC buffer is aligned to 1024. -/
  bufAl : UtBufAlA Z.T σ
  /-- [J] (D1b) A `Zombie`'s count fits its object. -/
  zombieBnd : UtZombieA st OS s
  /-- [J] (D1b-4) Device untyped regions are apart from the record (`P3/Stage3FieldsA`). -/
  devUtOff : DevUtOffA st Z H OS ia ie s
  /-- [J] (F3–F6, Architect 15:06Z) The idle objects of all cores (`SIdleA`). -/
  sidle : SIdleA σ m n
  /-- [J] (Architect 17:31Z) The `OS` caps' heap kinds (`CapTyA`). -/
  capTy : CapTyA st H OS s
  /-- [J] (record edit #3, Architect 19:30Z) Every related SC's core (`κ`, its `scCoreA` word) is a kernel core. -/
  scCpu : ∀ c ∈ Z.C, (κ c).val < Fl4SpecA64.fl4A64Platform.numNodes
  /-- [J] (record edit #3) No related SC is at address `0`. -/
  scNZ : ∀ c ∈ Z.C, c ≠ 0#u64
  /-- [J] (record edit #3) The VCPU binding words (`VcRunA`). -/
  vcRun : VcRunA st Z.T Z.V s
  /-- [J] (record edit #4, Architect 20:21Z) TCB → VCPU symmetry (`VcSym1A`). -/
  vcSym1 : VcSym1A st Z.T s
  /-- [J] (record edit #4) P1's `RunVcpuInv`: a thread running a VCPU is in `TS_RUNNING_VM`. -/
  runVcpu : RunVcpuInv st Z.T s
  /-- [J] (record edit #4) VCPU → TCB symmetry (`VcSym2A`). -/
  vcSym2 : VcSym2A st Z.V s
  /-- [J] (record edit #4) Blocked ⇒ queued, endpoints and notifications (`BlkQueuedA`). -/
  blkQ : BlkQueuedA Z.T E N (L.mem s) σ
  /-- [J] (record edit #5) Every heap object lies in `[PPTR_BASE, PPTR_BASE + 2^44)` (the [P] kernel-window bound of
  `Fl4SpecA64/PORTING.md`). -/
  heapWin : ∀ p k, H p = some k →
    layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ k.bits ≤ layout.PPTR_BASE.val + 2 ^ 44
  /-- [J] (record edit #5) Every kernel core is a core of the record. -/
  coresAll : ∀ k < Fl4SpecA64.fl4A64Platform.numNodes, ∃ c ∈ Z.Cs, c.val = k
  /-- [J] (record edit #5) Mapped page-table caps name tracked tables (`PtCapInA`). -/
  ptCapIn : PtCapInA Z (L.mem s)
  /-- [J] (record edit #5) The debug-list and yield links are symmetric (A64 P1's `SymL`). -/
  symL : SymL st H Z.Cs s
  /-- [J] (record edit #5) Every TCB's fault-handler slot holds `Null` or an endpoint cap. -/
  fhOK : ∀ t ∈ Z.T, NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))
  /-- (VfhA, Architect line `VfhA`) Every TCB's fault-handler and timeout-handler slot is `Null` or an endpoint cap
  satisfying Rust `faults::valid_fault_handler` (`send ∧ (grant ∨ grant_reply)`). Rust checks it only at install time
  (`tcb.rs`); `send_fault_ipc` / `handle_timeout` rely on it. Kept by every step (slot frames; installs carry the
  decode's check); `JStage3A.vfh_of_entry` exports it to P4. -/
  vfh : VfhA st Z.T s
  /-- [J] (record edit #5) Every typed slot's zombie is well formed (`DelInvA`). -/
  zwf : DelInvA st Z.th s
  /-- [J] (record edit #5, F8) The scheduler's validity facts (`SchedValidA`). -/
  schedValid : SchedValidA σ
  /-- [J] (record edit #6) Every RAM untyped of `OS` lies in the kernel window. -/
  utWin : UtWinCapA st OS s
  /-- [J] (record edit #8b-C, item 14) Every device untyped and device frame of `OS` lies in the `2^44` window. -/
  devWin : DevWinCapA st OS s
  /-- [J] (record edit #6) A bound VCPU's TCB names it back (`vcpu.rs`). -/
  vcBack : ∀ v ∈ Z.V, L.mem s v ≠ 0#u64 → L.mem s (core.num.U64.wrapping_add (L.mem s v) 3664#u64) = v
  /-- [J] (record edit #6) A running VCPU's `RUN_CALLER` names its runner back. -/
  runBack : ∀ t ∈ Z.T, L.mem s (runVcpuA t) ≠ 0#u64 →
    L.mem s (core.num.U64.wrapping_add (L.mem s (runVcpuA t)) 24#u64) = t
  /-- (record edit #6) The VCPU state snapshot (`VcpuStateSnapA`). -/
  vcSnap : VcpuStateSnapA Z.V (L.mem s) σ
  /-- [J] (record edit #6, G3) No `OS` slot covers a VCPU word (A64 P1's `VcOK.os`). -/
  vcOS : ∀ b, VcW Z.V b → ¬ InOS OS b
  /-- [J] (record edit #6, item 12) Non-device frame caps name spec data pages (`UserFrSpecA`). -/
  userFr : UserFrSpecA st H OS s σ
  /-- [J] (record edit #6, item 13) A tracked buffer's spec name is its FL4 address's. -/
  bfSpec : ∀ bp ∈ Bf, bp.2 = specPtr bp.1
  /-- [J] (record edit #7) No VCPU is loaded in the spec's `arm_current_vcpu` (FL4 switches VCPU registers lazily). -/
  curVcpuNone : σ.archState.armCurrentVcpu = none
  /-- [J] (record edit #8) The tracked endpoints' queues and notifications' wait queues are priority sorted
  (`IpcSortedA`). -/
  ipcSorted : IpcSortedA (specPtr '' E) (specPtr '' N) σ
  /-- [J] (record edit #8) An SC with replies is active (l4v `active_reply_scs`). -/
  activeReplyScs : ActRepA σ
  /-- [J] (record edit #8) No tracked IPC-buffer word is a reachable VSpace word. -/
  bufVs : ∀ b, BufW Bf b → ¬ VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b
  /-- [J] (record edit #8b-B1, Architect 04:04Z item 5) The concrete domain-schedule words (position, start and the
  two-entry table in the kernel-state block) match the spec's `domainIndex`, `domainStartIndex` and `domainList`:
  `NdOKA` (`P3/ScDomainA`), entries in domain `0`. Kept by every step off the words `DomW` with the spec's schedule
  kept (`NdOKA.keepS`; `QKeepA.dom`); the domain advance of `schedule` (`next_domain`, frame `MFrDA`) re-establishes it.
  (Record edit F1) It also says the kernel-state block's `NUM_NODES` word (offset 0, in `DomW`) is the platform's
  `numNodes`, which the IRQ control decode reads (`NdOKA.nodesGet`; no longer a premise of `IrqPlatA`).
  (Record edit F4) And that the `KERNEL_ROOT` word (offset 48, in `DomW`) is the spec's global user VSpace (`NdOKA.kroot`,
  `JStage3A.kroot`), which `set_kernel_vm_root` installs. -/
  domOK : Sched.NdOKA (st := st) s σ
  /-- [J] (record edit B2, Architect 04:04Z item 6) This core's `IPI_PENDING` pair is empty (`SilentScheduleIpiA`,
  `P3/ScScheduleTimerA`): the one-node invariant (`add_pending` writes only behind a thread of another core). Kept by
  every step off the node words of the scheduler's read set (`SchedSRN.ipiKeepR`) and by every scheduler step
  (`SchedSRN.ipiKeepW`: the narrowed `SKsA` leaves the pair out of `SWrA`). -/
  ipiZero : Sched.SilentScheduleIpiA (st := st) s
  /-- [J] (frth, Architect 21:53Z) Every live non-device frame cap names an `other` object of `Z.th` of its size. -/
  frTh : FrThA st Z.th OS s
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
  /-- [J] (F1–F2, Architect 15:06Z) Scheduler action and current thread (`SActA`). -/
  sact : SActA σ

variable {st} in
/-- **`VfhA` from the entry record** (the P4 bridge): every TCB's fault- and timeout-handler slot is `Null` or a valid
fault-handler endpoint cap. -/
theorem vfh_of_entry {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (E' : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) : VfhA st Z.T s :=
  E'.vfh

/-! ## P1 `S1aPath` bridges to `VsReachA` / `S2ReachA` (Design 1A) -/

private theorem peAF_of_off8A (t o : U64) (ho : o.val < 8192) (h8 : o.val % 8 = 0) :
    ∃ i : U64, i.val = o.val / 8 ∧ peAF t i = core.num.U64.wrapping_add t o := by
  refine ⟨⟨BitVec.ofNat 64 (o.val / 8)⟩, ?_, ?_⟩
  · show (BitVec.ofNat 64 (o.val / 8)).toNat = o.val / 8
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)
  · unfold peAF
    congr 1
    apply UScalar.eq_of_val_eq
    have hv : (⟨BitVec.ofNat 64 (o.val / 8)⟩ : U64).val = o.val / 8 := by
      show (BitVec.ofNat 64 (o.val / 8)).toNat = o.val / 8
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hv]
    omega

variable {st} in
/-- (record edit #8) **`bufVs` across one descriptor write that links a table with no valid descriptor** (a page-table
map's table, a Stage-1 pool assign's root): the written word `x` points only at `r`, `r` is a scheduler page, so
`BufOffA.page` keeps the buffers off it. -/
theorem bufVs_leafA {Z : XSetsA} {OS : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {Pp Tb Tb' : Set U64}
    {Lv Lv' : U64 → Nat} {s s' : S} {x r : U64} (B : BufOffA st Z OS s Bf)
    (h : ∀ b, BufW Bf b → ¬ VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b)
    (ty : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s)
    (ty' : VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tb' Lv' s') (hk : L.ksb s' = L.ksb s)
    (kA : ∀ b, AsW (L.ksb s) b → L.mem s' b = L.mem s b)
    (same : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → b ≠ x → L.mem s' b = L.mem s b)
    (hr : SchedPageA st Z OS s r)
    (x0 : L.mem s' x ≠ 0#u64 → (L.mem s' x &&& 3#u64) = 0#u64 → L.mem s' x = r)
    (x2 : (L.mem s' x &&& 3#u64) = 2#u64 → (L.mem s' x &&& ~~~3#u64) = r)
    (x3 : (L.mem s' x &&& 3#u64) = 3#u64 →
      core.num.U64.wrapping_add (L.mem s' x &&& vspace.ADDR_MASK) layout.PPTR_BASE = r)
    (leaf : ∀ j : U64, j.val < 512 → dBitA (L.mem s' (peAF r j)) 0 = false) :
    ∀ b, BufW Bf b → ¬ VsR (L.ksb s') (utVsPtA st Pp Tb' Lv' s') b := by
  refine bufVs_growA B h hk fun q hq => ?_
  have g := utVsPtA_wrA (N := {r}) (x := x) ty ty' (poolSet_asidA hk kA) same x0 x2 x3 (fun p hp o h1 h8 h3 => by
    rw [Set.mem_singleton_iff] at hp
    subst hp
    obtain ⟨j, hj, e⟩ := peAF_of_off8A p o (by omega) h8
    have b0 : dBitA (L.mem s' (core.num.U64.wrapping_add p o)) 0 = true := by
      have c := congrArg (fun v : U64 => v.bv.getLsbD 0) h3
      simpa [dBitA] using c
    rw [← e, leaf j (by omega)] at b0
    cases b0) hq
  rcases g with g | g
  · exact Or.inl g
  · rw [Set.mem_singleton_iff] at g
    exact Or.inr (g ▸ hr)

/-- P1's `ActiveAsidRoot` implies `VsRelA`'s pure `ActiveAsidRootA`. -/
theorem ActiveAsidRootA.of_p1 {Pp : Set U64} {s : S} {asid raw : U64}
    (h : ActiveAsidRoot st Pp s asid raw) : ActiveAsidRootA (L.mem s) (L.ksb s) Pp asid raw := by
  obtain ⟨hi, o, hhi, ho, h8, ha, pool, hp, htab, hw, hrne⟩ := h
  obtain ⟨hpool, _, _, _, _, _, hpne⟩ := hp
  obtain ⟨lo, hlov, hpe⟩ := peAF_of_off8A pool o (by omega) h8
  have hat : core.num.U64.wrapping_add (L.ksb s) (AtOff hi) = atAF (L.ksb s) hi := by
    unfold AtOff atAF
    have h127 : (hi &&& 127#u64) = hi := UScalar.eq_of_val_eq (by
      rw [and_maskA hi 7 _ rfl]; exact Nat.mod_eq_of_lt (by omega))
    rw [h127]
  rw [hat] at htab
  rw [← hpe] at hw
  exact ⟨hi, lo, hhi, by omega, by omega, pool, hpool, hpne, htab, hw, hrne⟩

private theorem addr_pptr_dTabA (w : U64) :
    core.num.U64.wrapping_add (w &&& vspace.ADDR_MASK) layout.PPTR_BASE = dTabA w := by
  unfold vspace.ADDR_MASK layout.PPTR_BASE dTabA dAddrA; rfl

/-- Bridge from P1's `S1aPath` (`tag = 0` or `tag = 2`) to `VsRelA`'s `VsPathA`. -/
theorem VsPathA.of_s1aPath {Pp Tb X Y T2 : Set U64} {Lv Sh2 : U64 → Nat} {n : U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    {tag asid : U64} {sh va : Nat} {q : U64} (htag : tag = 0#u64 ∨ tag = 2#u64)
    (hp : S1aPath st Pp n s tag asid sh va q) :
    VsPathA Pp Tb Y (L.mem s) (L.ksb s) tag sh q := by
  induction hp with
  | @native asid raw hact hr0 =>
    have hactA := ActiveAsidRootA.of_p1 st hact
    have htag0 : tagA raw = 0 := (tag_iffA raw).1 hr0
    obtain ⟨pool, hpool, hactP, lo, hlo, hw, hrne⟩ := hactA.activePool
    have hk := R.kind pool hpool hactP lo hlo
    rw [hw] at hk
    rcases hk with rfl | ⟨-, htb, -⟩ | ⟨h1, -⟩ | ⟨h2, -⟩
    · exact absurd rfl hrne
    · rw [untagA_of htag0] at htb
      exact .native hactA htag0 htb
    · omega
    · omega
  | @high asid raw hact hr2 _ =>
    have hactA := ActiveAsidRootA.of_p1 st hact
    have htag2 : tagA raw = 2 := by
      unfold tagA; have := congrArg UScalar.val hr2; rw [and3_valA] at this; exact this
    obtain ⟨pool, hpool, hactP, lo, hlo, hw, hrne⟩ := hactA.activePool
    have hk := R.kind pool hpool hactP lo hlo
    rw [hw] at hk
    rcases hk with rfl | ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨-, hy⟩
    · exact absurd rfl hrne
    · omega
    · omega
    · have hun : (raw &&& ~~~3#u64) = untagA raw := rfl
      have h511 : core.num.U64.wrapping_add (untagA raw) 4088#u64 = peAF (untagA raw) 511#u64 := rfl
      rw [hun, h511, addr_pptr_dTabA, (E.wl0 _ hy).2.2]
      exact .high hactA htag2 hy
  | stage2 =>
    rcases htag with h | h <;> cases h
  | @child tag asid t o sh va hpar h12 ho h8 _ h3 ih =>
    have hvp := ih htag
    have htY : t ∈ Tb ∨ ∃ y ∈ Y, t = core.num.U64.wrapping_add y 4096#u64 := by
      rcases (R.path_props hvp).2 with ⟨ht, -⟩ | ⟨-, -, y, hy, -, hq⟩
      · exact Or.inl ht
      · exact Or.inr ⟨y, hy, hq⟩
    have ho4k : o.val < 4096 := by
      rcases htag with rfl | rfl
      · have h01 : (0#u64 : U64) ≠ 1#u64 := by decide
        simp only [s1aTableWidth, h01, ↓reduceIte] at ho
        split_ifs at ho <;> omega
      · have h21 : (2#u64 : U64) ≠ 1#u64 := by decide
        have h20 : (2#u64 : U64) ≠ 0#u64 := by decide
        simp only [s1aTableWidth, h21, h20, ↓reduceIte] at ho
        split_ifs at ho <;> omega
    obtain ⟨i, hiv, hpe⟩ := peAF_of_off8A t o (by omega) h8
    rw [← hpe] at h3
    have hd : core.num.U64.wrapping_add (L.mem s (core.num.U64.wrapping_add t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE =
        dTabA (L.mem s (peAF t i)) := by rw [← hpe]; exact addr_pptr_dTabA _
    rw [hd]
    exact .child hvp htY h12 (by omega) h3

/-- One-line bridge from P1's `S1aPath` (`tag = 0` or `tag = 2`) to `VsReachA`. -/
theorem VsReachA.of_s1aPath {Pp Tb X Y T2 : Set U64} {Lv Sh2 : U64 → Nat} {n : U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    {tag asid : U64} {sh va : Nat} {q : U64} (htag : tag = 0#u64 ∨ tag = 2#u64)
    (hp : S1aPath st Pp n s tag asid sh va q) :
    VsReachA Pp Tb Y (L.mem s) (L.ksb s) q :=
  ⟨tag, sh, htag, VsPathA.of_s1aPath st R E htag hp⟩

/-- Bridge from P1's `S1aPath` (`tag = 1`) to `ExtVsRelA`'s `S2ReachA`. -/
theorem S2ReachA.of_s1aPath {Pp Tb X Y T2 : Set U64} {Lv Sh2 : U64 → Nat} {n : U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hn : n.val = Fl4SpecA64.fl4A64Platform.s2IpaBits)
    (hchild : ∀ asid sh va t, S1aPath st Pp n s 1#u64 asid sh va t → sh < s1aTopShift 1#u64 n →
      t ∈ T2 ∧ sh = Sh2 t)
    {asid : U64} {sh va : Nat} {q : U64}
    (hp : S1aPath st Pp n s 1#u64 asid sh va q) :
    S2ReachA Pp X T2 Sh2 (L.mem s) σ q := by
  suffices H : ∀ tag, tag = 1#u64 → ∀ {asid sh va q}, S1aPath st Pp n s tag asid sh va q →
      (q ∈ X ∧ ActiveS2RootA Pp X σ q ∧ sh = s1aTopShift 1#u64 n) ∨
      (q ∈ T2 ∧ S2ReachA Pp X T2 Sh2 (L.mem s) σ q ∧ sh < s1aTopShift 1#u64 n ∧ sh = Sh2 q) by
    rcases H 1#u64 rfl hp with ⟨-, ha, -⟩ | ⟨-, hr, -⟩
    · exact .root ha
    · exact hr
  intro tag htag asid sh va q hp
  induction hp with
  | native => cases htag
  | high => cases htag
  | @stage2 asid raw hact hr1 =>
    obtain ⟨hi, lo, hhi, hlo, ha, pool, hpool, hpne, htab, hw, hrne⟩ := ActiveAsidRootA.of_p1 st hact
    have hactP : ActivePoolA (L.mem s) (L.ksb s) pool := ⟨hpne, hi, hhi, htab⟩
    have htag1 : tagA raw = 1 := by
      unfold tagA; have := congrArg UScalar.val hr1; rw [and3_valA] at this; exact this
    have hk := R.kind pool hpool hactP lo hlo
    rw [hw] at hk
    have hrX : untagA raw ∈ X := by
      rcases hk with rfl | ⟨h0, -⟩ | ⟨-, hx⟩ | ⟨h2, -⟩
      · exact absurd rfl hrne
      · omega
      · exact hx
      · omega
    have hav : asid.val < 65536 := by omega
    have hpos : (0 : Fl4SpecA64.Asid) < BitVec.ofNat 16 asid.val := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat]
      simp only [Fl4SpecA64.asidRepLen, Fl4SpecA64.asidLen, Nat.reducePow]
      rw [Nat.mod_eq_of_lt hav]
      show 0 < asid.val
      by_cases haz : asid.val = 0
      · have hhi0 : hi = 0#u64 := UScalar.eq_of_val_eq (by change hi.val = 0; omega)
        have hlo0 : lo = 0#u64 := UScalar.eq_of_val_eq (by change lo.val = 0; omega)
        subst hhi0; subst hlo0
        have hz := R.asid0 (by rw [htab]; exact hpne)
        rw [htab, hw] at hz
        exact absurd hz hrne
      · omega
    obtain ⟨f, hkh, hfe⟩ := R.pool pool hpool
    have htabS := R.table hi hhi
    rw [htab, optPtrA_ne hpne] at htabS
    have hhiEq : Fl4SpecA64.asidHighBitsOf (BitVec.ofNat 16 asid.val) = BitVec.ofNat 7 hi.val := by
      rw [asidHi_eqA hav]; congr 1; omega
    have hloEq : Fl4SpecA64.asidLowBitsOf (BitVec.ofNat 16 asid.val) = BitVec.ofNat 9 lo.val := by
      rw [asidLo_eqA hav]; congr 1; omega
    have hfS := hfe hactP lo hlo
    rw [hw, poolEntA_ne hrne] at hfS
    have hun : (raw &&& ~~~3#u64) = untagA raw := rfl
    rw [hun]
    exact Or.inl ⟨hrX, ⟨hrX, BitVec.ofNat 16 asid.val, pool, f, hpos, hpool,
      by rw [hhiEq]; exact htabS, hkh, by rw [hloEq]; exact hfS⟩, rfl⟩
  | @child tag asid t o sh va hpar h12 ho h8 husr h3 ih =>
    subst htag
    have ih' := ih rfl
    have hltTop : sh - 9 < s1aTopShift 1#u64 n := by
      rcases ih' with ⟨-, -, hsh⟩ | ⟨-, -, hsh, -⟩ <;> omega
    obtain ⟨hdT2, hdSh⟩ := hchild asid (sh - 9) _ _ (.child hpar h12 ho h8 husr h3) hltTop
    have h10 : (1#u64 : U64) ≠ 0#u64 := by decide
    have h12' : (1#u64 : U64) ≠ 2#u64 := by decide
    have ho8k : o.val < 8192 := by
      by_cases htop : sh = s1aTopShift 1#u64 n
      · rw [htop] at ho
        simp only [s1aTableWidth, ↓reduceIte, s1aTopShift, s1aIpaWidth, h10, h12'] at ho
        split_ifs at ho <;> (try simp only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at ho) <;> omega
      · simp only [s1aTableWidth, htop, ↓reduceIte] at ho; omega
    obtain ⟨i, hiv, hpe⟩ := peAF_of_off8A t o ho8k h8
    have hd : core.num.U64.wrapping_add (L.mem s (core.num.U64.wrapping_add t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE =
        dTabA (L.mem s (peAF t i)) := by rw [← hpe]; exact addr_pptr_dTabA _
    rw [hd] at hdT2 hdSh ⊢
    rw [← hpe] at h3
    rcases ih' with ⟨_, ha, hsh⟩ | ⟨ht, hreach, hsh, hshT⟩
    · have hitop : i.val < Fl4SpecA64.s2Geom.topMask + 1 := by
        rw [hsh] at ho
        simp only [s1aTableWidth, ↓reduceIte, s1aTopShift, s1aIpaWidth, h10, h12'] at ho
        unfold Fl4SpecA64.s2Geom
        rw [← hn]
        unfold Fl4SpecA64.s2GeomOf
        split_ifs at ho ⊢ <;> dsimp only at ho ⊢ <;>
          (try simp only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at ho ⊢) <;> omega
      exact Or.inr ⟨hdT2, .stepRoot ha hitop h3 hdT2, hltTop, hdSh⟩
    · have hneTop : sh ≠ s1aTopShift 1#u64 n := by omega
      have ho4k : o.val < 4096 := by
        simp only [s1aTableWidth, hneTop, ↓reduceIte] at ho
        exact ho
      exact Or.inr ⟨hdT2, .stepPt hreach ht (by omega) (by omega) h3 hdT2, hltTop, hdSh⟩

end

/-! ## Record edit #6: keeping the new fields -/

section rec6
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem UtWinCapA.keepA {OS : Set U64} {s s' : S} (capE : ∀ u ∈ OS, capA st s' u = capA st s u)
    (h : UtWinCapA st OS s) : UtWinCapA st OS s' :=
  fun u hu p sb fi e => h u hu p sb fi ((capE u hu).symm.trans e)

theorem DevWinCapA.keepA {OS : Set U64} {s s' : S} (capE : ∀ u ∈ OS, capA st s' u = capA st s u)
    (h : DevWinCapA st OS s) : DevWinCapA st OS s' := fun u hu =>
  ⟨fun p sb fi e => (h u hu).1 p sb fi ((capE u hu).symm.trans e),
    fun p sz r m e a v c => (h u hu).2 p sz r m e a v ((capE u hu).symm.trans c)⟩

/-- `vcBack` across a step keeping the VCPUs' `TCB` words and the TCBs' VCPU words. -/
theorem vcBack_keepA {V T : Set U64} {s s' : S}
    (hR : ∀ v ∈ V, L.mem s v = 0#u64 ∨ L.mem s v ∈ T) (hv : ∀ v ∈ V, L.mem s' v = L.mem s v)
    (ht : ∀ t ∈ T, L.mem s' (core.num.U64.wrapping_add t 3664#u64) = L.mem s (core.num.U64.wrapping_add t 3664#u64))
    (h : ∀ v ∈ V, L.mem s v ≠ 0#u64 → L.mem s (core.num.U64.wrapping_add (L.mem s v) 3664#u64) = v) :
    ∀ v ∈ V, L.mem s' v ≠ 0#u64 → L.mem s' (core.num.U64.wrapping_add (L.mem s' v) 3664#u64) = v := by
  intro v hv0 hne
  rw [hv v hv0] at hne ⊢
  rcases hR v hv0 with e | e
  · exact absurd e hne
  · rw [ht _ e]; exact h v hv0 hne

/-- `runBack` across a step keeping the TCBs' `RUN_VCPU` words and the VCPUs' `RUN_CALLER` words. -/
theorem runBack_keepA {V T : Set U64} {s s' : S}
    (hR : ∀ t ∈ T, L.mem s (runVcpuA t) = 0#u64 ∨ L.mem s (runVcpuA t) ∈ V)
    (ht : ∀ t ∈ T, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t))
    (hv : ∀ v ∈ V, L.mem s' (core.num.U64.wrapping_add v 24#u64) = L.mem s (core.num.U64.wrapping_add v 24#u64))
    (h : ∀ t ∈ T, L.mem s (runVcpuA t) ≠ 0#u64 →
      L.mem s (core.num.U64.wrapping_add (L.mem s (runVcpuA t)) 24#u64) = t) :
    ∀ t ∈ T, L.mem s' (runVcpuA t) ≠ 0#u64 →
      L.mem s' (core.num.U64.wrapping_add (L.mem s' (runVcpuA t)) 24#u64) = t := by
  intro t ht0 hne
  rw [ht t ht0] at hne ⊢
  rcases hR t ht0 with e | e
  · exact absurd e hne
  · rw [hv _ e]; exact h t ht0 hne

/-- The snapshot's word offsets are aligned VCPU-object offsets. -/
theorem snapOffA (i : Nat) (hi : i < 64) :
    (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64).val < 4096 ∧ (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64).val % 8 = 0 := by
  have e : (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64).val = 64 + 8 * i := by
    show (BitVec.ofNat 64 (64 + 8 * i)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [e]; omega

/-- **`VcpuStateSnapA` across a step keeping every VCPU word and every spec VCPU object.** -/
theorem VcpuStateSnapA.keepA {V : Set U64} {m m' : U64 → U64} {σ σ' : Fl4SpecA64.State Unit}
    (hw : ∀ v ∈ V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      m' (core.num.U64.wrapping_add v o) = m (core.num.U64.wrapping_add v o))
    (hk : ∀ v ∈ V, ∀ x, σ'.kheap (specPtr v) = some (.archObj (.vcpu x)) →
      σ.kheap (specPtr v) = some (.archObj (.vcpu x)))
    (h : VcpuStateSnapA V m σ) : VcpuStateSnapA V m' σ' := by
  refine ⟨fun v hv x hx => ?_, fun v hv x hx => h.mask v hv x (hk v hv x hx)⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.snap v hv x (hk v hv x hx)
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨o1, o2⟩ := snapOffA i hi
    rw [hw v hv _ o1 o2]; exact h1 i hi
  · rw [hw v hv 16#u64 (by simp) (by simp)]; exact h2
  · rw [hw v hv 32#u64 (by simp) (by simp)]; exact h3
  · rw [hw v hv 40#u64 (by simp) (by simp)]; exact h4
  · rw [hw v hv 8#u64 (by simp) (by simp)]; exact h5

/-- **A VCPU word is no slot-write word**: aligned, in no `OS` slot (`vcOS`) and no TCB's low words (the VCPU is
an `other 12` heap object, apart from every TCB). -/
theorem vcw_notCapWA {H : Heap} (hH : HeapOK H) {V OS : Set U64} (vh : VcH H V)
    (vos : ∀ b, VcW V b → ¬ InOS OS b) {v o : U64} (hv : v ∈ V) (ho : o.val < 4096) (h8 : o.val % 8 = 0) :
    Aligned (core.num.U64.wrapping_add v o) ∧
      ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ (core.num.U64.wrapping_add v o) := by
  have hH12 := vh v hv
  have hf := hH.fits v _ hH12
  have hal := hH.align v _ hH12
  simp only [show (HKind.other 12).bits = 12 from rfl, Nat.reducePow] at hf hal
  have ev : (core.num.U64.wrapping_add v o).val = v.val + o.val := by
    rw [wa_val]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by unfold Aligned; rw [ev]; omega, ?_⟩
  rintro (⟨t, ht, K, hK, e⟩ | ⟨hin, -⟩)
  · have ht' : H t = some .tcb := ht
    have hft := hH.fits t _ ht'
    simp only [show HKind.tcb.bits = 12 from rfl, Nat.reducePow] at hft
    have et : (core.num.U64.wrapping_add t K).val = t.val + K.val := by
      rw [wa_val]; exact Nat.mod_eq_of_lt (by omega)
    have hne : t ≠ v := fun h => by rw [h, hH12] at ht'; cases ht'
    have hd := hH.disj t _ v _ ht' hH12 hne
    simp only [show HKind.tcb.bits = 12 from rfl, show (HKind.other 12).bits = 12 from rfl, Nat.reducePow] at hd
    have := congrArg UScalar.val e
    rw [ev, et] at this
    omega
  · exact vos _ ⟨v, hv, o, ho, h8, rfl⟩ hin

/-- `VcpuStateSnapA` with no VCPU. -/
theorem VcpuStateSnapA.empty (m : U64 → U64) (σ : Fl4SpecA64.State Unit) : VcpuStateSnapA ∅ m σ :=
  ⟨fun _ h => h.elim, fun _ h => h.elim⟩

end rec6

/-- (record edit #8b) The current idle thread has the null cap in slot 1. -/
theorem JStage3A.idleSlot_curA {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) (hc : m.curCore < n) :
    vtCapA σ σ.idleThread = some .nullCap := by
  rw [show σ.idleThread = m.idleThreadOf m.curCore from J.sinv.view]
  exact J.sidle.idleSlot _ hc

/-- (record edit #8b) The current idle thread has no VCPU. -/
theorem JStage3A.idleBound_curA {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) (hc : m.curCore < n) :
    vcpuOfA σ σ.idleThread = none := by
  rw [show σ.idleThread = m.idleThreadOf m.curCore from J.sinv.view]
  exact J.sidle.idleBound _ hc

end

end Fl4ProofsA64.P3
