/-
P1 (aarch64, gen 72): **the syscall-level bundle `SysZ`; the shared-frame retype by an AArch64 platform fact;
`UtDecP` from the decode's entry invariant and the bundle** (Architect ruling of 2026-11-28 12:27Z, items 1 and 2).

* **`SysZ st H Cs OS s`** (structure): `StZ ∧ FrameOK ∧ CoverZ ∧ UtRV` — MdbZK's state bundle (`StA`, `ZombiesFinal`,
  `KsOffA`), MdbNHO's frame-cap objects, MdbCovZ's coverage and MdbUtV's untyped-cap validity — carried over the same
  sets `H` / `OS` by every syscall-level top below. `SysZ.toDel` / `SysZ.ofDel`: the deletion tops' `DelZF` (with
  `ZombiesFinal`, `CoverZ`, `UtRV` beside it) and back (`CoverZ.toA`).
* **[P] `A64FrameMasks st s`**: the store's `frame_masks` are `(0, 0)` (named premise, AArch64 platform fact). With it
  `machine::sharing_enabled` is `false` (`A64FrameMasks.sharing`), so the shared-frame path of `untyped::decode`
  (`untyped.retype_shared`, the former hypothesis `hsh`) is dead (`A64FrameMasks.noShare`).
* **`untyped.decode.sysZ`**: `untyped::decode` keeps `∃ H' OS', SysZ` from MdbUtR's record `UtDecP` and
  `A64FrameMasks` (MdbUtR's `untyped.decode.stZFCRU` with `hsh` discharged). **`UtDecP.of_bundle`**: the record from
  QueueInvAll's `DecPre` (`bxi`, the debug lists by `XInv.dbg`, `run`), the bundle and the placement / lookup facts
  of the invoked slot, so the only reset-specific case fact left is `drop` (QueueHeapDrop's `DropOK`).
* **`cnode.decode.cnode_sysZ`** / **`syscall.decode_invocation.cnode_sysZ`**: CNode Copy / Mint / Move / Mutate /
  Rotate keep `SysZ` (MdbFrC's `cnode_stZF`, MdbCovZ's `cnode_covZ`, MdbUtVD's `cnode_ur`).
* **`LoopMZ.frS2ZCF`**: MdbUtVD's loop field `frS2ZC` at `UtCP H` with MdbZF's `ZombiesFinal` (`LoopMZ.zfM`) added
  below `CoverZ`; `SysZ.start` / `SysZ.fin` (MdbFrK's `DelZF.start` / `DelZF.fin`). The six deletion tops over the
  bundle: **`cdt.delete.zqIGTsysZ`**, **`cdt.delete_deferred.zqGsysZ`**, **`cdt.delete.zqETMsysZ`**,
  **`threadQETMsysZ`**, **`zqETRMsysZ`**, **`threadQETRMsysZ`** (hypotheses those of MdbUtVD's `…VFZC` tops, with
  `B : SysZ` for `DelZF ∧ CoverZ ∧ CapInv P`).

Named premises: **[P] `A64FrameMasks`** (defined here). Case facts: `UtDecP.of_bundle`'s placement / lookup facts of
the invoked slot and `drop`.
-/
import Fl4ProofsA64.P1.MdbUtR
import Fl4ProofsA64.P1.MdbUtVD
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64}

/-! ## The bundle -/

/-- **The syscall-level bundle** (module docstring): `StZ ∧ FrameOK ∧ CoverZ ∧ UtRV` over the heap `H` and the slot
set `OS`. -/
structure SysZ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (s : S) : Prop where
  stz : StZ st H Cs OS s
  fr : FrameOK st H OS s
  cz : CoverZ st OS s
  ur : UtRV st H OS s

/-- The deletion tops' bundle `DelZF` from `SysZ`. -/
theorem SysZ.toDel {s : S} (B : SysZ st H Cs OS s) : DelZF st H Cs OS s :=
  ⟨⟨B.stz.1.1, B.stz.1.2.1⟩, B.stz.1.2.2.1, B.stz.1.2.2.2.1, B.stz.2.2, B.fr⟩

/-- `SysZ` from `DelZF` with `ZombiesFinal`, `CoverZ` (hence `CoverA`) and `UtRV`. -/
theorem SysZ.ofDel {s : S} (hd : DelZF st H Cs OS s) (hz : ZombiesFinal st OS s) (hc : CoverZ st OS s)
    (hu : UtRV st H OS s) : SysZ st H Cs OS s :=
  ⟨⟨⟨hd.1.1, hd.1.2, hd.2.1, hd.2.2.1, hc.toA⟩, hz, hd.2.2.2.1⟩, hd.2.2.2.2, hc, hu⟩

/-! ## [P] The AArch64 store has no frame sharing -/

/-- **[P] (AArch64 platform) The store's frame masks are `(0, 0)`.** `crates/fl4-kernel-aarch64/src/entry.rs:43` and
`:113` build every AArch64 store as `PhysStore { frame_masks: (0, 0), … }`, so `machine::sharing_enabled`
(`crates/fl4-core/src/machine.rs:41`) is always `false` on AArch64 and `UntypedRetypeShared` (`untyped.rs:27`) is
never taken. Asked only at the state where `untyped::decode` reads it. If AArch64 ever enables frame sharing this
premise becomes false and `untyped.decode.sysZ` must take the shared-frame retype instead. (The `PlainStore` class
of P1's `Store` gives it at every state, `A64FrameMasks.of_plain`.) -/
def A64FrameMasks (st : machine.Store S) (s : S) : Prop := st.frame_masks s = ok (0#u64, 0#u64)

theorem A64FrameMasks.of_plain [PlainStore st] (s : S) : A64FrameMasks st s := PlainStore.frame_masks_eq s

theorem A64FrameMasks.sharing {s : S} (h : A64FrameMasks st s) : machine.sharing_enabled st s = ok false := by
  unfold A64FrameMasks at h
  simp [machine.sharing_enabled, h, lift]

/-- The shared-frame branch is unreachable under `A64FrameMasks`. -/
theorem A64FrameMasks.noShare {s : S} (h : A64FrameMasks st s) (hs : machine.sharing_enabled st s = ok true) :
    False :=
  absurd (okinj (hs.symm.trans h.sharing)) (by decide)

/-! ## The untyped decode -/

section ut
variable {A : Type _} {ar : machine.Arch A}

/-- **`untyped::decode` keeps `∃ H' OS', SysZ`** (module docstring): MdbUtR's `untyped.decode.stZFCRU` with the
shared-frame hypothesis `hsh` discharged by **[P] `A64FrameMasks`**. -/
theorem untyped.decode.sysZ (hA : P0.ArchTotal ar) {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev)
    (hfm : A64FrameMasks st s0) (a : A) (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysZ st H' Cs OS' s' ⦄ :=
  WP.spec_mono (untyped.decode.stZFCRU hA R a lbl len buf fun h => (hfm.noShare h).elim)
    fun _ ⟨H', OS', h1, h2, h3, h4⟩ => ⟨H', OS', h1, h2, h3, h4⟩

/-- **`UtDecP` from the decode's entry invariant and the bundle** (ruling item 2): `bxi` and `run` are
QueueInvAll's `DecPre` (over the heap's sets), the debug lists `XInv.dbg` of its `BXI`, `stz` / `fr` / `cz` / `ur`
the bundle `SysZ`; the cap from the decode gap's slot read. Left as hypotheses: the placement of the heap and the
slots (`HeapOK`, `OSOK`, `WinOK`, `SlotTy`, `WuApart`, the slot a cap slot), core 0, the invoked and the extra slots
in `OS`, and `drop` (`DropOK` of a childless RAM untyped's region). -/
theorem UtDecP.of_bundle {U Ac : Set U64} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64}
    {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (B : SysZ st H Cs OS s0) (heap : HeapOK H) (os : OSOK H.tcbs H.omega Sg OS) (win : WinOK H.tcbs H.omega)
    (ty : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s0) (core0 : 0#u64 ∈ Cs) (ext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (src : slot ∈ OS) (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (slotw : CapSlotW H.tcbs H.omega H.frame slot) (wu : WuApart OS (L.ksb s0))
    (drop : dev = false → (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) →
      DropOK st H (RegionD H p.val (p.val + 2 ^ sb.val)) Cs s0) :
    UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev :=
  { heap, os, win, ty, stz := B.stz, fr := B.fr, cz := B.cz, bxi := ⟨Ac, D.bxi⟩, dbg := XInv.dbg D.bxi.2.2.1,
    run := D.run, core0, ext, src, cap := okinj ((capA_eq s0 slot).symm.trans hcap), slotw, wu, drop, ur := B.ur }

end ut

/-! ## The CNode decode -/

section cn
variable {A : Type _} {ar : machine.Arch A}

/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `SysZ`** (module docstring). -/
theorem cnode.decode.cnode_sysZ (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s)
    (B : SysZ st H Cs OS s) {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hh : Held st OS s c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => SysZ st H Cs OS s' ⦄ :=
  WP.spec_mono (WP.spec_and (cnode.decode.cnode_stZF hH hO hW q hT B.stz B.fr a hl c hc hh hx)
    (WP.spec_and (cnode.decode.cnode_covZ hO hW q hT B.stz.1.1 B.cz a hl c hc hh hx)
      (cnode.decode.cnode_ur hO hW q hT B.stz.1.1 B.ur a hl c hc hx)))
    fun ⟨_, _, _⟩ ⟨⟨h1, h2⟩, ⟨_, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩

/-- **CNode Copy / Mint / Move / Mutate / Rotate at `decode_invocation`** of a CNode cap read from an `OS` slot keep
`SysZ`. -/
theorem syscall.decode_invocation.cnode_sysZ (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS)
    (hW : WinOK H.tcbs H.omega) {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s)
    (B : SysZ st H Cs OS s)
    (a : A) {lbl : U64} (len : U64) (slot : obj.Slot) (cap : capability.Cap) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hslot : slot ∈ OS) (hcap : obj.Slot.cap st slot s = ok cap)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      SysZ st H Cs OS s' ⦄ :=
  syscall.decode_invocation.cnodeG B a len slot cap blk call don fp buf extra hf
    (cnode.decode.cnode_sysZ hH hO hW q hT B a hl cap (RootOK.of_slot hT hslot hcap)
      ⟨slot, hslot, okinj ((capA_eq s slot).symm.trans hcap)⟩ hx)

end cn

/-! ## The deletion tops -/

section fld
variable {D Fp : Set U64} {Pt : Set U64}
variable {A : Type _} {ar : machine.Arch A}

/-- **The deletion loops' field for the bundle**: MdbUtVD's `frS2ZC` at `UtCP H` (`UtRV`) with `ZombiesFinal`
(MdbZF's `LoopMZ.zfM`) below `CoverZ`. -/
theorem LoopMZ.frS2ZCF {Ty : S → Prop} {K : capability.Cap → Prop} (hP : P0.ArchTotal ar)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0)) (s : S) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs Fp Ty (L.ksb s0))
      (fun s x p t n => (ZrA st OS s x p t ∧ ZrT st s x p t) ∧ ZrC st OS s x p t n) (EmC st OS)
      (fun s' => ((((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
        NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') ∧ UtRV st H OS s') ∧
        ZombiesFinal st OS s') ∧ CoverZ st OS s') :=
  LoopMZ.covZ hP hO hA hV hDO hDC hR hK hTy hW hIO hap
    (LoopMZ.zfM hP hO hA hV hDO hDC hR hK hTy hW hIO hap
      (LoopMZ.ciM (UtCP.null H) (UtCP.zombie H) hP hO hA hV hDO hDC hR hK hTy hW hIO hap
        (LoopMZ.frS2 hP hO hA hV hDO hDC hR hK hTy hW hIO hap s) fun _ m => m.1.1.1.1.mdbS)
      fun _ m => m.1.1.1.1.1.mdbS)
    fun _ m => m.1.1.1.1.1.1

/-- The loop field's invariant at the deletion's start, from the bundle. -/
theorem SysZ.start {s : S} (B : SysZ st H Cs OS s) :
    ((((((MdbST st OS s ∧ UtRev st OS s) ∧ UBm st OS s s) ∧
      NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s) ∧ FrameOK st H OS s) ∧ UtRV st H OS s) ∧
      ZombiesFinal st OS s) ∧ CoverZ st OS s :=
  ⟨⟨⟨B.toDel.start, B.ur⟩, B.stz.2.1⟩, B.cz⟩

/-- **The bundle at the loop's end** (MdbFrK's `DelZF.fin`; `ZombiesFinal`, `UtRV`, `CoverZ` from the field). -/
theorem SysZ.fin (hH : HeapOK H) {s0 s s' : S}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s)
    (h' : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s')
    (hUb : ∀ b ∈ Ub, b ∈ H.omega) (B : SysZ st H Cs OS s)
    (m : ((((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
      NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') ∧ UtRV st H OS s') ∧
      ZombiesFinal st OS s') ∧ CoverZ st OS s') : SysZ st H Cs OS s' :=
  SysZ.ofDel (DelZF.fin hH h h' hUb B.toDel m.1.1.1) m.1.2 m.2 m.1.1.2

end fld

section zq
variable {D Fp : Set U64} {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **gen 41's exposed deletion (`cdt.delete.zqIGTME`) keeps the syscall bundle `SysZ`** (field `LoopMZ.frS2ZCF`, `SysZ.start` / `SysZ.fin`). -/
theorem cdt.delete.zqIGTsysZ
    (hP : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    {s0 s : S} (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs Fp I Is s) (hX : XQ st K Vc D H.scs Fp I Is x s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (B : SysZ st H Cs OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧
        SysZ st H Cs OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTME (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY
    (LoopMZ.frS2ZCF hP hO hA hV hDO hDC hR hK hTy hW hIO hap s) B.start)
    fun _ ⟨j, y, m⟩ => ⟨j, y, B.fin hH h j hUb m⟩

set_option maxHeartbeats 1000000 in
/-- **gen 39's deferred deletion (`cdt.delete_deferred.zqGME`) keeps the syscall bundle `SysZ`** (field `LoopMZ.frS2ZCF`, `SysZ.start` / `SysZ.fin`). -/
theorem cdt.delete_deferred.zqGsysZ
    (hP : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    {s0 s : S} (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {y I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hy : y ∈ D)
    (hD : DomQ st K Vc D H.scs Fp I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (B : SysZ st H Cs OS s) :
    cdt.delete_deferred st ar s a y ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        DomQ st K Vc D H.scs Fp I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
        L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ SysZ st H Cs OS r.2.1 ∧
        (r.1 = .Ok () → EndE st y r.2.1) ⦄ :=
  WP.spec_mono (cdt.delete_deferred.zqGME (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hy hD hI hIs hN hY
    (LoopMZ.frS2ZCF hP hO hA hV hDO hDC hR hK hTy hW hIO hap s) B.start)
    fun _ ⟨j, d, o, i, is, y, m, e⟩ => ⟨j, d, o, i, is, y, B.fin hH h j hUb m, e⟩

end zq

section del
variable {D Fp : Set U64} {Pp Tb Pt Hr Te : Set U64} {Lv Re bits : U64 → Nat}
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `zqETM` (`cdt.delete.zqETGE`) keeps the syscall bundle `SysZ`** (field `LoopMZ.frS2ZCF`, `SysZ.start` / `SysZ.fin`). -/
theorem cdt.delete.zqETMsysZ
    (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) {s0 s : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hX : XQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) x s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTy st (L.ksb s0) Pp Tb Lv s) (h2 : S2Ty st hPl.ipa Pp Hr Te Re bits s) (B : SysZ st H Cs OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTy st (L.ksb s0) Pp Tb Lv r.2.1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits r.2.1 ∧ SysZ st H Cs OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqETGE hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hX hN hY h2
    (LoopMZ.frS2ZCF hP hO hA hV hDO hDC hR (finKT_s2 hP hPl hR hPp hTb hTe hHr hS) (tyk_s2 hPp hTb hTe hHr hS)
      hW hIO hap s) B.start)
    fun _ ⟨j, y, z, m⟩ => ⟨j, y, z, B.fin hH h j hUb m⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `threadQETM` (`cdt.delete.threadQETGE`) keeps the syscall bundle `SysZ`** (field `LoopMZ.frS2ZCF`, `SysZ.start` / `SysZ.fin`). -/
theorem cdt.delete.threadQETMsysZ
    (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) {s0 s : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x p : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTy st (L.ksb s0) Pp Tb Lv s) (h2 : S2Ty st hPl.ipa Pp Hr Te Re bits s)
    (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ L.idleW s) (hpF : p ∉ Fp)
    (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) (B : SysZ st H Cs OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTy st (L.ksb s0) Pp Tb Lv r.2.1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits r.2.1 ∧ SysZ st H Cs OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.threadQETGE hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hN hY h2
    hc hid hpF hcov
    (LoopMZ.frS2ZCF hP hO hA hV hDO hDC hR (finKT_s2 hP hPl hR hPp hTb hTe hHr hS) (tyk_s2 hPp hTb hTe hHr hS)
      hW hIO hap s) B.start)
    fun _ ⟨j, y, z, m⟩ => ⟨j, y, z, B.fin hH h j hUb m⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `zqETRM` (`cdt.delete.zqETRGE`) keeps the syscall bundle `SysZ`** (field `LoopMZ.frS2ZCF`, `SysZ.start` / `SysZ.fin`). -/
theorem cdt.delete.zqETRMsysZ
    (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) {s0 s : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hX : XQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) x s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTyR st (L.ksb s0) Pp Hr Tb Lv s) (h2 : S2TyR st hPl.ipa Pp Hr Te Re bits s)
    (B : SysZ st H Cs OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTyR st (L.ksb s0) Pp Hr Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        SysZ st H Cs OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqETRGE hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hX hN hY h2
    (LoopMZ.frS2ZCF hP hO hA hV hDO hDC hR
      (finKT_s2 hP hPl hR hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe)
        (hHr.mono VsRt_sub (hr_rt hHr.sub)) (S2OK.sub hS S2Rt_sub))
      (tyk_s2 hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe) (hHr.mono VsRt_sub (hr_rt hHr.sub))
        (S2OK.sub hS S2Rt_sub)) hW hIO hap s) B.start)
    fun _ ⟨j, y, z, m⟩ => ⟨j, y, z, B.fin hH h j hUb m⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `threadQETRM` (`cdt.delete.threadQETRGE`) keeps the syscall bundle `SysZ`** (field `LoopMZ.frS2ZCF`, `SysZ.start` / `SysZ.fin`). -/
theorem cdt.delete.threadQETRMsysZ
    (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) (hUb : ∀ b ∈ Ub, b ∈ H.omega)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) {s0 s : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x p : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTyR st (L.ksb s0) Pp Hr Tb Lv s) (h2 : S2TyR st hPl.ipa Pp Hr Te Re bits s)
    (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ L.idleW s) (hpF : p ∉ Fp)
    (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) (B : SysZ st H Cs OS s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTyR st (L.ksb s0) Pp Hr Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        SysZ st H Cs OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.threadQETRGE hP hPl hO hA hV hDO hDC hPp hTb hTe hR hHr hS hW hIO hap h hx hxI hD hN hY h2
    hc hid hpF hcov
    (LoopMZ.frS2ZCF hP hO hA hV hDO hDC hR
      (finKT_s2 hP hPl hR hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe)
        (hHr.mono VsRt_sub (hr_rt hHr.sub)) (S2OK.sub hS S2Rt_sub))
      (tyk_s2 hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe) (hHr.mono VsRt_sub (hr_rt hHr.sub))
        (S2OK.sub hS S2Rt_sub)) hW hIO hap s) B.start)
    fun _ ⟨j, y, z, m⟩ => ⟨j, y, z, B.fin hH h j hUb m⟩

end del

end ST
end R
end W7

end

end Fl4ProofsA64.P1
