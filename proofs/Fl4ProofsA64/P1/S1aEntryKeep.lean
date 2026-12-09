/-
P1 (aarch64, A64-P1 entry composition, E1): **the entry facts from the chain, and the chain at the boot witness `w1`**.

* **`S1aStepEnt.ofChain`**: a chain state, with the entry's user words `U` and the unchanged `ksb`, carries `S1aStepEnt` (`UserOK` by
  `UserOK.ksb`, `VsTy` by `S1aStepR2K.vsTy` of `S1aChain.toR2K`, `ksw` by `SysL.ly`).
* **`w1_s1aChain`** (witness-first): `S1aChain` holds at `BootW1`'s `w1` (the post-`create_root_task` state, `Vc = ∅`, the deletion frame set and the
  column set `w1Ub`, `Pt = w1Pt`, `Kt = ∅`), from the existing boot facts: `DelS` (`w1_delS`), `FrUb`, `VcCap`, `SysL`, `SymL`, the boot
  `BXI`, S1A's column (`w1_column`), `UbFr`/`UserOffFr`/`FrameOK`, `DevFrAl`, R2 and the separation (`w1_s1aR2Plain`), `S1aHiK` (no
  HighVSpace cap, `Kt = ∅`). Every field is a statement about the concrete `w1S`.
Named premises: [P] `P0.ArchTotal`, `BootLay1`, `BootCanon` (as `w1_delS`). No [J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryChain
import Fl4ProofsA64.P1.S1aCEnt
import Fl4ProofsA64.P1.S1aBootDel1

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A}

/-- **The entry facts after a chain step** (module docstring). -/
theorem S1aStepEnt.ofChain {U : Set U64} {s0 s : S}
    (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s)
    (hU : UserOK st H.tcbs Cs H.omega H U s0) (hk : L.ksb s = L.ksb s0) : S1aStepEnt st H Cs OS U ia ie s :=
  ⟨C.sys, C.del.heap, ⟨Ac, C.blk.bxi⟩, C.del.os, hU.ksb hk, C.toR2K.vsTy, C.sys.ly.ksw⟩

namespace BootWit

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option maxHeartbeats 4000000 in
/-- **The chain at `w1`** (module docstring). -/
theorem w1_s1aChain {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (Q : BootCanon kb ib nc) (Re bits KLv : U64 → Nat)
    (n : U64) :
    S1aChain bst ar (w1H kb ib nc) (bootCs nc) (w1OS kb ib nc) ∅ w1Ub w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv Re bits KLv n
      ib.val (ib.val + nc * 8192) (w1H kb ib nc).scs (w1S kb ib nc r now mt sl uw) :=
  have col := w1_column P Set.univ (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  have R2 := w1_s1aR2Plain P Re bits n (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  { del := w1_delS P hA Q
    fu := w1_frUb P
    vcc := VcCap.bootG (w1_caps P)
    sys := w1_sysL P
    sym := w1_symL P
    blk := (w1_bxi P).blk
    hc0 := P.w0.nc0
    ts := w1_tcbSlots P
    hks := w1H_ksOff P
    col := ⟨col.1.1, col.2.1, col.2.2.2.2, col.2.2.1, fun _ h => h.elim⟩
    kc := ⟨w1_ubFr P, w1_userOffFr P, w1_frameOK P⟩
    df := w1_devFrAl P
    r2 := R2.1
    sep := R2.2
    hik := ⟨fun t ht => absurd ht (Set.notMem_empty t), fun y hy R m a e => absurd e ((w1_ptCapK P hy).2 R m a)⟩ }

end

end BootWit

end Fl4ProofsA64.P1.W7.R.ST
