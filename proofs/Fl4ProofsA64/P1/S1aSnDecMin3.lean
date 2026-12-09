/-
P1 (aarch64, A64-P1 Wave-24 slot 5, part 1): **the minimal decode premise for the endpoint / thread send-class and call-class families**.

`SnDec` (notification caps, `SnArm`), `SnDecE` (`SnArmE`) and `SnDecT` (`SnArmT`) are each `gate ∧ DecPre ∧ SysPlace` over the same lookups as the W23 families, so they are
`SnDecFull G XnoneG` (`S1aSnDecMin2`) for their gate:
* **`SnDecFull.toSn` / `.toE` / `.toT`**, **`SnDec.toMinX` / `SnDecE.toMinX` / `SnDecT.toMinX`** (the premises are stronger).
* **`syscall.syscall.{send,sendE,sendT}.entN`** (the weakest: over `SnDecMinX'`, via `S1aDecRestX`'s `SnPreG.ofMin'`) over **`….entM`** and **`{call,callE,callT}.entM`**: the `.entK` (`send` / `sendE` / `call` / `callE`, `callT`) resp. `.entX` (`sendT`, `callT`) entries over
  `SnDecMinX … XnoneG`, by `syscall.prefix.addPlace` and `SnDecMinX.toFull` (as `sendG2.entM`). No `SysPlace` / `DecPre.cap` / `bxi` / `user` conjunct remains in the premise.
Named premises: [P] `P0.ArchTotal` only. No new premise. New file only.
-/
import Fl4ProofsA64.P1.S1aSnDecMin2
import Fl4ProofsA64.P1.S1aDecRestX
import Fl4ProofsA64.P1.S1aKsbGen
import Fl4ProofsA64.P1.S1aKXTop

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

theorem SnDecFull.toSn {s : S} {cptr : U64} (h : SnDecFull st SnArm XnoneG H Cs OS U Ac s cptr) :
    SnDec st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => (h r1 cap buf info e a b c d f).imp id fun h => ⟨h.1, h.2.1⟩

theorem SnDec.toMinX {s : S} {cptr : U64} (h : SnDec st H Cs OS U Ac s cptr) :
    SnDecMinX st SnArm XnoneG H Ac s cptr :=
  SnDecFull.toMinX (fun r1 cap buf info e a b c d f => let ⟨x, y, z⟩ := h r1 cap buf info e a b c d f; ⟨x, y, z, trivial⟩)

theorem SnDecFull.toE {s : S} {cptr : U64} (h : SnDecFull st SnArmE XnoneG H Cs OS U Ac s cptr) :
    SnDecE st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => (h r1 cap buf info e a b c d f).imp id fun h => ⟨h.1, h.2.1⟩

theorem SnDecE.toMinX {s : S} {cptr : U64} (h : SnDecE st H Cs OS U Ac s cptr) :
    SnDecMinX st SnArmE XnoneG H Ac s cptr :=
  SnDecFull.toMinX (fun r1 cap buf info e a b c d f => let ⟨x, y, z⟩ := h r1 cap buf info e a b c d f; ⟨x, y, z, trivial⟩)

theorem SnDecFull.toT {s : S} {cptr : U64} (h : SnDecFull st SnArmT XnoneG H Cs OS U Ac s cptr) :
    SnDecT st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => (h r1 cap buf info e a b c d f).imp id fun h => ⟨h.1, h.2.1⟩

theorem SnDecT.toMinX {s : S} {cptr : U64} (h : SnDecT st H Cs OS U Ac s cptr) :
    SnDecMinX st SnArmT XnoneG H Ac s cptr :=
  SnDecFull.toMinX (fun r1 cap buf info e a b c d f => let ⟨x, y, z⟩ := h r1 cap buf info e a b c d f; ⟨x, y, z, trivial⟩)

set_option maxHeartbeats 2000000 in
/-- **`Send` / `NBSend` over the `SnDec` arms with the minimal decode premise** (`send.entK` over `SnDecMinX`). -/
theorem syscall.syscall.send.entM (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMinX st SnArm XnoneG H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.send.entK hA a hnum D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar (fun s c => SnDec st H Cs OS U Ac s c) H Cs OS Ac extra slot blk)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toSn (SnDecMinX.toFull D2 Pz2 hU2 x), y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the `SnDec` arms with the minimal decode premise** (`call.entK` over `SnDecMinX`). -/
theorem syscall.syscall.call.entM (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMinX st SnArm XnoneG H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.call.entK hA a D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := CaQG st ar (fun s c => SnDec st H Cs OS U Ac s c) H Cs OS Ac extra slot)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toSn (SnDecMinX.toFull D2 Pz2 hU2 x), y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`Send` / `NBSend` over the `SnDecE` arms with the minimal decode premise** (`sendE.entK` over `SnDecMinX`). -/
theorem syscall.syscall.sendE.entM (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMinX st SnArmE XnoneG H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendE.entK hA a hnum D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar (fun s c => SnDecE st H Cs OS U Ac s c) H Cs OS Ac extra slot blk)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toE (SnDecMinX.toFull D2 Pz2 hU2 x), y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the `SnDecE` arms with the minimal decode premise** (`callE.entK` over `SnDecMinX`). -/
theorem syscall.syscall.callE.entM (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMinX st SnArmE XnoneG H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callE.entK hA a D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := CaQG st ar (fun s c => SnDecE st H Cs OS U Ac s c) H Cs OS Ac extra slot)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toE (SnDecMinX.toFull D2 Pz2 hU2 x), y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`Send` / `NBSend` over the `SnDecT` arms with the minimal decode premise** (`sendT.entX` over `SnDecMinX`). -/
theorem syscall.syscall.sendT.entM (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMinX st SnArmT XnoneG H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendT.entX hA a hnum D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar (fun s c => SnDecT st H Cs OS U Ac s c) H Cs OS Ac extra slot blk)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toT (SnDecMinX.toFull D2 Pz2 hU2 x), y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the `SnDecT` arms with the minimal decode premise** (`callT.entX` over `SnDecMinX`). -/
theorem syscall.syscall.callT.entM (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMinX st SnArmT XnoneG H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callT.entX hA a D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := CaQG st ar (fun s c => SnDecT st H Cs OS U Ac s c) H Cs OS Ac extra slot)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toT (SnDecMinX.toFull D2 Pz2 hU2 x), y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.send.entN (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMinX' st SnArm XnoneG H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.send.entM hA a hnum D Pz (SnPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.call.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMinX' st SnArm XnoneG H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.call.entM hA a D Pz (CaPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendE.entN (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMinX' st SnArmE XnoneG H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendE.entM hA a hnum D Pz (SnPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callE.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMinX' st SnArmE XnoneG H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callE.entM hA a D Pz (CaPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendT.entN (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMinX' st SnArmT XnoneG H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendT.entM hA a hnum D Pz (SnPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callT.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMinX' st SnArmT XnoneG H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callT.entM hA a D Pz (CaPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU

end Fl4ProofsA64.P1.W7.R.ST
