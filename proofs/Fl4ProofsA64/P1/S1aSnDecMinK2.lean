/-
P1 (aarch64, A64-P1 Wave-24 slot 4, part 4): **the `K2` arm family (TCB `ReadRegisters`, S1aCRrE) over the minimal decode premise** (`.entN`).

* **`SnDecFull.toK2`**: `SnDecFull SnArmK2 XnoneG` is `SnDecK2`; **`SnDecK2.toMinX`**: the premise `SnDecMinX SnArmK2 XnoneG` is weaker than `SnDecK2`.
* **`sendK2.entN`, `callK2.entN`** (over `.entK`): the premise is `SnDecMinX' SnArmK2 XnoneG`, as the K family's.
Named premises: [P] `P0.ArchTotal`. No new premise. New file only.
-/
import Fl4ProofsA64.P1.S1aCRrE
import Fl4ProofsA64.P1.S1aDecRestX

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

theorem SnDecFull.toK2 {s : S} {cptr : U64} (h : SnDecFull st SnArmK2 XnoneG H Cs OS U Ac s cptr) :
    SnDecK2 st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => (h r1 cap buf info e a b c d f).imp id fun h => ⟨h.1, h.2.1⟩

theorem SnDecK2.toMinX {s : S} {cptr : U64} (h : SnDecK2 st H Cs OS U Ac s cptr) :
    SnDecMinX st SnArmK2 XnoneG H Ac s cptr :=
  SnDecFull.toMinX (fun r1 cap buf info e a b c d f => let ⟨x, y, z⟩ := h r1 cap buf info e a b c d f; ⟨x, y, z, trivial⟩)

set_option maxHeartbeats 2000000 in
/-- **`Send` / `NBSend` over the `SnArmK2` arms with the minimal decode premise** (`sendK2.entK` over `SnDecMinX'`). -/
theorem syscall.syscall.sendK2.entN (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMinX' st SnArmK2 XnoneG H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendK2.entK hA a hnum D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar (fun s c => SnDecK2 st H Cs OS U Ac s c) H Cs OS Ac extra slot blk)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toK2 (SnDecMinX.toFull D2 Pz2 hU2 (SnDecMinX'.toMinX D2 Pz2 x)), y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the `SnArmK2` arms with the minimal decode premise** (`callK2.entK` over `SnDecMinX'`). -/
theorem syscall.syscall.callK2.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMinX' st SnArmK2 XnoneG H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callK2.entK hA a D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := CaQG st ar (fun s c => SnDecK2 st H Cs OS U Ac s c) H Cs OS Ac extra slot)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toK2 (SnDecMinX.toFull D2 Pz2 hU2 (SnDecMinX'.toMinX D2 Pz2 x)), y, z⟩) hpre) hU

end Fl4ProofsA64.P1.W7.R.ST
