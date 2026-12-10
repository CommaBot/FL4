/-
P1 (aarch64, A64-P1 Wave-24 slot 3, part 2): **the `SetSchedParams` (IS) arm family over the minimal decode premise** (`.entN`).

* **`XIS`**: the IS tail fact (S1aCArmIS's `SnDecIS` tail): `XI` (the old timeout-handler slot of a `SetTimeoutEndpoint` target) and, for a
  `SetSchedParams` target, the old fault-handler slot `NullOrEp` and `SnMcp`. **`SnDecFull.toIS`**: `SnDecFull SnArmIS XIS` is `SnDecIS`.
* **`sendIS.entN`, `callIS.entN`** (over `.entX`): the premise is `SnDecMinX' SnArmIS XIS` (S1aDecRestX: no `SysPlace`, no `bxi` / `user` / `cap`
  / `csc` / `extra` / `CanBlock.mem/ac/na`); `SnDecMinX'.toMinX` and `SnDecMinX.toFull` at the chain state after the prefix (`addPlace`).

Named premises: [P] `P0.ArchTotal`, `ArchPlat`; [S] the tail `XIS` (as `SnDecIS`'s, S1aCArmIS). No new premise. New file only.
-/
import Fl4ProofsA64.P1.S1aDecRestX
import Fl4ProofsA64.P1.S1aCArmIS

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

variable (st) in
/-- **IS's tail fact** (module docstring; [S] as `SnDecIS`'s). -/
def XIS (H : Heap) (s : S) (cap : capability.Cap) (lbl : U64) : Prop :=
  XI st H s cap lbl ∧ (∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBSetSchedParams →
    NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) ∧ SnMcp st H s)

theorem SnDecFull.toIS {s : S} {cptr : U64} (h : SnDecFull st SnArmIS (XIS st H) H Cs OS U Ac s cptr) :
    SnDecIS st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => h r1 cap buf info e a b c d f

set_option maxHeartbeats 2000000 in
/-- **`Send` / `NBSend` over the `SnArmIS` arms with the minimal decode premise** (`sendIS.entX` over `SnDecMinX'`). -/
theorem syscall.syscall.sendIS.entN (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A) {number : Std.I64}
    {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMinX' st SnArmIS (XIS st H) H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendIS.entX hA hPl a hnum D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar (fun s c => SnDecIS st H Cs OS U Ac s c) H Cs OS Ac extra slot blk)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toIS (SnDecMinX.toFull D2 Pz2 hU2 (SnDecMinX'.toMinX D2 Pz2 x)), y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the `SnArmIS` arms with the minimal decode premise** (`callIS.entX` over `SnDecMinX'`). -/
theorem syscall.syscall.callIS.entN (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMinX' st SnArmIS (XIS st H) H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callIS.entX hA hPl a D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := CaQG st ar (fun s c => SnDecIS st H Cs OS U Ac s c) H Cs OS Ac extra slot)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toIS (SnDecMinX.toFull D2 Pz2 hU2 (SnDecMinX'.toMinX D2 Pz2 x)), y, z⟩) hpre) hU

end Fl4ProofsA64.P1.W7.R.ST
