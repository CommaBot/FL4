/-
P1 (aarch64, A64-P1 Wave-24 slot 4, part 3): **the final entry siblings `.entR`** — each `Send` / `NBSend` / `SysCall` entry with the weakest decode
premise (`SnDecMinX'`, S1aDecRestX) **and** the per-run facts dropped on the Notification signal arm (`SnPreR` / `CaPreR`, S1aEntryW24S4Top).
The line is `.entK` (W18) → `.entM` (W23) → `.entN` (W24, decode premise) → `.entR` (W24, run premise). Each `.entR` is `.entN` after `SnPreR.toG` / `CaPreR.toG`.
**With `.entR`** (the entries that carry `SnRun` / `CaRun`): `send`, `call`, `sendE`, `callE`, `sendT`, `callT`, `sendC`, `sendC3`, `callC3`,
`sendG2`, `callG2`, `sendK`, `callK`, `sendK2`, `callK2`, `sendR2`, `callR2`, `sendI`, `callI`, `sendIS`, `callIS` (21 entries).
**Only `.entN`** (no `SnRun` / `CaRun` premise, so no `.entR`): `yield`, `recv`, `replyRecv`, `replyRecv.fast` (S1aEntryPlaceM).

**All remaining premises of an `.entR`**:
1. Entry parameters: `D` (the chain state with `DelIn`; at `hPl.ipa` for I and IS), `Pz` (`SysPlace` for some `extra` / `slot`), `hU` (`UserOK`);
   `hnum` on `Send` / `NBSend`.
2. Prefix: the `NEXT_IP` register read, the `FAULT_IP` write, `flags & TRAP_SYSCALLS = 0`, `update_timestamp`, and `BudgetSuff` after it; items
   3–5 are asked, for the `CAP` register value, at that state.
3. Decode: `SnDecMinX' G X`, asked only when the slot, cap, message-info, IPC-buffer and extra-caps lookups succeed: the family's gate
   `G cap label`; the ten fields of `DecRest'` (`run`, `act`, `hcsc`, `nb`, `nrp`, `nq`, `nr`, `ni`, `rv` [J], `nvm`); the gate-internal
   tail `X`: `XnoneG` (= `True`) for the plain, E, T, C, C3, G2, K, K2 families; [S] `XR2` (`SnMcp` of a `TCBSetPriority` target), `XI` (`NullOrEp` of the old timeout-handler
   slot of a `SetTimeoutEndpoint` target), `XIS` (`XI`, and for a `SetSchedParams` target `NullOrEp` of the old fault-handler slot and `SnMcp`).
4. `SnFlt` (when `blk = true`, i.e. `Send`, and on `SysCall`): some `SysPlace`, `CanBlock` of the current thread, its `STATE` not
   `TS_INACTIVE`, and [J] `RunVcpuInv`.
5. `SnRunR` / `CaRunR`: `NtfnArm` (the lookups give a Notification cap with the send right: nothing to assume), or `SnRun` / `CaRun`: after
   `handle_invocation`, `SysPlace`; on `Err`, `McsPre` and, if the preemption point finds an interrupt, `SysPlace` and `RunVcpuInv`; after
   `after_invocation`, `RunVcpuInv`.
Named premises: [P] `P0.ArchTotal`, `ArchPlat` (I, IS); [J] `rv` and `RunVcpuInv`; [S] the tails above. No new premise. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW24S4Top
import Fl4ProofsA64.P1.S1aDecRestX
import Fl4ProofsA64.P1.S1aSnDecMinIS
import Fl4ProofsA64.P1.S1aSnDecMin3
import Fl4ProofsA64.P1.S1aSnDecMinK2

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **`SnDecMinX' G X` gives `LkDec`** at a chain state. -/
theorem LkDec.ofMin' {G X} {s : S} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (h : SnDecMinX' st G X H Ac s cptr) : LkDec st H Cs OS U Ac s cptr :=
  LkDec.ofMinX D Pz hU (SnDecMinX'.toMinX D Pz h)

section entR
variable {number : Std.I64} {blk : Bool}

local notation "SnN" G:max X:max => fun s c => SnDecMinX' st G X H Ac s c

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendC.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR st ar (SnN SnArmC XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendC.entN hA a hnum D Pz
    (SnPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendC3.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR st ar (SnN SnArmC3 XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendC3.entN hA a hnum D Pz
    (SnPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callC3.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreR st ar (SnN SnArmC3 XnoneG) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callC3.entN hA a D Pz
    (CaPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendG2.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR st ar (SnN SnArmG2 XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendG2.entN hA a hnum D Pz
    (SnPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callG2.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreR st ar (SnN SnArmG2 XnoneG) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callG2.entN hA a D Pz
    (CaPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendK.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR st ar (SnN SnArmK XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendK.entN hA a hnum D Pz
    (SnPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callK.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreR st ar (SnN SnArmK XnoneG) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callK.entN hA a D Pz
    (CaPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendR2.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR st ar (SnN SnArmR2 (XR2 st H)) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendR2.entN hA a hnum D Pz
    (SnPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callR2.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreR st ar (SnN SnArmR2 (XR2 st H)) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callR2.entN hA a D Pz
    (CaPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendI.entR (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR st ar (SnN SnArmI (XI st H)) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendI.entN hA hPl a hnum D Pz
    (SnPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callI.entR (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreR st ar (SnN SnArmI (XI st H)) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callI.entN hA hPl a D Pz
    (CaPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendIS.entR (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR st ar (SnN SnArmIS (XIS st H)) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendIS.entN hA hPl a hnum D Pz
    (SnPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callIS.entR (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreR st ar (SnN SnArmIS (XIS st H)) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callIS.entN hA hPl a D Pz
    (CaPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.send.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR st ar (SnN SnArm XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.send.entN hA a hnum D Pz
    (SnPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.call.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreR st ar (SnN SnArm XnoneG) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.call.entN hA a D Pz
    (CaPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendE.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR st ar (SnN SnArmE XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendE.entN hA a hnum D Pz
    (SnPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callE.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreR st ar (SnN SnArmE XnoneG) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callE.entN hA a D Pz
    (CaPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendT.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR st ar (SnN SnArmT XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendT.entN hA a hnum D Pz
    (SnPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callT.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreR st ar (SnN SnArmT XnoneG) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callT.entN hA a D Pz
    (CaPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendK2.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR st ar (SnN SnArmK2 XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendK2.entN hA a hnum D Pz
    (SnPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callK2.entR (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreR st ar (SnN SnArmK2 XnoneG) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callK2.entN hA a D Pz
    (CaPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMin' D2 Pz2 hU2 h) hpre) hU

end entR

end Fl4ProofsA64.P1.W7.R.ST
