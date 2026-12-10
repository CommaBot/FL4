/-
P1 (aarch64, Wave 20 slot 5): **the first `ArmInPost` arm in the `S1aKX` layer: `SetTimeoutEndpoint` over the `SnK` arms** (prefix `ksw3_`).

S1aCArmIT's `syscall.decode_invocation.tmo_armIn` is the first producer of `ArmInPost` (S1aCInV); this file wires it into the entry.

* **`SnArmI`**: S1aCTcbCrE's `SnArmK` plus a `Thread` cap with the `TCBSetTimeoutEndpoint` label; **`SnDecI`**: `SnDecK` over `SnArmI`, with the
  old timeout-handler slot `Null` or an endpoint on that arm.
* **`KDecX.ofSnI`**: the `SnArmK` arms through S1aCTcbCrE's `sendArmK` (`S1aChainD.ofArmTK`, then `S1aKX.ofKD`); the new arm through `tmo_armIn`
  and `S1aChainD.ofArmInX`, with `PoolIdx` from `D.ch.r2.poolCaps.toIdx`, the typing from `HiDelTyR.ofR2` (`FinKZ` derived, no hook) and `n := hPl.ipa`.
* **`syscall.syscall.{sendI,callI}.entX`**: `S1aStepEnt` without `[S] hksb`, over S1aKsbWire's `SnPreG` / `CaPreG`, stated at `hPl.ipa`.

Not covered: `SetSchedParams` (S1aCArmIT's docstring: `VcTy` across its scheduling tail).

Named premises: [P] `P0.ArchTotal`; [S] `SnDecI` (the lookups' facts of the invoked cap, incl. `NullOrEp` for the old timeout-handler slot, gated on
`TCBSetTimeoutEndpoint`) and [J] `SnFlt` (both inside the per-run `SnPreG` / `CaPreG`); the per-run `SnPreG` / `CaPreG`. [P] `hPl : ArchPlat ar` with `n = hPl.ipa`
(no equality premise). No `[S] hksb`, no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aCArmIT
import Fl4ProofsA64.P1.S1aKsbWire2
import Fl4ProofsA64.P1.S1aKXTop

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **The arms covered by the `Send` / `NBSend` / `Call` walks with the `SetTimeoutEndpoint` install** (module docstring). -/
def SnArmI (cap : capability.Cap) (lbl : U64) : Prop :=
  SnArmK cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetTimeoutEndpoint

variable (st) in
/-- **The lookups' facts of the invoked cap** (`SnDecK` over `SnArmI`; **[S]**: the old timeout-handler slot of a `SetTimeoutEndpoint` target holds
`Null` or an endpoint). -/
def SnDecI (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      SnArmI cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot ∧
        (∀ t, cap = .Thread t → info.label = fl4_abi.label.TCBSetTimeoutEndpoint →
          NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER)))

set_option maxHeartbeats 4000000 in
/-- **The `SnArmI` arms as a `KDecX`**, at `hPl.ipa` (module docstring). -/
theorem KDecX.ofSnI (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {a : A} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (hDec : SnDecI st H Cs OS U Ac s cptr) (call blk don fp : Bool) :
    KDecX st ar H Cs OS Vc Uq Ub Pt Kt KLv hPl.ipa ia ie Ac K Ty s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp', hth⟩ := hDec r1 cap buf info e er ec ei eb er2
  rcases hsn with hK | ⟨t, rfl, hl⟩
  · exact WP.spec_mono (syscall.decode_invocation.sendArmK hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hK length
      blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact S1aKX.ofKD (D.ofArmTK h)
  · have R := D.ch.r2.relabel D.I.del.heap D.ch.hik
    have W := HiDelTyR.ofR2 R
    replace R := R.activePools
    exact WP.spec_mono (syscall.decode_invocation.tmo_armIn hA D.I hPl W D.ch.r2.poolCaps.toIdx Dp Pp' D.ch.sys
      D.ch.sym D.ch.hks R D.ch.sep (hth t rfl hl) a hl length blk call don fp buf) fun r h => by
      obtain ⟨_, s1, _⟩ := r; exact D.ofArmInX h

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over the `SnArmI` arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.sendI.entX (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A) {number : Std.I64}
    {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecI st H Cs OS U Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entX hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainX hA _ hnum D2 (Dec := fun s c => SnDecI st H Cs OS U Ac s c)
      hQ (fun _ h => KDecX.ofSnI hA hPl D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the `SnArmI` arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.callI.entX (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecI st H Cs OS U Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entX hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainX hA _ D2 (Dec := fun s c => SnDecI st H Cs OS U Ac s c) hQ
      (fun _ h => KDecX.ofSnI hA hPl D2 h _ _ _ _)) hU

end Fl4ProofsA64.P1.W7.R.ST
