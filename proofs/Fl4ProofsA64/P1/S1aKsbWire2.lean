/-
P1 (aarch64, Wave 19 integration): **the `.entK` of the `Send` / `NBSend` and `SysCall` shapes over the Wave-19 TCB-arm families** (prefix `ksw2_`).

* **`KDec.ofSnK`**: S1aCTcbCrE's `sendArmK` (the arms of `SnArmT` and TCB `CopyRegisters`) as a `KDec`.
* **`syscall.syscall.{send,call}K.entK`**: `S1aStepEnt` without `[S] hksb`, over S1aKsbWire's `SnPreG` / `CaPreG`.

Named premises: [P] `P0.ArchTotal`; [S] `SnDecK` and [J] `SnFlt` (both inside the per-run `SnPreG` / `CaPreG`); the per-run `SnPreG` / `CaPreG`.
No `[S] hksb`, no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbWire
import Fl4ProofsA64.P1.S1aCTcbCrE

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

theorem KDec.ofSnK (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : SnDecK st H Cs OS U Ac s cptr) (call blk don fp : Bool) : KDc Ub s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  exact WP.spec_mono (syscall.decode_invocation.sendArmK hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hsn length
    blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact D.ofArmTK h

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over the `K` arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.sendK.entK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecK st H Cs OS U Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := fun s c => SnDecK st H Cs OS U Ac s c)
      hQ (fun _ h => KDec.ofSnK hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the `K` arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.callK.entK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecK st H Cs OS U Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainDK hA _ D2 (Dec := fun s c => SnDecK st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSnK hA D2 h _ _ _ _)) hU

end Fl4ProofsA64.P1.W7.R.ST
