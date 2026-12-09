/-
P1 (aarch64, Wave 18 integration, T3): **the `.entK` of the `Send` / `NBSend` and `SysCall` shapes over the TCB-arm families, wired into S1aKsbGen** (prefix `ksw_`).

* **`SnPreG Dec` / `CaPreG Dec`**: the entry's per-run premise (S1aCTcbSysE's `SnPreT` / `CaPreT`) over any lookup-facts predicate `Dec`.
* **`KDec.ofSnR2`**: S1aCTcbRpB's `sendArmR2` (Resume / SetPriority / SetMCPriority / BindNotification, `SnDecR2` incl. its `SnMcp` gate) as a `KDec`.
* **`KDec.ofSnC3`**, **`KDec.ofSnG2`**: Slot 3's CNode arm (`sendArmC3`) and Slot 4's `Reply` / `Domain` / `SetTLSBase` / `SetFlags` / `UnbindNotification` / `WriteRegisters` arm (`sendArmG2`).
* **`syscall.syscall.{send,call}{R2,C3,G2}.entK`**: `S1aStepEnt` without `[S] hksb`.

Named premises: [P] `P0.ArchTotal`; [S] `SnDecR2` (incl. its `SnMcp` gate), [S] `SnDecC3` (incl. `hNI`, and `hNIp` for `CNodeRotate` only), [S] `SnDecG2`; [J] `SnFlt` (on the blocking shapes); the per-run `SnPreG` / `CaPreG`. No `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbGen
import Fl4ProofsA64.P1.S1aCTcbRpB
import Fl4ProofsA64.P1.S1aCnRtVC
import Fl4ProofsA64.P1.S1aCGEV2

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

variable (st ar) in
/-- **The facts at the state after `update_timestamp`, over any lookup predicate `Dec`** (`SnQT` / `SnQE` / `SnQC` shape). -/
def SnQG (Dec : S → U64 → Prop) (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64)
    (blk : Bool) (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
    Dec s cptr ∧ (blk = true → SnFlt st H Cs OS Ac s) ∧ SnRun st ar H Cs OS Ac extra slot blk s a cptr

variable (st ar) in
/-- **The `Send` / `NBSend` entry's per-run premise over any `Dec`** (`SnPreT` shape). -/
def SnPreG (Dec : S → U64 → Prop) (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (slot : U64) (blk : Bool) (s : S) (a : A) : Prop :=
  obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
      obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
        sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
          SnQG st ar Dec H Cs OS Ac extra slot blk s2 a2 ⦄ ⦄ ⦄ ⦄

variable (st ar) in
/-- **The facts at the state after `update_timestamp` for `SysCall`, over any `Dec`** (`CaQT` shape). -/
def CaQG (Dec : S → U64 → Prop) (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64)
    (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
    Dec s cptr ∧ SnFlt st H Cs OS Ac s ∧ CaRun st ar H Cs OS Ac extra slot s a cptr

variable (st ar) in
/-- **The `SysCall` entry's per-run premise over any `Dec`** (`CaPreT` shape). -/
def CaPreG (Dec : S → U64 → Prop) (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (slot : U64) (s : S) (a : A) : Prop :=
  obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
      obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
        sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
          CaQG st ar Dec H Cs OS Ac extra slot s2 a2 ⦄ ⦄ ⦄ ⦄

theorem KDec.ofSnR2 (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : SnDecR2 st H Cs OS U Ac s cptr) (call blk don fp : Bool) : KDc Ub s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp', hm⟩ := hDec r1 cap buf info e er ec ei eb er2
  exact WP.spec_mono (syscall.decode_invocation.sendArmR2 hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hsn hm length
    blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact D.ofArmTK h

theorem KDec.ofSnC3 (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : SnDecC3 st H Cs OS U Ac s cptr) (call blk don fp : Bool) : KDc Ub s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp', hNI⟩ := hDec r1 cap buf info e er ec ei eb er2
  exact WP.spec_mono (syscall.decode_invocation.sendArmC3 hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks
    D.ch.r2.capRefs.refs a hsn hNI length blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact D.ofArmVCK h

theorem KDec.ofSnG2 (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : SnDecG2 st H Cs OS U Ac s cptr) (call blk don fp : Bool) : KDc Ub s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  exact WP.spec_mono (syscall.decode_invocation.sendArmG2 hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hsn length
    blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact D.ofArmTK h

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over the R2 TCB arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.sendR2.entK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecR2 st H Cs OS U Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := fun s c => SnDecR2 st H Cs OS U Ac s c)
      hQ (fun _ h => KDec.ofSnR2 hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the R2 TCB arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.callR2.entK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecR2 st H Cs OS U Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainDK hA _ D2 (Dec := fun s c => SnDecR2 st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSnR2 hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over the C3 arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.sendC3.entK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecC3 st H Cs OS U Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := fun s c => SnDecC3 st H Cs OS U Ac s c)
      hQ (fun _ h => KDec.ofSnC3 hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the C3 arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.callC3.entK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecC3 st H Cs OS U Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainDK hA _ D2 (Dec := fun s c => SnDecC3 st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSnC3 hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over the G2 arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.sendG2.entK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecG2 st H Cs OS U Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := fun s c => SnDecG2 st H Cs OS U Ac s c)
      hQ (fun _ h => KDec.ofSnG2 hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the G2 arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.callG2.entK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecG2 st H Cs OS U Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainDK hA _ D2 (Dec := fun s c => SnDecG2 st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSnG2 hA D2 h _ _ _ _)) hU

end Fl4ProofsA64.P1.W7.R.ST
