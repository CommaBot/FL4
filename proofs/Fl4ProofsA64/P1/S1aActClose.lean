import Fl4ProofsA64.P1.S1aActEntDFam
import Fl4ProofsA64.P1.S1aActUnkX
import Fl4ProofsA64.P1.S1aActVmEnter
import Fl4ProofsA64.P1.S1aActRecvW31
import Fl4ProofsA64.P1.S1aActVcRunEnt

/-!
P1 (aarch64, A64-P1 Wave-30 slot 1): **closure under "user step; entry"** over `Yield`, `Send` / `NBSend`, `Call`, the receive entries and the
out-of-range syscalls (`SysVMEnter` included, Wave 31), **`SysCall` on a VCPU cap with label `ARMVCPURun`** (Wave 32, `vcRun`), and over any number of entries.

* **`S1aEntryOK … extra slot s a number`**: syscall `number` from `s` is one of the covered entries, with that family's per-run premise (its
  syscall number, the caller not in `TS_RUNNING_VM`, and `S1aPre` on its arm; `Yield` has no condition on the caller's state; `recvF`, the
  receive entries (Wave 31, S1aActRecvW31), has no arm condition). The
  out-of-range arm's premise `UnkPreR` (`SysVMEnter`'s: `UnkPreV`, S1aActVmEnter) names the chain's SC set `Ac`, so it is asked for every
  `Ac`, `Ub` at which the chain holds at `s`.
* **`S1aEntryState.entry`**: from an entry state, every covered entry ends in an exit state.
* **`S1aRun … s s'`**: `s'` is reached from `s` by a covered entry followed by any number of "user step; covered entry"; each user step has
  `idle ≠ cur`, [W] `hW` and `WritesIn`; each entry has its own `SysPlace` (`extra`, `slot`).
* **`S1aRun.exit`**: from an entry state, every run ends in an exit state (induction on the run).

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (inside the states); [W] `hW` (the user's write set); each entry's per-run premise. The
user step leaves every word outside `W` unchanged: no register save at the trap, no interrupt. No theorem here shows that some state
satisfies `S1aEntryState`. **Not covered**: reply-receive, the fault, interrupt and VCPU entries, the
out-of-range number `SysDebugNameThread`. No `[S]`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq U Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "SendNum" number:max blk:max =>
  ((number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
local notation "RecvNum" number:max blk:max rep:max =>
  ((number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
    (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
    (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
    (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))

/-- **The covered entries with their per-run premises** (module docstring). -/
inductive S1aEntryOK {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (H : Heap)
    (Cs OS Vc Uq Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop)
    (Ty : S → Prop) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (s : S) (a : A) : Std.I64 → Prop
  | yield (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ⦄ ⦄ ⦄ ⦄) :
      S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a fl4_abi.syscall.SysYield
  | sendC {number : Std.I64} {blk : Bool} (hnum : SendNum number blk) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : S1aPre st ar s a (S1aCapArm st fun s c => NtfnArm st s c ∨ CnCpArm st s c)) : S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a number
  | sendG2 {number : Std.I64} {blk : Bool} (hnum : SendNum number blk) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : S1aPre st ar s a (S1aCapArm st fun s c => NtfnArm st s c ∨ G2Arm st s c)) : S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a number
  | sendE {number : Std.I64} {blk : Bool} (hnum : SendNum number blk) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : S1aPre st ar s a (S1aCapArm st fun s c => EpArm st s c)) : S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a number
  | callC (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hpre : S1aPre st ar s a (S1aCapArm st fun s c => NtfnArm st s c ∨ CnCpArm st s c)) :
      S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a fl4_abi.syscall.SysCall
  | callG2 (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hpre : S1aPre st ar s a (S1aCapArm st fun s c => NtfnArm st s c ∨ G2Arm st s c)) :
      S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a fl4_abi.syscall.SysCall
  | callE (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hpre : S1aPre st ar s a (S1aCapArm st fun s c => EpArm st s c)) :
      S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a fl4_abi.syscall.SysCall
  | vcRun (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hpre : S1aPre st ar s a (S1aCapArm st fun s c => VrArm st s c)) :
      S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a fl4_abi.syscall.SysCall
  | recvF {number : Std.I64} {blk rep : Bool} (hnum : RecvNum number blk rep) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : S1aPre st ar s a (fun _ _ => True)) :
      S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a number
  | unk {number : Std.I64} (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
      (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN2 : number ≠ fl4_abi.syscall.SysVMEnter)
      (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : ∀ (Ac Ub : Set U64), S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s →
        obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
          obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
            obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
              UnkPreR st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄) :
      S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a number
  | unkVm (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hpre : ∀ (Ac Ub : Set U64), S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s →
        obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
          obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
            obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
              UnkPreV st ar H Ac Cs OS extra slot fl4_abi.syscall.SysVMEnter s1 a ⦄ ⦄ ⦄) :
      S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a fl4_abi.syscall.SysVMEnter

set_option maxHeartbeats 16000000 in
/-- **From an entry state, every covered entry ends in an exit state** (module docstring). -/
theorem S1aEntryState.entry (hA : P0.ArchTotal ar) {s : S} {a : A} {number : Std.I64}
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (k : S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a number) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
  have fin : ∀ {num : Std.I64}, syscall.syscall st ar s a num false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ →
      syscall.syscall st ar s a num false ⦃ _ s' _ =>
        S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := fun h =>
    WP.spec_mono h fun r h => by
      obtain ⟨x, y, z⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      obtain ⟨⟨h1, h2, h3, h4⟩, Ac', Ub', -, c⟩ := h
      exact ⟨⟨Ac', Ub', c⟩, h1, h2, h3, h4⟩
  cases k with
  | yield hpre => exact fin (syscall.syscall.yield.entD hA a D Pz hU hC ni hRV hpre)
  | sendC hnum nvm hpre => exact fin (syscall.syscall.sendC3.entD hA a hnum D Pz hU hC ni nvm hRV hpre)
  | sendG2 hnum nvm hpre => exact fin (syscall.syscall.sendG2.entD hA a hnum D Pz hU hC ni nvm hRV hpre)
  | sendE hnum nvm hpre => exact fin (syscall.syscall.sendE.entD hA a hnum D Pz hU hC ni nvm hRV hpre)
  | callC nvm hpre => exact fin (syscall.syscall.callC3.entD hA a D Pz hU hC ni nvm hRV hpre)
  | callG2 nvm hpre => exact fin (syscall.syscall.callG2.entD hA a D Pz hU hC ni nvm hRV hpre)
  | callE nvm hpre => exact fin (syscall.syscall.callE.entD hA a D Pz hU hC ni nvm hRV hpre)
  | vcRun nvm hpre => exact fin (syscall.syscall.callVcRun.entD hA a D Pz hU hC ni nvm hRV hpre)
  | recvF hnum nvm hpre => exact fin (syscall.syscall.recv.entDF hA a hnum D Pz hU hC ni nvm hRV hpre)
  | unk hu hN1 hN2 nvm hpre =>
    exact fin (syscall.syscall.unk.entD hA a hu hN1 hN2 D Pz hC hRV nvm (hpre _ _ D) hU)
  | unkVm nvm hpre => exact fin (syscall.syscall.vm.entD hA a D Pz hC hRV nvm (hpre _ _ D) hU)

/-- **A run: covered entries separated by user steps** (module docstring). -/
inductive S1aRun {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (H : Heap)
    (Cs OS Vc Uq Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop)
    (Ty : S → Prop) : S → S → Prop
  | first {s s' : S} {a a' : A} {number : Std.I64} {r} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
      (hP : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
      (k : S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s a number)
      (e : syscall.syscall st ar s a number false = ok (r, s', a')) :
      S1aRun st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty s s'
  | next {s s1 s2 s' : S} {a a' : A} {number : Std.I64} {r} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
      {W : Set U64}
      (prev : S1aRun st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty s s1)
      (ni : L.idleW s1 ≠ L.curW s1) (hW : ∀ b ∈ W, b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s1 b)
      (w : WritesIn st s1 s2 (fun b => b ∈ W)) (hP : SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot)
      (k : S1aEntryOK st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty extra slot s2 a number)
      (e : syscall.syscall st ar s2 a number false = ok (r, s', a')) :
      S1aRun st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty s s'

/-- **From an entry state, every run ends in an exit state** (module docstring). -/
theorem S1aRun.exit (hA : P0.ArchTotal ar) {s s' : S}
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (run : S1aRun st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie K Ty s s') :
    S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' := by
  induction run with
  | first hP k e =>
    have h := spec_of_eq (S1aEntryState.entry hA ⟨E.1, hP, E.2.2⟩ k) e
    simpa only [WP.uncurry'_pair] using h
  | next _ ni hW w hP k e ih =>
    have h := spec_of_eq (S1aEntryState.entry hA (S1aExitState.user ih ni hW w hP) k) e
    simpa only [WP.uncurry'_pair] using h

end Fl4ProofsA64.P1.W7.R.ST
