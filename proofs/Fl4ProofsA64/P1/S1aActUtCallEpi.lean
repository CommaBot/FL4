import Fl4ProofsA64.P1.S1aActUtEpi

/-!
P1 (aarch64, Wave 35 slot 3): **the `Send` / `NBSend` / `Call` dispatch around `handle_invocation`, with the entry heap and the exit heap apart.**

* **`syscall.dispatch_syscall.invGen.chainDK2`**: `sendGen.chainDK2` (`S1aActUtEpi`) with `SysCall` as a third case. `hhi` is asked for every `call` / `don` (`Send` / `NBSend` use `false false`, `SysCall` uses `true true`), with `first_phase = false`.

This is an internal combinator: `hhi` is a hook about this run that the caller's theorem discharges ([V?] no theorem here instantiates it; `syscall.syscall.utRetype.entD` does).
Premises: [P] `P0.ArchTotal`, and the hook. No [S].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Pin : Heap → Set U64 → Set U64 → Set U64 → Prop}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KD2" H2:max OS2:max Hr2:max Ac2:max Ub:max s0:max s:max =>
  S1aKD st ar H2 Cs OS2 Vc Uq Ub Pt Pp Tb Hr2 Te Kt Lv Re bits KLv n ia ie Ac2 K Ty s0 s

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` / `Call` dispatch, ending over the exit heap.** -/
theorem syscall.dispatch_syscall.invGen.chainDK2 (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false) ∨
      (number = fl4_abi.syscall.SysCall ∧ blk = true))
    (hhi : ∀ (call don : Bool) (cptr : U64), obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
      syscall.handle_invocation st ar s a call blk don false cptr ⦃ r s1 a1 =>
        ∃ (H2 : Heap) (OS2 Hr2 Ac2 U2 : Set U64), Pin H2 OS2 Hr2 U2 ∧
        r = core.result.Result.Ok () ∧ SchedAct st s1 ∧
        UserOK st H2.tcbs Cs H2.omega H2 U2 s1 ∧
        KD2 H2 OS2 Hr2 Ac2 Ub s s1 ∧
        SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s1 extra slot ∧
        (∀ e, r = core.result.Result.Err e → McsPre st ar H2 Ac2 s1 a1 ∧
          syscall.mcs_preemption_point st ar s1 a1 ⦃ s1' a1' => ar.take_pending_irq a1' ⦃ irq a2 =>
            (irq != syscall.NO_IRQ) = true →
              SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s1' extra slot ∧ RunVcpuInv st H2.tcbs s1' ⦄ ⦄) ∧
        syscall.after_invocation st ar s1 a1 r ⦃ _ s2 _ => RunVcpuInv st H2.tcbs s2 ⦄ ⦄) :
    syscall.dispatch_syscall st ar s a number ⦃ s3 _ => ∃ (H2 : Heap) (OS2 Hr2 Ac2 U2 : Set U64), Pin H2 OS2 Hr2 U2 ∧
      KD2 H2 OS2 Hr2 Ac2 Ub s s3 ∧ RunVcpuInv st H2.tcbs s3 ∧ UserOK st H2.tcbs Cs H2.omega H2 U2 s3 ∧ SchedAct st s3 ⦄ := by
  rcases hnum with h | h | ⟨rfl, rfl⟩
  · exact syscall.dispatch_syscall.sendGen.chainDK2 hA a (Or.inl h) (hhi false false)
  · exact syscall.dispatch_syscall.sendGen.chainDK2 hA a (Or.inr h) (hhi false false)
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  have e2' : t2 = L.curW s := e2
  subst e2'
  refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total)
    (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total))) fun cptr hc => ?_
  obtain ⟨-, ec, -⟩ := hc
  refine WP.spec_bind (Pₘ := fun _ => True) (P0.obj.Tcb.reg.p0 st _ s layout.reg.REPLY L.total) fun reply _ => ?_
  simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall]
  exact syscall.invBody.gen.chainDK2 hA a cptr true true true false (hhi true true cptr ec)

end Fl4ProofsA64.P1.W7.R.ST
