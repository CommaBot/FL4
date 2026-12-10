import Fl4ProofsA64.P1.S1aActSys
import Fl4ProofsA64.P1.S1aActEntD
import Fl4ProofsA64.P1.S1aEntryStagesA

/-!
P1 (aarch64, Wave 32 slot 3): **the `Yield` entry keeps the invoked slot's placement `SysPlace`** (leaf).

* **`syscall.finish.osKeep`**: `finish` keeps every `OS` word (`OSKeep`) and the kernel base (the walk of `finish.chainKD` with `vcpu.check.swCKDA`'s `OSKeep`).
* **`syscall.syscall.gen.keep`**: the walk of `gen.schedAct` (prefix, `budget_ok`, `dispatch_syscall`, `finish`) with `OSKeep` and the kernel base carried from the state `s2` after
  the prefix to the exit; the arm hooks `hd` / `hfin` give them.
* **`syscall.syscall.yield.place`**: `Yield` from an entry state ends in a state with `SysPlace extra slot` (`SysPlace.keepO` over `OSKeep s2 s'`).

Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (inside the entry); the clock and flag facts of `yield.entD`. No `[S]`/`[W]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 16000000 in
/-- **`syscall::finish` keeps every `OS` word and the kernel base** (module docstring). -/
theorem syscall.finish.osKeep (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (hRV : RunVcpuInv st H.tcbs s) :
    syscall.finish st ar s a ⦃ s' _ => OSKeep st OS s s' ∧ L.ksb s' = L.ksb s ⦄ := by
  have h := D.ch.blk
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hS, hSg⟩ := id h
  unfold syscall.finish
  refine WP.spec_bind (WP.spec_and (sched.schedule.sw hA a D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hc0 D.ch.hks hRV)
    (sched.schedule.inv hA s a Q Rq q hB hS hX (WP.spec_mono (timer.fire.sw hA a D.I D.ch.hc0 D.ch.hks (SW.start D.ch.sys D.ch.sym D.ch.blk) hRV)
      fun r hr => by
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        obtain ⟨⟨Q', R', q'⟩, hB', hX', hS', -⟩ := hr.1.1.blk
        exact ⟨⟨Q', R', q'⟩, hB', hS', hX'⟩))) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨W1, -, -, -, -, hA1, ea1, hcs1⟩ := hh
  obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, -⟩ := id W1.1.blk
  have E1 : EntryInv st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 :=
    ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hX1.2.2.tm, hA1,
      fun e => notT_small (v := 0#u64) q1.tcbs (by simp) (by rw [← ea1, e]; exact q1.curT), fun _ => hcs1⟩
  refine WP.spec_bind (WP.spec_and (sched.activate_thread.sw hA a1 D.I D.ch.hc0 D.ch.hks W1)
    (sched.activate_thread.entry hA s1 a1 E1)) ?_
  rintro ⟨s2, a2⟩ hh2
  simp only [WP.uncurry'_pair] at hh2 ⊢
  obtain ⟨⟨W2, ea2⟩, E2⟩ := hh2
  have q2 := W2.1.blk.1.choose_spec.choose_spec
  step with sched.cur_thread.spec as ⟨t, et⟩
  have e : t = L.curW s2 := et
  subst e
  refine WP.spec_mono (vcpu.check.swCKDA hA a2 D W2 E2.2.2.2.2.2.2.2 (fun y hy e => ?hna)) ?post
  case post =>
    rintro ⟨s', a'⟩ h
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ub', -, -, k, ko⟩ := h
    exact ⟨W2.2.1.trans' ko, k.trans W2.1.ksb⟩
  case hna =>
    rcases ea2 with e2 | e2
    · rw [e2, ea1] at e; exact notT_small (v := 0#u64) q2.tcbs (by simp) (by rw [e]; exact hy)
    · rw [e2] at e; exact notT_small (v := 1#u64) q2.tcbs (by simp) (by rw [e]; exact hy)

/-- **`syscall` (`fast = false`) with `OSKeep` and the kernel base carried from the state after the prefix** (module docstring). -/
theorem syscall.syscall.gen.keep (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64}
    (hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {Q : S → A → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄)
    (hd : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, Q s2 a2 → CD Ub2 s2 →
      syscall.dispatch_syscall st ar s2 a2 number ⦃ s3 _ => (KD Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3) ∧
        OSKeep st OS s2 s3 ∧ L.ksb s3 = L.ksb s2 ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ s2 a2, Q s2 a2 ∧ OSKeep st OS s2 s' ∧ L.ksb s' = L.ksb s2 ⦄ := by
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  refine WP.spec_bind (syscall.fault_ip_set.chainDK _ D Pz hn) ?_
  rintro s1 ⟨⟨Ub1, hs1, D1, k1⟩, Pz1, h1⟩
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hrest⟩
  simp only [lift, bind_ok, hf0, bne_self_eq_false, if_false, hmm.1, hmm.2]
  refine WP.spec_bind (syscall.budget_ok.chainDK (Q := Q) hA a D1 hrest) ?_
  rintro ⟨b, s2, a2⟩ ⟨hb, ⟨Ub2, hs2, D2, k2⟩, hQ⟩
  subst hb
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind (hd hQ D2) ?_
  rintro ⟨s3, a3⟩ ⟨⟨⟨Ub3, hs3, D3, k3⟩, hRV3⟩, ko3, ks3⟩
  refine WP.spec_bind (syscall.finish.osKeep hA a3 D3 hRV3) ?_
  rintro ⟨s', a'⟩ ⟨ko, ks⟩
  exact (WP.spec_ok _).2 ⟨s2, a2, hQ, ko3.trans' ko, ks.trans ks3⟩

set_option maxHeartbeats 16000000 in
/-- **The `Yield` entry keeps `SysPlace`** (module docstring). -/
theorem syscall.syscall.yield.place (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
      SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot ⦄ := by
  have h0 : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ True ⦄ ⦄ ⦄ ⦄ :=
    WP.spec_mono hpre fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        exact ⟨hr, trivial⟩⟩
  have hR := syscall.prefix.addRv hA a D Pz hU hRV (Q' := fun s2 _ => RunVcpuInv st H.tcbs s2)
    (fun _ _ _ _ _ rv _ => rv) h0
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 _ => SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧
      (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
      L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
      RunVcpuInv st H.tcbs s2)
    (fun s2 a2 d Pz2 _ k rv => by
      obtain ⟨Ub', -, D2⟩ := d
      have C2 := hC.of_keep k
      have ni2 : L.idleW s2 ≠ L.curW s2 := by rw [k.1, k.2.1]; exact ni
      have f := C2 ni2
      have hB := D2.ch.blk
      exact ⟨Pz2, f.2.2.2.2.2.2, na_of_act D2.ch.sys hB f.1, (cur_ac hB.2.1 (BlkOK.curMem hB) f.1 f.2.2.2.2.2.2).2,
        CanBlock.ofCur D2.ch.sys hB C2 ni2, rv⟩) hR
  refine WP.spec_mono (syscall.syscall.gen.keep hA a
    (by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]) D Pz hP
    (fun {Ub2 s2 a2} hQ D2 => ?_)) fun r h => ?_
  · obtain ⟨Pz2, hcsc, hna, hcA, hcb, hRV2⟩ := hQ
    unfold syscall.dispatch_syscall
    step with sched.cur_thread.spec as ⟨t2, e2⟩
    step with obj.Tcb.reg.spec as ⟨cptr⟩
    step with obj.Tcb.reg.spec as ⟨reply⟩
    simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
      fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait, fl4_abi.syscall.SysYield]
    refine WP.spec_mono (WP.spec_and (syscall.handle_yield.sw hA a2 D2.I D2.ch.sys D2.ch.sym D2.ch.blk Pz2
      D2.ch.hks hcsc hna hcA hcb hRV2) (syscall.handle_yield.rvSt hA a2 D2.ch.blk D2.ch.sys D2.ch.sym hcsc hna hcA)) fun r h => ?_
    obtain ⟨s3, a3⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨W, f⟩ := h
    exact ⟨D2.ofRpWVK (SW.toV W) (IrqN.ofK D2.I rfl W.1.ksb D2.I.irq W.2.1), hRV2.rvSt f, W.2.1, W.1.ksb⟩
  · obtain ⟨x, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨s2, a2, hQ, ko, ks⟩ := h
    exact SysPlace.keepO hQ.1 ko ks

end Fl4ProofsA64.P1.W7.R.ST
