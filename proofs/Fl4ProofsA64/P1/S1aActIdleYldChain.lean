import Fl4ProofsA64.P1.S1aActIdleFinish
import Fl4ProofsA64.P1.S1aEntrySysYieldA
import Fl4ProofsA64.P1.S1aActEntD

/-!
P1 (aarch64, Wave 33 slot 2): **`IdleInv` through the `Yield` arm of `syscall`** (`fast = false`), over the chain.

* **`syscall.syscall.yield.idleInv`**: `syscall.syscall.yield.chainD`'s walk with `IdleInv ∧ TmN` carried alongside the chain state: the `FAULT_IP` write
  (`set_reg.idleTmn`, through `fault_ip_set.chainD`'s continuation), `update_timestamp` (`update_timestamp.idleTmn`, through `budget_ok.chainD`), `handle_yield`
  (`handle_yield.allGP` with `BudPrimG.idleTmz`) and `finish` (`syscall.finish.idleInv`).

Premises: those of `yield.chainD` (the per-run nested facts of `hpre`, `BudgetSuff` at the state after `update_timestamp`), and at the start `IdleInv` and `TmN`
(an empty timer tree, no thread in `TS_RUNNING_VM`). The conclusion carries `NoVm` too. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 16000000 in
/-- **`syscall` (`fast = false`) on the `Yield` arm keeps `IdleInv` and `NoVm`** (module docstring). -/
theorem syscall.syscall.yield.idleInv (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧
            (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
            L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            RunVcpuInv st H.tcbs s2 ∧
            syscall.handle_yield st ar s2 a2 ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄)
    (hI : IdleInv st s) (hz : TmN st H.tcbs s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ => IdleInv st s' ∧ NoVm st H.tcbs s' ⦄ := by
  have hmm : ¬ fl4_abi.syscall.SysYield < fl4_abi.syscall.SYSCALL_MIN ∧
      ¬ fl4_abi.syscall.SysYield > fl4_abi.syscall.SYSCALL_MAX := by
    simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  have hq := D.ch.blk.1.choose_spec.choose_spec
  refine WP.spec_bind (syscall.fault_ip_set.chainD _ D Pz (WP.spec_and hn
    (obj.Tcb.set_reg.idleTmn s (L.curW s) layout.reg.FAULT_IP _ hq hq.curT (by simp [layout.reg.FAULT_IP]) hI hz))) ?_
  rintro s1 ⟨Ub1, hs1, D1, Pz1, h1, hI1, hz1⟩
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hrest⟩
  simp only [lift, bind_ok, hf0, bne_self_eq_false, if_false, hmm.1, hmm.2]
  have hBS : sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ⦄ :=
    WP.spec_mono hrest fun r h => by
      obtain ⟨s2, a2⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      exact h.1
  have hUT : sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ (IdleInv st s2 ∧ TmN st H.tcbs s2) ⦄ :=
    WP.spec_mono (WP.spec_and hBS (sched.update_timestamp.idleTmn hA s1 a D1.ch.blk hI1 hz1)) fun r h => by
      obtain ⟨s2, a2⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      exact h
  refine WP.spec_bind (WP.spec_and (syscall.budget_ok.chainD hA a D1 hrest) (syscall.budget_ok.chainD hA a D1 hUT)) ?_
  rintro ⟨b, s2, a2⟩ hb2
  simp only [WP.uncurry'_pair] at hb2
  obtain ⟨⟨hb, Ub2, hs2, D2, Pz2, hcsc, hna, hcA, hcb, hRV, hhi⟩, ⟨-, -, -, -, ⟨hI2, hz2⟩⟩⟩ := hb2
  subst hb
  have hd : syscall.dispatch_syscall st ar s2 a2 fl4_abi.syscall.SysYield ⦃ s3 a3 => ∃ Ac3, ∃ Ub3, Ub3 ⊆ Ub2 ∧
      S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac3 K Ty s3 ∧
      RunVcpuInv st H.tcbs s3 ∧ IdleInv st s3 ∧ TmN st H.tcbs s3 ⦄ := by
    unfold syscall.dispatch_syscall
    step with sched.cur_thread.spec as ⟨t2, e2⟩
    step with obj.Tcb.reg.spec as ⟨cptr⟩
    step with obj.Tcb.reg.spec as ⟨reply⟩
    have key : syscall.handle_yield st ar s2 a2 ⦃ s3 a3 => ∃ Ac3, ∃ Ub3, Ub3 ⊆ Ub2 ∧
        S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac3 K Ty s3 ∧
        RunVcpuInv st H.tcbs s3 ∧ IdleInv st s3 ∧ TmN st H.tcbs s3 ⦄ :=
      WP.spec_mono (WP.spec_and (WP.spec_and (syscall.handle_yield.sw hA a2 D2.I D2.ch.sys D2.ch.sym D2.ch.blk Pz2 D2.ch.hks
        hcsc hna hcA hcb hRV) hhi)
        (syscall.handle_yield.allGP hA s2 a2 (BlkOK.bxi D2.ch.blk) hcA hna hcsc BudPrimG.idleTmz ⟨hI2, hz2⟩)) fun r h => by
        obtain ⟨s3, a3⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        obtain ⟨⟨W, hR⟩, hg⟩ := h
        obtain ⟨Ub3, hs3, D3⟩ := S1aChainD.ofRpWV D2 (SW.toV W) (IrqN.ofK D2.I rfl W.1.ksb D2.I.irq W.2.1)
        exact ⟨Ac, Ub3, hs3, D3, hR, hg.1, hg.2⟩
    simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
      fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait, fl4_abi.syscall.SysYield]
    exact key
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind hd ?_
  rintro ⟨s3, a3⟩ ⟨Ac3, Ub3, hs3, D3, hRV3, hI3, hz3⟩
  refine WP.spec_bind (syscall.finish.idleInv hA s3 a3 (BlkOK.bxi D3.ch.blk) hI3 hz3) ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr
  exact (WP.spec_ok _).2 hr

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 16000000 in
/-- **The `Yield` entry keeps `IdleInv` and `NoVm`, with `yield.entD`'s premises**: the per-run facts of `hpre` are lifted to `yield.idleInv`'s by `prefix.addRv` and `prefix.addKeep`
exactly as `yield.entD` does (that block is repeated here: a step of its own, not exported). -/
theorem syscall.syscall.yield.idleInvD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {U : Set U64} (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ⦄ ⦄ ⦄ ⦄)
    (hI : IdleInv st s) (hz : TmN st H.tcbs s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ => IdleInv st s' ∧ NoVm st H.tcbs s' ⦄ := by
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
    (Q' := fun s2 a2 => SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧
      (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
      L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
      RunVcpuInv st H.tcbs s2 ∧ syscall.handle_yield st ar s2 a2 ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄)
    (fun s2 a2 d Pz2 _ k rv => by
      obtain ⟨Ub', -, D2⟩ := d
      have C2 := hC.of_keep k
      have ni2 : L.idleW s2 ≠ L.curW s2 := by rw [k.1, k.2.1]; exact ni
      have f := C2 ni2
      have hB := D2.ch.blk
      have p1 := f.2.2.2.2.2.2
      have p2 := na_of_act D2.ch.sys hB f.1
      have p3 := (cur_ac hB.2.1 (BlkOK.curMem hB) f.1 f.2.2.2.2.2.2).2
      refine ⟨Pz2, p1, p2, p3, CanBlock.ofCur D2.ch.sys hB C2 ni2, rv, ?_⟩
      exact WP.spec_mono (syscall.handle_yield.rvSt hA a2 hB D2.ch.sys D2.ch.sym p1 p2 p3) fun r hh => by
        obtain ⟨s3, a3⟩ := r
        simp only [WP.uncurry'_pair] at hh ⊢
        exact rv.rvSt hh) hR
  exact syscall.syscall.yield.idleInv hA a D Pz hP hI hz

end Fl4ProofsA64.P1.W7.R.ST
