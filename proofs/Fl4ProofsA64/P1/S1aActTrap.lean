import Fl4ProofsA64.P1.S1aActUnkX
import Fl4ProofsA64.P1.S1aEntryEntA
import Fl4ProofsA64.P1.S1aActEntNS

/-!
P1 (aarch64, Wave 32 slot 1): **the `TRAP_SYSCALLS` branch of `syscall.syscall`** — the flag as a branch, not a per-run premise.

`syscall.syscall` writes `FAULT_IP`, reads the current thread's flags word and, if `flags &&& TRAP_SYSCALLS ≠ 0`, reads `X8` and runs
`unknown_syscall_fault s1 a x8 fast` whatever the syscall number (Rust `syscall.rs:554`, l4h 0001): no range test, no
`handle_unknown_syscall` arm. Every other entry theorem assumes `(flags &&& TRAP_SYSCALLS) = 0` as a fact of the run; this file proves the other
side.

* **`syscall.unknown_syscall_fault.hookOfR`**: the fault arm's `update_timestamp` premise without the `handle_fault … ⦃ RunVcpuInv ⦄` hook gives it with
  the hook (`faults.handle_fault.schedRvX`, as `UnkPre.ofR`).
* **`syscall.syscall.trap.entD`**: from a chain state with `DelIn` and `CurRun`, the run with the flag set (`≠ 0`) ends in the exit four-piece of
  `unk.entD` with `S1aChainD`: `S1aStepEnt`, `SchedAct`, `CurRun`, `RunVcpuInv`. No number exclusions (any `number`).

The budget is the sufficient one (`BudgetSuff` in the `update_timestamp` post, as every entry); the exhausted branch is `budget_ok.exh` (S1aActExh,
Wave 32 slot 5), which composes with this arm through `unknown_syscall_fault`'s `budget_ok`.

**[V?]** no state with the flag set has a witness: `S2` has flags 0, and `flags_closed`'s exit is abstract.
Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv`. No [S] / [W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 16000000 in
/-- **The fault arm's per-run premise with the `handle_fault` hook** (`UnkPre.ofR`'s last step, for `unknown_syscall_fault`). -/
theorem syscall.unknown_syscall_fault.hookOfR (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : U64) (D : CD Ub s) (hC : CurRun st s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (h : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ⦄) :
    sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      faults.handle_fault st ar s1 a1 (L.curW s1) (.UnknownSyscall number) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ := by
  have q := D.ch.blk.1.choose_spec.choose_spec
  refine WP.spec_mono (WP.spec_and (WP.spec_and (sched.update_timestamp.chainDK hA a D) h)
    (sched.update_timestamp.w (T := H.tcbs) hA s a (q.nodes _ q.cur))) ?_
  rintro ⟨s2, a2⟩ h2
  simp only [WP.uncurry'_pair] at h2
  obtain ⟨⟨⟨Ub2, hs2, D2, k2⟩, hb2, Pz2, hc, hrun, hRV⟩, w⟩ := h2
  have ck : CurKeep st s s2 := CurKeep.ofPP q (ks_work_units D.ch.blk).2.1 (w : WritesIn st s s2 (PPW st s))
  refine ⟨hb2, Pz2, hc, hrun, hRV, ?_⟩
  refine WP.spec_mono (faults.handle_fault.schedRvX hA a2 _ _ Pz2 (RpWV.start D2.ch.sys D2.ch.sym D2.ch.blk) D2.I D2.ch.hks
    hc hRV (ck.nvm nvm) (SchedAct.ofCurKeep (SchedAct.ofCurRun hC) ck) (fun _ => rfl)) fun r hr => ?_
  obtain ⟨s3, a3⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  exact hr.2

set_option maxHeartbeats 16000000 in
/-- **`syscall` with `TRAP_SYSCALLS` set, from the start state with `CurRun`** (module docstring). -/
theorem syscall.syscall.trap.entD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) ≠ 0#u64 ∧
          obj.Tcb.reg st (L.curW s) s1 layout.reg.X8 ⦃ _x8 =>
            sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
              SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ RunVcpuInv st H.tcbs s2 ⦄ ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  have B := D.ch.blk
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  refine WP.spec_bind (WP.spec_and (syscall.fault_ip_set.chainDK _ D Pz hn)
    (curreg_set.keep layout.reg.FAULT_IP _ (by simp [layout.reg.FAULT_IP]) B)) ?_
  rintro s1 ⟨⟨⟨Ub1, hs1, D1, k1⟩, Pz1, h1⟩, c1, rv1⟩
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hx8⟩
  simp only [bne_iff_ne, ne_eq, hf0, not_false_eq_true, ite_true]
  refine WP.spec_bind hx8 ?_
  intro x8 hrest
  have hC1 : CurRun st s1 := hC.of_keep c1
  have nvm1 := c1.nvm nvm
  have ni1 : L.idleW s1 ≠ L.curW s1 := by rw [c1.1, c1.2.1]; exact ni
  have hrest' : sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
      L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s2 ⦄ := by
    refine WP.spec_mono (WP.spec_and (WP.spec_and hrest (sched.update_timestamp.curKeep hA a D1))
      (sched.update_timestamp.chainDK hA a D1)) ?_
    rintro ⟨s2, a2⟩ h2
    simp only [WP.uncurry'_pair] at h2
    obtain ⟨⟨⟨hb, Pz2, hRV2⟩, ck⟩, ⟨Ub2, hs2, D2, k2⟩⟩ := h2
    have C2 := hC1.of_keep ck
    have ni2 : L.idleW s2 ≠ L.curW s2 := by rw [ck.1, ck.2.1]; exact ni1
    exact ⟨hb, Pz2, CanBlock.ofCur D2.ch.sys D2.ch.blk C2 ni2, Runnable.ne_inactive (C2 ni2).2.1, hRV2⟩
  have KC := syscall.unknown_syscall_fault.chainKD hA a x8 D1
    (syscall.unknown_syscall_fault.hookOfR hA a x8 D1 hC1 nvm1 hrest')
  have KR := syscall.unknown_syscall_fault.curRun hA a x8 D1 hC1 nvm1 hrest'
  refine WP.spec_mono (WP.spec_and KC KR) fun r h => ?_
  obtain ⟨b, s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h
  obtain ⟨⟨Ac', Ub', hs, c, k⟩, hsa, hcr, hrv⟩ := h
  have SE : S1aStepEnt st H Cs OS U ia ie s' := S1aStepEnt.ofChain c.ch hU (k.trans k1)
  exact ⟨SE, hsa, hcr, hrv, Ac', Ub', fun x hx => hs1 (hs hx), c⟩

end Fl4ProofsA64.P1.W7.R.ST
