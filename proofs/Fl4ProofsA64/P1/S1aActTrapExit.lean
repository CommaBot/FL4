import Fl4ProofsA64.P1.S1aActTrap
import Fl4ProofsA64.P1.S1aActExh
import Fl4ProofsA64.P1.S1aActExitNS

/-!
P1 (aarch64, Wave 32 slot 1): **the `TRAP_SYSCALLS` branch of `syscall.syscall` from an entry state to an exit state**, both budgets.

* **`syscall.syscall.trap.exit`**: from `S1aEntryState`, `nvm` and the per-run facts (the prefix, `flags &&& TRAP_SYSCALLS ≠ 0`, the `X8` read,
  `update_timestamp ⦃ BudgetSuff ∧ SysPlace ∧ RunVcpuInv ⦄`) the run ends in `S1aExitState`: `trap.entD` with `S1aExitState.ofEntD`.
* **`syscall.syscall.trap.exh.exit`**: the same with an insufficient budget (`update_timestamp ⦃ ¬ BudgetSuff ⦄`): `syscall.budget_ok.exh`
  (S1aActExh) and `finish.entDK`, as `syscall.syscall.exh.exit`; the fault is not raised.

`CanBlock` and `stA cur ≠ TS_INACTIVE` are not per-run facts: `trap.entD` derives them from `CurRun`, `idle ≠ cur` and `update_timestamp`'s
`CurKeep`. **[V?]** no state with the flag set has a witness (`S2` has flags 0). Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv`.
No [S] / [W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 16000000 in
/-- **`syscall` with `TRAP_SYSCALLS` set, sufficient budget: entry state to exit state** (module docstring). -/
theorem syscall.syscall.trap.exit (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64}
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) ≠ 0#u64 ∧
          obj.Tcb.reg st (L.curW s) s1 layout.reg.X8 ⦃ _x8 =>
            sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
              SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ RunVcpuInv st H.tcbs s2 ⦄ ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.syscall.trap.entD hA a D Pz hC ni nvm hpre hU) fun r h => ?_
  obtain ⟨b, s', a'⟩ := r
  exact S1aExitState.ofEntD (by simpa using h)

set_option maxHeartbeats 16000000 in
/-- **`syscall` with `TRAP_SYSCALLS` set, insufficient budget: entry state to exit state** (module docstring). -/
theorem syscall.syscall.trap.exh.exit (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64}
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) ≠ 0#u64 ∧
          obj.Tcb.reg st (L.curW s) s1 layout.reg.X8 ⦃ _x8 =>
            sched.update_timestamp st ar s1 a ⦃ s2 a2 => ¬ BudgetSuff st ar s2 a2 ⦄ ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
  have q := D.ch.blk.1.choose_spec.choose_spec
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (syscall.fault_ip_set.chainDK _ D Pz hn)
    (reg_rw (Ω := H.omega) (s := s) (d := L.curW s) (r := layout.reg.FAULT_IP) (q.tcbs _ q.curT)
      (by simp [layout.reg.FAULT_IP])))
    (obj.Tcb.set_reg.wrK s _ layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) (q.tcbs _ q.curT)
      (by simp [layout.reg.FAULT_IP])))
    (syscall.fault_ip_set.osk (OS := OS) _ D)) ?_
  rintro s1 ⟨⟨⟨⟨⟨Ub1, hs1, D1, k1⟩, Pz1, h1⟩, w1⟩, K1, hK1, e1⟩, os1⟩
  have c1 : CurKeep st s s1 := CurKeep.ofReg q w1
  have f1 : RvSt st H.tcbs s s1 := by
    rw [e1]
    exact RvSt.wr_field q.tcbs q.curT (by rw [hK1]; simp [layout.reg.FAULT_IP]) (by rw [hK1]; simp [layout.reg.FAULT_IP])
      (by rw [hK1]; simp [layout.reg.FAULT_IP]) (by rw [hK1]; simp [layout.reg.FAULT_IP])
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hx8⟩
  simp only [bne_iff_ne, ne_eq, hf0, not_false_eq_true, ite_true]
  refine WP.spec_bind hx8 ?_
  intro x8 hrest
  unfold syscall.unknown_syscall_fault
  refine WP.spec_bind (show syscall.budget_ok st ar s1 a ⦃ b s3 _ => b = false ∧
      (∃ Ac3 : Set U64, ∃ Ub3, Ub3 ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac3 K Ty s3) ∧
      SchedAct st s3 ∧ RunVcpuInv st H.tcbs s3 ∧ L.ksb s3 = L.ksb s ⦄ from ?_) ?_
  · refine WP.spec_mono (syscall.budget_ok.exh hA a D1 Pz1 (hC.of_keep c1)
      (by rw [c1.1, c1.2.1]; exact ni) (hRV.rvSt f1) (by rw [c1.1, c1.2.2.2.2.1]; exact nvm) hrest) ?_
    rintro ⟨b, s3, a3⟩ h3
    simp only [WP.uncurry'_pair] at h3 ⊢
    obtain ⟨hb, ⟨Ac3, Ub3, hsub, D3⟩, hs3, hRV3, k3⟩ := h3
    exact ⟨hb, ⟨Ac3, Ub3, fun x hx => hs1 (hsub hx), D3⟩, hs3, hRV3, k3.trans k1⟩
  rintro ⟨b, s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨hb, ⟨Ac3, Ub3, -, D3⟩, hs3, hRV3, k3⟩ := h3
  subst hb
  simp only [Bool.false_eq_true, if_false]
  refine WP.spec_bind (finish.entDK (U := U) (s0 := s) hA a3 D3 hRV3 hs3 hU k3) ?_
  rintro ⟨s4, a4⟩ h4
  simp only [WP.uncurry'_pair] at h4
  obtain ⟨h4, Ac4, Ub4, -, c4⟩ := h4
  exact (WP.spec_ok _).2 ⟨⟨Ac4, Ub4, c4⟩, h4⟩

end Fl4ProofsA64.P1.W7.R.ST
