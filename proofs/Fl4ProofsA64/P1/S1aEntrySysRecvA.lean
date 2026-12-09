/-
P1 (aarch64, A64-P1 entry composition, Wave 13 slot 1, stage 1b): **`syscall.syscall` (`fast = false`, i.e. `handle_syscall_general`) on the
`Recv` / `NBRecv` / `Wait` / `NBWait` arms**, `.chain` and `.ent`.

* `syscall.fault_ip_set.chainD`: the `FAULT_IP` register write at the head of `syscall` keeps the chain state with `DelIn` and the placement
  (the `RpWV.dmd` step of `handle_vcpu_fault`).
* `syscall.syscall.recv.chainD`: `FAULT_IP := NEXT_IP - 4`, the `TRAP_SYSCALLS` flag clear, `budget_ok.chainD`, `handle_recv.chainD` (S1aEntryRpWVF),
  `finish.chain`; `.chain` / `.ent` as `S1aEntryTop`.
Not here: `Yield` (`handle_yield.rpw` ends in `RpPost`, which lacks the `VKeep` that `DelIn` needs) and `ReplyRecv` (no chain-level `handle_invocation` / `after_invocation`).
Named premises: [P] `P0.ArchTotal`; per-run, nested `⦃ ⦄` facts about the states this very run reaches (as `S1aEntryRpWVH`); `.ent` additionally
[S] the run keeps `ksb`. No new [S] / [J] / [W]; no free `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryEntA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 16000000 in
/-- **The `FAULT_IP` register write keeps the chain state with `DelIn` and the placement** (`P` rides along). -/
theorem syscall.fault_ip_set.chainD {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (v : U64) {P : S → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hset : obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v ⦃ s3 => P s3 ⦄) :
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v ⦃ s3 => ∃ Ub3, Ub3 ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s3 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s3 extra slot ∧ P s3 ⦄ := by
  have I := D.I
  have B := D.ch.sys
  have Y := D.ch.sym
  have hb1 := D.ch.blk
  have hc0 := D.ch.hc0
  have hks := D.ch.hks
  have h0 := B.ly.h0
  have q := hb1.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q.curT
  refine WP.spec_mono (WP.spec_and (obj.Tcb.set_reg.wrK s _ layout.reg.FAULT_IP v (q.tcbs _ hct)
    (by simp [layout.reg.FAULT_IP])) hset) ?_
  rintro s3 ⟨⟨K, hK, e3⟩, hP⟩
  subst e3
  have hKb : K.val < 3328 := by
    have : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
    omega
  obtain ⟨h2, -, -⟩ := regW_all (K := K) (v := v) hb1 hct (by omega) hKb (by omega)
  have d2 : DMD st H Cs 0#u64 s (L.wr s (wa (L.curW s) K) v) :=
    DMD.ofFld 0#u64 hb1 h0 Y B.vr ((writesIn_wr (field_aligned (q.tcbs _ hct) (by omega) (by omega))).mono
      fun b e => ⟨_, hct, K, by omega, by omega, by omega, by unfold LvO; omega, by omega, by omega, by omega, e⟩)
  have hp : ∀ k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s x) 0#u64 k := fun k hk _ => by rw [h0] at hk; cases hk
  have W0 : RpWV st H Cs OS Vc ia ie Ac s s := RpWV.start B Y hb1
  obtain ⟨R3, k3⟩ := W0.1.dmdK I.del.heap I.del.os I.del.sca hc0 I.del.vr hks hp d2 h2
  have W3 := W0.dmd I hc0 hks hp d2 h2
  obtain ⟨Ub3, hs3, D3⟩ := S1aChainD.ofRpWV D W3 (IrqN.ofK I rfl R3.ksb I.irq k3)
  exact ⟨Ub3, hs3, D3, SysPlace.ofXfer Pz R3.sys.sys.stz.1.1.mdbS R3.xs R3.ksb, hP⟩

set_option maxHeartbeats 16000000 in
/-- **`syscall` (`fast = false`) on the `Recv` / `NBRecv` / `Wait` / `NBWait` arms maps a chain state with `DelIn` to a chain state** (module docstring).
The premise is the run's own: after the register read and the `FAULT_IP` write the `TRAP_SYSCALLS` flag is clear, and at the state after
`update_timestamp` the budget suffices, the placement and `handle_recv`'s facts hold, and `handle_recv` keeps `RunVcpuInv`. -/
theorem syscall.syscall.recv.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧
            RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
            syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  have hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait,
        fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  refine WP.spec_bind (syscall.fault_ip_set.chainD _ D Pz hn) ?_
  rintro s1 ⟨Ub1, hs1, D1, Pz1, h1⟩
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hrest⟩
  simp only [lift, bind_ok, hf0, bne_self_eq_false, if_false, hmm.1, hmm.2]
  refine WP.spec_bind (syscall.budget_ok.chainD hA a D1 hrest) ?_
  rintro ⟨b, s2, a2⟩ ⟨hb, Ub2, hs2, D2, Pz2, hc, hrun, h3, hRV, hvm, hhi⟩
  subst hb
  have hd : syscall.dispatch_syscall st ar s2 a2 number ⦃ s3 a3 => ∃ Ac3, ∃ Ub3, Ub3 ⊆ Ub2 ∧
      S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac3 K Ty s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
    unfold syscall.dispatch_syscall
    step with sched.cur_thread.spec as ⟨t2, e2⟩
    step with obj.Tcb.reg.spec as ⟨cptr⟩
    step with obj.Tcb.reg.spec as ⟨reply⟩
    have key : syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 a3 => ∃ Ac3, ∃ Ub3, Ub3 ⊆ Ub2 ∧
        S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac3 K Ty s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ :=
      WP.spec_mono (WP.spec_and (syscall.handle_recv.chainD hA a2 blk rep D2 Pz2 hc hrun h3 hRV hvm) hhi) fun r h => by
        obtain ⟨s3, a3⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        obtain ⟨⟨Ac3, Ub3, hs3, D3⟩, hR⟩ := h
        exact ⟨Ac3, Ub3, hs3, D3, hR⟩
    rcases hnum with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
        fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait]
      exact key
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind hd ?_
  rintro ⟨s3, a3⟩ ⟨Ac3, Ub3, hs3, D3, hRV3⟩
  refine WP.spec_bind (syscall.finish.chain hA a3 D3 hRV3) ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr
  obtain ⟨Ac', Ub', hs, c⟩ := hr
  exact (WP.spec_ok _).2 ⟨Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hs hx))), c⟩

set_option maxHeartbeats 16000000 in
/-- **The `Recv`-arm `syscall`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on `syscall.syscall.recv.chain`; [S] the run keeps `ksb`). -/
theorem syscall.syscall.recv.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧
            RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
            syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.syscall st ar s a number false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.syscall.recv.chain hA a hnum D Pz hpre) hksb) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
