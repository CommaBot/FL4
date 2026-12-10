import Fl4ProofsA64.P1.S1aActRv
import Fl4ProofsA64.P1.S1aEntrySysYieldA

/-!
P1 (aarch64, A64-P1 Wave-29 slot 1): **the `Yield` entry with the exit chain** (`yield.entD`).

* **`syscall.syscall.yield.entD`**: `yield.entC`'s conclusion (`S1aStepEnt ∧ SchedAct ∧ CurRun ∧ RunVcpuInv`) together with the chain and `DelIn` at the exit
  (`∃ Ac' Ub', Ub' ⊆ Ub ∧ S1aChainD … s'`, `yield.chainD`: the W29 middle-file sibling of `yield.chain` over `finish.chainKD`). The two are joined by
  `WP.spec_and`; `yield.chainD`'s per-run premise (the facts at the state after `update_timestamp`, and that `handle_yield` keeps `RunVcpuInv`)
  is derived from `entC`'s own premise exactly as `entC` does (`prefix.addRv`, `prefix.addKeep`, `CanBlock.ofCur`, `handle_yield.rvSt`).

**Premises**: those of `yield.entC` ([P] `P0.ArchTotal`, [J] `RunVcpuInv`, the clock and flag facts). No `[S]`.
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
/-- **The `Yield` entry with the chain and `DelIn` at the exit** (module docstring). -/
theorem syscall.syscall.yield.entD (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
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
  exact WP.spec_mono (WP.spec_and (syscall.syscall.yield.entC hA a D Pz hU hC ni hRV hpre)
    (syscall.syscall.yield.chainD hA a D Pz hP)) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h

end Fl4ProofsA64.P1.W7.R.ST
