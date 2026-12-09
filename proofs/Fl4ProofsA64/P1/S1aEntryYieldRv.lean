/-
P1 (aarch64, A64-P1 Wave-22 slot 3): **`handle_yield` keeps every thread's `STATE` and `RUN_VCPU` words**, so the `Yield` entry needs no
per-run `RunVcpuInv` fact after `handle_yield`.

`handle_yield` is `charge_budget … false` between two reads and the SC's `CONSUMED` write. Without a timeout fault it writes only the refill ring and
`CONSUMED` of the current SC, node words, and the scheduler links of `append` / `postpone` / `reschedule_required`: every TCB field outside the link
offsets is kept. `VKeep` (the post of `handle_yield.sw`) keeps `RUN_VCPU` but not `STATE`; the frame of `charge_budget` comes from the one walk,
`charge_budget.dmdFld` (`S1aEntrySysYieldA`).
* `syscall.handle_yield.fld`: the same frame for `handle_yield`.
* **`sched.charge_budget.rvSt`**, **`syscall.handle_yield.rvSt`**: both are `RvSt` steps, at any state with the invariants.
* **`syscall.syscall.yield.entK'`**: `yield.entK` without the premise `handle_yield … ⦃ RunVcpuInv ⦄`, by `RunVcpuInv.rvSt` at the state's own chain
  (`fault_ip_set.chainDK`, `update_timestamp.chainDK`).
Named premises: [P] `P0.ArchTotal`; the other per-run facts of `yield.entK`, unchanged. No new [S]/[J]/[W]; no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbGen

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **`charge_budget` without a timeout fault keeps every thread's `STATE` and `RUN_VCPU` words.** -/
theorem sched.charge_budget.rvSt (hA : P0.ArchTotal ar) {s : S} (a : A) (used : U64) (h : BK s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac) :
    sched.charge_budget st ar s a used false ⦃ s' _ => RvSt st H.tcbs s s' ⦄ :=
  WP.spec_mono (WP.spec_and
    (sched.charge_budget.dmdFld hA a used h B.ly.h0 Y B.vr (fun _ => hcsc) hna hcA (F := 3328#u64) (by simp) (by simp)
      (by simp) (by simp))
    (sched.charge_budget.dmdFld hA a used h B.ly.h0 Y B.vr (fun _ => hcsc) hna hcA (F := 3672#u64) (by simp) (by simp)
      (by simp) (by simp)))
    fun r f => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at f ⊢
      exact fun y hy => ⟨by rw [stA_eq]; exact f.1.2.2 y hy, f.2.2.2 y hy⟩

set_option maxHeartbeats 8000000 in
/-- **`handle_yield` keeps those fields.** -/
theorem syscall.handle_yield.fld (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    {F : U64} (hF : F.val < 4096) (hF8 : F.val % 8 = 0)
    (hFl : F.val ≠ 3480 ∧ F.val ≠ 3488 ∧ F.val ≠ 3496 ∧ F.val ≠ 3504) (hFq : F.val ≠ 3592) :
    syscall.handle_yield st ar s a ⦃ s' _ => ∀ y ∈ H.tcbs, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ := by
  obtain ⟨⟨Q, R, q⟩, -, hX, -, -⟩ := id h
  have hcS : L.cscW s ∈ H.scs := hX.2.2.cur
  obtain ⟨hP, hz⟩ := hX.1.sc _ hcS
  unfold syscall.handle_yield
  step with sched.cur_sc.spec as ⟨csc, ecsc⟩
  have e1 : csc = L.cscW s := ecsc
  subst e1
  step with obj.Sc.consumed.spec as ⟨i⟩
  step with sched.consumed.spec as ⟨i1⟩
  step as ⟨total, _⟩
  step with sporadic.head.spec as ⟨hd, ehd⟩
  refine WP.spec_bind (sched.charge_budget.dmdFld hA a hd.amount h B.ly.h0 Y B.vr (fun _ => hcsc) hna hcA hF hF8 hFl hFq) ?_
  rintro ⟨s1, a1⟩ P1
  simp only [WP.uncurry'_pair] at P1 ⊢
  have fr1 := P1.2.2
  step with obj.Sc.set_consumed.spec as ⟨s2, e2⟩
  subst e2
  intro y hy
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hal : Aligned (wa (L.cscW s) layout.sc.CONSUMED) := by
    unfold Aligned; rw [hv]; simp [layout.sc.CONSUMED]; omega
  have inC : InSC (L.cscW s) (H.scBits (L.cscW s)) (wa (L.cscW s) layout.sc.CONSUMED) :=
    ⟨by rw [hv]; simp, by rw [hv]; simp [layout.sc.CONSUMED]; omega⟩
  have hfa := field_aligned (q.tcbs y hy) hF hF8
  refine (L.mem_wr_ne hal hfa fun e => ?_).trans (fr1 y hy)
  have e' : wa y F = wa (L.cscW s) layout.sc.CONSUMED := (UScalar.eq_of_val_eq e).symm
  exact out_ne_field (q.omega _ (hX.1.scW _ hcS _ hfa (by rw [e']; exact inC))) hy (q.tcbs y hy) hF rfl

/-- **`handle_yield` keeps every thread's `STATE` and `RUN_VCPU` words.** -/
theorem syscall.handle_yield.rvSt (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac) :
    syscall.handle_yield st ar s a ⦃ s' _ => RvSt st H.tcbs s s' ⦄ :=
  WP.spec_mono (WP.spec_and
    (syscall.handle_yield.fld hA a h B Y hcsc hna hcA (F := 3328#u64) (by simp) (by simp) (by simp) (by simp))
    (syscall.handle_yield.fld hA a h B Y hcsc hna hcA (F := 3672#u64) (by simp) (by simp) (by simp) (by simp)))
    fun r f => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at f ⊢
      exact fun y hy => ⟨by rw [stA_eq]; exact f.1 y hy, f.2 y hy⟩

/-- **The `Yield` arm without the per-run `RunVcpuInv` fact after `handle_yield`** (`yield.entK`, that premise derived). -/
theorem syscall.syscall.yield.entK' (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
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
            RunVcpuInv st H.tcbs s2 ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ := by
  refine syscall.syscall.yield.entK hA a D Pz (WP.spec_mono hpre fun next hn => ?_) hU
  refine WP.spec_mono (syscall.fault_ip_set.chainDK _ D Pz hn) ?_
  rintro s1 ⟨⟨Ub1, -, D1, -⟩, -, h1⟩
  refine WP.spec_mono h1 fun f hf => ⟨hf.1, ?_⟩
  refine WP.spec_mono (WP.spec_and (sched.update_timestamp.chainDK hA a D1) hf.2) fun r h => ?_
  obtain ⟨s2, a2⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨Ub2, -, D2, -⟩, hb, Pz2, hcsc, hna, hcA, hcb, hRV⟩ := h
  refine ⟨hb, Pz2, hcsc, hna, hcA, hcb, hRV, ?_⟩
  refine WP.spec_mono (syscall.handle_yield.rvSt hA a2 D2.ch.blk D2.ch.sys D2.ch.sym hcsc hna hcA) fun r f => ?_
  obtain ⟨s3, a3⟩ := r
  simp only [WP.uncurry'_pair] at f ⊢
  exact hRV.rvSt f

end Fl4ProofsA64.P1.W7.R.ST
