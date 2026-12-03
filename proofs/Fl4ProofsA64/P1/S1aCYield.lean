/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c5): **`Yield`** (frozen D4: one theorem per kernel function).

* **`syscall.handle_yield.s1a`**: S1aCBudget's `charge_budget.rpw` with the SC's head amount, then the current SC's
  `CONSUMED` word (QueueKeeps's `handle_yield.bxi`: `ring_bx`, `SCsOK.ringc`; a `DMD` step by S1aCSchedCtlC's
  `scw_dmd`), closed by `S1aStepR2K.ofRpPost`.

Named premises: [P] `P0.ArchTotal`. Per-state facts: those of `charge_budget.s1a`.
-/
import Fl4ProofsA64.P1.S1aCFault

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop} {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 8000000 in
/-- **`Yield` keeps the S1a step post** (module docstring). -/
theorem syscall.handle_yield.s1a (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h : BK s) (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    (hcb : CanBlock st H.tcbs Ac s (L.curW s)) (hRV : RunVcpuInv st H.tcbs s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    syscall.handle_yield st ar s a ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := by
  have h0 := B.ly.h0
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hS, hSg⟩ := id h
  have hcS : L.cscW s ∈ H.scs := hX.2.2.cur
  unfold syscall.handle_yield
  step with sched.cur_sc.spec as ⟨csc, ecsc⟩
  have e1 : csc = L.cscW s := ecsc
  subst e1
  step with obj.Sc.consumed.spec as ⟨i⟩
  step with sched.consumed.spec as ⟨i1⟩
  step as ⟨total, _⟩
  step with sporadic.head.spec as ⟨hd, ehd⟩
  refine WP.spec_bind (sched.charge_budget.rpw (Vc := Vc) hA a hd.amount false B Y h Pz I.del.sca I.ts hks
    I.del.vr hcsc hna hcA hcb hRV) ?_
  rintro ⟨s1, a1⟩ P1
  simp only [WP.uncurry'_pair] at P1 ⊢
  step with obj.Sc.set_consumed.spec as ⟨s2, e2⟩
  subst e2
  obtain ⟨⟨Q1, R1, h1⟩, hB1, hX1, hS1, hSg1⟩ := id P1.2.2.1
  have hW1 : RefillsWF st s1 (L.cscW s) (H.scBits (L.cscW s)) := hS1.wf hcS hcA
  obtain ⟨hP, hz⟩ := hX1.1.sc _ hcS
  have hal : Aligned (wa (L.cscW s) layout.sc.CONSUMED) := by
    obtain ⟨h8, -, -⟩ := sc_lo hP hz
    unfold Aligned; rw [sc_word_val hP hz (by simp [layout.sc.CONSUMED])]; simp [layout.sc.CONSUMED]; omega
  have w : WritesIn st s1 (L.wr s1 (wa (L.cscW s) layout.sc.CONSUMED) total)
      (fun b => InRing (L.cscW s) (H.scBits (L.cscW s)) b ∨ b = wa (L.cscW s) layout.sc.CONSUMED) :=
    (writesIn_wr hal).mono fun b hb => Or.inr hb
  have hS2 := SCsOK.ringc h1 hS1 hX1 hcS w hW1.wr_cons
  obtain ⟨h2, hB2, hX2, hSg2, -⟩ := ring_bx h1 hB1 hX1 hSg1 hcS w
  have b2 : BK (L.wr s1 (wa (L.cscW s) layout.sc.CONSUMED) total) := ⟨⟨Q1, R1, h2⟩, hB2, hX2, hS2, hSg2⟩
  have d2 : DMD st H Cs 0#u64 s1 (L.wr s1 (wa (L.cscW s) layout.sc.CONSUMED) total) :=
    scw_dmd P1.2.2.1 h0 P1.2.1 P1.1.vr hcS (by simp [layout.sc.CONSUMED]) (by simp [layout.sc.CONSUMED])
      ⟨by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED],
        by simp [layout.sc.CONSUMED], fun e => absurd e (by simp [layout.sc.CONSUMED])⟩
  exact S1aStepR2K.ofRpPost I (P1.dmdK Pz.heap Pz.os I.del.sca Pz.core0 I.del.vr hks
    (fun k hk => by rw [h0] at hk; cases hk) d2 b2).1 C Df R sep KC

end Fl4ProofsA64.P1.W7.R.ST
