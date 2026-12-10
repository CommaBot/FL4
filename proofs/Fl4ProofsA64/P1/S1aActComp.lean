import Fl4ProofsA64.P1.S1aActPrim2
import Fl4ProofsA64.P1.S1aEntrySysYieldA

/-!
P1 (aarch64, A64-P1 Wave-25 slot 4): **`SchedAct` through `charge_budget`** (the composite step whose middle breaks the invariant and
`reschedule_required` restores it).

* **`sched.charge_budget.schedAct`** (`can_timeout_fault = false`, the `Yield` path): `SchedAct s → charge_budget ⦃ SchedAct ⦄`, with the hypotheses of
  `sched.charge_budget.dmdFld` (S1aEntrySysYieldA) plus `SchedAct s`. If the current thread is schedulable the call ends with
  `end_timeslice; reschedule_required; set_reprogram`: the invariants after `end_timeslice` (`.dmdFld`'s `BK`) feed
  `reschedule_required.schedAct` (action `1`), and `SchedAct.wrReprogram` carries it over the `REPROGRAM` write. Otherwise the call is the ring / SC `CONSUMED`
  writes and the node `CONSUMED` write only (`ring_bx`, `node_bx` keep the action, current and idle words and every thread's `STATE` / `IN_QUEUES`),
  so the key is unchanged.
* (W27) The walk up to `is_schedulable` is `sched.charge_budget.part1` (S1aEntrySysYieldA); the former 60-line copy is gone.

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 8000000 in
/-- **`charge_budget` without a timeout fault keeps `SchedAct`** (module docstring). -/
theorem sched.charge_budget.schedAct (hA : P0.ArchTotal ar) {s : S} (a : A) (used : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (hcsc : Runnable (L.mem s (stA (L.curW s))) →
      L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac) (hs : SchedAct st s) :
    sched.charge_budget st ar s a used false ⦃ s' _ => SchedAct st s' ⦄ := by
  have hcT0 : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  refine sched.charge_budget.part1 (Φ := fun s' _ => SchedAct st s') (F := 3328#u64) hA a used false h h0 Y VR hcA
    (by simp) (by simp) fun s3 b3 d ea ec ecs f fr => ?_
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e2 : ct = L.curW s3 := ct_post
  subst e2
  step with sched.is_schedulable.spec' as ⟨b1, b1_post⟩
  split
  · rename_i hb1
    obtain ⟨hrun, hbd, hrl, hrm⟩ := b1_post hb1
    have hcT : L.curW s ∈ H.tcbs := hcT0
    have esc : L.mem s3 (scA (L.curW s3)) = L.mem s (scA (L.curW s)) := by
      rw [ec, (f _ hcT).1]
    have est : L.mem s3 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := (f _ hcT).2.1
    have hrunS : Runnable (L.mem s (stA (L.curW s))) := by
      have e := hrun
      rw [ec, est] at e
      exact e
    have hc : CurOK st H.tcbs s3 :=
      { run := hrun, bnd := hbd, rel := hrl, rmx := hrm
        csc := by rw [ecs, esc]; exact hcsc hrunS (by rw [← esc]; exact hbd)
        act := by rw [ea, ec]; exact hna }
    refine WP.spec_bind (sched.end_timeslice.dmdFld hA a b3 h0 d.sym d.vr hc (F := 3328#u64) (by simp) (by simp)
      (by simp) (by simp)) ?_
    rintro ⟨s4, a1⟩ P4
    simp only [WP.uncurry'_pair] at P4
    try simp only [WP.uncurry'_pair]
    obtain ⟨d4, b4, -⟩ := P4
    obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := id b4
    refine WP.spec_bind (WP.spec_and (sched.reschedule_required.sch s4 Q4 R4 h4 hB4 hSg4)
      (sched.reschedule_required.schedAct s4 Q4 R4 h4 hB4 hSg4)) ?_
    rintro s5 ⟨⟨⟨⟨Q5, R5, h5⟩, hB5, f5⟩, -, -, -⟩, hs5⟩
    refine WP.spec_bind (sched.set_reprogram.spec s5) fun s6 e6 => ?_
    subst e6
    refine (WP.spec_ok _).2 ?_
    exact hs5.wrReprogram h5.tcbs h5.curT (h5.nodes _ h5.cur) (h5.nodes _ h5.cur)
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    refine hs.ofKey ?_
    have ei3 : L.idleW s3 = L.idleW s := d.idle
    simp only [ActKey, Prod.mk.injEq]
    refine ⟨ea, ec, ei3, ?_, ?_⟩
    · rw [ec]; exact (f _ hcT0).2.1
    · rw [ec]; exact (f _ hcT0).2.2

/-- **`handle_yield` keeps `SchedAct`** (`charge_budget false` by `.schedAct`, then the SC's `CONSUMED` write: a word of an SC, outside every TCB and node). -/
theorem syscall.handle_yield.schedAct (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac) (hs : SchedAct st s) :
    syscall.handle_yield st ar s a ⦃ s' _ => SchedAct st s' ⦄ := by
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
  refine WP.spec_bind (WP.spec_and
    (sched.charge_budget.schedAct hA a hd.amount h B.ly.h0 Y B.vr (fun _ => hcsc) hna hcA hs)
    (sched.charge_budget.dmdFld hA a hd.amount h B.ly.h0 Y B.vr (fun _ => hcsc) hna hcA (F := 3328#u64) (by simp)
      (by simp) (by simp) (by simp))) ?_
  rintro ⟨s1, a1⟩ ⟨hs1, d1, b1, -⟩
  simp only [WP.uncurry'_pair] at hs1 b1 ⊢
  step with obj.Sc.set_consumed.spec as ⟨s2, e2⟩
  subst e2
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hal : Aligned (wa (L.cscW s) layout.sc.CONSUMED) := by
    unfold Aligned; rw [hv]; simp [layout.sc.CONSUMED]; omega
  have inC : InSC (L.cscW s) (H.scBits (L.cscW s)) (wa (L.cscW s) layout.sc.CONSUMED) :=
    ⟨by rw [hv]; simp, by rw [hv]; simp [layout.sc.CONSUMED]; omega⟩
  obtain ⟨⟨Q1, R1, h1⟩, -, -, -, -⟩ := id b1
  exact hs1.wrOut h1.tcbs h1.curT (h1.nodes _ h1.cur) h1.cur (h1.omega _ (hX.1.scW _ hcS _ hal inC))

end Fl4ProofsA64.P1.W7.R.ST
