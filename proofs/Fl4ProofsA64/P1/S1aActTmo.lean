import Fl4ProofsA64.P1.S1aActComp

/-!
P1 (aarch64, A64-P1 Wave-26 slot 4): **`SchedAct` through `charge_budget` with either value of `can_timeout_fault`** (so the timeout
path of `end_timeslice` / `check_budget` too).

* `sched.charge_budget.part1` (W27: now in S1aEntrySysYieldA, with a TCB word `F`) is used here at `F = 3672` (`RUN_VCPU`).
* **`sched.charge_budget.schedActT`**: `SchedAct s → charge_budget cto ⦃ SchedAct ⦄`, with the hypotheses of `sched.charge_budget.rpwC`
  plus `SchedAct s`. If the current thread is schedulable, `end_timeslice` (including `handle_timeout`) need not keep `SchedAct`: only its
  invariants are used (`end_timeslice.rpw`), because the `reschedule_required` that follows establishes it.

Premises: those of `sched.charge_budget.rpwC`, among them [J] `RunVcpuInv`. No new one.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Ac : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 8000000 in
/-- **`charge_budget` keeps `SchedAct`, with or without a timeout fault** (module docstring). -/
theorem sched.charge_budget.schedActT (hA : P0.ArchTotal ar) {Vc' Ub' Pt' : Set U64} {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (a : A) (used : U64) (cto : Bool)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt')
    (hcsc : Runnable (L.mem s (stA (L.curW s))) →
      L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    (hcb : Runnable (L.mem s (stA (L.curW s))) → CanBlock st H.tcbs Ac s (L.curW s))
    (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s) :
    sched.charge_budget st ar s a used cto ⦃ s' _ => SchedAct st s' ⦄ := by
  have h0 := B.ly.h0
  have hcT : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  refine sched.charge_budget.part1 (Φ := fun s' _ => SchedAct st s') (F := 3672#u64) hA a used cto h h0 Y B.vr hcA
    (by simp) (by simp) fun s3 b3 d ea ec ecs f rv => ?_
  have R0 : RpW st H Cs OS ∅ ia ie Ac s s := RpW.start B Y h
  have R3 : RpW st H Cs OS ∅ ia ie Ac s s3 :=
    (R0.dmdK Pz.heap Pz.os hSA Pz.core0 hvr hks (fun k hk => by rw [h0] at hk; cases hk) d b3).1
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e2 : ct = L.curW s3 := ct_post
  subst e2
  step with sched.is_schedulable.spec' as ⟨b1, b1_post⟩
  split
  · rename_i hb1
    obtain ⟨hrun, hbd, hrl, hrm⟩ := b1_post hb1
    have esc : L.mem s3 (scA (L.curW s3)) = L.mem s (scA (L.curW s)) := by rw [ec, (f _ hcT).1]
    have est : L.mem s3 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := (f _ hcT).2.1
    have hrunS : Runnable (L.mem s (stA (L.curW s))) := by
      have e := hrun
      rw [ec, est] at e
      exact e
    have hc : CurOK st H.tcbs s3 :=
      { run := hrun, bnd := hbd, rel := hrl, rmx := hrm
        csc := by rw [ecs, esc]; exact hcsc hrunS (by rw [← esc]; exact hbd)
        act := by rw [ea, ec]; exact hna }
    have hcb := hcb hrunS
    have eq' : L.mem s3 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := (f _ hcT).2.2
    have hcb3 : CanBlock st H.tcbs Ac s3 (L.curW s3) := by
      rw [ec]
      exact
        { mem := hcb.mem, nb := by rw [est]; exact hcb.nb, nrp := by rw [est]; exact hcb.nrp
          nq := by rw [eq']; exact hcb.nq, nr := by rw [eq']; exact hcb.nr
          na := by rw [ea]; exact hcb.na, ni := by rw [d.idle]; exact hcb.ni
          ac := by rw [(f _ hcT).1]; exact hcb.ac }
    have hRV3 : RunVcpuInv st H.tcbs s3 := hRV.keep (fun y hy => (f y hy).2.1) rv
    refine WP.spec_bind (sched.end_timeslice.rpw hA a cto R3 Pz hSA hTS hks hvr hc hcb3 hRV3) ?_
    rintro ⟨s4, a1⟩ P4
    simp only [WP.uncurry'_pair] at P4
    try simp only [WP.uncurry'_pair]
    obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := id P4.2.2.1
    refine WP.spec_bind (WP.spec_and (sched.reschedule_required.sch s4 Q4 R4 h4 hB4 hSg4)
      (sched.reschedule_required.schedAct s4 Q4 R4 h4 hB4 hSg4)) ?_
    rintro s5 ⟨⟨⟨⟨Q5, R5, h5⟩, hB5, f5⟩, -, -, -⟩, hs5⟩
    refine WP.spec_bind (sched.set_reprogram.spec s5) fun s6 e6 => ?_
    subst e6
    refine (WP.spec_ok _).2 ?_
    exact hs5.wrReprogram h5.tcbs h5.curT (h5.nodes _ h5.cur) (h5.nodes _ h5.cur)
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    refine hs.ofKey ?_
    simp only [ActKey, Prod.mk.injEq]
    refine ⟨ea, ec, d.idle, ?_, ?_⟩
    · rw [ec]; exact (f _ hcT).2.1
    · rw [ec]; exact (f _ hcT).2.2

end Fl4ProofsA64.P1.W7.R.ST
