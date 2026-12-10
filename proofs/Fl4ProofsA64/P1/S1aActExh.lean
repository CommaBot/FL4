import Fl4ProofsA64.P1.S1aActTmo
import Fl4ProofsA64.P1.S1aActTmoTail
import Fl4ProofsA64.P1.S1aActEntNS
import Fl4ProofsA64.P1.S1aActClose

/-!
P1 (aarch64, Wave 31 slot 1): **the syscall entry with an insufficient budget.** `syscall::syscall` dispatches nothing when
`budget_ok` is false (it only runs `finish`), so on that branch no arm condition is needed.

* **`sched.check_budget_restart.exh`**: without `BudgetSuff` it charges the budget (timeout fault included) and returns false
  with `RpPI`, `SchedAct` and [J] `RunVcpuInv`.
* **`syscall.syscall.exh.exit`**: from `S1aEntryState`, **any syscall number in range** ends in `S1aExitState` when the
  budget is insufficient after `update_timestamp`. Branch conditions: the flags word clear, the caller not in
  `TS_RUNNING_VM`.

All of `.exit`'s premises hold at `S2` with an empty budget (`s2_exh`, S1aActExhS2). Premises: [P] `P0.ArchTotal`;
[J] `RunVcpuInv`. No [S] / [W].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- **A `DMD p` step keeps `RpPI`.** -/
theorem RpPI.dmd {p : U64} {s0 s s' : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (P : RpPI st H Cs OS Vc ia ie Ac s0 s)
    (hp : ∀ k, H p = some k → ¬ (ia ≤ p.val ∧ p.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (d : DMD st H Cs p s s') (b : BK s') : RpPI st H Cs OS Vc ia ie Ac s0 s' :=
  have R := RpPost.dmdK P.1 I.del.heap I.del.os I.del.sca hc0 I.del.vr hks hp d b
  ⟨R.1, P.2.1.trans (VKeep.dmdS I P.2.1 P.1.2.2.1 d), IrqN.ofK I P.1.2.2.2.2.1.1.1 d.w.1 P.2.2 R.2⟩

/-- **The append / postpone block keeps every TCB field outside the queue words** (`end_timeslice.dmdFld`'s). -/
theorem end_suff.fldF (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s) (hc : CurOK st H.tcbs s)
    {F : U64} (hF : F.val < 4096) (hF8 : F.val % 8 = 0)
    (hFl : F.val ≠ 3480 ∧ F.val ≠ 3488 ∧ F.val ≠ 3496 ∧ F.val ≠ 3504) (hFq : F.val ≠ 3592) :
    (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ =>
        ∀ y ∈ H.tcbs, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ := by
  obtain ⟨⟨Q, R, q⟩, -, hX, -, hSg⟩ := id h
  have hcT : L.curW s ∈ H.tcbs := q.curT
  obtain ⟨hSc, htc, hcore⟩ := hX.2.2.bound (L.curW s) hcT hc.bnd
  rw [← hc.csc] at hSc htc hcore
  have hco : OutsideObjs st H.tcbs Cs s (scCoreA (L.cscW s)) :=
    q.omega _ ((objs_omega hX.1 hSg.sub).2 _ hSc).2.1
  have P : (do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ =>
      ∀ y ∈ H.tcbs, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ :=
    WP.spec_bind (sched.postpone.fld s _ Q R q (by rw [htc]; exact hcT) (by rw [htc]; exact hc.rel) hco hcore
      hF hF8 hFl hFq) fun s1 f1 => by simp only [WP.spec_ok, WP.uncurry'_pair]; exact f1
  have Ap : (do let s1 ← sched.append st s (L.curW s); ok (s1, a)) ⦃ s' _ =>
      ∀ y ∈ H.tcbs, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ :=
    WP.spec_bind (sched.append.fld s _ q hcT hF hF8 hFl hFq) fun s1 f1 => by
      simp only [WP.spec_ok, WP.uncurry'_pair]; exact f1
  step with sporadic.ready.spec as ⟨b⟩
  split
  · step with sporadic.sufficient.ok (st := st) hA as ⟨b1⟩
    split
    · exact Ap
    · exact P
  · exact P

/-- **The append / postpone block keeps the current thread** (`append.sch`, `postpone.allF`). -/
theorem end_suff.cur (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s) (hc : CurOK st H.tcbs s) (hcA : L.cscW s ∈ Ac) :
    (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ => L.curW s' = L.curW s ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, -, hSg⟩ := id h
  have hcT : L.curW s ∈ H.tcbs := q.curT
  obtain ⟨hSc, htc, hcore⟩ := hX.2.2.bound (L.curW s) hcT hc.bnd
  rw [← hc.csc] at hSc htc hcore
  have hco : OutsideObjs st H.tcbs Cs s (scCoreA (L.cscW s)) :=
    q.omega _ ((objs_omega hX.1 hSg.sub).2 _ hSc).2.1
  have hba : L.mem s (scA (L.curW s)) ∈ Ac := hc.csc ▸ hcA
  have P : (do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ => L.curW s' = L.curW s ⦄ :=
    WP.spec_bind (sched.postpone.allF s _ Q R q (by rw [htc]; exact hcT) hB hX hSg (by rw [htc]; exact hc.rel) hco hcore
      (by rw [htc]; exact hc.run) (by rw [htc]; exact hc.act) (by rw [htc]; exact hc.bnd) (by rw [htc]; exact hba))
      fun s1 f1 => by
        obtain ⟨-, -, -, -, -, -, -, -, ec, -⟩ := f1
        simp only [WP.spec_ok, WP.uncurry'_pair]; exact ec
  have Ap : (do let s1 ← sched.append st s (L.curW s); ok (s1, a)) ⦃ s' _ => L.curW s' = L.curW s ⦄ :=
    WP.spec_bind (sched.append.sch s _ Q R q hB hSg hcT (fun _ => hc.rel) (fun _ => hc.run) (fun _ => hc.bnd)
      (fun _ => hba)) fun s1 f1 => by
      obtain ⟨-, -, ec, -⟩ := f1
      simp only [WP.spec_ok, WP.uncurry'_pair]; exact ec
  step with sporadic.ready.spec as ⟨b⟩
  split
  · step with sporadic.sufficient.ok (st := st) hA as ⟨b1⟩
    split
    · exact Ap
    · exact P
  · exact P

set_option maxHeartbeats 8000000 in
/-- **`end_timeslice`, timeout fault included** (`handle_timeout.rpwv` / `.schedRvXWC` on the fault branch). -/
theorem sched.end_timeslice.exh (hA : P0.ArchTotal ar) {s0 s : S} (a : A) (cto : Bool)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (W : RpWV st H Cs OS Vc ia ie Ac s0 s) (ir : IrqN st (L.ksb s) s)
    (hc : CurOK st H.tcbs s) (hcA : L.cscW s ∈ Ac) (hRV : RunVcpuInv st H.tcbs s)
    (hcb : CanBlock st H.tcbs Ac s (L.curW s)) (hs : SchedAct st s) :
    sched.end_timeslice st ar s a cto ⦃ s' _ => RpPI st H Cs OS Vc ia ie Ac s0 s' ∧
      RunVcpuInv st H.tcbs s' ∧ L.curW s' = L.curW s ⦄ := by
  have R := W.1
  have h0 := R.sys.ly.h0
  have E : (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ =>
        RpPI st H Cs OS Vc ia ie Ac s0 s' ∧
        RunVcpuInv st H.tcbs s' ∧ L.curW s' = L.curW s ⦄ := by
    refine WP.spec_mono (WP.spec_and (WP.spec_and (end_suff.dmd hA 0#u64 a R.blk h0 R.sym R.sys.vr hc)
      (end_suff.cur hA a R.blk hc hcA))
      (WP.spec_and (end_suff.fldF hA a R.blk hc (F := 3328#u64) (by simp) (by simp) (by simp) (by simp))
        (end_suff.fldF hA a R.blk hc (F := 3672#u64) (by simp) (by simp) (by simp) (by simp)))) fun r d => ?_
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at d ⊢
    obtain ⟨⟨⟨d, b⟩, ec⟩, f1, f2⟩ := d
    exact ⟨RpPI.dmd I hc0 hks ⟨R.post, W.2, ir⟩ (fun k hk => by rw [h0] at hk; cases hk) d b,
      hRV.keep (fun y hy => by rw [stA_eq]; exact f1 y hy) f2, ec⟩
  unfold sched.end_timeslice
  step with sched.cur_sc.spec as ⟨sc, sc_post⟩
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e1 : sc = L.cscW s := sc_post
  have e2 : ct = L.curW s := ct_post
  subst e1 e2
  step with sporadic.is_round_robin.spec as ⟨rr⟩
  step with obj.Tcb.state.spec as ⟨ts, ts_post⟩
  refine WP.spec_bind (Pₘ := fun v => v = true → L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) ?_ fun valid hv => ?_
  · split
    · rename_i hne
      exact WP.spec_mono (P0.faults.valid_timeout_handler.p0 st s _ L.total) fun _ _ _ => by
        rw [← ts_post]; intro hst; rw [hst] at hne; simp at hne
    · simp
  split
  · split
    · exact E
    · split
      · step with P0.obj.Sc.badge.p0 st _ s L.total as ⟨badge⟩
        have hvm := hv (by simp_all)
        refine WP.spec_mono (WP.spec_and
          (faults.handle_timeout.rpwv hA a (L.curW s) _ Pz W I hks ir hcb
            (fun e => not_runnable_inactive (e ▸ hc.run)) hRV)
          (faults.handle_timeout.schedRvXWC hA a (L.curW s) _ Pz R I hks hcb hRV hvm hs (fun _ => rfl)))
          fun r h => ?_
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        exact ⟨h.1, h.2.2.1, h.2.2.2⟩
      · exact E
  · exact E

set_option maxHeartbeats 16000000 in
/-- **`charge_budget`, timeout fault included** (over the walk `charge_budget.part1`). -/
theorem sched.charge_budget.exh (hA : P0.ArchTotal ar) {s : S} (a : A) (used : U64) (cto : Bool)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac) (hRV : RunVcpuInv st H.tcbs s) (hc0 : 0#u64 ∈ Cs)
    (hcb : CanBlock st H.tcbs Ac s (L.curW s)) (hs : SchedAct st s) :
    sched.charge_budget st ar s a used cto ⦃ s' _ => RpPI st H Cs OS Vc ia ie Ac s s' ∧
      RunVcpuInv st H.tcbs s' ∧ L.curW s' = L.curW s ⦄ := by
  have h0 := B.ly.h0
  have hcT : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  have hp0 : ∀ {s1 : S} k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s1 x) 0#u64 k := fun k hk => by rw [h0] at hk; cases hk
  have W0 : RpWV st H Cs OS Vc ia ie Ac s s := RpWV.start B Y h
  have P0' : RpPI st H Cs OS Vc ia ie Ac s s := ⟨W0.1.post, W0.2, I.irq⟩
  refine sched.charge_budget.part1 (Φ := fun s' _ => RpPI st H Cs OS Vc ia ie Ac s s' ∧
      RunVcpuInv st H.tcbs s' ∧ L.curW s' = L.curW s)
    (F := 3672#u64) hA a used cto h h0 Y B.vr hcA (by simp) (by simp) fun s3 b3 d ea ec ecs f rv => ?_
  have P3 := RpPI.dmd I hc0 hks P0' hp0 d b3
  obtain ⟨R3, -⟩ := W0.1.dmdK I.del.heap I.del.os I.del.sca hc0 I.del.vr hks hp0 d b3
  have V3 : RpWV st H Cs OS Vc ia ie Ac s s3 := ⟨R3, VKeep.dmdS I (VKeep.refl s) h d⟩
  have hRV3 : RunVcpuInv st H.tcbs s3 := hRV.keep (fun y hy => (f y hy).2.1) rv
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e2 : ct = L.curW s3 := ct_post
  subst e2
  step with sched.is_schedulable.spec' as ⟨b1, b1_post⟩
  split
  · rename_i hb1
    obtain ⟨hrun, hbd, hrl, hrm⟩ := b1_post hb1
    have esc : L.mem s3 (scA (L.curW s3)) = L.mem s (scA (L.curW s)) := by rw [ec, (f _ hcT).1]
    have hc : CurOK st H.tcbs s3 :=
      { run := hrun, bnd := hbd, rel := hrl, rmx := hrm
        csc := by rw [ecs, esc]; exact hcsc (by rw [← esc]; exact hbd)
        act := by rw [ea, ec]; exact hna }
    have est : L.mem s3 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := (f _ hcT).2.1
    have eq' : L.mem s3 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := (f _ hcT).2.2
    have hcb3 : CanBlock st H.tcbs Ac s3 (L.curW s3) := by
      rw [ec]
      exact
        { mem := hcb.mem, nb := by rw [est]; exact hcb.nb, nrp := by rw [est]; exact hcb.nrp
          nq := by rw [eq']; exact hcb.nq, nr := by rw [eq']; exact hcb.nr
          na := by rw [ea]; exact hcb.na, ni := by rw [d.idle]; exact hcb.ni
          ac := by rw [(f _ hcT).1]; exact hcb.ac }
    have hs3 : SchedAct st s3 := by
      refine hs.ofKey ?_
      simp only [ActKey, Prod.mk.injEq]
      refine ⟨ea, ec, d.idle, ?_, ?_⟩
      · rw [ec]; exact est
      · rw [ec]; exact eq'
    refine WP.spec_bind (sched.end_timeslice.exh hA a cto Pz I hc0 hks V3 P3.2.2 hc (by rw [ecs]; exact hcA) hRV3
      hcb3 hs3) ?_
    rintro ⟨s4, a1⟩ P4
    simp only [WP.uncurry'_pair] at P4
    obtain ⟨P4, hRV4, ec4⟩ := P4
    obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := id P4.1.2.2.1
    refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.reschedule_required.sch s4 Q4 R4 h4 hB4 hSg4)
      (K8.sched.reschedule_required.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s4 h4))
      (WP.spec_and
        (sched.reschedule_required.fldX s4 Q4 R4 h4 hB4 hSg4 (K := 3328#u64) (by simp) (by simp) (by simp) (by simp))
        (sched.reschedule_required.fldX s4 Q4 R4 h4 hB4 hSg4 (K := 3672#u64) (by simp) (by simp) (by simp)
          (by simp)))) ?_
    rintro s5 ⟨⟨⟨p5, -, ec5, -⟩, f5⟩, g1, g2⟩
    obtain ⟨b5, -, d5⟩ := qstep 0#u64 P4.1.2.2.1 h0 P4.1.2.1 P4.1.1.vr p5 f5
    have P5 := RpPI.dmd I hc0 hks P4 hp0 d5 b5
    obtain ⟨⟨Q5, R5, h5⟩, hB5, hX5, hS5, hSg5⟩ := id b5
    refine WP.spec_bind (sched.set_reprogram.spec s5) fun s6 e6 => ?_
    subst e6
    have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
    obtain ⟨b6, -⟩ := node_any_blk b5 h5.cur (by rw [rp]; unfold LowFree; omega) (by rw [rp]; omega) (by rw [rp]; omega)
    have d6 := nodew_dmd (p := 0#u64) (v := 1#u64) b5 h0 P5.1.2.1 P5.1.1.vr h5.cur (o := layout.node.REPROGRAM)
      (by rw [rp]; omega) (by rw [rp]) (by rw [rp]; omega) (fun _ => by rw [rp]; omega)
    have ec6 : L.curW (L.wr s5 (L.nodeA s5 layout.node.REPROGRAM) 1#u64) = L.curW s5 :=
      cur_wr_nodeW (h5.nodes _ h5.cur) (by rw [rp]; omega) (by rw [rp]) (by rw [rp, curth0]; omega)
    refine (WP.spec_ok _).2 ⟨RpPI.dmd I hc0 hks P5 hp0 d6 b6, ?_, ?_⟩
    · refine hRV4.keep (fun y hy => ?_) (fun y hy => ?_)
      · rw [stA_eq]
        exact (field_wr_node h5 h5.cur (by rw [rp]; omega) (by rw [rp]) hy (by simp) (by simp)).trans (g1 y hy)
      · exact (field_wr_node h5 h5.cur (by rw [rp]; omega) (by rw [rp]) hy (K := 3672#u64) (by simp)
          (by simp)).trans (g2 y hy)
    · rw [ec6, ec5, ec4, ec]
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨P3, hRV3, ec⟩

set_option maxHeartbeats 16000000 in
/-- **Without `BudgetSuff`, `check_budget` returns false** after charging the budget (timeout fault included); the current thread is unchanged. -/
theorem sched.check_budget.exh (hA : P0.ArchTotal ar) {s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    (hcb : CanBlock st H.tcbs Ac s (L.curW s)) (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s) (hc0 : 0#u64 ∈ Cs)
    (hx : ¬ BudgetSuff st ar s a) :
    sched.check_budget st ar s a ⦃ r s' _ =>
      r = false ∧ RpPI st H Cs OS Vc ia ie Ac s s' ∧ SchedAct st s' ∧
        RunVcpuInv st H.tcbs s' ∧ L.curW s' = L.curW s ⦄ := by
  have h0 := B.ly.h0
  have hcT : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  unfold sched.check_budget
  obtain ⟨sc, esc, -⟩ := specEx (sched.cur_sc.spec (st := st) s)
  obtain ⟨c, ec', -⟩ := specEx (sched.consumed.spec (st := st) s)
  rw [esc, bind_ok, ec', bind_ok]
  obtain ⟨b, eb, -⟩ := specEx (sporadic.sufficient.ok (st := st) hA s a sc c)
  have hbf : b = false := by
    cases b
    · rfl
    exact absurd ⟨sc, c, esc, ec', eb⟩ hx
  rw [eb, bind_ok, hbf]
  simp only [Bool.false_eq_true, if_false]
  refine WP.spec_bind (WP.spec_and
    (sched.charge_budget.exh hA a c true I B Y h hks Pz hcsc hna hcA hRV hc0 hcb hs)
    (sched.charge_budget.schedActT hA a c true B Y h Pz I.del.sca I.ts hks I.del.vr (fun _ => hcsc) hna hcA
      (fun _ => hcb) hRV hs)) ?_
  rintro ⟨s1, a1⟩ P1
  simp only [WP.uncurry'_pair] at P1
  exact (WP.spec_ok _).2 ⟨rfl, P1.1.1, P1.2, P1.1.2.1, P1.1.2.2⟩

set_option maxHeartbeats 16000000 in
/-- **Without `BudgetSuff`, `check_budget_restart` returns false.** -/
theorem sched.check_budget_restart.exh (hA : P0.ArchTotal ar) {s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    (hcb : CanBlock st H.tcbs Ac s (L.curW s)) (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s) (hc0 : 0#u64 ∈ Cs)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hx : ¬ BudgetSuff st ar s a) :
    sched.check_budget_restart st ar s a ⦃ r s' _ =>
      r = false ∧ RpPI st H Cs OS Vc ia ie Ac s s' ∧ SchedAct st s' ∧
        RunVcpuInv st H.tcbs s' ⦄ := by
  have h0 := B.ly.h0
  have hcT : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  have CB := sched.check_budget.exh (Ac := Ac) (extra := extra) (slot := slot) hA a I B Y h hks Pz hcsc hna hcA hcb hRV hs hc0 hx
  unfold sched.check_budget_restart
  refine WP.spec_bind CB ?_
  rintro ⟨r, s1, a1⟩ P1
  simp only [WP.uncurry'_pair] at P1
  obtain ⟨er, P1, hs1, hRV1, ecur⟩ := P1
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e2 : ct = L.curW s1 := ct_post
  subst e2
  obtain ⟨⟨Q1, R1, h1⟩, hB1, hX1, hS1, hSg1⟩ := id P1.1.2.2.1
  have hct : L.curW s1 ∈ H.tcbs := h1.curT
  split
  · exact (WP.spec_ok _).2 ⟨er, P1, hs1, hRV1⟩
  step with sched.is_runnable.spec' as ⟨b, b_post⟩
  split
  · rename_i hb
    have hrun := b_post hb
    obtain ⟨hnb, hnr⟩ := runnable_ok hrun
    have hz : L.mem s1 (runVcpuA (L.curW s1)) = 0#u64 := by
      rw [P1.2.1.run _ hct, ecur]; exact hRV.zero hcT hnvm
    refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.set_thread_state.restart_blk (Es := ∅) s1 _ P1.1.2.2.1 hct hnb hnr)
      (sched.set_thread_state.dmdT _ _ P1.1.2.2.1 h0 P1.1.2.1 P1.1.1.vr hct hnr))
      (WP.spec_and (sched.set_thread_state.schedAct s1 _ sched.TS_RESTART h1 hct hs1)
        (sched.set_thread_state.rvi s1 _ _ Q1 R1 h1 hct hX1.1 hSg1.sub hRV1 (Or.inr hz)))) fun s2 hh => ?_
    obtain ⟨⟨⟨b2, -, -, -⟩, d2⟩, hs2, hrv2⟩ := hh
    have X := RpPI.dmd I hc0 hks P1 (p := L.curW s1) (fun k hk hia => by
      have e : H (L.curW s1) = some .tcb := hct
      rw [e] at hk; cases hk
      exact P1.1.1.ln _ .tcb hct (LiveQ.tcb hct (Or.inl fun e' => not_runnable_inactive (e' ▸ hrun))) hia) d2 b2
    exact (WP.spec_ok _).2 ⟨er, X, hs2, hrv2.2⟩
  · exact (WP.spec_ok _).2 ⟨er, P1, hs1, hRV1⟩

/-- **The `FAULT_IP` write keeps the `OS` words** (the `DMD` step of `fault_ip_set.chainD`). -/
theorem syscall.fault_ip_set.osk {s : S} (v : U64) (D : CD Ub s) :
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v ⦃ s3 => OSKeep st OS s s3 ⦄ := by
  have I := D.I
  have hb1 := D.ch.blk
  have h0 := D.ch.sys.ly.h0
  have q := hb1.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q.curT
  refine WP.spec_mono (obj.Tcb.set_reg.wrK s _ layout.reg.FAULT_IP v (q.tcbs _ hct) (by simp [layout.reg.FAULT_IP])) ?_
  rintro s3 ⟨K, hK, e3⟩
  subst e3
  have hKb : K.val < 3328 := by
    have : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
    omega
  obtain ⟨h2, -, -⟩ := regW_all (K := K) (v := v) hb1 hct (by omega) hKb (by omega)
  have d2 : DMD st H Cs 0#u64 s (L.wr s (wa (L.curW s) K) v) :=
    DMD.ofFld 0#u64 hb1 h0 D.ch.sym D.ch.sys.vr ((writesIn_wr (field_aligned (q.tcbs _ hct) (by omega) (by omega))).mono
      fun b e => ⟨_, hct, K, by omega, by omega, by omega, by unfold LvO; omega, by omega, by omega, by omega, e⟩) -- audit:anon-ok (FldW witness)
  have W0 : RpWV st H Cs OS Vc ia ie Ac s s := RpWV.start D.ch.sys D.ch.sym hb1
  exact (W0.1.dmdK I.del.heap I.del.os I.del.sca D.ch.hc0 I.del.vr D.ch.hks
    (fun k hk _ => by rw [h0] at hk; cases hk) d2 h2).2

set_option maxHeartbeats 16000000 in
/-- **`budget_ok` without `BudgetSuff` returns false** (after `update_timestamp`; the caller is not in `TS_RUNNING_VM`): the budget is charged
(timeout fault included) and the chain, `SchedAct` and [J] `RunVcpuInv` hold. -/
theorem syscall.budget_ok.exh (hA : P0.ArchTotal ar) {s1 : S} (a : A) {Ub1 : Set U64} (D1 : CD Ub1 s1)
    (Pz1 : SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot) (hC : CurRun st s1)
    (ni : L.idleW s1 ≠ L.curW s1) (hRV : RunVcpuInv st H.tcbs s1)
    (nvm : L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM)
    (hrest : sched.update_timestamp st ar s1 a ⦃ s2 a2 => ¬ BudgetSuff st ar s2 a2 ⦄) :
    syscall.budget_ok st ar s1 a ⦃ b s3 _ => b = false ∧
      (∃ Ac3 : Set U64, ∃ Ub3, Ub3 ⊆ Ub1 ∧
        S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac3 K Ty s3) ∧
      SchedAct st s3 ∧ RunVcpuInv st H.tcbs s3 ∧ L.ksb s3 = L.ksb s1 ⦄ := by
  unfold syscall.budget_ok
  have C := D1.ch
  have q1 := C.blk.1.choose_spec.choose_spec
  have hT := sched.update_timestamp.chainDK hA a D1
  have hK := sched.update_timestamp.keepS (Vc := Vc) (Vc' := Vc) (Ub' := Uq) (Pt' := Pt) hA a C.sys C.sym C.blk C.del.heap
    C.del.os C.hc0 C.del.vr C.del.wu
  have hu := sched.update_timestamp.rvSt hA a q1.tcbs (q1.nodes _ q1.cur)
  have hw := sched.update_timestamp.w (T := H.tcbs) hA s1 a (q1.nodes _ q1.cur)
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (WP.spec_and hT hK) hu) hw) hrest) ?_
  rintro ⟨s2, a2⟩ ⟨⟨⟨⟨⟨Ub2, hs2, D2, k2⟩, ⟨⟨-, -, -, ok⟩, -⟩⟩, fu⟩, w2⟩, hx⟩
  have w2' : WritesIn st s1 s2 (PPW st s1) := w2
  have c2 : CurKeep st s1 s2 := CurKeep.ofPP q1 (ks_work_units C.blk).2.1 w2'
  have C2 := hC.of_keep c2
  have ni2 := c2.ni ni
  have g := C2 ni2
  have hB := D2.ch.blk
  have hRV2 : RunVcpuInv st H.tcbs s2 := hRV.rvSt fu
  have nvm2 : L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM := by rw [c2.1, c2.2.2.2.2.1]; exact nvm
  refine WP.spec_mono (sched.check_budget_restart.exh hA a2 D2.I D2.ch.sys D2.ch.sym hB D2.ch.hks (Pz1.keepO ok k2)
    g.2.2.2.2.2.2 (na_of_act D2.ch.sys hB g.1) (cur_ac hB.2.1 (BlkOK.curMem hB) g.1 g.2.2.2.2.2.2).2
    (CanBlock.ofCur D2.ch.sys hB C2 ni2) hRV2 (SchedAct.ofCurRun C2) D2.ch.hc0 nvm2 hx) ?_
  rintro ⟨b, s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3 ⊢
  obtain ⟨hb, P3, hs3', hRV3⟩ := h3
  obtain ⟨Ub3, hs3, D3⟩ := S1aChainD.ofRpPI D2 P3
  exact ⟨hb, ⟨Ac, Ub3, fun x hx => hs2 (hs3 hx), D3⟩, hs3', hRV3, (RpPI.ksb P3).trans k2⟩

set_option maxHeartbeats 16000000 in
/-- **A syscall with an insufficient budget ends in an exit state** (module docstring; branch conditions [V?]). -/
theorem syscall.syscall.exh.exit (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64}
    (hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => ¬ BudgetSuff st ar s2 a2 ⦄ ⦄ ⦄ ⦄) :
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
  intro f ⟨hf0, hrest⟩
  simp only [lift, bind_ok, hf0, bne_self_eq_false, if_false, hmm.1, hmm.2]
  have C := D1.ch
  have q1 := C.blk.1.choose_spec.choose_spec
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
