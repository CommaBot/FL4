import Fl4ProofsA64.P3.A64SchedResValA
import Fl4ProofsA64.P1.S1aActUtFin2

/-!
P3 (aarch64, Wave 35 slot 3): **the values after a `finish` that resumes the current thread on its own SC with `REPROGRAM` set** (`finish_resume_vals`).

With the action `RESUME_CURRENT`, no timer and no release head, `schedule` is its tail `LT.schedRes`, whose writes and values are `schedRes_same_vals`.
The current thread is running and not yielding, so `activate_thread` and `vcpu::check` then do nothing.
So the state after `finish` differs from the state before only in the five node words `SchedResW`; the current thread is the same and still `TS_RUNNING`.

Stated on the witness store `bst`, for any arch `ar`.
Premises: [P] `P0.ArchTotal`; the node block placed and the current thread a placed TCB; the action, timer, release-head, yield, state, `CONSUMED`, `CUR_SC`, thread SC and `REPROGRAM` words; the run `finish = ok (y, a')`.
The state hypotheses are instantiated at the witness by `ut_yWords` (`P3/A64UtHyWit`). No [S].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P2.PathObl

noncomputable section

/-- `bst` answers as itself: the instances `vcpu.check.guard_running` needs. -/
local instance : GRd bst bst (fun _ => True) :=
  { ks_base := rfl, cur_cpu := rfl, frame_masks := rfl, read := fun _ _ => rfl, read_pair := fun _ _ _ => rfl }

local instance : GWr bst bst (fun _ => True) :=
  { ks_base := rfl, cur_cpu := rfl, frame_masks := rfl, write := fun _ _ _ => rfl }

set_option maxHeartbeats 4000000 in
/-- **`finish` resuming the current thread on its own SC with `REPROGRAM` set: its writes and the values after** (module docstring). -/
theorem finish_resume_vals {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (X y : BS) (a a' : A) {sc : U64} {T : Set U64}
    (np : NodePlaced bst T X (bL.cpu X)) (hT : bL.curW X ∈ T) (ta : TcbAddr (bL.curW X))
    (hact : bL.actionW X = sched.ACTION_RESUME_CURRENT)
    (htm : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.TIMER_MIN) = 0#u64)
    (hrh : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.RELEASE_HEAD) = 0#u64)
    (hy : bL.mem X (yieldA (bL.curW X)) = 0#u64) (hst : bL.mem X (stA (bL.curW X)) = sched.TS_RUNNING)
    (hc : bL.mem X (bL.nodeA X layout.node.CONSUMED) = 0#u64)
    (hcur : bL.mem X (bL.nodeA X layout.node.CUR_SC) = sc) (hsc : obj.Tcb.sc bst (bL.curW X) X = ok sc)
    (hrp : bL.mem X (bL.nodeA X layout.node.REPROGRAM) ≠ 0#u64)
    (e : syscall.finish bst ar X a = ok (y, a')) :
    WritesIn bst X y (SchedResW X) ∧ bL.curW y = bL.curW X ∧ bL.mem y (stA (bL.curW X)) = sched.TS_RUNNING ∧
    bL.mem y (bL.nodeA X layout.node.REPROGRAM) = 0#u64 ∧ bL.mem y (bL.nodeA X layout.node.CONSUMED) = 0#u64 ∧
    bL.mem y (bL.nodeA X layout.node.CUR_SC) = sc ∧
    bL.mem y (bL.nodeA X layout.node.SCHED_ACTION) = sched.ACTION_RESUME_CURRENT := by
  -- `schedule` is its resume-current tail
  have aw : sched.awaken bst ar X a = ok (X, a) :=
    Fl4ProofsA64.P2.PathObl.LT.sched.awaken.guard_none (st := bst) (gS := bst) (R := fun _ => True)
      ar X a trivial trivial trivial htm hrh
  have ac : sched.action bst X = ok sched.ACTION_RESUME_CURRENT := by
    unfold sched.action
    rw [bL.cur_cpu_eq, bind_ok, node_get_ok]
    exact congrArg ok hact
  unfold syscall.finish at e
  rw [Fl4ProofsA64.P2.PathObl.LT.schedule_res_eq bst ar X a aw ac] at e
  obtain ⟨⟨y1, a2⟩, h1, e⟩ := bind_eq_ok e
  have V := schedRes_same_vals hA X a np hT ta hc hcur hsc hrp
  rw [h1, WP.spec_ok] at V
  simp only [WP.uncurry'_pair] at V
  obtain ⟨w, vSA, vRP, vC, vSC⟩ := V
  -- the current thread, and its words, are not among the five node words
  have ctOff : ¬ SchedResW X (bL.nodeA X layout.node.CUR_THREAD) := by
    have ne : ∀ o : U64, o.val < 4288 → o.val ≠ 0 → bL.nodeA X layout.node.CUR_THREAD ≠ bL.nodeA X o := fun o ho d h => by
      have h' := congrArg UScalar.val h
      change (bL.nodeAt X (bL.cpu X) layout.node.CUR_THREAD).val = (bL.nodeAt X (bL.cpu X) o).val at h'
      rw [nodeAt_val np (by simp [layout.node.CUR_THREAD]), nodeAt_val np ho] at h'
      have z : layout.node.CUR_THREAD.val = 0 := by simp [layout.node.CUR_THREAD]
      omega
    rintro (h | h | h | h | h)
    · exact ne _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]) h
    · exact ne _ (by simp [layout.node.ARMED]) (by simp [layout.node.ARMED]) h
    · exact ne _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]) h
    · exact ne _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]) h
    · exact ne _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI]) h
  have ec : bL.curW y1 = bL.curW X := by
    show bL.mem y1 (bL.nodeAt y1 (bL.cpu y1) layout.node.CUR_THREAD) = bL.mem X (bL.nodeA X layout.node.CUR_THREAD)
    rw [w.2.1, nodeAt_of_ksb w.1]
    exact w.mem_eq (nodeAt_aligned np (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])) ctOff
  have fld : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      bL.mem y1 (core.num.U64.wrapping_add (bL.curW X) K) = bL.mem X (core.num.U64.wrapping_add (bL.curW X) K) := fun K hK h8 => by
    refine w.mem_eq (field_aligned ta hK h8) ?_
    rintro (h | h | h | h | h)
    · exact node_ne_field np (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION]) hT ta hK h.symm
    · exact node_ne_field np (o := layout.node.ARMED) (by simp [layout.node.ARMED]) hT ta hK h.symm
    · exact node_ne_field np (o := layout.node.REPROGRAM) (by simp [layout.node.REPROGRAM]) hT ta hK h.symm
    · exact node_ne_field np (o := layout.node.IPI_PENDING) (by simp [layout.node.IPI_PENDING]) hT ta hK h.symm
    · exact node_ne_field np (o := layout.node.IPI_PENDING_HI) (by simp [layout.node.IPI_PENDING_HI]) hT ta hK h.symm
  have yv : bL.mem y1 (yieldA (bL.curW X)) = 0#u64 := (fld 3472#u64 (by simp) (by simp)).trans hy
  have sv : bL.mem y1 (stA (bL.curW X)) = sched.TS_RUNNING := by
    rw [stA_eq] at hst ⊢
    exact (fld 3328#u64 (by simp) (by simp)).trans hst
  -- `activate_thread` and `vcpu::check` do nothing
  have act := sched.activate_thread.id_running (st := bst) (ar := ar) a2 (by rw [ec]; exact yv) (by rw [ec]; exact sv)
  simp only [uncurry_apply_pair] at e
  rw [act, bind_ok] at e
  simp only [uncurry_apply_pair] at e
  rw [cur_thread_ok, ec, bind_ok,
    (Fl4ProofsA64.P2.PathObl.LT.vcpu.check.guard_running (R := fun _ => True) (st := bst) (gS := bst) ar y1 a2 _ trivial sv).2] at e
  have eq := ok_inj_ff e
  simp only [Prod.mk.injEq] at eq
  rw [← eq.1]
  exact ⟨w, ec, sv, vRP, vC, vSC, vSA⟩

end

end Fl4ProofsA64.P3.Wit
