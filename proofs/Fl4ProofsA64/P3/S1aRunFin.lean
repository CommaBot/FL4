import Fl4ProofsA64.P3.A64FinishValA

/-!
P3 (aarch64, W36 slot 4): **`schedRes` / `finish` resuming the current thread on its own SC with `REPROGRAM = 0`** (`schedRes_same_vals0`, `finish_resume_vals0`).
The variants of `A64SchedResValA.schedRes_same_vals` and `A64FinishValA.finish_resume_vals` for a state whose `REPROGRAM` word is already `0` (the state after an earlier `finish`): `schedule`'s tail then skips `set_next_interrupt`
and leaves `REPROGRAM` at `0`, writing at most `SCHED_ACTION` and the two `IPI_PENDING` words. Same premises (hypotheses only); `hrp : REPROGRAM = 0` instead of `≠ 0`. No [S]/[J]/[W]/[V?].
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
/-- **`schedRes` with the same SC, nothing consumed and `REPROGRAM` clear: its writes and the values after** (`schedRes_same_vals` with `REPROGRAM = 0`: no `set_next_interrupt`, the `REPROGRAM` word stays `0`) (module docstring). -/
theorem schedRes_same_vals0 {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : BS) (a : A) {sc : U64} {T : Set U64}
    (np : NodePlaced bst T s (bL.cpu s)) (hT : bL.curW s ∈ T) (ta : TcbAddr (bL.curW s))
    (hc : bL.mem s (bL.nodeA s layout.node.CONSUMED) = 0#u64)
    (hcur : bL.mem s (bL.nodeA s layout.node.CUR_SC) = sc)
    (hsc : obj.Tcb.sc bst (bL.curW s) s = ok sc)
    (hrp : bL.mem s (bL.nodeA s layout.node.REPROGRAM) = 0#u64) :
    Fl4ProofsA64.P2.PathObl.LT.schedRes bst ar s a ⦃ s' _ =>
      WritesIn bst s s' (SchedResW s) ∧
      bL.mem s' (bL.nodeA s layout.node.SCHED_ACTION) = sched.ACTION_RESUME_CURRENT ∧
      bL.mem s' (bL.nodeA s layout.node.REPROGRAM) = 0#u64 ∧
      bL.mem s' (bL.nodeA s layout.node.CONSUMED) = 0#u64 ∧
      bL.mem s' (bL.nodeA s layout.node.CUR_SC) = sc ⦄ := by
  -- the node words of the current core
  have al : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (bL.nodeA s o) := fun o h h8 => nodeAt_aligned np h h8
  have ne : ∀ o p : U64, o.val < 4288 → p.val < 4288 → o.val ≠ p.val → bL.nodeA s o ≠ bL.nodeA s p := fun o p ho hp d e => by
    have h := congrArg UScalar.val e
    change (bL.nodeAt s (bL.cpu s) o).val = (bL.nodeAt s (bL.cpu s) p).val at h
    rw [nodeAt_val np ho, nodeAt_val np hp] at h
    omega
  have aSA := al layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
  have aRP := al layout.node.REPROGRAM (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])
  have aC := al layout.node.CONSUMED (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
  have aSC := al layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have aCT := al layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  unfold Fl4ProofsA64.P2.PathObl.LT.schedRes
  -- `set_action`
  have e4 : sched.set_action bst s sched.ACTION_RESUME_CURRENT =
      ok (bL.wr s (bL.nodeA s layout.node.SCHED_ACTION) sched.ACTION_RESUME_CURRENT) :=
    eq_of_spec_fd (sched.set_action.spec (L := bL) s _)
  rw [e4, bind_ok]
  have w4 : WritesIn bst s (bL.wr s (bL.nodeA s layout.node.SCHED_ACTION) sched.ACTION_RESUME_CURRENT)
      (fun b => b = bL.nodeA s layout.node.SCHED_ACTION) := writesIn_wr aSA
  have m4 : bL.mem (bL.wr s (bL.nodeA s layout.node.SCHED_ACTION) sched.ACTION_RESUME_CURRENT)
      (bL.nodeA s layout.node.SCHED_ACTION) = sched.ACTION_RESUME_CURRENT := bL.mem_wr_same aSA
  generalize bL.wr s (bL.nodeA s layout.node.SCHED_ACTION) sched.ACTION_RESUME_CURRENT = s4 at w4 m4 ⊢
  have n4 : ∀ o, bL.nodeA s4 o = bL.nodeA s o := fun o => by
    show bL.nodeAt s4 (bL.cpu s4) o = bL.nodeAt s (bL.cpu s) o
    rw [w4.2.1, nodeAt_of_ksb w4.1]
  have cur4 : bL.curW s4 = bL.curW s := by
    show bL.mem s4 (bL.nodeA s4 layout.node.CUR_THREAD) = bL.mem s (bL.nodeA s layout.node.CUR_THREAD)
    rw [n4]
    exact w4.mem_eq aCT (ne _ _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.CUR_THREAD, layout.node.SCHED_ACTION]))
  -- `switch_sched_context` is the identity
  have hc4 : bL.mem s4 (bL.nodeA s4 layout.node.CONSUMED) = 0#u64 := by
    rw [n4, ← hc]
    exact w4.mem_eq aC (ne _ _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.CONSUMED, layout.node.SCHED_ACTION]))
  have hcur4 : bL.mem s4 (bL.nodeA s4 layout.node.CUR_SC) = sc := by
    rw [n4, ← hcur]
    exact w4.mem_eq aSC (ne _ _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.CUR_SC, layout.node.SCHED_ACTION]))
  have hsc4 : obj.Tcb.sc bst (bL.curW s4) s4 = ok sc := by
    rw [cur4, eq_of_spec_fd (obj.Tcb.sc.spec (L := bL) s4 _)]
    rw [eq_of_spec_fd (obj.Tcb.sc.spec (L := bL) s _)] at hsc
    rw [← hsc]
    refine congrArg ok (w4.mem_eq (field_aligned ta (K := 3464#u64) (by simp) (by simp)) fun e => ?_)
    exact node_ne_field np (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION]) hT ta
      (K := 3464#u64) (by simp) e.symm
  rw [switch_sched_context_same s4 a hc4 hcur4 hsc4, bind_ok]
  simp only [uncurry_apply_pair]
  rw [LawfulStore.cur_cpu_eq, bind_ok, node_get_ok, bind_ok]
  have rp4 : bL.mem s4 (bL.nodeAt s4 (bL.cpu s4) layout.node.REPROGRAM) = 0#u64 := by
    change bL.mem s4 (bL.nodeA s4 layout.node.REPROGRAM) = 0#u64
    rw [n4, w4.mem_eq aRP (ne _ _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.REPROGRAM, layout.node.SCHED_ACTION]))]
    exact hrp
  rw [rp4]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
  have np4 : NodePlaced bst T s4 (bL.cpu s4) := by
    rw [w4.2.1]; exact np.ksb w4.1
  refine WP.spec_mono (smp.send_pending.fp hA s4 a
    (B := fun b => b = bL.nodeA s layout.node.IPI_PENDING ∨ b = bL.nodeA s layout.node.IPI_PENDING_HI) np4
    (Or.inl (n4 _)) (Or.inr (n4 _))) ?_
  rintro ⟨s9, a9⟩ w9
  simp only [WP.uncurry'_pair] at w9 ⊢
  have W : WritesIn bst s s9 (SchedResW s) :=
    (w4.mono fun _ h => Or.inl h).trans1 (w9.mono fun _ h => Or.inr (Or.inr (Or.inr h)))
  have off : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ layout.node.SCHED_ACTION.val → o.val ≠ layout.node.ARMED.val →
      o.val ≠ layout.node.REPROGRAM.val → o.val ≠ layout.node.IPI_PENDING.val → o.val ≠ layout.node.IPI_PENDING_HI.val →
      bL.mem s9 (bL.nodeA s o) = bL.mem s (bL.nodeA s o) := fun o ho h8 d1 d2 d3 d4 d5 => by
    refine W.mem_eq (al o ho h8) ?_
    rintro (e | e | e | e | e)
    · exact ne _ _ ho (by simp [layout.node.SCHED_ACTION]) d1 e
    · exact ne _ _ ho (by simp [layout.node.ARMED]) d2 e
    · exact ne _ _ ho (by simp [layout.node.REPROGRAM]) d3 e
    · exact ne _ _ ho (by simp [layout.node.IPI_PENDING]) d4 e
    · exact ne _ _ ho (by simp [layout.node.IPI_PENDING_HI]) d5 e
  have notIpi : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ layout.node.IPI_PENDING.val →
      o.val ≠ layout.node.IPI_PENDING_HI.val → bL.mem s9 (bL.nodeA s o) = bL.mem s4 (bL.nodeA s o) := fun o ho h8 d4 d5 => by
    refine w9.mem_eq (al o ho h8) ?_
    rintro (e | e)
    · exact ne _ _ ho (by simp [layout.node.IPI_PENDING]) d4 e
    · exact ne _ _ ho (by simp [layout.node.IPI_PENDING_HI]) d5 e
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · rw [notIpi _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.SCHED_ACTION, layout.node.IPI_PENDING]) (by simp [layout.node.SCHED_ACTION, layout.node.IPI_PENDING_HI])]
    exact m4
  · rw [notIpi _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])
      (by simp [layout.node.REPROGRAM, layout.node.IPI_PENDING]) (by simp [layout.node.REPROGRAM, layout.node.IPI_PENDING_HI]),
      w4.mem_eq aRP (ne _ _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.REPROGRAM, layout.node.SCHED_ACTION]))]
    exact hrp
  · rw [off _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
      (by simp [layout.node.CONSUMED, layout.node.SCHED_ACTION]) (by simp [layout.node.CONSUMED, layout.node.ARMED])
      (by simp [layout.node.CONSUMED, layout.node.REPROGRAM]) (by simp [layout.node.CONSUMED, layout.node.IPI_PENDING])
      (by simp [layout.node.CONSUMED, layout.node.IPI_PENDING_HI])]
    exact hc
  · rw [off _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC, layout.node.SCHED_ACTION]) (by simp [layout.node.CUR_SC, layout.node.ARMED])
      (by simp [layout.node.CUR_SC, layout.node.REPROGRAM]) (by simp [layout.node.CUR_SC, layout.node.IPI_PENDING])
      (by simp [layout.node.CUR_SC, layout.node.IPI_PENDING_HI])]
    exact hcur

set_option maxHeartbeats 4000000 in
/-- **`finish` resuming the current thread on its own SC with `REPROGRAM` clear: its writes and the values after** (`finish_resume_vals` with `REPROGRAM = 0`) (module docstring). -/
theorem finish_resume_vals0 {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (X y : BS) (a a' : A) {sc : U64} {T : Set U64}
    (np : NodePlaced bst T X (bL.cpu X)) (hT : bL.curW X ∈ T) (ta : TcbAddr (bL.curW X))
    (hact : bL.actionW X = sched.ACTION_RESUME_CURRENT)
    (htm : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.TIMER_MIN) = 0#u64)
    (hrh : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.RELEASE_HEAD) = 0#u64)
    (hy : bL.mem X (yieldA (bL.curW X)) = 0#u64) (hst : bL.mem X (stA (bL.curW X)) = sched.TS_RUNNING)
    (hc : bL.mem X (bL.nodeA X layout.node.CONSUMED) = 0#u64)
    (hcur : bL.mem X (bL.nodeA X layout.node.CUR_SC) = sc) (hsc : obj.Tcb.sc bst (bL.curW X) X = ok sc)
    (hrp : bL.mem X (bL.nodeA X layout.node.REPROGRAM) = 0#u64)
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
  have V := schedRes_same_vals0 hA X a np hT ta hc hcur hsc hrp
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
