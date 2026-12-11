import Fl4ProofsA64.P3.A64CommitTimeA
import Fl4ProofsA64.P2.FootTimerFin
import Fl4ProofsA64.P1.QueueCallers

/-!
P3 (aarch64, Wave 35 slot 3): **the values after `schedule`'s resume-current tail when the current SC stays and `REPROGRAM` is set** (`schedRes_same_vals`).

`LT.schedRes` is `set_action ResumeCurrent; switch_sched_context; (if REPROGRAM: set_next_interrupt; REPROGRAM := 0); send_pending`.
With nothing consumed and the current thread's SC already current, `switch_sched_context` is the identity (`switch_sched_context_same`), so the run writes at most five node words of the current core:
`SCHED_ACTION`, `ARMED`, `REPROGRAM`, `IPI_PENDING`, `IPI_PENDING_HI`. In particular no SC word (ring, head, consumed) and neither `CUR_TIME` nor `CONSUMED` is written.
Afterwards `SCHED_ACTION = ResumeCurrent`, `REPROGRAM = 0`, `CONSUMED = 0` and `CUR_SC` is unchanged.

Stated on the witness store `bst` (as `switch_sched_context_same`), for any arch `ar`.
Premises: [P] `P0.ArchTotal`; the state's node block placed and the current thread a placed TCB; `CONSUMED = 0`, `CUR_SC = sc`, the current thread's SC is `sc`, `REPROGRAM ≠ 0`.
The state hypotheses are instantiated at the witness by `ut_yWords` (`P3/A64UtHyWit`). No [S].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

/-- The node words `schedRes_same_vals` may write. -/
def SchedResW (s : BS) (b : U64) : Prop :=
  b = bL.nodeA s layout.node.SCHED_ACTION ∨ b = bL.nodeA s layout.node.ARMED ∨ b = bL.nodeA s layout.node.REPROGRAM ∨
    b = bL.nodeA s layout.node.IPI_PENDING ∨ b = bL.nodeA s layout.node.IPI_PENDING_HI

set_option maxHeartbeats 4000000 in
/-- **`schedRes` with the same SC, nothing consumed and `REPROGRAM` set: its writes and the values after** (module docstring). -/
theorem schedRes_same_vals {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : BS) (a : A) {sc : U64} {T : Set U64}
    (np : NodePlaced bst T s (bL.cpu s)) (hT : bL.curW s ∈ T) (ta : TcbAddr (bL.curW s))
    (hc : bL.mem s (bL.nodeA s layout.node.CONSUMED) = 0#u64)
    (hcur : bL.mem s (bL.nodeA s layout.node.CUR_SC) = sc)
    (hsc : obj.Tcb.sc bst (bL.curW s) s = ok sc)
    (hrp : bL.mem s (bL.nodeA s layout.node.REPROGRAM) ≠ 0#u64) :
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
  have rp4 : bL.mem s4 (bL.nodeAt s4 (bL.cpu s4) layout.node.REPROGRAM) ≠ 0#u64 := by
    change bL.mem s4 (bL.nodeA s4 layout.node.REPROGRAM) ≠ 0#u64
    rw [n4, w4.mem_eq aRP (ne _ _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.REPROGRAM, layout.node.SCHED_ACTION]))]
    exact hrp
  rw [if_pos (bne_iff_ne.2 rp4)]
  -- `set_next_interrupt`, then `REPROGRAM := 0`
  have np4 : NodePlaced bst T s4 (bL.cpu s4) := by
    rw [w4.2.1]; exact np.ksb w4.1
  refine WP.spec_bind (Pₘ := fun r : BS × A => ∃ s7, WritesIn bst s4 s7 (fun b => b = bL.nodeA s layout.node.ARMED) ∧
      r.1 = bL.wr s7 (bL.nodeA s layout.node.REPROGRAM) 0#u64) ?_ ?_
  · refine WP.spec_bind (sched.set_next_interrupt.fp hA s4 a (B := fun b => b = bL.nodeA s layout.node.ARMED) np4
      (n4 _)) ?_
    rintro ⟨s7, a5⟩ w7
    simp only [WP.uncurry'_pair] at w7
    simp only [uncurry_apply_pair]
    rw [eq_of_spec_fd (obj.node_set.spec (L := bL) s7 _ _ _), bind_ok]
    refine (WP.spec_ok _).2 ⟨s7, w7, ?_⟩
    have e : bL.nodeAt s7 (bL.cpu s4) layout.node.REPROGRAM = bL.nodeA s layout.node.REPROGRAM := by
      rw [nodeAt_of_ksb (w7.1.trans w4.1), w4.2.1]
      rfl
    show bL.wr s7 (bL.nodeAt s7 (bL.cpu s4) layout.node.REPROGRAM) 0#u64 = _
    rw [e]
  rintro ⟨s8, a4⟩ ⟨s7, w7, e8⟩
  simp only at e8
  simp only [uncurry_apply_pair]
  have w8 : WritesIn bst s7 s8 (fun b => b = bL.nodeA s layout.node.REPROGRAM) := e8 ▸ writesIn_wr aRP
  have m8 : bL.mem s8 (bL.nodeA s layout.node.REPROGRAM) = 0#u64 := by rw [e8]; exact bL.mem_wr_same aRP
  have k8 : bL.ksb s8 = bL.ksb s := w8.1.trans (w7.1.trans w4.1)
  have c8 : bL.cpu s8 = bL.cpu s := w8.2.1.trans (w7.2.1.trans w4.2.1)
  have np8 : NodePlaced bst T s8 (bL.cpu s8) := by
    rw [c8]; exact np.ksb k8
  have n8 : ∀ o, bL.nodeAt s8 (bL.cpu s8) o = bL.nodeA s o := fun o => by
    rw [c8, nodeAt_of_ksb k8]
    rfl
  -- `send_pending`
  refine WP.spec_mono (smp.send_pending.fp hA s8 a4
    (B := fun b => b = bL.nodeA s layout.node.IPI_PENDING ∨ b = bL.nodeA s layout.node.IPI_PENDING_HI) np8
    (Or.inl (n8 _)) (Or.inr (n8 _))) ?_
  rintro ⟨s9, a9⟩ w9
  simp only [WP.uncurry'_pair] at w9 ⊢
  have W : WritesIn bst s s9 (SchedResW s) :=
    (w4.mono fun _ h => Or.inl h).trans1 ((w7.mono fun _ h => Or.inr (Or.inl h)).trans1
      ((w8.mono fun _ h => Or.inr (Or.inr (Or.inl h))).trans1 (w9.mono fun _ h => Or.inr (Or.inr (Or.inr h)))))
  -- a word that is none of the five is unchanged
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
      o.val ≠ layout.node.IPI_PENDING_HI.val → bL.mem s9 (bL.nodeA s o) = bL.mem s8 (bL.nodeA s o) := fun o ho h8 d4 d5 => by
    refine w9.mem_eq (al o ho h8) ?_
    rintro (e | e)
    · exact ne _ _ ho (by simp [layout.node.IPI_PENDING]) d4 e
    · exact ne _ _ ho (by simp [layout.node.IPI_PENDING_HI]) d5 e
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · rw [notIpi _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.SCHED_ACTION, layout.node.IPI_PENDING]) (by simp [layout.node.SCHED_ACTION, layout.node.IPI_PENDING_HI]),
      w8.mem_eq aSA (ne _ _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.REPROGRAM])
        (by simp [layout.node.SCHED_ACTION, layout.node.REPROGRAM])),
      w7.mem_eq aSA (ne _ _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.ARMED])
        (by simp [layout.node.SCHED_ACTION, layout.node.ARMED]))]
    exact m4
  · rw [notIpi _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])
      (by simp [layout.node.REPROGRAM, layout.node.IPI_PENDING]) (by simp [layout.node.REPROGRAM, layout.node.IPI_PENDING_HI])]
    exact m8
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

end

end Fl4ProofsA64.P3.Wit
