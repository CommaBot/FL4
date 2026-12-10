import Fl4ProofsA64.P3.S1aRunFin
import Fl4ProofsA64.P3.S1aRunPre

/-!
P3 (aarch64, Wave 36 slot 5): **what `finish` leaves after any write set** (`rc_tcb_post`): the exit of a `Send` to a TCB cap, generic in the writes.

Let `X` be the state the invocation leaves from the `RunCtx` state `x`: `WritesIn x X A` for a word set `A` that contains `STATE_r` (which is `RUNNING` in `X`), and meets neither the `RunCtx` words (but `STATE_r`) nor the per-CPU node words.
Then `finish` (`finish_resume_vals0`, S4: the caller resumes on its own SC, `REPROGRAM = CONSUMED = 0`) is the identity but for `SchedResW` (five node words): `WritesIn x y (A ∪ SchedResW X)`, `RunCtx` holds again at `y` (`RunCtx.of_writes`), the words of `A` read as in `X`, `CONSUMED` reads `0`.
Used by `rc_ssp_post` (SetSchedParams) and the Configure exit. Premises: hypotheses only. No [S]/[J]/[W]. Not covered: a write set meeting the node words or the `RunCtx` words other than `STATE_r`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 8000000 in
/-- **What `finish` leaves after the written state `X`** (module docstring). -/
theorem rc_tcb_post {T : Set U64} {x X y : BS} {a1 a' : WA} {r rsc cn ib : U64} (R1 : RunCtx bst T r rsc cn ib x) {A : U64 → Prop}
    (WX : WritesIn bst x X A) (hAr : A (stA r)) (hSt : bL.mem X (stA r) = sched.TS_RUNNING)
    (hfoot : ∀ b, RcFoot bst r x b → A b → b = stA r)
    (hNoNode : ∀ b, A b → ∀ o : U64, o.val < 4288 → b ≠ bL.nodeAt x (bL.cpu x) o)
    (hcons : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64)
    (ef : syscall.finish bst AR1 X a1 = ok (y, a')) :
    WritesIn bst x y (fun b => A b ∨ SchedResW X b) ∧ RunCtx bst T r rsc cn ib y ∧
      (∀ b, Aligned b → A b → bL.mem y b = bL.mem X b) ∧ bL.mem y (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64 ∧
      (∀ b, Aligned b → ¬ A b → (∀ o : U64, o.val < 4288 → b ≠ bL.nodeAt x (bL.cpu x) o) → bL.mem y b = bL.mem x b) := by
  have ar := R1.taddr
  have aSr : Aligned (stA r) := by rw [stA_eq]; exact field_aligned ar (by simp) (by simp)
  have np : NodePlaced bst T x (bL.cpu x) := R1.placed
  have hk : bL.ksb X = bL.ksb x := WX.1
  have hc' : bL.cpu X = bL.cpu x := WX.2.1
  have nodeEq : ∀ o, bL.nodeAt X (bL.cpu X) o = bL.nodeAt x (bL.cpu x) o := fun o => by
    rw [hc', nodeAt_of_ksb hk]
  have keepN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      bL.mem X (bL.nodeAt x (bL.cpu x) o) = bL.mem x (bL.nodeAt x (bL.cpu x) o) := fun o ho h8 =>
    WX.mem_eq (nodeAt_aligned np ho h8) (fun h => hNoNode _ h o ho rfl)
  have rcKeep : ∀ b, Aligned b → RcFoot bst r x b → b ≠ stA r → bL.mem X b = bL.mem x b := fun b hb hF hn =>
    WX.mem_eq hb (fun h => hn (hfoot b hF h))
  have curX : bL.curW X = r := by
    unfold LawfulStore.curW; rw [nodeEq]
    exact (keepN layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans R1.cur
  have hact : bL.actionW X = sched.ACTION_RESUME_CURRENT := by
    unfold LawfulStore.actionW; rw [nodeEq]
    exact (keepN layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans
      (R1.act.trans resume_val.symm)
  have htm : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.TIMER_MIN) = 0#u64 := by
    rw [nodeEq]
    exact (keepN layout.node.TIMER_MIN (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])).trans R1.tmin
  have hrh : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.RELEASE_HEAD) = 0#u64 := by
    rw [nodeEq]
    exact (keepN layout.node.RELEASE_HEAD (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])).trans R1.rhd
  have nYS : yieldA r ≠ stA r := by
    rw [stA_eq]; exact field_ne (K1 := 3472#u64) (K2 := 3328#u64) ar ar (by simp) (by simp) (fun _ => by simp)
  have nSS : scA r ≠ stA r := by
    rw [stA_eq]; exact field_ne (K1 := 3464#u64) (K2 := 3328#u64) ar ar (by simp) (by simp) (fun _ => by simp)
  have hy : bL.mem X (yieldA (bL.curW X)) = 0#u64 := by
    rw [curX]
    exact (rcKeep (yieldA r) (field_aligned (K := 3472#u64) ar (by simp) (by simp)) (by unfold RcFoot; simp) nYS).trans R1.yld
  have hst : bL.mem X (stA (bL.curW X)) = sched.TS_RUNNING := by rw [curX]; exact hSt
  have hc : bL.mem X (bL.nodeA X layout.node.CONSUMED) = 0#u64 := by
    show bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.CONSUMED) = 0#u64
    rw [nodeEq]
    exact (keepN layout.node.CONSUMED (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).trans hcons
  have hcur : bL.mem X (bL.nodeA X layout.node.CUR_SC) = rsc := by
    show bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.CUR_SC) = rsc
    rw [nodeEq]
    exact (keepN layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])).trans R1.csc
  have hsc : obj.Tcb.sc bst (bL.curW X) X = ok rsc := by
    rw [curX]
    rw [eq_of_spec_fd (obj.Tcb.sc.spec (st := bst) X r)]
    exact congrArg ok ((rcKeep (scA r) (field_aligned (K := 3464#u64) ar (by simp) (by simp)) (by unfold RcFoot; simp) nSS).trans R1.scw)
  have hrp : bL.mem X (bL.nodeA X layout.node.REPROGRAM) = 0#u64 := by
    show bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.REPROGRAM) = 0#u64
    rw [nodeEq]
    exact (keepN layout.node.REPROGRAM (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])).trans R1.repr
  have npX : NodePlaced bst T X (bL.cpu X) := by rw [hc']; exact R1.placed.ksb hk
  obtain ⟨FW, FC, FS, FRP, FCons, FCurSc, FSA⟩ := finish_resume_vals0 (ar := AR1) Wit2.ar1_total X y a1 a' npX
    (by rw [curX]; exact R1.inT) (by rw [curX]; exact R1.taddr) hact htm hrh hy hst hc hcur hsc hrp ef
  have nA : ∀ o, bL.nodeA X o = bL.nodeAt x (bL.cpu x) o := nodeEq
  have FS' : bL.mem y (stA r) = sched.TS_RUNNING := by simpa [curX] using FS
  have WY : WritesIn bst x y (fun b => A b ∨ SchedResW X b) := WritesIn.trans WX FW
  have nSR : ∀ b, (∀ o : U64, o.val < 4288 → b ≠ bL.nodeAt x (bL.cpu x) o) → ¬ SchedResW X b := fun b h => by
    rintro (e | e | e | e | e) <;> rw [nA] at e <;>
      exact h _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
        layout.node.IPI_PENDING_HI]) e
  refine ⟨WY, ?_, fun b hb hA => FW.mem_eq hb (nSR b (hNoNode b hA)), ?_, fun b hb hA hN => ?_⟩
  · refine R1.of_writes WY (fun b hb => ?_)
    rcases hb with h | h
    · by_cases hs : b = stA r
      · refine Or.inr ?_
        rw [hs, FS']; exact R1.run.symm
      · exact Or.inl (fun hF => hs (hfoot b hF h))
    · rcases h with e | e | e | e | e
      · refine Or.inr ?_
        rw [e, FSA, nA]
        rw [resume_val]; exact R1.act.symm
      · rw [e, nA]
        refine Or.inl (RcFoot.not_node R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [layout.node.ARMED]
      · refine Or.inr ?_
        rw [e, FRP, nA]
        exact R1.repr.symm
      · rw [e, nA]
        refine Or.inl (RcFoot.not_node R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [layout.node.IPI_PENDING]
      · rw [e, nA]
        refine Or.inl (RcFoot.not_node R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [layout.node.IPI_PENDING_HI]
  · have := FCons
    rw [show bL.nodeA X layout.node.CONSUMED = bL.nodeAt x (bL.cpu x) layout.node.CONSUMED from nodeEq _] at this
    exact this
  · exact WY.mem_eq hb (fun h => h.elim hA (nSR b hN))

end

end Fl4ProofsA64.P3
