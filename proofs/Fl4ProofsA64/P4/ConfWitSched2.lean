/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witnesses for Slice C, part 2** on the pair `sS true` / `sS false` of `ConfWitSched`: `scAndTimer`.

`scAndTimer_witness`: on the pair, the current context `7` is the thread's own, nothing is to be reprogrammed: both runs leave the state alone, and `scAndTimer_rr` holds there.
-/
import Fl4ProofsA64.P4.ConfWitSched

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem getObj_mem {σ : State DetExt} {p : ObjRef} {ko : KernelObject} (hk : σ.kheap p = some ko) :
    (ko, σ) ∈ ((getObject p : SMonad DetExt KernelObject) σ).1 := by
  unfold getObject NonDet.getsThe readObject
  rw [hk]
  exact Set.mem_singleton _

theorem gSc_mem {σ : State DetExt} {p : ObjRef} {c : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext c n)) :
    (c, σ) ∈ ((getSchedContext p : SMonad DetExt SchedContext) σ).1 := by
  unfold getSchedContext
  exact bind_mem' ⟨(.schedContext c n, σ), getObj_mem hk, Set.mem_singleton _⟩

theorem sw_mem (b : Bool) : ((), sS b) ∈ ((switchSchedContext : SMonad DetExt Unit) (sS b)).1 := by
  unfold switchSchedContext
  have hk : (sS b).kheap (sS b).curThread = some (.tcb tLo) := sS_k1 b
  refine bind_mem' ⟨((sS b).curSc, sS b), Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨((sS b).curThread, sS b), Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨(tLo.tcbSchedContext, sS b), by rw [getTcbObjRef_eq hk]; exact Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨(7, sS b), Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨(scL, sS b), gSc_mem (sS_k7 b), ?_⟩
  dsimp only
  refine bind_mem' ⟨((), sS b), ?_, ?_⟩
  · unfold NonDet.when
    simp only [show ¬ ((7 : ObjRef) ≠ (sS b).curSc) from not_not.mpr rfl, if_false]
    exact Set.mem_singleton _
  · dsimp only
    refine bind_mem' ⟨((sS b).reprogramTimer, sS b), Set.mem_singleton _, ?_⟩
    dsimp only
    refine bind_mem' ⟨((), sS b), ?_, ?_⟩
    · unfold NonDet.when
      have e : (sS b).reprogramTimer = false := rfl
      simp only [show ¬ ((sS b).reprogramTimer = true) by rw [e]; decide, if_false]
      exact Set.mem_singleton _
    · exact Set.mem_singleton_iff.mpr rfl

theorem sc_mem (b : Bool) : ((), sS b) ∈ ((scAndTimer : SMonad DetExt Unit) (sS b)).1 := by
  unfold scAndTimer
  refine bind_mem' ⟨((), sS b), sw_mem b, ?_⟩
  dsimp only
  refine bind_mem' ⟨((sS b).reprogramTimer, sS b), Set.mem_singleton _, ?_⟩
  dsimp only
  unfold NonDet.when
  have e : (sS b).reprogramTimer = false := rfl
  simp only [show ¬ ((sS b).reprogramTimer = true) by rw [e]; decide, if_false]
  exact Set.mem_singleton _

theorem sc_noflag (b : Bool) : ¬ ((sS b).reprogramTimer = true ∨ (7 : ObjRef) ≠ (sS b).curSc) :=
  fun h => h.elim (fun h => Bool.noConfusion h) (fun h => h rfl)

theorem scAndTimer_witness : ∃ x y : Unit × State DetExt, x ∈ ((scAndTimer : SMonad DetExt Unit) (sS true)).1 ∧
    y ∈ ((scAndTimer : SMonad DetExt Unit) (sS false)).1 ∧ SchedEq wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 := by
  refine ⟨_, _, sc_mem true, sc_mem false, ?_⟩
  obtain ⟨r1, r2, -⟩ := scAndTimer_rr wAagS ExL.lo sS_equiv.1.sched sS_equiv.2 (xs := tLo) (xt := tLo) (scp := 7) (scp' := 7)
    (sS_k1 true) (sS_k1 false) rfl rfl (Or.inl ⟨rfl, canRead_lo (Or.inl rfl), canRead_lo (Or.inr rfl)⟩)
    (Or.inl ⟨canRead_lo (Or.inr rfl), rfl⟩)
    (fun sc n h => by rw [sS_k7] at h; exact (KernelObject.schedContext.inj (Option.some.inj h)).1 ▸ rfl)
    (fun sc n h => by rw [sS_k7] at h; exact (KernelObject.schedContext.inj (Option.some.inj h)).1 ▸ rfl)
    ⟨fun h => absurd h (sc_noflag true), fun h => absurd h (sc_noflag false)⟩ (sc_mem true) (sc_mem false)
  exact ⟨r1, r2⟩

/-! ### Finding: after the hidden wake-up the two runs disagree on `reprogramTimer` -/

theorem sA_reprog : sA.reprogramTimer = true := by
  unfold sA swStep
  split_ifs <;> simp [relDeq, tcbSchedDequeue, sS_rq, rqMap, rqUpd, schedUpd]

/-- **`ScPre` is false on the outcome pair of the asynchronous wake-up**: the run that wakes the hidden thread `3` (`sA`) has `reprogramTimer = true` (`tcbReleaseRemove` of the queue head),
the run that does not (`sS false`) has it `false`, and both current contexts are the thread's own, so the final clause of `ScPre` (equal `scAndTimer` reprogram decision) fails.
So `schedule_eq_rr`'s `hSc` is satisfiable only on pairs whose `awaken` outcomes agree on the timer flag. -/
theorem scPre_fails_wake : ¬ ScPre wAagS ExL.lo sA (sS false) := by
  rintro ⟨xs, xt, scp, scp', -, k2, -, k4, -, -, -, -, hflag⟩
  have h : (some (KernelObject.tcb tLo) : Option KernelObject) = some (.tcb xt) := (sS_k1 false).symm.trans k2
  have e : xt = tLo := (KernelObject.tcb.inj (Option.some.inj h)).symm
  subst e
  have hs : scp' = 7 := (Option.some.inj k4).symm
  rcases hflag.mp (Or.inl sA_reprog) with l | l
  · exact Bool.noConfusion (show false = true from l)
  · exact l (by rw [hs]; rfl)

end

end Fl4ProofsA64.P4
