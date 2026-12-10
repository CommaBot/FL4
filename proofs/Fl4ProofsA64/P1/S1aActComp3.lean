import Fl4ProofsA64.P1.S1aActComp2
import Fl4ProofsA64.P1.S1aActSig
import Fl4ProofsA64.P1.QueueUnbindB

/-!
P1 (aarch64, A64-P1 Wave-27 slot 2): **`SchedAct` through `yield_to` and `bind_tcb`**, composed from the Rule-R splits.

* **`schedcontext.yield_to.schedAct`**: QueueYield's `yield_to.pre` (the middle state after `resume`, with the five `ActKey` words kept), then
  `yield_switches.schedAct` (`ct` is the current thread); when it does not switch, `set_consumed` (a `YW` footprint: words of SCs and
  the TCB fields below `STATE`, so the five words are kept) and `set_thread_state.schedAct`.
* **`schedcontext.bind_tcb.schedAct`**: QueueBind's `bind_tcb.pre` (the middle state after the unblock check), then
  `resume.schedAct`, and when the thread is schedulable `enqueue.schedAct` and `reschedule_required.schedAct`. At the resume action the
  bound thread is not current (`BoundInv.resume` and its `SC` word 0 before the bind), which is what `resume` and `enqueue` need.

`configure_flags` is not here: its split is left to the next wave (`cfA`'s post lacks `curW` / `actionW` equalities).

No new `[J]`/`[P]`/`[W]`/`[S]` premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

/-- **`yield_to` keeps `SchedAct`** (premises of `ScYieldGap`, with the thread's `STATE` restart). -/
theorem schedcontext.yield_to.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (sc : U64) (call : Bool) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hsc : sc ∈ Scs)
    (hst : L.mem s (stA (L.curW s)) = sched.TS_RESTART) (hi0 : L.mem s (scTcbA sc) ≠ 0#u64)
    (hne : L.mem s (scTcbA sc) ≠ L.curW s) (hact : L.actionW s = 0#u64 ∨ L.actionW s = 1#u64)
    (hbd : L.mem s (scA (L.curW s)) ≠ 0#u64) (hba : L.mem s (scA (L.curW s)) ∈ Ac)
    (hnr : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64) (hs : SchedAct st s) :
    schedcontext.yield_to st ar s a sc call ⦃ r => SchedAct st r.1 ⦄ := by
  have hct : L.curW s ∈ T := h.1.choose_spec.choose_spec.curT
  unfold schedcontext.yield_to
  refine schedcontext.yield_to.pre hA s a sc h hsc hi0 hne hact _ _ ?_
  intro s2 a2 h2 ea2 ec2 ei2 sc2 st2 iq2 t2 W2
  have hs2 : SchedAct st s2 := hs.keep' (Or.inl ea2) ec2 ei2 st2 iq2
  set ct := L.curW s with hctdef
  step with sched.cur_thread.spec as ⟨ct', ect'⟩
  have hc' : ct' = ct := by rw [ect']; exact ec2
  subst hc'
  have hi0' : L.mem s2 (scTcbA sc) ≠ 0#u64 := by rw [t2]; exact hi0
  have hne' : L.mem s2 (scTcbA sc) ≠ ct := by rw [t2]; exact hne
  have hrun : Runnable (L.mem s2 (stA ct)) := by rw [st2, hst]; exact runnable_restart
  have hbd' : L.mem s2 (scA ct) ≠ 0#u64 := by rw [sc2]; exact hbd
  have hba' : L.mem s2 (scA ct) ∈ Ac := by rw [sc2]; exact hba
  have hr' : (L.mem s2 (inqA ct) &&& sched.Q_RELEASE) = 0#u64 := by rw [iq2]; exact hnr
  refine WP.spec_bind (WP.spec_and (schedcontext.yield_switches.blkY s2 sc ct h2 hsc hct hi0' hne' hrun hbd' hba' hr')
    (schedcontext.yield_switches.schedAct s2 sc ct h2 hsc hct hi0' hne' hrun hbd' hba' hr' ec2.symm hs2)) ?_
  rintro ⟨b1, s3⟩ ⟨⟨h3, hk3, F3⟩, hs3⟩
  simp only at h3 hk3 F3 hs3
  cases b1
  · try simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨⟨Q3, R3, h03⟩, -, -, -, -⟩ := id h3
    have hct3 : L.curW s3 ∈ T := h03.curT
    have st3 : L.mem s3 (stA ct) = sched.TS_RESTART := by rw [hk3 rfl, st2, hst]
    refine WP.spec_bind (WP.spec_and (schedcontext.set_consumed.blk hA s3 a2 sc ct call h3 hsc hct)
      (schedcontext.set_consumed.yw hA s3 a2 sc ct call h3 hsc hct)) fun s4 ⟨⟨h4, f4, _⟩, w4⟩ => ?_
    have hani := ani_of_wi w4 (h03.nodes _ h03.cur) h03.cur h03.tcbs (fun b hb => by
      rcases hb with hm | ⟨y, hy, K, hK, -, e⟩
      · exact Or.inl (h03.omega _ hm)
      · exact Or.inr ⟨y, hy, K, by rcases hK with hK | hK <;> omega, e⟩)
    have hk := yw_keep h03 w4 (L.curW s3) hct3
    have hs4 : SchedAct st s4 := hs3.keep' (Or.inl hani.1.1) hani.1.2.2 hani.1.2.1 hk.2.2.1 hk.2.2.2
    have hct4 : L.curW s ∈ T := hct
    refine WP.spec_bind (sched.set_thread_state.schedAct s4 (L.curW s) sched.TS_RUNNING
      h4.1.choose_spec.choose_spec hct4 hs4) fun s5 h5 => ?_
    exact (WP.spec_ok _).2 h5
  · try simp only [↓reduceIte]
    exact (WP.spec_ok _).2 hs3

/-- **`bind_tcb` keeps `SchedAct`** (premises of `bind_tcb.blk`). -/
theorem schedcontext.bind_tcb.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (sc t : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ht : t ∈ T) (hsc : sc ∈ Scs) (hsc0 : sc ≠ 0#u64)
    (ht0 : L.mem s (scA t) = 0#u64) (hc0 : L.mem s (scTcbA sc) = 0#u64)
    (hbA : BlockedR (L.mem s (stA t)) → sc ∈ Ac) (hrv : L.mem s (runVcpuA t) = 0#u64) (hs : SchedAct st s) :
    schedcontext.bind_tcb st ar s a sc t ⦃ r => SchedAct st r.1 ⦄ := by
  have hB := h.2.1
  have hna : L.actionW s ≠ t := fun e => hB.act (e ▸ ht) (by rw [e]; exact ht0)
  -- at the resume action the bound thread is not current: it has no SC before the bind
  have hnc : L.actionW s = 0#u64 → L.curW s ≠ t := fun h0 e => hB.resume h0 (by rw [e]; exact ht0)
  unfold schedcontext.bind_tcb
  refine schedcontext.bind_tcb.pre hA s a sc t h ht hsc hsc0 ht0 hc0 hbA hrv _ _ ?_
  intro s4 a1 h4' sc4 ea4 ec4 ei4 st4 iq4
  have hs4 : SchedAct st s4 := hs.keep' (Or.inl ea4) ec4 ei4 st4 iq4
  obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := id h4'
  have tc4 : L.mem s4 (scTcbA sc) = t := by
    have := (hX4.2.2.bound t ht (by rw [sc4]; exact hsc0)).2.1; rwa [sc4] at this
  have hsc' : sc ≠ 0#u64 → L.mem s4 (scTcbA sc) ≠ 0#u64 →
      L.mem s4 (scTcbA sc) ∈ T ∧ OutsideObjs st T Cs s4 (scCoreA sc) ∧ L.mem s4 (scCoreA sc) ∈ Cs ∧
        L.actionW s4 ≠ L.mem s4 (scTcbA sc) := fun _ _ => by
    rw [tc4]
    exact ⟨ht, h4.omega _ ((objs_omega hX4.1 hSg4.sub).2 sc hsc).2.1, hX4.2.2.core sc hsc, by rw [ea4]; exact hna⟩
  have hne4 : L.actionW s4 = 0#u64 → L.curW s4 ≠ L.mem s4 (scTcbA sc) := fun h0 e =>
    hnc (by rw [← ea4]; exact h0) (by rw [← ec4, e, tc4])
  refine WP.spec_bind (WP.spec_and (schedcontext.resume.allF hA s4 a1 sc Q4 R4 h4 hB4 hX4 hSg4 hS4 hsc')
    (schedcontext.resume.schedAct hA s4 a1 sc Q4 R4 h4 hSg4 hsc' hs4 hne4)) ?_
  rintro ⟨s5, a2⟩ ⟨⟨Q5, R5, h5, hB5, hX5, hSg5, f5, ea5, ec5, -⟩, hs5⟩
  try simp only [WP.uncurry'_pair] at hs5 ⊢
  have hS5 := hS4.fr f5
  step with sched.is_schedulable.spec' as ⟨b3, eb3⟩
  split
  · rename_i hb3
    obtain ⟨hrun, hbd, hrl, hrm⟩ := eb3 hb3
    have hA5 : L.mem s5 (scA t) ∈ Ac := (hS5.act _ (hX5.2.2.bound t ht hbd).1).2 hrm
    have hcur5 : L.curW s5 = t → L.actionW s5 ≠ 0#u64 := fun e h0 =>
      hnc (by rw [← ea4, ← ea5]; exact h0) (by rw [← ec4, ← ec5]; exact e)
    refine WP.spec_bind (WP.spec_and (sched.enqueue.sch s5 t Q5 R5 h5 hB5 hSg5 ht (fun _ => hrl) (fun _ => hrun)
      (fun _ => hbd) (fun _ => hA5))
      (sched.enqueue.schedAct (Sg := Sg) s5 t Q5 R5 h5 hSg5 ht hs5 hcur5)) ?_
    rintro s6 ⟨⟨⟨⟨Q6, R6, h6⟩, hB6, f6⟩, -, -, -⟩, hs6⟩
    refine WP.spec_bind (sched.reschedule_required.schedAct (Sg := Sg) s6 Q6 R6 h6 hB6 (hSg5.fr f6)) ?_
    intro s7 h7
    exact (WP.spec_ok _).2 h7
  · exact (WP.spec_ok _).2 hs5

end

end Fl4ProofsA64.P1
