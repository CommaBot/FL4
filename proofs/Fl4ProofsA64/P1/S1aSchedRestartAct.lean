import Fl4ProofsA64.P1.S1aActSig
import Fl4ProofsA64.P1.S1aActIpcR
import Fl4ProofsA64.P1.QueueYield

/-!
P1 (aarch64, Wave 36 slot 5, for slot 2's TCB seam): **`sched.restart` of a thread other than the current one keeps `SchedAct` and the current thread** (`sched.restart.schedAct`).

`restart t` does nothing to a thread that is not stopped; for a stopped `t ≠ curW s` it is `cancel_ipc`, `set_thread_state t TS_RESTART`, the `unblock_check`, `schedcontext.resume` and `possible_switch_to`.
Each step keeps `SchedAct` (`ipc.cancel_ipc.schedAct`, `sched.set_thread_state.schedAct`, `sporadic.unblock_check.schedAct`, `schedcontext.resume.schedAct`, `sched.possible_switch_to.schedAct`: the first and the three last need `t` not current at the resume action, here `hne`)
and the current thread (`KeepT.curW`, `unblock_check.all`, `resume.allF`, `possible_switch_to.sch`). The invariant hypotheses are those of `sched.restart.all`; the proof follows `sched.restart.rvi`.

Premises: those of `sched.restart.all`, `hne : t ≠ curW s`, `SchedAct st s` (hypotheses only). No [S]/[J]/[W]. Not covered: the other invariants (see `sched.restart.all`); `t = curW s`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64} {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **`sched.restart` of a non-current thread keeps `SchedAct` and `curW`** (module docstring). -/
theorem sched.restart.schedAct (hA : P0.ArchTotal ar) (s : S) (a : A) (t : obj.Tcb)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (ht : t ∈ T)
    (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hne : t ≠ L.curW s) (hSA : SchedAct st s) :
    sched.restart st ar s a t ⦃ s' _ => SchedAct st s' ∧ L.curW s' = L.curW s ⦄ := by
  have hSg := hS.sg
  have hsub := hSg.sub
  have hT := h.tcbs
  have hne' : L.actionW s = 0#u64 → L.curW s ≠ t := fun _ => fun e => hne e.symm
  unfold sched.restart
  step with sched.is_stopped.spec as ⟨b, b_post⟩
  split
  swap
  · simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨hSA, trivial⟩
  rename_i hb
  have hnr : ¬ Runnable (L.mem s (stA t)) := b_post hb
  have hna : L.actionW s ≠ t := fun e => hnr (by have := (h.actOK (e ▸ ht)).1; rwa [e] at this)
  refine WP.spec_bind (ipc.cancel_ipc.all s a t Q R h ht hB hX hsub) ?_
  rintro ⟨s1, a1⟩ ⟨h1, hB1, hX1, nb1, nr1, hst1, k1, -⟩
  try simp only [WP.uncurry'_pair]
  have na1 : L.actionW s1 ≠ t := by
    rcases hst1 with e | ⟨-, e⟩
    · intro ea
      have := (h1.actOK (ea ▸ ht)).1; rw [ea, e] at this; exact not_runnable_inactive this
    · rw [e]; exact hna
  have SA1 : SchedAct st s1 := hSA.keepT h.curT k1 hne'
  have cw1 : L.curW s1 = L.curW s := k1.curW
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.inv s1 t _ Q R h1 ht not_blocked_restart (Or.inr nb1)
    ⟨fun _ _ _ _ _ => runnable_restart, fun _ _ _ => runnable_restart, fun _ => runnable_restart⟩)
    (sched.set_thread_state.state s1 t _ Q R h1 ht hX1.1 hsub)) ?_
  rintro s2 ⟨h2', e2, k2⟩
  have h2 : SchedQueuesInv st T Cs Ω H s2 Q R := h2'.congrX empty_congr
  have nrr : sched.TS_RESTART ≠ sched.TS_BLOCKED_ON_REPLY ∧ sched.TS_RESTART ≠ sched.TS_BLOCKED_ON_RECV := by
    obtain ⟨-, -, h3', -⟩ := ts_vals
    rw [ts_restart, ts_reply, h3']; decide
  have hB2 := hB1.keepT h1 k2 (by rw [e2]; exact not_blocked_restart) (by rw [e2]; exact nrr.1)
  have hX2 := hX1.keepT k2 (by rw [e2]; exact nrr)
    (fun r hr e => absurd e (hX1.noref (h1.tcbs t ht) nr1 (fun e' => nb1 (Or.inr (Or.inl e'))) r hr))
  have hS2 : SCsOK st T Ω Sg Scs Z Ac s2 := (hS.keepT hX k1).keepT hX1 k2
  have k12 := k1.trans k2
  have SA2 : SchedAct st s2 := SA1.keepT h1.curT k2 (fun _ => fun e => hne (by rw [← cw1]; exact e.symm))
  have cw2 : L.curW s2 = L.curW s := k2.curW.trans cw1
  have hSg2 : SgOK st Ω Sg s2 := ⟨hsub, fun b hb => by rw [k12.ksb]; exact hSg.ks b hb,
    fun o h1' h2'' => by rw [k12.ksb]; exact hSg.ksΩ o h1' h2''⟩
  have na2 : L.actionW s2 ≠ t := by
    rcases k2.act with e | e
    · rw [e]; exact na1
    · rw [e]; intro e'; exact notT_small hT (by simp) (e' ▸ ht)
  step with obj.Tcb.sc.spec as ⟨i, i_post⟩
  step with sporadic.sc_sporadic.spec as ⟨b1, b1_post⟩
  refine WP.spec_bind (Pₘ := fun s3 => SchedQueuesInv st T Cs Ω H s3 Q R ∧ BoundInv st T Ac s3 ∧
      XInv st T Cs Ω Sg Rp Scs Nt Z s3 ∧ SgOK st Ω Sg s3 ∧ L.actionW s3 ≠ t ∧ L.mem s3 (scA t) = i ∧
      SCsOK st T Ω Sg Scs Z Ac s3 ∧ SchedAct st s3 ∧ L.curW s3 = L.curW s) ?_ ?_
  · split
    · rename_i hb1
      obtain ⟨hi0, hsp⟩ := b1_post hb1
      have hbt : L.mem s2 (scA t) ≠ 0#u64 := by rw [← i_post]; exact hi0
      obtain ⟨hiS, -, -⟩ := hX2.2.2.bound t ht hbt
      rw [← i_post] at hiS
      step with sched.cur_sc.spec as ⟨c4, _⟩
      step with sc_ne.spec as ⟨b2⟩
      split
      · refine WP.spec_mono (WP.spec_and (sporadic.unblock_check.all s2 t i h2 hB2 hX2 hS2 hSg2 ht i_post hi0
          (hS2.spor i hiS hsp))
          (sporadic.unblock_check.schedAct s2 t i h2 hB2 hX2 hS2 hSg2 ht i_post hi0 (hS2.spor i hiS hsp) SA2)) ?_
        rintro s3 ⟨⟨h3, hB3, hX3, hS3, hSg3, ea3, ec3, -, f, -⟩, SA3⟩
        refine ⟨h3, hB3, hX3, hSg3, by rw [ea3]; exact na2, ?_, hS3, SA3, ec3.trans cw2⟩
        rw [scA_eq, f t ht 3464#u64 (by simp) (by simp), ← scA_eq]; exact i_post.symm
      · exact (WP.spec_ok _).2 ⟨h2, hB2, hX2, hSg2, na2, i_post.symm, hS2, SA2, cw2⟩
    · exact (WP.spec_ok _).2 ⟨h2, hB2, hX2, hSg2, na2, i_post.symm, hS2, SA2, cw2⟩
  rintro s3 ⟨h3, hB3, hX3, hSg3, na3, sc3, hS3, SA3, cw3⟩
  have hsc : i ≠ 0#u64 → L.mem s3 (scTcbA i) ≠ 0#u64 →
      L.mem s3 (scTcbA i) ∈ T ∧ OutsideObjs st T Cs s3 (scCoreA i) ∧ L.mem s3 (scCoreA i) ∈ Cs ∧
        L.actionW s3 ≠ L.mem s3 (scTcbA i) := fun hi0 _ => by
    obtain ⟨hiS, hti, hci⟩ := hX3.2.2.bound t ht (by rw [sc3]; exact hi0)
    rw [sc3] at hiS hti hci
    rw [hti]
    exact ⟨ht, h3.omega _ ((objs_omega hX3.1 hsub).2 i hiS).2.1, hci, na3⟩
  have rz : i = 0#u64 → schedcontext.resume st ar s3 a1 i ⦃ s' _ => s' = s3 ⦄ := fun hi0 => by
    unfold schedcontext.resume
    step with obj.Sc.is_null.spec as ⟨b, b_post⟩
    split
    · exact (WP.spec_ok _).2 rfl
    · rename_i hb; exact absurd hi0 (by simpa [b_post] using hb)
  refine WP.spec_bind (Pₘ := fun r : S × A => ∃ Q4 R4, SchedQueuesInv st T Cs Ω H r.1 Q4 R4 ∧ BoundInv st T Ac r.1 ∧
      XInv st T Cs Ω Sg Rp Scs Nt Z r.1 ∧ SgOK st Ω Sg r.1 ∧ Fr st T Sg s3 r.1 ∧ SchedAct st r.1 ∧
      L.curW r.1 = L.curW s) ?_ ?_
  · by_cases hi0 : i = 0#u64
    · refine WP.spec_mono (rz hi0) fun r e => ?_
      obtain ⟨s4, a2⟩ := r
      simp only [WP.uncurry'_pair] at e ⊢
      subst e
      exact ⟨Q, R, h3, hB3, hX3, hSg3, Fr.refl _ _, SA3, cw3⟩
    · have hnec : L.actionW s3 = 0#u64 → L.curW s3 ≠ L.mem s3 (scTcbA i) := fun _ => by
        obtain ⟨-, hti, -⟩ := hX3.2.2.bound t ht (by rw [sc3]; exact hi0)
        rw [sc3] at hti
        rw [hti, cw3]; exact fun e => hne e.symm
      refine WP.spec_mono (WP.spec_and (schedcontext.resume.allF hA s3 a1 i Q R h3 hB3 hX3 hSg3 hS3 hsc)
        (schedcontext.resume.schedAct hA s3 a1 i Q R h3 hSg3 hsc SA3 hnec)) fun r hr => ?_
      obtain ⟨s4, a2⟩ := r
      simp only [WP.uncurry'_pair] at hr ⊢
      obtain ⟨⟨Q4, R4, h4, hB4, hX4, hSg4, fr4, -, cw4, -⟩, SA4⟩ := hr
      exact ⟨Q4, R4, h4, hB4, hX4, hSg4, fr4, SA4, cw4.trans cw3⟩
  rintro ⟨s4, a2⟩ ⟨Q4, R4, h4, hB4, hX4, hSg4, fr4, SA4, cw4'⟩
  try simp only [WP.uncurry'_pair]
  have hS4 := hS3.fr fr4
  step with sched.is_schedulable.spec' as ⟨b2, b2_post⟩
  split
  · rename_i hb2
    obtain ⟨hrun4, hbd4, -, hmx4⟩ := b2_post hb2
    have hta4 : L.mem s4 (scA t) ≠ 0#u64 → L.mem s4 (scA t) ∈ Ac :=
      fun _ => (hS4.act _ (hX4.2.2.bound t ht hbd4).1).2 hmx4
    refine WP.spec_bind (WP.spec_and (sched.possible_switch_to.schedAct s4 t Q4 R4 h4 hB4 hSg4 ht hrun4 hta4 SA4
        (by rw [cw4']; exact fun e => hne e.symm))
      (sched.possible_switch_to.sch s4 t Q4 R4 h4 hB4 hSg4 ht hrun4 hta4)) ?_
    rintro s5 ⟨SA5, -, cw5, -⟩
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨SA5, cw5.trans cw4'⟩
  · simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨SA4, cw4'⟩

end

end Fl4ProofsA64.P1
