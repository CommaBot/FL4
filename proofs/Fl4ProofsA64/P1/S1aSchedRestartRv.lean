import Fl4ProofsA64.P1.RunVcpuKeep
import Fl4ProofsA64.P1.RunVcpuFam
import Fl4ProofsA64.P1.QueueRestart

/-!
P1 (aarch64, Wave 36 slot 5, for slot 2's TCB seam): **`sched.restart` keeps `RunVcpuInv`** (`sched.restart.rvi`).

`restart t` does nothing to a thread that is not stopped; for a stopped `t` it is `cancel_ipc`, `set_thread_state t TS_RESTART`, the `unblock_check`, `schedcontext.resume` and `possible_switch_to`.
A stopped thread is not in `TS_RUNNING_VM`, so by `RunVcpuInv.zero` it runs no VCPU (`RUN_VCPU t = 0`): `cancel_ipc` and `set_thread_state` change only `t`'s `STATE` among the `STATE`/`RUN_VCPU` words (`RunVcpuInv.keepT`, from `KeepT`);
`unblock_check` (`sporadic.unblock_check.all`'s every-TCB-field frame), `schedcontext.resume` (`.fld`) and `possible_switch_to` (`.fld`) keep every thread's `STATE` (offset 3328) and `RUN_VCPU` (3672) word.
The invariant hypotheses are those of `sched.restart.all` (`P1/QueueRestart`) plus `RunVcpuInv`; the proof follows its steps and reuses its lemmas (the `unblock_check` branch through `.all` instead of the ring-word chase).

Premises: those of `sched.restart.all` and `hRV` (hypotheses only). No [S]/[J]/[W]. Not covered: the other invariants after the restart (see `sched.restart.all`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64} {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **`sched.restart` keeps [J] `RunVcpuInv`** (module docstring). -/
theorem sched.restart.rvi (hA : P0.ArchTotal ar) (s : S) (a : A) (t : obj.Tcb)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (ht : t ∈ T)
    (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hRV : RunVcpuInv st T s) :
    sched.restart st ar s a t ⦃ s' _ => RunVcpuInv st T s' ⦄ := by
  have hSg := hS.sg
  have hsub := hSg.sub
  have hT := h.tcbs
  unfold sched.restart
  step with sched.is_stopped.spec as ⟨b, b_post⟩
  split
  swap
  · simp only [WP.spec_ok, WP.uncurry'_pair]; exact hRV
  rename_i hb
  have hnr : ¬ Runnable (L.mem s (stA t)) := b_post hb
  have hz : L.mem s (runVcpuA t) = 0#u64 := RunVcpuInv.zero hRV ht (fun e => hnr (Or.inr (Or.inr e)))
  have hna : L.actionW s ≠ t := fun e => hnr (by have := (h.actOK (e ▸ ht)).1; rwa [e] at this)
  refine WP.spec_bind (ipc.cancel_ipc.all s a t Q R h ht hB hX hsub) ?_
  rintro ⟨s1, a1⟩ ⟨h1, hB1, hX1, nb1, nr1, hst1, k1, -⟩
  try simp only [WP.uncurry'_pair]
  have na1 : L.actionW s1 ≠ t := by
    rcases hst1 with e | ⟨-, e⟩
    · intro ea
      have := (h1.actOK (ea ▸ ht)).1; rw [ea, e] at this; exact not_runnable_inactive this
    · rw [e]; exact hna
  have RV1 : RunVcpuInv st T s1 := RunVcpuInv.keepT hRV k1 (Or.inr hz)
  have hz1 : L.mem s1 (runVcpuA t) = 0#u64 :=
    (k1.fld t ht 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)).trans hz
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
  have RV2 : RunVcpuInv st T s2 := RunVcpuInv.keepT RV1 k2 (Or.inr hz1)
  have hSg2 : SgOK st Ω Sg s2 := ⟨hsub, fun b hb => by rw [k12.ksb]; exact hSg.ks b hb,
    fun o h1' h2'' => by rw [k12.ksb]; exact hSg.ksΩ o h1' h2''⟩
  have na2 : L.actionW s2 ≠ t := by
    rcases k2.act with e | e
    · rw [e]; exact na1
    · rw [e]; intro e'; exact notT_small hT (by simp) (e' ▸ ht)
  have sc2 : L.mem s2 (scA t) = L.mem s (scA t) := k12.scf ht
  step with obj.Tcb.sc.spec as ⟨i, i_post⟩
  step with sporadic.sc_sporadic.spec as ⟨b1, b1_post⟩
  refine WP.spec_bind (Pₘ := fun s3 => SchedQueuesInv st T Cs Ω H s3 Q R ∧ BoundInv st T Ac s3 ∧
      XInv st T Cs Ω Sg Rp Scs Nt Z s3 ∧ SgOK st Ω Sg s3 ∧ L.actionW s3 ≠ t ∧ L.mem s3 (scA t) = i ∧
      SCsOK st T Ω Sg Scs Z Ac s3 ∧ RunVcpuInv st T s3) ?_ ?_
  · split
    · rename_i hb1
      obtain ⟨hi0, hsp⟩ := b1_post hb1
      have hbt : L.mem s2 (scA t) ≠ 0#u64 := by rw [← i_post]; exact hi0
      obtain ⟨hiS, -, -⟩ := hX2.2.2.bound t ht hbt
      rw [← i_post] at hiS
      step with sched.cur_sc.spec as ⟨c4, _⟩
      step with sc_ne.spec as ⟨b2⟩
      split
      · refine WP.spec_mono (sporadic.unblock_check.all s2 t i h2 hB2 hX2 hS2 hSg2 ht i_post hi0
          (hS2.spor i hiS hsp)) ?_
        rintro s3 ⟨h3, hB3, hX3, hS3, hSg3, ea3, -, -, f, -⟩
        refine ⟨h3, hB3, hX3, hSg3, by rw [ea3]; exact na2, ?_, hS3, ?_⟩
        · rw [scA_eq, f t ht 3464#u64 (by simp) (by simp), ← scA_eq]; exact i_post.symm
        · exact RunVcpuInv.rvSt RV2 fun z hz' => ⟨by rw [stA_eq]; exact f z hz' _ (by simp) (by simp),
            f z hz' 3672#u64 (by simp) (by simp)⟩
      · exact (WP.spec_ok _).2 ⟨h2, hB2, hX2, hSg2, na2, i_post.symm, hS2, RV2⟩
    · exact (WP.spec_ok _).2 ⟨h2, hB2, hX2, hSg2, na2, i_post.symm, hS2, RV2⟩
  rintro s3 ⟨h3, hB3, hX3, hSg3, na3, sc3, hS3, RV3⟩
  have hsc : i ≠ 0#u64 → L.mem s3 (scTcbA i) ≠ 0#u64 →
      L.mem s3 (scTcbA i) ∈ T ∧ OutsideObjs st T Cs s3 (scCoreA i) ∧ L.mem s3 (scCoreA i) ∈ Cs ∧
        L.actionW s3 ≠ L.mem s3 (scTcbA i) := fun hi0 _ => by
    obtain ⟨hiS, hti, hci⟩ := hX3.2.2.bound t ht (by rw [sc3]; exact hi0)
    rw [sc3] at hiS hti hci
    rw [hti]
    exact ⟨ht, h3.omega _ ((objs_omega hX3.1 hsub).2 i hiS).2.1, hci, na3⟩
  refine WP.spec_bind (WP.spec_and (schedcontext.resume.all hA s3 a1 i Q R h3 hB3 hX3 hSg3 hS3 hsc)
    (WP.spec_and (schedcontext.resume.fld hA s3 a1 i Q R h3 hsc (K := 3328#u64) (by simp) (by simp) (by simp) (by simp))
      (schedcontext.resume.fld hA s3 a1 i Q R h3 hsc (K := 3672#u64) (by simp) (by simp) (by simp) (by simp)))) ?_
  rintro ⟨s4, a2⟩ ⟨⟨Q4, R4, h4, hB4, hX4, hSg4, fr4⟩, f4a, f4b⟩
  have RV4 : RunVcpuInv st T s4 := RunVcpuInv.rvSt RV3 fun z hz' => ⟨by rw [stA_eq]; exact f4a z hz', f4b z hz'⟩
  try simp only [WP.uncurry'_pair]
  step with sched.is_schedulable.spec' as ⟨b2, b2_post⟩
  split
  · refine WP.spec_bind (WP.spec_and
      (sched.possible_switch_to.fld (Sg := Sg) s4 t h4 hB4 hSg4 ht (K := 3328#u64) (by simp) (by simp) (by simp) (by simp))
      (sched.possible_switch_to.fld (Sg := Sg) s4 t h4 hB4 hSg4 ht (K := 3672#u64) (by simp) (by simp) (by simp) (by simp))) ?_
    rintro s5 ⟨f5a, f5b⟩
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact RunVcpuInv.rvSt RV4 fun z hz' => ⟨by rw [stA_eq]; exact f5a z hz', f5b z hz'⟩
  · simp only [WP.spec_ok, WP.uncurry'_pair]; exact RV4

end

end Fl4ProofsA64.P1
