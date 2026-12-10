import Fl4ProofsA64.P1.S1aActIdleFin
import Fl4ProofsA64.P1.S1aActIdleAwk
import Fl4ProofsA64.P1.S1aActIdleYield
import Fl4ProofsA64.P1.S1aActIdleSched
import Fl4ProofsA64.P1.FastSched

/-!
P1 (aarch64, Wave 33 slot 2): **`IdleInv` through `syscall::finish`**, from a state where the timer tree is empty and no thread is in `TS_RUNNING_VM`.

* **`sched.update_timestamp.idleTmn`**, **`obj.Tcb.set_reg.idleTmn`**: the entry prefix's two writes keep `IdleInv ∧ TmN`.
* **`sched.awaken.fr`**: with the timer tree empty, `awaken` is the release-queue loop and is a `Fr` step.
* **`syscall.finish.idleInv`**: `schedule` (`schedule.idleInv`, its `awaken` from `awaken.idleInv` with `timer_fire_none`; the threads' `STATE` words are those after `awaken`, by
  `schedule.midG`), `activate_thread` (`activate_thread.idleInv`) and `vcpu::check` of the current thread, which does nothing off `TS_RUNNING_VM`: `NoVm` carries through.

**Not covered**: a run with a guest in `TS_RUNNING_VM` (the `RUNNING_VM` branch of `vcpu::check` is not walked: its user-frame write needs `hpw`, which P1 cannot give), and a
non-empty timer tree (`timer::fire` would need the idle thread to be in no timer tree). Named premises: `TmN` at the start (docstring of `TmN`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {Q : U64 → U64 → List U64} {R : U64 → List U64}
variable {A : Type _} {ar : machine.Arch A}

/-- **`update_timestamp` keeps `IdleInv ∧ TmN`.** -/
theorem sched.update_timestamp.idleTmn (hA : P0.ArchTotal ar) (s : S) (a : A)
    (hb : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hI : IdleInv st s) (hz : TmN st T s) :
    sched.update_timestamp st ar s a ⦃ s' _ => IdleInv st s' ∧ TmN st T s' ⦄ := by
  have q := hb.1.choose_spec.choose_spec
  have hT := q.tcbs
  have hN := q.nodes _ q.cur
  have hΩ := (ks_work_units hb).2.1
  refine WP.spec_mono (WP.spec_and (sched.update_timestamp.idleInv hA s a hT hN q.idleT hI)
    (sched.update_timestamp.w (T := T) hA s a hN)) ?_
  rintro ⟨s', a'⟩ ⟨hI', w⟩
  simp only [WP.uncurry'_pair] at hI' w ⊢
  refine ⟨hI', TmN.ofWrites hT hN w ?_ ?_ hz⟩
  · rintro (e | e | e)
    · exact out_ne_node (o := layout.node.TIMER_MIN) (q.omega _ hΩ) q.cur hN (by rw [tmin112]; omega) (congrArg UScalar.val e)
    · exact nodeAt_ne_of_off hN (o2 := layout.node.CUR_TIME) (by rw [tmin112]; omega) (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME, tmin112])
        (by unfold LawfulStore.nodeA at e; exact e)
    · exact nodeAt_ne_of_off hN (o2 := layout.node.CONSUMED) (by rw [tmin112]; omega) (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED, tmin112])
        (by unfold LawfulStore.nodeA at e; exact e)
  · intro y hy
    rintro (e | e | e)
    · exact out_ne_field (K := 3328#u64) (q.omega _ hΩ) hy (hT y hy) (by simp) (by rw [stA_eq] at e; exact congrArg UScalar.val e)
    · exact node_ne_field hN (o := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME]) hy (hT y hy) (K := 3328#u64) (by simp)
        (by unfold LawfulStore.nodeA at e; rw [stA_eq] at e; exact e.symm)
    · exact node_ne_field hN (o := layout.node.CONSUMED) (by simp [layout.node.CONSUMED]) hy (hT y hy) (K := 3328#u64) (by simp)
        (by unfold LawfulStore.nodeA at e; rw [stA_eq] at e; exact e.symm)

/-- **A register write of the current thread keeps `IdleInv ∧ TmN`.** -/
theorem obj.Tcb.set_reg.idleTmn (s : S) (t : obj.Tcb) (r v : U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (ht : t ∈ T)
    (hr : r.val < 384) (hI : IdleInv st s) (hz : TmN st T s) :
    obj.Tcb.set_reg st t s r v ⦃ s' => IdleInv st s' ∧ TmN st T s' ⦄ := by
  have hT := h.tcbs
  have hN := h.nodes _ h.cur
  refine WP.spec_mono (obj.Tcb.set_reg.wrK s t r v (hT t ht) hr) fun s' ⟨K, hK, e⟩ => ?_
  subst e
  have hw := writesIn_wr (st := st) (s := s) (v := v) (field_aligned (hT t ht) (by omega) (by omega) : Aligned (core.num.U64.wrapping_add t K))
  refine ⟨IdleInv.wrField hT hN h.idleT ht hI (by omega) (by omega) (by omega) (by omega) (by omega),
    TmN.ofWrites hT hN hw (fun e => node_ne_field hN (by rw [tmin112]; omega) ht (hT t ht) (by omega) e)
      (fun y hy e => tcb_word_ne (hT y hy) (hT t ht) (K1 := 3328#u64) (K2 := K) (by simp) (by omega)
        (fun _ => by first | omega | (simp; omega) | simp) (by rw [stA_eq] at e; exact e)) hz⟩

/-- **With the timer tree empty, `awaken` is a `Fr` step.** -/
theorem sched.awaken.fr (s : S) (a : A) (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s)
    (hz : TmZ st s) : sched.awaken st ar s a ⦃ r => Fr st T Sg s r.1 ⦄ := by
  unfold sched.awaken
  rw [timer_fire_none ar s a (Or.inl hz)]
  simp only [bind_ok]
  refine WP.spec_bind (sched.awaken_loop.sch s _ Q R h hB hS) ?_
  rintro s2 ⟨⟨-, -, f⟩, -⟩
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact f

/-- **`syscall::finish` keeps `IdleInv` and `NoVm`**, from a state with an empty timer tree and no thread in `TS_RUNNING_VM` (module docstring). -/
theorem syscall.finish.idleInv (hA : P0.ArchTotal ar) (s : S) (a : A)
    (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hI : IdleInv st s) (hz : TmN st T s) :
    syscall.finish st ar s a ⦃ s' _ => IdleInv st s' ∧ NoVm st T s' ⦄ := by
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hSg, hS⟩ := h
  have hfireN : timer.fire st ar s a = ok (s, a) := timer_fire_none ar s a (Or.inl hz.1)
  have hGood : Good st T Cs Ω H Sg Rp Scs Nt Z Ac s := ⟨⟨Q, Rq, q⟩, hB, hS, hX⟩ -- audit:anon-ok P1 `Good` is a def (a conjunction), not a structure
  have hfire : timer.fire st ar s a ⦃ s1 _ => Good st T Cs Ω H Sg Rp Scs Nt Z Ac s1 ⦄ := by
    rw [hfireN]; simp only [WP.spec_ok, WP.uncurry'_pair]; exact hGood
  have hfireI : timer.fire st ar s a ⦃ s1 _ => Good st T Cs Ω H Sg Rp Scs Nt Z Ac s1 ∧ IdleInv st s1 ⦄ := by
    rw [hfireN]; simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨hGood, hI⟩
  have hfr : sched.awaken st ar s a ⦃ r => Fr st T Sg s r.1 ⦄ := sched.awaken.fr s a q hB hSg hz.1
  unfold syscall.finish
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.schedule.idleInv hA s a Q Rq q hB hS hX hfire hI
      (fun _ => sched.awaken.idleInv s a hfireI)) (sched.schedule.inv hA s a Q Rq q hB hS hX hfire))
    (sched.schedule.midG hA s a Q Rq q hB hS hX hfire)) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨⟨hI1, ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hA1, ea1, hcs1⟩⟩, ⟨-, -, -, -, -, -, -, -, ⟨s1', a1', haw, hst⟩⟩⟩ := hh
  have hfr' := hfr
  rw [haw] at hfr'
  simp only [WP.spec_ok, WP.uncurry'_pair] at hfr'
  have hv1 : NoVm st T s1 := fun y hy => by rw [hst y hy]; exact (NoVm.ofFr hfr' hz.2) y hy
  have E1 : EntryInv st T Cs Ω H Sg Rp Scs Nt Z Ac s1 :=
    ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hX1.2.2.tm, hA1,
      fun e => notT_small (v := 0#u64) q1.tcbs (by simp) (by rw [← ea1, e]; exact q1.curT), fun _ => hcs1⟩
  have hbk : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s1 := ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hS1.sg⟩
  refine WP.spec_bind (WP.spec_and (sched.activate_thread.entry hA s1 a1 E1)
    (sched.activate_thread.idleInv hA s1 a1 hbk hI1 hv1)) ?_
  rintro ⟨s2, a2⟩ hh2
  simp only [WP.uncurry'_pair] at hh2
  obtain ⟨E2, hI2, hv2⟩ := hh2
  step with sched.cur_thread.spec as ⟨t, et⟩
  have e : t = L.curW s2 := et
  subst e
  have hcT : L.curW s2 ∈ T := (EntryInv.vckBlk E2).1.choose_spec.choose_spec.curT
  unfold vcpu.check
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  rw [if_pos (by rw [ei]; exact bne_iff_ne.mpr (hv2 _ hcT))]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨hI2, hv2⟩

end
end Fl4ProofsA64.P1
