import Fl4ProofsA64.P1.S1aSchedWrResRun

/-!
P3 (aarch64, W36 slot 5): **`finish` when the current thread `r` is `Running` and an equal-priority thread `t` is the scheduler action** (c3, mainline step 11):
`schedule` is `appendPickV` (`r` stays current, `t` goes to the ready queue), `activate_thread` and `vcpu::check` do nothing.

Premises: [P] `P0.ArchTotal`; the queue invariant at `s` and plain facts about words of `s` (those of `appendPickV`, plus `r`'s yield word and state).
No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs : Set U64} {A : Type} {ar : machine.Arch A}

set_option maxHeartbeats 2000000 in
/-- **`finish` with an equal-priority scheduler action** (module docstring). -/
theorem syscall.finish.appendPickV (hA : P0.ArchTotal ar) (s : S) (a : A) {Q : U64 → U64 → List U64}
    {R : U64 → List U64} {r t sc : U64} (h : SchedQueuesInv st T Cs Ω H s Q R)
    (htm : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) = 0#u64)
    (hrh : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) = 0#u64)
    (hdt : L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hrep : L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = 0#u64)
    (hcur : L.curW s = r) (hnidle : r ≠ L.idleW s) (hrun : L.mem s (stA r) = sched.TS_RUNNING)
    (hyield : L.mem s (yieldA r) = 0#u64)
    (hrinq : L.mem s (inqA r) = 0#u64) (hrsc : L.mem s (scA r) = sc) (hsc0 : sc ≠ 0#u64)
    (hactive : L.mem s (maxA sc) ≠ 0#u64) (hcsc : L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_SC) = sc)
    (hact : L.actionW s = t) (htT : t ∈ T) (tne : t ≠ r) (htrun : Runnable (L.mem s (stA t)))
    (htinq : L.mem s (inqA t) = 0#u64)
    (hpr : L.mem s (prioA r) = 255#u64) (hpt : L.mem s (prioA t) = 255#u64)
    (har : L.mem s (affA r) = L.cpu s) (hat : L.mem s (affA t) = L.cpu s) (hq : Q (L.cpu s) 255#u64 = []) :
    ∃ (s' : S) (a' : A), syscall.finish st ar s a = ok (s', a') ∧
      L.curW s' = r ∧ L.actionW s' = 0#u64 ∧
      SchedQueuesInv st T Cs Ω H s' (Function.update Q (L.cpu s) (Function.update (Q (L.cpu s)) 255#u64 [t])) R ∧
      L.mem s' (inqA t) = sched.Q_QUEUED ∧ L.mem s' (inqA r) = 0#u64 ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.CUR_SC) = sc ∧
      L.mem s' (stA r) = sched.TS_RUNNING ∧ L.mem s' (stA t) = L.mem s (stA t) ∧
      WritesIn st s s' (AppendPickW st s r t) := by
  have hrT : r ∈ T := hcur ▸ h.curT
  have hN := h.nodes _ h.cur
  obtain ⟨⟨s', a'⟩, esch, hp⟩ := W7.R.ST.specEx (sched.schedule.appendPickV (ar := ar) hA s a (r := r) (t := t) (sc := sc) h
    htm hrh hdt hrep hcur hnidle (Or.inl hrun) hrinq hrsc hsc0 hactive hcsc hact htT tne htrun htinq hpr hpt har hat hq)
  simp only [WP.uncurry'_pair] at hp
  obtain ⟨cur', act', h', it', ir', cs', w'⟩ := hp
  have kf : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504) → K.val ≠ 3592 →
      L.mem s' (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) := fun y hy K p q u v =>
    AppendPickW.keep_field w' h.tcbs hrT htT hN hy p q u v
  have sr : L.mem s' (stA r) = sched.TS_RUNNING := by
    rw [stA_eq, kf r hrT _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact hrun
  have st' : L.mem s' (stA t) = L.mem s (stA t) := by
    rw [stA_eq, kf t htT _ (by simp) (by simp) (by simp) (by simp)]
  have y' : L.mem s' (yieldA r) = 0#u64 := (kf r hrT _ (by simp) (by simp) (by simp) (by simp)).trans hyield
  have eact : sched.activate_thread st ar s' a' = ok (s', a') :=
    sched.activate_thread.id_running (st := st) (ar := ar) a' (by rw [cur']; exact y') (by rw [cur']; exact sr)
  have echk : vcpu.check st ar s' a' r = ok (s', a') := by
    unfold vcpu.check
    rw [eq_of_spec_fd (WP.spec_mono (obj.Tcb.state.spec s' r) fun _ e => e.trans sr), bind_ok]
    have ne : (sched.TS_RUNNING != sched.TS_RUNNING_VM) = true := by simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
    simp only [ne, ↓reduceIte]
  refine ⟨s', a', ?_, cur', act', h', it', ir', cs', sr, st', w'⟩
  unfold syscall.finish
  simp only [esch, eact, cur_thread_ok, cur', echk, bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]

end

end Fl4ProofsA64.P3
