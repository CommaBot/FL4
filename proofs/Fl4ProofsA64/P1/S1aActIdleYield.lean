import Fl4ProofsA64.P1.S1aActIdlePrim3
import Fl4ProofsA64.P1.S1aActIdleExh
import Fl4ProofsA64.P1.QueueEntry
import Fl4ProofsA64.P1.QueueSchedInv

/-!
P1 (aarch64, Wave 32 slot 2): **`IdleInv` along the `Yield` path** (fourth leaf of the idle invariant's price).

* **`sched.update_timestamp.idleInv`**: `update_timestamp` writes the current core's `CUR_TIME` (48) and `CONSUMED` words only, neither
  of which is a thread/idle/SC word of the node, so `IdleInv` is kept (two `IdleInv.wrNode`). **`sched.update_timestamp.idleSk`** its `IdleSk`
  corollary (`IdleInv.sk`), for the entry's `ni`-free exit.

Premises: the placement facts `TcbPlaced`, `NodePlaced` of the current node, `idle ∈ T` (all in `BlkOK`/`SchedQueuesInv`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {A : Type _} {ar : machine.Arch A}

/-- A write of a non-`IDLE_THREAD` word of the current node keeps the idle thread. -/
theorem idleW_wrNode {s : S} {v off : U64} (hN : NodePlaced st T s (L.cpu s)) (hlt : off.val < 4288) (h8 : off.val % 8 = 0)
    (hoff : off.val ≠ 8) : L.idleW (L.wr s (L.nodeAt s (L.cpu s) off) v) = L.idleW s := by
  have w := writesIn_wr (st := st) (s := s) (v := v) (nodeAt_aligned hN hlt h8)
  unfold LawfulStore.idleW
  rw [w.2.1, nodeAt_of_ksb w.1]
  refine w.2.2 _ (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8])) ?_
  exact fun e => nodeAt_ne_of_off hN (by rw [idle8]; omega) hlt (by rw [idle8]; omega) e

/-- **`IdleInv0` from the queue invariant and the idle thread's state alone.**  Queued and released threads are runnable (`runQ`, `runR`),
the idle thread is not, so its `IN_QUEUES` word has neither bit (`queued`, `released`).  After this, `IdleInv0` through any step with
`SchedQueuesInv` at its end is the single fact that the step keeps the idle thread's `STATE` word. -/
theorem IdleInv0.of_queues {Ω : Set U64} {H : Heap} {Cs X : Set U64} {s : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hn : ¬ Runnable (L.mem s (stA (L.idleW s)))) : IdleInv0 st s := by
  have hT : L.idleW s ∈ T := h.idleT
  refine ⟨hn, ?_, ?_⟩
  · by_contra hq
    exact hn (h.runQ _ (h.aff _ hT) _ (h.prio _ hT) _ ((h.queued _ hT).1 hq))
  · by_contra hq
    exact hn (h.runR _ (h.aff _ hT) _ ((h.released _ hT).1 hq))

/-- `IdleInv` from the queue invariant, the idle thread's state and `IdleCsc`. -/
theorem IdleInv.of_queues {Ω : Set U64} {H : Heap} {Cs X : Set U64} {s : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hn : ¬ Runnable (L.mem s (stA (L.idleW s)))) (hc : IdleCsc st s) :
    IdleInv st s := ⟨IdleInv0.of_queues h hn, hc⟩

theorem sched.update_timestamp.idleInv (hA : P0.ArchTotal ar) (s : S) (a : A) (hT : TcbPlaced T)
    (hN : NodePlaced st T s (L.cpu s)) (hidT : L.idleW s ∈ T) (hI : IdleInv st s) :
    sched.update_timestamp st ar s a ⦃ s' _ => IdleInv st s' ⦄ := by
  unfold sched.update_timestamp
  step with sched.cur_time.spec as ⟨prev⟩
  refine WP.spec_bind (hA.now a) ?_
  rintro ⟨now, a1⟩ -
  try simp only [WP.uncurry'_pair]
  step with LawfulStore.cur_cpu_spec as ⟨c, ec⟩
  step with obj.node_set.spec as ⟨s1, e1⟩
  subst ec e1
  have h1 : IdleInv st (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now) :=
    IdleInv.wrNode hT hN hN hidT hI (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
      (fun _ => by simp [layout.node.CUR_TIME])
  step as ⟨used, _⟩
  step with sched.consumed.spec as ⟨i⟩
  step as ⟨total, _⟩
  step with sched.set_consumed.spec as ⟨s2, e2⟩
  rw [show ∀ s0 : S, L.nodeA s0 layout.node.CONSUMED = L.nodeAt s0 (L.cpu s0) layout.node.CONSUMED from
    fun _ => rfl] at e2
  subst e2
  have hN1 : NodePlaced st T (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now) (L.cpu s) := hN.wr
  have hN1' : NodePlaced st T (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now) (L.cpu (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now)) := by
    rw [L.cpu_wr]; exact hN1
  have hid1 : L.idleW (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now) ∈ T := by
    rw [idleW_wrNode hN (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]
    exact hidT
  have h2 : IdleInv st (L.wr (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now)
      (L.nodeAt (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now) (L.cpu (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now))
        layout.node.CONSUMED) total) := by
    exact IdleInv.wrNode hT hN1' hN1' hid1 h1 (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
      (fun _ => by simp [layout.node.CONSUMED])
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  have hnd : ¬ ((1#u64) > (1#u64)) := by simp
  simp only [hnd, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  first | exact h2 | (rw [L.cpu_wr] at h2 ⊢; exact h2)

theorem sched.update_timestamp.idleSk (hA : P0.ArchTotal ar) (s : S) (a : A) (hT : TcbPlaced T)
    (hN : NodePlaced st T s (L.cpu s)) (hidT : L.idleW s ∈ T) (hI : IdleInv st s) :
    sched.update_timestamp st ar s a ⦃ s' _ => W7.R.ST.IdleSk st s' ⦄ :=
  WP.spec_mono (sched.update_timestamp.idleInv hA s a hT hN hidT hI) fun _ h => IdleInv.sk h

end
end Fl4ProofsA64.P1
