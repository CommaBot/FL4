import Fl4ProofsA64.P1.QueueSchedStep

/-!
P1 (aarch64, A64-P1 Wave-25 slot 1): **the footprint lemma for the scheduler-action invariant** (`SchedAct`).

* **`ActKey st s`**: the five words the resume-path facts of the current thread read: the node's `SCHED_ACTION`, `CUR_THREAD` and
  `IDLE_THREAD` words (`actionW`, `curW`, `idleW`) and the current thread's `STATE` and `IN_QUEUES` words. An `abbrev` tuple, as the key
  pattern of AGENTS.md "Proof records" asks.
* **`SchedAct st s`** (the invariant whose price the slot's report gives): at the resume action, a non-idle current thread is runnable
  and in neither the ready nor the release queue. It reads `ActKey` only.
* **`SchedAct.ofKey`**: equal keys, equal `SchedAct`. **`ActKey.of_writesIn`**: a footprint that avoids the five words keeps the key.
  Together (`SchedAct.of_writesIn`): every step whose `WritesIn` footprint avoids those words keeps `SchedAct` with no further proof;
  only the steps that may write them (the `set_thread_state` / queue / action / `cur_thread` families) need their own lemma.

No premise; nothing is hypothesised about any step. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **The words the resume-path facts of the current thread read** (module docstring). -/
abbrev ActKey (s : S) : U64 × U64 × U64 × U64 × U64 :=
  (L.actionW s, L.curW s, L.idleW s, L.mem s (stA (L.curW s)), L.mem s (inqA (L.curW s)))

variable (st) in
/-- **At the resume action, a non-idle current thread is runnable and in no ready or release queue.** -/
def SchedAct (s : S) : Prop :=
  L.actionW s = 0#u64 → L.idleW s ≠ L.curW s →
    Runnable (L.mem s (stA (L.curW s))) ∧ (L.mem s (inqA (L.curW s)) &&& sched.Q_QUEUED) = 0#u64 ∧
      (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64

/-- **Equal keys, equal `SchedAct`.** -/
theorem SchedAct.ofKey {s s' : S} (h : SchedAct st s) (e : ActKey st s' = ActKey st s) : SchedAct st s' := by
  simp only [ActKey, Prod.mk.injEq] at e
  obtain ⟨ea, ec, ei, es, eq⟩ := e
  intro h0 hn
  rw [ea] at h0
  rw [ei, ec] at hn
  rw [es, eq]
  exact h h0 hn

/-- **A footprint that avoids the five words keeps the key.** -/
theorem ActKey.of_writesIn {s s' : S} {A : U64 → Prop} (w : WritesIn st s s' A)
    (ha : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) (hna : ¬ A (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    (hc : Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)) (hnc : ¬ A (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD))
    (hi : Aligned (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD)) (hni : ¬ A (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD))
    (hs : Aligned (stA (L.curW s))) (hns : ¬ A (stA (L.curW s)))
    (hq : Aligned (inqA (L.curW s))) (hnq : ¬ A (inqA (L.curW s))) : ActKey st s' = ActKey st s := by
  have nd : ∀ o, L.nodeAt s' (L.cpu s') o = L.nodeAt s (L.cpu s) o := fun o => by
    rw [w.2.1, nodeAt_of_ksb w.1]
  have ea : L.actionW s' = L.actionW s := by
    unfold LawfulStore.actionW; rw [nd]; exact w.2.2 _ ha hna
  have ec : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; rw [nd]; exact w.2.2 _ hc hnc
  have ei : L.idleW s' = L.idleW s := by
    unfold LawfulStore.idleW; rw [nd]; exact w.2.2 _ hi hni
  simp only [ActKey, ea, ec, ei, w.2.2 _ hs hns, w.2.2 _ hq hnq]

/-- **A footprint that avoids the five words keeps `SchedAct`.** -/
theorem SchedAct.of_writesIn {s s' : S} {A : U64 → Prop} (h : SchedAct st s) (w : WritesIn st s s' A)
    (ha : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) (hna : ¬ A (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    (hc : Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)) (hnc : ¬ A (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD))
    (hi : Aligned (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD)) (hni : ¬ A (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD))
    (hs : Aligned (stA (L.curW s))) (hns : ¬ A (stA (L.curW s)))
    (hq : Aligned (inqA (L.curW s))) (hnq : ¬ A (inqA (L.curW s))) : SchedAct st s' :=
  h.ofKey (ActKey.of_writesIn w ha hna hc hnc hi hni hs hns hq hnq)

end Fl4ProofsA64.P1
