import Fl4ProofsA64.P1.QueueBlock
import Fl4ProofsA64.P1.S1aActKey

/-!
P1 (aarch64, Wave 32 slot 2): **the idle thread's invariant `IdleInv`** (the first leaf of its price, as `S1aActKey` is for `SchedAct`).

* **`IdleInv0 s`**: the idle thread is not runnable (`TS_IDLE`) and its `IN_QUEUES` word has no `Q_QUEUED` and no `Q_RELEASE` bit (it is in no ready or
  release queue).
* **`IdleCsc s`**: when the idle thread is current, the current SC is its `SC` field (what `switch_sched_context` sets at the end of every `schedule`;
  it fails *inside* `schedule`, between `switch_to_idle_thread` and `switch_sched_context`).
* **`IdleInv s := IdleInv0 s ∧ IdleCsc s`**; `IdleSk` of S1aActIdleExh follows (**`IdleInv.sk`**: `IdleInv0`'s first part and `IdleCsc`).
* **`IdleScW s`** (separate, not part of `IdleInv`): the node's `IDLE_SC` word is the idle thread's `SC` field. Only `smp::stall` needs it (it sets `CUR_SC` to the
  `IDLE_SC` word); it is kept apart because `schedule`'s tail may write any low node word (`L.Free`), so it cannot ride the `IdleInv0` predicate through
  `SchedMid`'s closure.
* **`IdleKey0`**, **`IdleKeyC`** (the words the two read), **`IdleInv0.ofKey`**, **`IdleCsc.ofKey`**, **`IdleInv.of_writesIn`**: a footprint that avoids the
  idle thread's `STATE` / `IN_QUEUES` / `SC` words and the node's `CUR_THREAD` / `IDLE_THREAD` / `CUR_SC` / `IDLE_SC` words keeps `IdleInv`; only the steps
  that may write those words (the `set_thread_state` / queue / `cur_thread` / `CUR_SC` families) need their own lemma (S1aActIdlePrim).
* (S1aActIdleInvWit) **`boot_idleInv`**: `IdleInv` at the boot state.

Named premises: none; nothing is hypothesised about any step. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **The idle thread is not runnable, in no queue, and the node's `IDLE_SC` is its `SC`** (module docstring). -/
def IdleInv0 (s : S) : Prop :=
  ¬ Runnable (L.mem s (stA (L.idleW s))) ∧ (L.mem s (inqA (L.idleW s)) &&& sched.Q_QUEUED) = 0#u64 ∧
    (L.mem s (inqA (L.idleW s)) &&& sched.Q_RELEASE) = 0#u64

variable (st) in
/-- **The node's `IDLE_SC` word is the idle thread's `SC` field** (module docstring). -/
def IdleScW (s : S) : Prop := L.mem s (L.nodeA s layout.node.IDLE_SC) = L.mem s (scA (L.idleW s))

variable (st) in
/-- **With the idle thread current, the current SC is its `SC`** (module docstring). -/
def IdleCsc (s : S) : Prop := L.idleW s = L.curW s → L.cscW s = L.mem s (scA (L.idleW s))

variable (st) in
/-- **The idle thread's invariant** (module docstring). -/
def IdleInv (s : S) : Prop := IdleInv0 st s ∧ IdleCsc st s

variable (st) in
/-- **The words `IdleInv0` reads.** -/
abbrev IdleKey0 (s : S) : U64 × U64 × U64 :=
  (L.idleW s, L.mem s (stA (L.idleW s)), L.mem s (inqA (L.idleW s)))

variable (st) in
/-- **The words `IdleCsc` reads.** -/
abbrev IdleKeyC (s : S) : U64 × U64 × U64 × U64 :=
  (L.idleW s, L.curW s, L.cscW s, L.mem s (scA (L.idleW s)))

theorem IdleInv0.ofKey {s s' : S} (h : IdleInv0 st s) (e : IdleKey0 st s' = IdleKey0 st s) : IdleInv0 st s' := by
  simp only [IdleKey0, Prod.mk.injEq] at e
  obtain ⟨-, es, eq⟩ := e
  unfold IdleInv0
  rw [es, eq]
  exact h

theorem IdleCsc.ofKey {s s' : S} (h : IdleCsc st s) (e : IdleKeyC st s' = IdleKeyC st s) : IdleCsc st s' := by
  simp only [IdleKeyC, Prod.mk.injEq] at e
  obtain ⟨ei, ec, ecs, es⟩ := e
  intro hid
  rw [ecs, es]
  rw [ei, ec] at hid
  exact h hid

theorem IdleInv.sk {s : S} (h : IdleInv st s) :
    L.idleW s = L.curW s → ¬ Runnable (L.mem s (stA (L.idleW s))) ∧ L.cscW s = L.mem s (scA (L.idleW s)) :=
  fun hid => ⟨h.1.1, h.2 hid⟩

/-- **The node words after a footprint that avoids the node's idle / current words.** -/
theorem node_keep_of_writesIn {s s' : S} {A : U64 → Prop} (w : WritesIn st s s' A) (o : U64)
    (ha : Aligned (L.nodeAt s (L.cpu s) o)) (hn : ¬ A (L.nodeAt s (L.cpu s) o)) :
    L.mem s' (L.nodeA s' o) = L.mem s (L.nodeA s o) := by
  unfold LawfulStore.nodeA
  rw [w.2.1, nodeAt_of_ksb w.1]
  exact w.2.2 _ ha hn

/-- **A footprint that avoids the idle thread's `STATE`, `IN_QUEUES` words and the node's `IDLE_THREAD` word keeps `IdleKey0`.** -/
theorem IdleKey0.of_writesIn {s s' : S} {A : U64 → Prop} (w : WritesIn st s s' A)
    (hi : Aligned (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD)) (hni : ¬ A (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD))
    (hs : Aligned (stA (L.idleW s))) (hns : ¬ A (stA (L.idleW s)))
    (hq : Aligned (inqA (L.idleW s))) (hnq : ¬ A (inqA (L.idleW s))) : IdleKey0 st s' = IdleKey0 st s := by
  have ei : L.idleW s' = L.idleW s := by
    unfold LawfulStore.idleW
    rw [w.2.1, nodeAt_of_ksb w.1]; exact w.2.2 _ hi hni
  simp only [IdleKey0, ei, w.2.2 _ hs hns, w.2.2 _ hq hnq]

/-- **A footprint that avoids the idle thread's `SC` word and the node's `IDLE_THREAD`, `CUR_THREAD`, `CUR_SC` words keeps `IdleKeyC`.** -/
theorem IdleKeyC.of_writesIn {s s' : S} {A : U64 → Prop} (w : WritesIn st s s' A)
    (hi : Aligned (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD)) (hni : ¬ A (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD))
    (hc : Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)) (hnc : ¬ A (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD))
    (hk : Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_SC)) (hnk : ¬ A (L.nodeAt s (L.cpu s) layout.node.CUR_SC))
    (hq : Aligned (scA (L.idleW s))) (hnq : ¬ A (scA (L.idleW s))) : IdleKeyC st s' = IdleKeyC st s := by
  have ei : L.idleW s' = L.idleW s := by
    unfold LawfulStore.idleW
    rw [w.2.1, nodeAt_of_ksb w.1]; exact w.2.2 _ hi hni
  have ec : L.curW s' = L.curW s := by
    unfold LawfulStore.curW
    rw [w.2.1, nodeAt_of_ksb w.1]; exact w.2.2 _ hc hnc
  have ek : L.cscW s' = L.cscW s := by
    unfold LawfulStore.cscW
    exact node_keep_of_writesIn w _ hk hnk
  simp only [IdleKeyC, ei, ec, ek, w.2.2 _ hq hnq]

/-- **A footprint that avoids the idle thread's `SC` / `STATE` / `IN_QUEUES` words and the node's `IDLE_THREAD`, `CUR_THREAD`, `CUR_SC` words keeps
`IdleInv`.** -/
theorem IdleInv.of_writesIn {s s' : S} {A : U64 → Prop} (h : IdleInv st s) (w : WritesIn st s s' A)
    (hi : Aligned (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD)) (hni : ¬ A (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD))
    (hc : Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)) (hnc : ¬ A (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD))
    (hk : Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_SC)) (hnk : ¬ A (L.nodeAt s (L.cpu s) layout.node.CUR_SC))
    (hs : Aligned (stA (L.idleW s))) (hns : ¬ A (stA (L.idleW s)))
    (hq : Aligned (inqA (L.idleW s))) (hnq : ¬ A (inqA (L.idleW s)))
    (hsc : Aligned (scA (L.idleW s))) (hnsc : ¬ A (scA (L.idleW s))) : IdleInv st s' :=
  ⟨h.1.ofKey (IdleKey0.of_writesIn w hi hni hs hns hq hnq),
    h.2.ofKey (IdleKeyC.of_writesIn w hi hni hc hnc hk hnk hsc hnsc)⟩

end Fl4ProofsA64.P1
