import Fl4ProofsA64.P1.S1aActIdleInv
import Fl4ProofsA64.P1.S1aActIdlePrim
import Fl4ProofsA64.P1.LocalVcpuKeep
import Fl4ProofsA64.P1.S1aActPrim
import Fl4ProofsA64.P1.QueueSchedule

/-!
P1 (aarch64, Wave 32 slot 2): **`IdleInv` through the node-word and thread-state primitives** (third leaf of the idle invariant's price; the analogue of
`S1aActPrim` / `S1aActPrim2` for `set_action`, `set_thread_state`, `schedule_tcb`, `reschedule_required`).

* **`IdleInv.wrNode`**: a write of a word of the current core's node at an offset other than `CUR_THREAD` (0), `IDLE_THREAD` (8), `CUR_SC` (24)
  keeps `IdleInv` (`IdleInv.of_writesIn`); **`sched.set_action.idleInv`** is the instance at `SCHED_ACTION` (16).
* **`IdleInv.wrState`**: writing the `STATE` word of a thread other than the idle thread keeps `IdleInv`. **`sched.schedule_tcb.idleInv`**,
  **`sched.set_thread_state.idleInv`** (the state write, then `schedule_tcb`, whose only write is `set_action`): for `t ≠ idle`.
* **`sched.reschedule_required.idleInv`**: the candidate of the action word (runnable, hence not the idle thread by `IdleInv`) is enqueued (`enqueue.idleInv`), then
  `set_action`.

The side condition `t ≠ idle` is a hypothesis (S1aActIdlePrim). No other premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Ac : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}

theorem curSc24 : layout.node.CUR_SC.val = 24 := by simp [layout.node.CUR_SC]

/-- Two words of one placed node at different offsets differ. -/
theorem nodeAt_ne_of_off {s : S} {c o1 o2 : U64} (hN : NodePlaced st T s c) (h1 : o1.val < 4288) (h2 : o2.val < 4288)
    (hne : o1.val ≠ o2.val) : L.nodeAt s c o1 ≠ L.nodeAt s c o2 := fun e => by
  have := congrArg UScalar.val e
  rw [nodeAt_val hN h1, nodeAt_val hN h2] at this
  omega

/-- Words of two placed nodes at offsets that differ when the nodes are the same differ. -/
theorem nodeAt_ne_gen {s : S} {c1 c2 o1 o2 : U64} (hN1 : NodePlaced st T s c1) (hN2 : NodePlaced st T s c2)
    (h1 : o1.val < 4288) (h2 : o2.val < 4288) (hne : c1 = c2 → o1.val ≠ o2.val) :
    L.nodeAt s c1 o1 ≠ L.nodeAt s c2 o2 := by
  by_cases hc : c1 = c2
  · subst hc; exact nodeAt_ne_of_off hN1 h1 h2 (hne rfl)
  · exact nodeAt_ne_cpu hN1 hN2 h1 h2 hc

/-- **A write of a word of a node (of the current core's node: other than its thread and SC words) keeps `IdleInv`** (module docstring). -/
theorem IdleInv.wrNode {s : S} {c v off : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hNc : NodePlaced st T s c)
    (hidT : L.idleW s ∈ T) (hI : IdleInv st s) (hlt : off.val < 4288) (h8 : off.val % 8 = 0)
    (hoff : c = L.cpu s → off.val ≠ 0 ∧ off.val ≠ 8 ∧ off.val ≠ 24) :
    IdleInv st (L.wr s (L.nodeAt s c off) v) := by
  have w := writesIn_wr (st := st) (s := s) (v := v) (nodeAt_aligned hNc hlt h8)
  refine hI.of_writesIn w
    (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8]))
    (fun e => nodeAt_ne_gen hN hNc (by rw [idle8]; omega) hlt (fun hc => by rw [idle8]; have := hoff hc.symm; omega) e)
    (nodeAt_aligned hN (by rw [curth0]; omega) (by rw [curth0]))
    (fun e => nodeAt_ne_gen hN hNc (by rw [curth0]; omega) hlt (fun hc => by rw [curth0]; have := hoff hc.symm; omega) e)
    (nodeAt_aligned hN (by rw [curSc24]; omega) (by rw [curSc24]))
    (fun e => nodeAt_ne_gen hN hNc (by rw [curSc24]; omega) hlt (fun hc => by rw [curSc24]; have := hoff hc.symm; omega) e)
    (by rw [stA_eq]; exact field_aligned (hT _ hidT) (by simp) (by simp))
    (fun e => node_ne_field hNc hlt hidT (hT _ hidT) (K := 3328#u64) (by simp) (by rw [stA_eq] at e; exact e.symm))
    (field_aligned (hT _ hidT) (K := 3592#u64) (by simp) (by simp))
    (fun e => node_ne_field hNc hlt hidT (hT _ hidT) (K := 3592#u64) (by simp) e.symm)
    (field_aligned (hT _ hidT) (K := 3464#u64) (by simp) (by simp))
    (fun e => node_ne_field hNc hlt hidT (hT _ hidT) (K := 3464#u64) (by simp) e.symm)

/-- **`set_action` keeps `IdleInv`.** -/
theorem sched.set_action.idleInv (s : S) (v : U64) (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hidT : L.idleW s ∈ T)
    (hI : IdleInv st s) : sched.set_action st s v ⦃ s' => IdleInv st s' ⦄ :=
  WP.spec_mono (sched.set_action.spec s v) fun s' e => by
    subst e
    exact IdleInv.wrNode hT hN hN hidT hI (by rw [act_val]; omega) (by rw [act_val])
      (fun _ => by rw [act_val]; omega)

/-- **`set_reprogram_on` keeps `IdleInv`** (the `REPROGRAM` word of any placed node). -/
theorem sched.set_reprogram_on.idleInv (s : S) (c : U64) (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s))
    (hNc : NodePlaced st T s c) (hidT : L.idleW s ∈ T) (hI : IdleInv st s) :
    sched.set_reprogram_on st s c ⦃ s' => IdleInv st s' ⦄ :=
  WP.spec_mono (sched.set_reprogram_on.spec s c) fun s' e => by
    subst e
    exact IdleInv.wrNode hT hN hNc hidT hI (by rw [repr_val]; omega) (by rw [repr_val])
      (fun _ => by rw [repr_val]; omega)

/-- **Writing the `STATE` word of a thread other than the idle thread keeps `IdleInv`.** -/
theorem IdleInv.wrState {s : S} {t v : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hidT : L.idleW s ∈ T)
    (ht : t ∈ T) (hI : IdleInv st s) (hne : L.idleW s ≠ t) : IdleInv st (L.wr s (stA t) v) := by
  have al : Aligned (stA t) := by rw [stA_eq]; exact field_aligned (hT t ht) (by simp) (by simp)
  have w := writesIn_wr (st := st) (s := s) (v := v) al
  have hiT := hT _ hidT
  refine hI.of_writesIn w
    (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8]))
    (fun e => node_ne_field hN (by rw [idle8]; omega) ht (hT t ht) (K := 3328#u64) (by simp) (by rw [stA_eq] at e; exact e))
    (nodeAt_aligned hN (by rw [curth0]; omega) (by rw [curth0]))
    (fun e => node_ne_field hN (by rw [curth0]; omega) ht (hT t ht) (K := 3328#u64) (by simp) (by rw [stA_eq] at e; exact e))
    (nodeAt_aligned hN (by rw [curSc24]; omega) (by rw [curSc24]))
    (fun e => node_ne_field hN (by rw [curSc24]; omega) ht (hT t ht) (K := 3328#u64) (by simp) (by rw [stA_eq] at e; exact e))
    (by rw [stA_eq]; exact field_aligned hiT (by simp) (by simp))
    (fun e => tcb_word_ne hiT (hT t ht) (K1 := 3328#u64) (K2 := 3328#u64) (by simp) (by simp) (fun h => absurd h hne)
      (by rw [stA_eq, stA_eq] at e; exact e))
    (field_aligned hiT (K := 3592#u64) (by simp) (by simp))
    (fun e => tcb_word_ne hiT (hT t ht) (K1 := 3592#u64) (K2 := 3328#u64) (by simp) (by simp) (fun _ => by simp)
      (by rw [stA_eq] at e; exact e))
    (field_aligned hiT (K := 3464#u64) (by simp) (by simp))
    (fun e => tcb_word_ne hiT (hT t ht) (K1 := 3464#u64) (K2 := 3328#u64) (by simp) (by simp) (fun _ => by simp)
      (by rw [stA_eq] at e; exact e))

/-- **`schedule_tcb` keeps `IdleInv`** (its only write is `set_action`). -/
theorem sched.schedule_tcb.idleInv (s : S) (t : obj.Tcb) (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s))
    (hidT : L.idleW s ∈ T) (hI : IdleInv st s) : sched.schedule_tcb st s t ⦃ s' => IdleInv st s' ⦄ := by
  unfold sched.schedule_tcb
  step with sched.cur_thread.spec as ⟨t1, e1⟩
  step with tcb_eq.blk as ⟨b, eb⟩
  split
  · step with sched.action.spec as ⟨i, ei⟩
    split
    · step with sched.is_schedulable.spec' as ⟨b1, eb1⟩
      split
      · exact (WP.spec_ok _).2 hI
      · exact sched.set_action.idleInv s _ hT hN hidT hI
    · exact (WP.spec_ok _).2 hI
  · exact (WP.spec_ok _).2 hI

/-- **`set_thread_state` keeps `IdleInv`** (for `t ≠ idle`). -/
theorem sched.set_thread_state.idleInv {X : Set U64} (s : S) (t : obj.Tcb) (v : U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hI : IdleInv st s) (hne : L.idleW s ≠ t) :
    sched.set_thread_state st s t v ⦃ s' => IdleInv st s' ⦄ := by
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s t v) fun s1 e1 => ?_
  subst e1
  have hN : NodePlaced st T s (L.cpu s) := h.nodes _ h.cur
  have hI1 : IdleInv st (L.wr s (stA t) v) := IdleInv.wrState h.tcbs hN h.idleT ht hI hne
  refine sched.schedule_tcb.idleInv _ t h.tcbs ?_ ?_ hI1
  · rw [LawfulStore.cpu_wr]; exact hN.ksb (L.ksb_wr _ _ _)
  · obtain ⟨-, -, ei, -⟩ := wr_state_keys (v := v) h ht
    rw [ei]; exact h.idleT

/-- **`reschedule_required` keeps `IdleInv`**: the candidate of the action word is runnable, hence not the idle thread; it is enqueued, then `set_action`. -/
theorem sched.reschedule_required.idleInv (s : S) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) (hI : IdleInv st s) :
    sched.reschedule_required st s ⦃ s' => IdleInv st s' ⦄ := by
  unfold sched.reschedule_required
  step with sched.action.spec as ⟨act, act_post⟩
  refine WP.spec_bind (Pₘ := fun s1 => IdleInv st s1 ∧ (∃ Q1 R1, SchedQueuesInv st T Cs Ω H s1 Q1 R1)) ?_ ?_
  · split
    · split
      · rename_i h1 h2
        have hT : act ∈ T := by
          rcases h.action with e | e | e
          · rw [← act_post] at e; exfalso; rw [e, resume_val] at h1; simp at h1
          · rw [← act_post] at e; exfalso; rw [e, choose_val] at h2; simp at h2
          · rw [← act_post] at e; exact e
        have hrun : Runnable (L.mem s (stA act)) := by
          have := (h.actOK (act_post ▸ hT)).1; rw [← act_post] at this; exact this
        have hbd : L.mem s (scA act) ≠ 0#u64 := by
          have := hB.act (act_post ▸ hT); rw [← act_post] at this; exact this
        have hne : L.idleW s ≠ act := fun e => hI.1.1 (e ▸ hrun)
        step with sched.is_schedulable.spec as ⟨b, hb⟩
        split
        · exact WP.spec_mono (WP.spec_and (sched.enqueue.idleInv s act Q R h hS hT hI hne)
            (sched.enqueue.sch s act Q R h hB hS hT (fun _ => hb ‹_›) (fun _ => hrun)
              (fun _ => hbd) (fun _ => hB.sact act hT (Or.inr (Or.inr (Or.inl act_post.symm))) hbd)))
            fun s1 h1 => ⟨h1.1, h1.2.1.1⟩
        · exact (WP.spec_ok _).2 ⟨hI, Q, R, h⟩
      · exact (WP.spec_ok _).2 ⟨hI, Q, R, h⟩
    · exact (WP.spec_ok _).2 ⟨hI, Q, R, h⟩
  · rintro s1 ⟨hI1, Q1, R1, h1⟩
    rw [choose_val]
    exact sched.set_action.idleInv s1 _ h1.tcbs (h1.nodes _ h1.cur) h1.idleT hI1

/-- **A write of the `CUR_THREAD` word keeps `IdleKey0`.** -/
theorem IdleKey0.wrCur {s : S} {t : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hidT : L.idleW s ∈ T) :
    IdleKey0 st (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) t) = IdleKey0 st s := by
  have hlt : layout.node.CUR_THREAD.val < 4288 := by rw [curth0]; omega
  have w := writesIn_wr (st := st) (s := s) (v := t) (nodeAt_aligned hN hlt (by rw [curth0]))
  exact IdleKey0.of_writesIn w
    (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8]))
    (fun e => nodeAt_ne_of_off hN (by rw [idle8]; omega) hlt (by rw [idle8, curth0]; omega) e)
    (by rw [stA_eq]; exact field_aligned (hT _ hidT) (by simp) (by simp))
    (fun e => node_ne_field hN hlt hidT (hT _ hidT) (K := 3328#u64) (by simp) (by rw [stA_eq] at e; exact e.symm))
    (field_aligned (hT _ hidT) (K := 3592#u64) (by simp) (by simp))
    (fun e => node_ne_field hN hlt hidT (hT _ hidT) (K := 3592#u64) (by simp) e.symm)

/-- **A write of the `CUR_THREAD` word keeps `IdleInv0`** (`switch_to_thread` / `switch_to_idle_thread`: `IdleCsc` is not kept when the idle thread becomes
current; `schedule`'s `switch_sched_context` restores it). -/
theorem IdleInv0.wrCur {s : S} {t : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hidT : L.idleW s ∈ T)
    (hI : IdleInv0 st s) : IdleInv0 st (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) t) :=
  hI.ofKey (IdleKey0.wrCur hT hN hidT)

/-- **A write of the `CUR_THREAD` word of a thread other than the idle thread keeps `IdleInv`.** -/
theorem IdleInv.wrCur {s : S} {t : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hidT : L.idleW s ∈ T)
    (hI : IdleInv st s) (hne : L.idleW s ≠ t) :
    IdleInv st (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) t) := by
  have hlt : layout.node.CUR_THREAD.val < 4288 := by rw [curth0]; omega
  have k0 := IdleKey0.wrCur (t := t) hT hN hidT
  have ei : L.idleW (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) t) = L.idleW s := congrArg (·.1) k0
  have ec : L.curW (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) t) = t := by
    unfold LawfulStore.curW
    rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
    exact L.mem_wr_same (nodeAt_aligned hN hlt (by rw [curth0]))
  exact ⟨hI.1.ofKey k0, fun hid => by rw [ei, ec] at hid; exact absurd hid hne⟩

/-- **A write inside the free words keeps `IdleInv0`** (the tail of `schedule`; `SchedMid`'s closure). -/
theorem IdleInv0.free {X : Set U64} {s s' : S} (h : SchedQueuesInvX st T Cs Ω H X s Q R)
    (hw : WritesIn st s s' (L.Free s Ω Cs)) (hI : IdleInv0 st s) : IdleInv0 st s' := by
  have hT := h.tcbs
  obtain ⟨-, -, ei, -⟩ := free_keys h hw
  have fld : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem s' (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) := by
    intro y hy K hK hK8
    refine hw.mem_eq (field_aligned (hT y hy) hK hK8) ?_
    rintro (hm | ⟨c, hc, o, ho, e⟩)
    · exact out_ne_field (h.omega _ hm) hy (hT y hy) hK rfl
    · exact node_ne_field (h.nodes c hc) (by simp only [LowFree] at ho; omega) hy (hT y hy) hK e.symm
  have hidT : L.idleW s ∈ T := h.idleT
  refine hI.ofKey ?_
  simp only [IdleKey0, ei]
  rw [stA_eq, inqA_eq, fld _ hidT 3328#u64 (by simp) (by simp), fld _ hidT 3592#u64 (by simp) (by simp)]

end

end Fl4ProofsA64.P1
