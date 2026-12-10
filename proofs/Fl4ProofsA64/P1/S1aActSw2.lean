import Fl4ProofsA64.P1.S1aActSw

/-!
P1 (aarch64, A64-P1 Wave-25 slot 1): **the candidate branch of `schedule`, and the tail's footprint** (third leaf, after `S1aActSw`).

* **`cand_choose.curFacts`**: `cand_choose` (`QueueSchedule`: `append`/`enqueue` the switch-to candidate, `set_action choose-new`, then
  `schedule_choose_new_thread`) leaves the queue invariant and `CurFacts`. Together with `sched.switch_to_thread.curFactsAct` (the candidate
  switched to directly) and `sched.schedule_choose_new_thread.curFacts` (action `choose-new`), these are the three ways `schedule` picks a
  new current thread when the action is not `resume`; each is followed by `set_action 0` (`sched.set_action.schedAct0`).
* **`CurFacts.free`**: a write footprint inside `L.Free` (the words `schedule`'s tail writes: the two refill rings, `CONSUMED`/`REPROGRAM`/
  `CUR_SC`/`ARMED`, `IPI_PENDING`) keeps `CurFacts` and the action. Words of the TCBs of `T` are never free.

**What is left for `sched.schedule.schedAct`** (stated, not proved): (1) `SchedAct` (at `act = 0`) through `awaken`, i.e. through
`timer::fire` and `awaken_loop` (not a leaf: `release_remove`, `possible_switch_to`, wake-ups); (2) the `bind` glue that unfolds `schedule`
down to the three branches above; (3) the tail (`switch_sched_context`, `set_next_interrupt`, `node_set REPROGRAM`, `send_pending`):
each is a `WritesIn … (L.Free …)` step in `sched.schedule.inv`'s proof, whose hypotheses (`hcq`, `htin`, `npn`, `hO4`, …) are built in
that proof body from `Good`; reusing them without copying ≈ 45 lines of it needs those hypotheses exposed by `schedule.inv` (an
existing-file change, W26-B/W27), after which each tail step is one `CurFacts.free` application.

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Ac Scs : Set U64} {Z : U64 → Nat} {A : Type _} {ar : machine.Arch A}

/-- **`cand_choose` leaves `CurFacts`** (module docstring). -/
theorem cand_choose.curFacts (hA : P0.ArchTotal ar) (s : S) (a : A) (act : obj.Tcb)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hact : L.actionW s = act) (hT : act ∈ T) (app : Bool) :
    (do
      let s5 ← if app then sched.append st s act else sched.enqueue st s act
      let s6 ← sched.set_action st s5 sched.ACTION_CHOOSE_NEW
      sched.schedule_choose_new_thread st ar s6 a) ⦃ s' _ => (∃ Q' R', SchedQueuesInv st T Cs Ω H s' Q' R') ∧
        CurFacts st s' ⦄ := by
  have hok := h.actOK (hact ▸ hT)
  rw [hact] at hok
  have hr : (L.mem s (inqA act) &&& sched.Q_RELEASE) = 0#u64 := by
    by_contra hc
    exact hok.2 _ (h.aff act hT) ((h.released act hT).1 hc)
  have hbd : L.mem s (scA act) ≠ 0#u64 := by have := hB.act (hact ▸ hT); rw [hact] at this; exact this
  refine WP.spec_bind (Pₘ := fun s5 => Post st T Cs Ω H Sg Ac s s5) ?_ ?_
  · split
    · exact WP.spec_mono (sched.append.sch s act Q R h hB hS.sg hT (fun _ => hr) (fun _ => hok.1) (fun _ => hbd)
        (fun _ => by have := hB.actA (hact ▸ hT); rwa [hact] at this)) fun s5 h5 => h5.1
    · exact WP.spec_mono (sched.enqueue.sch s act Q R h hB hS.sg hT (fun _ => hr) (fun _ => hok.1) (fun _ => hbd)
        (fun _ => by have := hB.actA (hact ▸ hT); rwa [hact] at this)) fun s5 h5 => h5.1
  rintro s5 ⟨⟨Q5, R5, h5⟩, hB5, f5⟩
  rw [choose_val]
  refine WP.spec_bind (sched.set_action.sch s5 1#u64 Q5 R5 h5 hB5 (hS.fr f5).sg (Or.inr (Or.inl rfl))
    (fun hT => absurd hT (one_notT h)) (fun hT => absurd hT (one_notT h)) (fun e => by simp at e)
    (fun hT => absurd hT (one_notT h))) ?_
  rintro s6 ⟨⟨⟨Q6, R6, h6⟩, hB6, f6⟩, -, -, -⟩
  exact sched.schedule_choose_new_thread.curFacts hA s6 a Q6 R6 h6 hB6 ((hS.fr f5).fr f6)

/-- **A write inside the free words keeps `CurFacts` and the action.** -/
theorem CurFacts.free {X : Set U64} {s s' : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hw : WritesIn st s s' (L.Free s Ω Cs)) (hs : CurFacts st s) :
    CurFacts st s' ∧ L.actionW s' = L.actionW s := by
  have hT := h.tcbs
  obtain ⟨ka, kc, ki, -⟩ := free_keys h hw
  have fld : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem s' (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) := by
    intro y hy K hK hK8
    refine hw.mem_eq (field_aligned (hT y hy) hK hK8) ?_
    rintro (hm | ⟨c, hc, o, ho, e⟩)
    · exact out_ne_field (h.omega _ hm) hy (hT y hy) hK rfl
    · exact node_ne_field (h.nodes c hc) (by simp only [LowFree] at ho; omega) hy (hT y hy) hK e.symm
  refine ⟨fun hne => ?_, ka⟩
  rw [ki, kc] at hne
  have hc : L.curW s ∈ T := h.curT
  have e1 : L.mem s' (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := fld _ hc 3592#u64 (by simp) (by simp)
  have e2 : L.mem s' (stA (L.curW s)) = L.mem s (stA (L.curW s)) := by
    rw [stA_eq]; exact fld _ hc 3328#u64 (by simp) (by simp)
  rw [kc, e1, e2]
  exact hs hne

end

end Fl4ProofsA64.P1
