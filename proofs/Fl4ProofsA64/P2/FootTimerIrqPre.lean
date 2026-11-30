/-
# P2 (AArch64 local timer): the x86_64 P1 helpers the timer-interrupt footprint modules use

The generated AArch64 copies of `P2/FootTimerIrq*.lean` (`port_p2_a64.py`) name four x86_64 P1 lemmas that no
AArch64 module has. Their AArch64 copies, with x86_64's statements and proofs (the bodies they reason about,
`sched.is_schedulable`, `sporadic.ready`, `U64.sub`, are the same on AArch64):

* `node_outside_sc` (x86_64 `P1/FastFaultInv.lean`): a node word lies outside every SC whose words are `Ω` words;
* `is_schedulable_congr` (x86_64 `P1/FastRREnt.lean`): `is_schedulable` reads the thread's state (as runnable or
  not), its SC word, the SC's `REFILL_MAX` word and its queue word;
* `u64_sub0`, `sporadic.ready_of` (x86_64 `P1/FastRRSum.lean`).

It also imports P2-A64's `P1/FastVmLocal.lean` for `num_domains_ne_one_false` and `P1/QueueHeap.lean` for
`ntfn_word_val` (x86_64: both reached through `P1/LocalTimer.lean`).

No named premises.
-/
import Fl4ProofsA64.P1.LocalTimer
import Fl4ProofsA64.P1.FastVmLocal
import Fl4ProofsA64.P1.QueueHeap
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- A node word is outside every SC whose words are `Ω` words (x86_64 `P1/FastFaultInv.lean`). -/
theorem node_outside_sc {T Cs Ω : Set U64} {s : S} {sc : U64} {sb : Nat} {off : U64}
    (hN : NodePlaced st T s (L.cpu s)) (hcC : L.cpu s ∈ Cs) (hΩ : ∀ a ∈ Ω, OutsideObjs st T Cs s a)
    (scW : ∀ b, Aligned b → InSC sc sb b → b ∈ Ω) (ho : off.val < 4288) (h8 : off.val % 8 = 0) :
    Outside (L.nodeAt s (L.cpu s) off) sc sb := by
  by_contra hc
  unfold Outside at hc
  have hm := scW _ (nodeAt_aligned hN ho h8) ⟨by omega, by omega⟩
  have := (hΩ _ hm).2.2 _ hcC
  rw [nodeAt_val hN ho] at this hc
  omega

/-- `is_schedulable` reads `t`'s state (as runnable or not), its SC word, the SC's `REFILL_MAX` word and `t`'s
queue word (x86_64 `P1/FastRREnt.lean`). -/
theorem is_schedulable_congr {s s' : S} {t : U64}
    (hr : Runnable (L.mem s' (stA t)) ↔ Runnable (L.mem s (stA t)))
    (hsc : L.mem s' (scA t) = L.mem s (scA t))
    (hm : L.mem s (scA t) ≠ 0#u64 → L.rmax s' (L.mem s (scA t)) = L.rmax s (L.mem s (scA t)))
    (hq : L.mem s' (inqA t) = L.mem s (inqA t)) :
    sched.is_schedulable st s' t = sched.is_schedulable st s t := by
  unfold sched.is_schedulable
  rw [eq_of_spec_fd (sched.is_runnable.spec (L := L) s' t), eq_of_spec_fd (sched.is_runnable.spec (L := L) s t)]
  have hd : decide (L.mem s' (stA t) = sched.TS_RUNNING ∨ L.mem s' (stA t) = sched.TS_RESTART ∨
      L.mem s' (stA t) = sched.TS_RUNNING_VM) = decide (L.mem s (stA t) = sched.TS_RUNNING ∨
      L.mem s (stA t) = sched.TS_RESTART ∨ L.mem s (stA t) = sched.TS_RUNNING_VM) := by
    unfold Runnable at hr; exact decide_eq_decide.2 hr
  rw [hd]; simp only [bind_ok]
  split
  · simp only [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s' t), eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t), hsc,
      bind_ok, eq_of_spec_fd (obj.Sc.is_null.spec _)]
    split
    · rfl
    · rename_i h0
      have h0' : L.mem s (scA t) ≠ 0#u64 := by simpa using h0
      unfold sporadic.sc_active
      simp only [eq_of_spec_fd (obj.Sc.refill_max.spec (L := L) s' _),
        eq_of_spec_fd (obj.Sc.refill_max.spec (L := L) s _), hm h0', bind_ok,
        eq_of_spec_fd (sched.in_release_queue.spec (L := L) s' t),
        eq_of_spec_fd (sched.in_release_queue.spec (L := L) s t), hq]
  · rfl

/-- `x - 0 = x` (x86_64 `P1/FastRRSum.lean`). -/
theorem u64_sub0 (x : U64) : x - 0#u64 = ok x := by
  obtain ⟨z, hz, hv⟩ := spec_ex_fd (U64.sub_spec (x := x) (y := 0#u64) (by scalar_tac))
  rw [hz]; congr 1; apply UScalar.eq_of_val_eq; simp at hv; omega

/-- `ready` read at any state whose head starts no later than its current time (x86_64 `P1/FastRRSum.lean`). -/
theorem sporadic.ready_of {X : S} {sc : obj.Sc} (h : (L.refill X sc (L.rhead X sc)).time ≤ L.curTime X) :
    sporadic.ready st X sc = ok true := by
  rw [eq_of_spec_fd (sporadic.ready.spec (L := L) X sc)]; simp [h]

end

end Fl4ProofsA64.P1
