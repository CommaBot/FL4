/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c2 part 2): **the scheduler's switch to a thread**.

* **`sched.switch_to_thread.dmd`**: `switch_to_thread t` (`set_vm_root` writes nothing, QueueSwitch's
  `set_vm_root_same`; `dequeue`; the current node's `CUR_THREAD` word) is a `DMD p` step with `BlkOK` at its end
  (S1aCYieldTo's `qstep`, QueueSchedule's `set_cur_thread.sch`).

Named premises: [P] `P0.ArchTotal`.
-/
import Fl4ProofsA64.P1.S1aCBufAt

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 4000000 in
/-- **`switch_to_thread t` is a `DMD p` step** (module docstring). -/
theorem sched.switch_to_thread.dmd (hA : P0.ArchTotal ar) (p : U64) {s : S} (a : A) (t : U64) (h : BK s)
    (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s) (ht : t ∈ H.tcbs)
    (hbd : L.mem s (scA t) ≠ 0#u64) (hta : L.mem s (scA t) ∈ Ac) :
    sched.switch_to_thread st ar s a t ⦃ s' _ => DMD st H Cs p s s' ∧ BK s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  unfold sched.switch_to_thread
  refine WP.spec_bind (set_vm_root_same hA s a t) ?_
  rintro ⟨s1, a1⟩ e
  simp only [WP.uncurry'_pair] at e
  subst e
  refine WP.spec_bind (WP.spec_and (sched.dequeue.sch s1 t Q R q hB hSg ht)
    (K8.sched.dequeue.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s1 t q ht)) ?_
  rintro s2 ⟨⟨p2, -, -⟩, f2⟩
  obtain ⟨b2, -, d2⟩ := qstep p h h0 Y VR p2 f2
  obtain ⟨⟨Q2, R2, q2⟩, hB2, -, -, hSg2⟩ := id b2
  refine WP.spec_bind (WP.spec_and (sched.set_cur_thread.sch s2 t Q2 R2 q2 hB2 hSg2 ht
    (fun _ => by rw [p2.fr.sc t ht]; exact hbd) (fun _ => by rw [p2.fr.sc t ht]; exact hta))
    (sched.set_cur_thread.spec s2 t)) ?_
  rintro s3 ⟨⟨p3, -, -⟩, e3⟩
  have f3 : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s2 s3 := by
    rw [e3]; exact K8.foot_node (q2.nodes _ q2.cur) q2.cur (by rw [curth0]; omega) (by rw [curth0])
      (by rw [curth0]; omega)
  obtain ⟨b3, -, d3⟩ := qstep p b2 h0 d2.sym d2.vr p3 f3
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨d2.trans d3, b3⟩

end Fl4ProofsA64.P1.W7.R.ST
