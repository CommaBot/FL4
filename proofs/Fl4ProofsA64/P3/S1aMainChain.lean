import Fl4ProofsA64.P1.QueueCallers
import Fl4ProofsA64.P1.S1aActExit
import Fl4ProofsA64.P3.EpRelA
import Fl4ProofsA64.P1.MdbTreeS
import Fl4ProofsA64.P1.MdbUt

/-!
P3 (aarch64, W36 slot 4): **the main line's non-pinned step premises, from the chain**. A step lemma asks for the scheduler queue invariant at `x`, the state after the `FAULT_IP` write.
* `sqi_of_exit`: an exit state of the run has `SchedQueuesInv` at `T = H.tcbs`, `Ω = H.omega`;
* `sqi_fip`: the `FAULT_IP` write of a TCB (offset 528) keeps it;
* `child_of_exit`: at an exit state, an `Untyped` slot with a key cap of its region in some `OS` slot has a CDT child (so a Retype of it does not reset);
* `scWord_omega`: an aligned word of an SC object of the heap is a word of `H.omega`.
Premises: hypotheses only. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {H : Heap}
variable {Cs OS Vc Uq Pt Pp Tb Hr Te Kt U : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
variable {K : capability.Cap → Prop} {Ty : S → Prop}

theorem sqi_of_exit {s : S} (E : S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s) :
    ∃ Q R, SchedQueuesInv st H.tcbs Cs H.omega H s Q R := by
  obtain ⟨⟨_, _, D⟩, -⟩ := E
  exact D.ch.blk.1

theorem sqi_fip {T Ω : Set U64} {s : S} {Q : U64 → U64 → List U64} {R : U64 → List U64} {r v : U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hr : r ∈ T) :
    SchedQueuesInv st T Cs Ω H (L.wr s (Endp.regA r layout.reg.FAULT_IP) v) Q R := by
  have e : Endp.regA r layout.reg.FAULT_IP = core.num.U64.wrapping_add r 528#u64 := by
    apply UScalar.eq_of_val_eq
    unfold Endp.regA layout.tcb.REGS layout.reg.FAULT_IP
    simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq]
    simp [U64.size_def, U64.numBits]
  rw [e]
  exact inv_wr_field h hr (by simp) (by simp) (by simp)

theorem child_of_exit {s : S} (E : S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s)
    {u x p b i : U64} {d : Bool} (hu : u ∈ OS) (hc : capA st s u = .Untyped p b i d) (hx : x ∈ OS) (hk : RngKeyA (capA st s x))
    (h1 : p.val ≤ (ptrA (capA st s x)).val) (h2 : (ptrA (capA st s x)).val < p.val + 2 ^ b.val) :
    ∀ v, cdt.ensure_no_children st s u ≠ ok (core.result.Result.Ok v) := by
  intro v he
  obtain ⟨-, hSE, -⟩ := E
  have A : StA st H OS s := hSE.1.sys.stz.1
  exact cdt.ensure_no_children.noKey hSE.2.2.2.1 A.1.tu.flat.1 A.2.1 hu hc he x hx hk ⟨h1, h2⟩

theorem scWord_omega {c b : U64} {z : Nat} (hc : H c = some (.sc z)) (ha : Aligned b) (hin : InObj c (.sc z) b) :
    b ∈ H.omega :=
  ⟨ha, c, .sc z, hc, Or.inr (Or.inl ⟨z, rfl⟩), hin⟩

end

end Fl4ProofsA64.P3
