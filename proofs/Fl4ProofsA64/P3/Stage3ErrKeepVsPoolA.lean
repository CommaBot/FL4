/-
P3 (aarch64, A64-P3 Lift 1b, batch a): **`vspace.decode` on an ASID pool cap**: an `Err` other than `Preempted` keeps the
store and the arch state. Its own module: the make-assign body (a 28-way cap match, three loops and the High-VSpace
cases) is by far the largest branch of `vspace.decode`. No premise beyond P0's `ArchTotal`. New module.
-/
import Fl4ProofsA64.P3.Stage3ErrKeepMacA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : Fl4ProofsA64.P1.LawfulStore st]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem vspace.decode.errKA_asidPool (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (ptr base : Std.U64) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) :
    vspace.decode st ar s a lbl length slot (capability.Cap.AsidPool ptr base) call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  unfold vspace.decode
  errk_steps3
  all_goals (try errk_close3)

end

end

end Fl4ProofsA64.P3
