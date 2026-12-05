/-
P3 (aarch64, A64-P3 Lift 1b, batch a): **`vspace.decode`'s `Err` other than `Preempted` keeps the store and the arch
state** (`DecErrKeepA` for the VSpace / ASID / Frame caps). Split by cap: the AsidControl branch (a 28-way match inside
the make-pool body) is its own theorem. Hand-written from `gen_errk3.py`'s shape; no premise beyond P0's `ArchTotal`.
New module.
-/
import Fl4ProofsA64.P3.Stage3ErrKeepMacA
import Fl4ProofsA64.P3.Stage3ErrKeepVsA
import Fl4ProofsA64.P3.Stage3ErrKeepVsPoolA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : Fl4ProofsA64.P1.LawfulStore st]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem vspace.decode.errKA_asidCtl (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) :
    vspace.decode st ar s a lbl length slot capability.Cap.AsidControl call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  unfold vspace.decode
  errk_steps3
  all_goals (try errk_close3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem vspace.decode.errKA_other (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (cap : capability.Cap) (hne : cap ≠ capability.Cap.AsidControl)
    (hne2 : ∀ p b, cap ≠ capability.Cap.AsidPool p b) (call : Bool) (buf : Std.U64)
    (ex : Array obj.Slot 3#usize) :
    vspace.decode st ar s a lbl length slot cap call buf ex ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  have h_vspace_decode_frame := @vspace.decode_frame.errKA S A st ar L hA
  have h_vspace_decode_page_table := @vspace.decode_page_table.errKA S A st ar L hA
  have h_vspace_decode_vspace_flush := @vspace.decode_vspace_flush.errKA S A st ar L hA
  cases cap
  all_goals (first | exact absurd rfl hne | exact absurd rfl (hne2 _ _) |
    (unfold vspace.decode; errk_steps3; all_goals (try errk_close3)))

theorem vspace.decode.errKA (hA : ArchTotal ar) (s : S) (a : A) (lbl length : Std.U64) (slot : obj.Slot)
    (cap : capability.Cap) (call : Bool) (buf : Std.U64) (ex : Array obj.Slot 3#usize) :
    vspace.decode st ar s a lbl length slot cap call buf ex ⦃ ErrKeepA s a ⦄ := by
  by_cases h : cap = capability.Cap.AsidControl
  · subst h; exact vspace.decode.errKA_asidCtl hA s a lbl length slot call buf ex
  by_cases h2 : ∃ p b, cap = capability.Cap.AsidPool p b
  · obtain ⟨p, b, rfl⟩ := h2
    exact vspace.decode.errKA_asidPool hA s a lbl length slot p b call buf ex
  exact vspace.decode.errKA_other hA s a lbl length slot cap h (fun p b e => h2 ⟨p, b, e⟩) call buf ex

end

end

end Fl4ProofsA64.P3
