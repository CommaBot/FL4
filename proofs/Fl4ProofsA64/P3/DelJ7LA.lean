/-
P3 (AArch64, delete hooks E4; Architect ruling 09:08Z, "a field no hook reads inside the loop may be restored at the
top"): **`J7LA`**, the deletion loop's J7 slot: `P3/Stage3J7A`'s `J7A` without `UserOffFr`.

`UserOffFr`'s childless clause reads the MDB successor of an untyped: no state-level argument keeps it across the
emptying of a slot (A64 P1 itself rebuilds it from `SysL`: `S1aColU.of`), and no finaliser hook reads it. The loop
carries `UbFr ∧ FrameOK`; the twin top restores `UserOffFr` from A64 P1's deletion top (`cdt.delete.s1aColU`), as it
does `SysL` (Option T). `J7A.toLA` enters the loop, `J7LA.toA` leaves it. No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3J7A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **J7 inside the deletion loop** (module docstring). -/
def J7LA (R : Set U64 → JSlotA S) : JSlotA S := fun Z H OS s σ m =>
  ∃ Pt Ub : Set U64,
    VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt ∧ PoolNamed st OS s ∧
    S1aArmCol st H Z.Cs OS Z.V Ub s ∧ (UbFr st OS Ub s ∧ FrameOK st H OS s) ∧ VcCap st Z.V OS s ∧ DevFrAl st OS s ∧
    HiCap511 st OS s ∧ (∀ p, SchedPageA st Z OS s p → p ∈ Pt) ∧
    (∀ b, VcW Z.V b → ∀ o : U64, o.val < 223488 → wa (L.ksb s) o ≠ b) ∧ FrUb st Ub OS s ∧ (∀ b ∈ Ub, Aligned b) ∧ (∀ b, VcW Z.V b → b ∉ Ub) ∧ R Pt Z H OS s σ m

variable {st}

/-- Entering the loop. -/
theorem J7A.toLA {R : Set U64 → JSlotA S} {Z : XSetsA} {H : Heap} {OS : Set U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (h : J7A st R Z H OS s σ m) : J7LA st R Z H OS s σ m := by
  obtain ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, r⟩ := h
  exact ⟨Pt, Ub, vr, pn, arm, ⟨capc.uf, capc.fo⟩, vc, df, hicap, link, vcks, r⟩

/-- Leaving the loop, with `UserOffFr` restored. -/
theorem J7LA.toA {R : Set U64 → JSlotA S} {Z : XSetsA} {H : Heap} {OS : Set U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (h : J7LA st R Z H OS s σ m)
    (uo : UserOffFr st OS s) : J7A st R Z H OS s σ m := by
  obtain ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, r⟩ := h
  exact ⟨Pt, Ub, vr, pn, arm, ⟨capc.1, uo, capc.2⟩, vc, df, hicap, link, vcks, r⟩

end

end

end Fl4ProofsA64.P3
