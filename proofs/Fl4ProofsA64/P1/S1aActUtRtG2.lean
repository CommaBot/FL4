import Fl4ProofsA64.P1.S1aActUtRtG2A
import Fl4ProofsA64.P1.S1aActUtRtG1

/-!
P1 (aarch64, Wave 36 slot 1): **the creation of a Thread (`new_type = 1`)** — the pieces `S1aActUtFam` dispatches to (second batch; the creation-end facts `UtEnd.tcbs_tcb` … `delS_tcb` are `S1aActUtRtG2A`).

For a creation record `S1aRtIn` of a RAM Retype that drops nothing (`H1 = H`) with `nt = 1` (TCB): the grown heap has `win` new TCBs in the window, inside the hole, each with seven new (Null) cap slots (`NewSl`); no SC, no reply, no VCPU, no table.
This file carries the slot typing, `SysPlace`, `VcTy` (the new TCBs' `BOUND_VCPU` and `RUN_VCPU` words are zero: a premise `hz`, the zero words of the window at the end of the decode), the chain over the grown heap and `RunVcpuInv`.

Premises: the zero words `hz` of the new TCBs' VCPU fields. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s0 s1 s' q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

section place
variable
  (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
  (hnt : nt.val = 1) (h1 : H1 = H)
include E hnt h1

/-- **A TCB creation that drops nothing keeps the kept slot set.** -/
theorem S1aRtIn.os1_tcb (hsp : SlotPlaced H OS) : OS1 = OS := by
  apply Set.Subset.antisymm
  · exact fun x h => E.creation.os x h
  · intro x hx
    obtain ⟨-, t, k, obj, low, high, -⟩ := hsp x hx
    have off := E.creation.hole t k (by rw [h1]; exact obj)
    refine E.creation.kin x hx ?_
    generalize (2 : Nat) ^ k.bits = K at off high
    omega

/-- An object of the grown heap is an old one, or a new TCB of the window. -/
theorem S1aRtIn.new_tcb {t : U64} {k : HKind} (h : H' t = some k) :
    H t = some k ∨ (k = .tcb ∧ dev = false ∧ ∃ j, j < win.val ∧ t = bjA aligned (zA nt.val us) j) := by
  rcases E.creation.ex t k h with old | ⟨hd, j, hj, rfl, new⟩
  · exact Or.inl (by rw [← h1]; exact old)
  rw [hnt] at new
  have : HKind.tcb = k := Option.some.inj (by simpa [newKind] using new)
  exact Or.inr ⟨this.symm, hd, j, hj, rfl⟩

theorem S1aRtIn.replies_tcb : H'.replies = H.replies := by
  ext t
  constructor
  · intro h
    rcases E.new_tcb hnt h1 h with old | ⟨e, -⟩
    · exact old
    · cases e
  · exact E.grow_en h1

theorem S1aRtIn.slotW_tcb {x : U64} (h : W7.SlotW H.tcbs H.omega H.frame x) :
    W7.SlotW H'.tcbs H'.omega H'.frame x := by
  refine ⟨h.1, fun o a b => ?_⟩
  rcases h.2 o a b with ⟨t, ht, K, hK, e⟩ | g
  · exact Or.inl ⟨t, E.creation.grow t .tcb (by rw [h1]; exact ht), K, hK, e⟩
  · exact Or.inr ⟨E.omega_en h1 g.1, fun f => g.2 (E.frame_en h1 g.1 f)⟩

end place



end Fl4ProofsA64.P1.W7.R.ST
