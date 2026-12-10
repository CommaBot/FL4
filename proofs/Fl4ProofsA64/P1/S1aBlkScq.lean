import Fl4ProofsA64.P1.QueueBlock
import Fl4ProofsA64.P1.QueueSchedule

/-!
P1 (aarch64, W36 slot 2): **`SCq` of every SC of `Scs` at a `BlkOK` state** (`BlkOK.scq`), and of the current SC (`BlkOK.curScq`).

`SCq st s Ω sc zo` (`QueueSc.lean`) is what `syscall.syscall.yield.switch_ok` takes as `hq` for the current SC; it is not a field of `BlkOK`, but its parts are: `RefillsWF` when active (`SCsOK.all`), the SC's words inside `Sg ⊆ Ω` (`SCsOK.all` and `SgOK.sub`), and the placement of the `CONSUMED` and `MAX` words (`XInv`'s `ObjsOK.sc`, `maxA_facts`).
The proof is the one of `QueueSchedule.lean:698` (also `QueueFootS`, `FastTailRR`), whose inputs are exactly `BlkOK`'s components.

Premises: none (hypotheses only). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

section

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}

/-- **`SCq` of an SC of `Scs` at a `BlkOK` state.** -/
theorem BlkOK.scq (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) {c : U64} (hc : c ∈ Scs) : SCq st s Ω c (Z c) := by
  have hO := h.2.2.1.1
  have hS := h.2.2.2.1
  have hsub := h.2.2.2.2.sub
  obtain ⟨hP, hz⟩ := hO.sc _ hc
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
  obtain ⟨a1, a2, a3⟩ := maxA_facts hO hc
  exact ⟨(hS.all _ hc).1, fun b hb hi => hsub _ ((hS.all _ hc).2.2 b hb hi),
    ⟨⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩, by unfold Aligned; rw [hv, hcv]; omega⟩, ⟨a2, a3⟩, a1⟩

/-- **`SCq` of the current SC at a `BlkOK` state.** -/
theorem BlkOK.curScq (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) : SCq st s Ω (L.cscW s) (Z (L.cscW s)) :=
  h.scq h.2.2.1.2.2.cur

end

end Fl4ProofsA64.P1
