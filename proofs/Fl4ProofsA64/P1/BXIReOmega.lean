-- GENERATED from Fl4Proofs/P2/../P1/FastFaultEntU.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P1 (AArch64, A64-P3 S1b gen 3): `BXI` over another word set

x86_64 `P1/FastFaultEntU.lean`'s `BXI.reΩ` (its first declaration; the fault-path lemmas after it are not ported):
`BXI` moves from `Ω` to any `Ω'` whose words are `Ω` words or words of a set `V` placed like kernel words (outside
the TCBs and nodes, off the endpoints and notifications), that holds the frame words `Sg` and the kernel-state
globals. Every invariant of `BXI` reads `Ω` only through "an `Ω` word is outside the TCBs / nodes / endpoints"
(anti-monotone) or "these words are `Ω` words" (`Sg`, the SCs' words, the block). The A64 layout bridge
(`P2/S1bOmega.lean`) takes `Ω' = Heap.omega H ∪` the ASID-table words (x86_64's `OmegaU`), so `AsidOff Ω' Sg` holds.
AArch64 delta: the globals' bound 223488 (`SgOK.ksΩ`). No premises beyond the theorem's hypotheses.
-/
import Fl4ProofsA64.P1.QueueBudget2  -- a64: x86_64 P1.FastTailFault
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- **`BXI` over another word set** (module docstring). -/
theorem BXI.reΩ {T Cs Ω Ω' V : Set U64} {H : Heap} {Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {s : S}
    (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hsub : ∀ a ∈ Ω', a ∈ Ω ∨ a ∈ V)
    (hV : ∀ a ∈ V, OutsideObjs st T Cs s a ∧
      ∀ e, (H e = some .ep ∨ H e = some .ntfn) → a.val + 8 ≤ e.val ∨ e.val + 16 ≤ a.val)
    (hSg : ∀ b ∈ Sg, b ∈ Ω')
    (hks : ∀ o : U64, o.val < 223488 → o.val % 8 = 0 → core.num.U64.wrapping_add (L.ksb s) o ∈ Ω') :  -- a64: 13568->223488
    BXI st T Cs Ω' H Sg Rp Scs Nt Z Ac s := by
  obtain ⟨⟨Q, R, hSQ⟩, hB, ⟨hO, hR, hX⟩, hSgK, hS⟩ := h
  obtain ⟨E, EQ, w1, w2, w3, w4, w5, w6⟩ := hSQ.eps
  have hΩ' : ∀ a ∈ Ω', OutsideObjs st T Cs s a := fun a ha =>
    (hsub a ha).elim (hSQ.omega a) fun hv => (hV a hv).1
  have w3' : ∀ e ∈ E, ∀ a ∈ Ω', a.val + 8 ≤ e.val ∨ e.val + 16 ≤ a.val := by
    intro e he a ha
    rcases hsub a ha with h1 | h1
    · exact w3 e he a h1
    · exact (hV a h1).2 e ((w6.2.2.1 e).1 he)
  refine ⟨⟨Q, R, { hSQ with eps := ⟨E, EQ, w1, w2, w3', w4, w5, w6⟩, omega := hΩ' }⟩, hB,
    ⟨{ hO with scW := fun c hc b hb hin => hSg _ ((hS.all c hc).2.2 b hb hin) }, hR, hX⟩,
    ⟨hSg, hSgK.ks, hks⟩, { hS with sub := hSg, ksΩ := hks }⟩

end

end Fl4ProofsA64.P1
