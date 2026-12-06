import L4vRefX64.Prim

namespace L4vRefX64.Prim

open Classical

noncomputable section

/-- Isabelle `Set.Bex`, bounded existential quantification. -/
def holBex {α : Type} (S : Set α) (p : α → Bool) : Bool :=
  decide (∃ x ∈ S, p x = true)

/-- Operations used by the checked polymorphic definition of `cr3_addr_mask`. -/
class HolShiftMask (α : Type) where
  shiftLeft : α → Nat → α
  mask : Nat → α

instance {w : Nat} : HolShiftMask (BitVec w) where
  shiftLeft := holWordShiftl
  mask := holWordMask

end

end L4vRefX64.Prim
