/-
P3 (aarch64, A64-P3 Untyped, closure item C; Architect 04:38Z, J13): **`IdleAllA`**, the clause the retype drop
needs about every core's idle objects, and the drop premises it discharges. For the merge line to add to
`JStage3A`; until then the lemmas here take it as a named hypothesis in this exact shape.

* **[J] `IdleAllA`**: A64 P1's `A64Layout.idleIn` / `idleScIn` for every core: each core's `IDLE_THREAD` and
  `IDLE_SC` words lie in the idle area `[ia, ie)`; and every platform core's spec idle thread names an address of that
  area (`IdleNoFaultA` ranges over `numNodes`, which may exceed the cores of `Cs`).
* **`utIdleAll_dropA`**: with a removed set inside a RAM untyped of `OS` (which `A64Layout.idleOff` keeps off the idle
  area), no core's idle thread or idle SC and no platform idle thread is removed.
-/
import Fl4ProofsA64.P3.UtDropA
import Fl4ProofsA64.P1.MdbLive
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **[J] J13** (module docstring). -/
structure IdleAllA (ia ie : Nat) (Cs : Set U64) (m : Fl4SpecA64.McState) (s : S) : Prop where
  tcb : ∀ c ∈ Cs, ia ≤ (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD)).val ∧
    (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD)).val < ie
  sc : ∀ c ∈ Cs, ia ≤ (L.mem s (L.nodeAt s c layout.node.IDLE_SC)).val ∧
    (L.mem s (L.nodeAt s c layout.node.IDLE_SC)).val < ie
  spec : ∀ c < Fl4SpecA64.fl4A64Platform.numNodes,
    ∃ t : U64, m.idleThreadOf c = specPtr t ∧ ia ≤ t.val ∧ t.val < ie

variable {st}

/-- **The drop's idle premises** (module docstring). -/
theorem utIdleAll_dropA {ia ie : Nat} {Cs : Set U64} {m : Fl4SpecA64.McState} {s : S}
    (h : IdleAllA st ia ie Cs m s) {D : Set Fl4SpecA64.ObjRef} {p sb : U64}
    (off : ie ≤ p.val ∨ p.val + 2 ^ sb.val ≤ ia)
    (hD : ∀ a : U64, specPtr a ∈ D → p.val ≤ a.val ∧ a.val < p.val + 2 ^ sb.val) :
    (∀ c ∈ Cs, specPtr (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD)) ∉ D) ∧
      (∀ c ∈ Cs, specPtr (L.mem s (L.nodeAt s c layout.node.IDLE_SC)) ∉ D) ∧
      ∀ c < Fl4SpecA64.fl4A64Platform.numNodes, m.idleThreadOf c ∉ D := by
  have out : ∀ a : U64, ia ≤ a.val → a.val < ie → specPtr a ∉ D := fun a h1 h2 hd => by
    obtain ⟨g1, g2⟩ := hD a hd
    rcases off with o | o <;> omega
  refine ⟨fun c hc => out _ (h.tcb c hc).1 (h.tcb c hc).2, fun c hc => out _ (h.sc c hc).1 (h.sc c hc).2,
    fun c hc => ?_⟩
  obtain ⟨t, e, h1, h2⟩ := h.spec c hc
  rw [e]
  exact out t h1 h2

end Fl4ProofsA64.P3
