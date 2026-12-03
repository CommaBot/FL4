/-
P1 (aarch64, gen 113): **`FrUb`, the live non-device frames' words in the ghost user-frame set `Ub`** (Architect
ruling of 2026-11-29 14:37Z, item 2): a field of MdbDelIn's `DelIn` / `DelR` (flat beside `VcTy` / `VcCap`, not in
`SysL`; `Ub` fixed, the set QueueVcTy's `VcTy` reads, "the words of the live non-device frames").

* **`FrUbP Ub c`** (cap-local): if `c` is a non-device `Frame ptr size …` cap, every aligned word of
  `[ptr, ptr + 2 ^ bits size)` is in `Ub`. **`FrUb st Ub OS s`**: MdbCapI's `CapInv (FrUbP Ub) OS s` (every `OS`
  slot's cap is `FrUbP`).
* It holds of `Null` and of every `Zombie` (**`FrUbP.null`**, **`FrUbP.zombie`**), so MdbCapI's `LoopME.ciM` carries
  it through the deletion loop; it passes along `AlikeA ∧ FE` (**`FrUbP.al`**: MdbFrE's `FE` keeps a non-device
  frame's pointer and size), so MdbCapI's `cdt.insert_with_cap.ciA` carries it through an insert; any step keeping
  the `OS` slots' words keeps it (`CapInv.keepO`).

Named premises: none. `FrUb` is owed at the entry layer with `DelIn`'s other fields (MdbDelIn's docstring).
-/
import Fl4ProofsA64.P1.MdbCapI
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

namespace W7
namespace R
namespace ST

variable {OS Ub : Set U64}

/-- **A non-device frame cap's words are in `Ub`** (module docstring). -/
def FrUbP (Ub : Set U64) (c : capability.Cap) : Prop :=
  ∀ ptr size rights x1 x2 x3 x4, c = .Frame ptr size rights false x1 x2 x3 x4 →
    ∀ bits, capability.FrameSize.bits size = ok bits →
      ∀ b : U64, Aligned b → ptr.val ≤ b.val → b.val < ptr.val + 2 ^ bits.val → b ∈ Ub

/-- **Every `OS` slot's non-device frame cap has its words in `Ub`** (module docstring). -/
def FrUb (st : machine.Store S) [L : LawfulStore st] (Ub OS : Set U64) (s : S) : Prop :=
  CapInv st (FrUbP Ub) OS s

theorem FrUbP.null (Ub : Set U64) : FrUbP Ub .Null := fun _ _ _ _ _ _ _ h => by cases h

theorem FrUbP.zombie (Ub : Set U64) (p t n : U64) : FrUbP Ub (.Zombie p t n) := fun _ _ _ _ _ _ _ h => by cases h

/-- `FrUbP` along `FE` (the frame's pointer and size kept). -/
theorem FrUbP.fe {d c : capability.Cap} (e : FE d c) (h : FrUbP Ub c) : FrUbP Ub d := by
  intro ptr size rights x1 x2 x3 x4 hd
  obtain ⟨r, y1, y2, y3, y4, e0⟩ := e.1 ptr size rights false x1 x2 x3 x4 hd
  exact h ptr size r y1 y2 y3 y4 e0

/-- `FrUbP` along `AlikeA ∧ FE` (MdbCapI's `ciA` closure). -/
theorem FrUbP.al {d c : capability.Cap} (_ : AlikeA d c ∨ d = .Null) (e : FE d c) (h : FrUbP Ub c) :
    FrUbP Ub d :=
  FrUbP.fe e h

theorem FrUb.keepO {s s' : S} (h : FrUb st Ub OS s) (k : OSKeep st OS s s') : FrUb st Ub OS s' :=
  CapInv.keepO h k

end ST
end R
end W7

end

end Fl4ProofsA64.P1
