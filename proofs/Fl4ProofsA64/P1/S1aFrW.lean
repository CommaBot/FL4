/-
P1 (aarch64, gen 137): **`UserOffUt` over the live frame words** (Architect ruling R1 of 03:36Z: the fact is
stated over MdbFrK's `FrameWords st OS s`, a function of the state, and moved to the ghost `Ub` at entry).

* **`UserOffFr st OS s`** := `UserOffUt st OS (FrameWords st OS s) s` (the ruled statement).
* **`UserOffUt.mono`** (antitone in the word set) and **`UserOffFr.toUb`** (with MdbNHO's `UbFr` and aligned `Ub`
  words, `Ub ⊆ FrameWords st OS s`): the entry transfer of R1.

Preservation across the arms is not in this module (sized in handoff §141). Named premises: none. Case facts:
S1aUser's `UserOffUt` (ruled gen 134), stated here at the ruled word set.
-/
import Fl4ProofsA64.P1.S1aUser
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-- **[ruled 03:36Z, R1] `UserOffUt` at the live non-device frame words** (module docstring). -/
def UserOffFr (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Prop :=
  UserOffUt st OS (FrameWords st OS s) s

/-- `UserOffUt` is antitone in the word set. -/
theorem UserOffUt.mono {U U' : Set U64} {s : S} (hs : ∀ w ∈ U', w ∈ U) (h : UserOffUt st OS U s) :
    UserOffUt st OS U' s :=
  ⟨fun u hu p b i hc w hw => h.1 u hu p b i hc w (hs w hw),
    fun u hu p b i hc hn w hw => h.2 u hu p b i hc hn w (hs w hw)⟩

/-- **R1's entry transfer**: a `Ub` of aligned words covered by live frames (`UbFr`) inherits `UserOffFr`. -/
theorem UserOffFr.toUb {Ub : Set U64} {s : S} (h : UserOffFr st OS s) (hU : UbFr st OS Ub s)
    (hal : ∀ b ∈ Ub, Aligned b) : UserOffUt st OS Ub s :=
  UserOffUt.mono (U := FrameWords st OS s) (fun w hw => ⟨hal w hw, hU w hw⟩) h

/-- At `Ub := FrameWords st OS s` the transfer is the identity. -/
theorem UserOffFr.toFw {s : S} (h : UserOffFr st OS s) : UserOffUt st OS (FrameWords st OS s) s := h

end ST
end R
end W7

end

end Fl4ProofsA64.P1
