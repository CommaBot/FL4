/-
P3 (AArch64, delete hooks E4; Architect Option H): **the MDB words across the deletion loop's slot steps** as the
three hook hypotheses of `P3/CnodeDelHookA` receive them: **`SwapMdbA`** (links and flags renamed by the
transposition), **`EmpMdbA`** (`EmpCtxA`'s `hrev`, `hfb`, `hnext`) and **`ZombMdbA`** (links and flags kept; the
written zombie covers a replaced thread / CNode object). Definitions only. No named premise. New module.
-/
import Fl4ProofsA64.P3.CnodeFinalA
import Fl4ProofsA64.P1.MdbSemA
import Fl4ProofsA64.P1.MdbTreeA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- The swap's MDB words: links and flags renamed by the transposition of `x` and `p`. -/
def SwapMdbA (G : List (List U64)) (x p : U64) (s r : S) : Prop :=
  ∀ a ∈ G.flatten, NxA st r (Equiv.swap x p a) = Equiv.swap x p (NxA st s a) ∧
    Fl4ProofsA64.P1.W7.R.ST.revA st r (Equiv.swap x p a) = Fl4ProofsA64.P1.W7.R.ST.revA st s a ∧
    fbA st r (Equiv.swap x p a) = fbA st s a

variable (st) in
/-- The emptying's MDB words (`EmpCtxA`'s `hrev`, `hfb`, `hnext`). -/
structure EmpMdbA (G : List (List U64)) (x : U64) (s r : S) : Prop where
  rev : ∀ a ∈ G.flatten, a ≠ x → Fl4ProofsA64.P1.W7.R.ST.revA st r a = Fl4ProofsA64.P1.W7.R.ST.revA st s a
  fb : ∀ a ∈ G.flatten, a ≠ x → fbA st r a =
    if NxA st s x ≠ 0#u64 ∧ a = NxA st s x then (fbA st s a || fbA st s x) else fbA st s a
  next : ∀ a ∈ G.flatten, a ≠ x → NxA st r a =
    if L.mem s (wa x 16#u64) ≠ 0#u64 ∧ a = L.mem s (wa x 16#u64) then NxA st s x else NxA st s a

variable (st) in
/-- The zombie write's MDB words, and the zombie covers a replaced thread / CNode object. -/
structure ZombMdbA (G : List (List U64)) (x : U64) (s r : S) : Prop where
  next : ∀ a ∈ G.flatten, NxA st r a = NxA st s a
  rev : ∀ a ∈ G.flatten, Fl4ProofsA64.P1.W7.R.ST.revA st r a = Fl4ProofsA64.P1.W7.R.ST.revA st s a
  fb : ∀ a ∈ G.flatten, fbA st r a = fbA st s a
  cover : ¬ IsZombieA (capA st s x) → UA (capA st r x) (capA st s x)

end

end

end Fl4ProofsA64.P3
