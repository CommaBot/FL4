/-
P1 (aarch64, gen 143): **`TabKeep`, the shared table frame** (Architect 06:55Z / 07:13Z, item 1).

* **`TabKeep st s s'`**: the state block's base and every ASID-table entry word (`AtOff j`) are kept. Stated verbatim
  as A64-S1A gen 7 defines it in `S1aArmCol` (par/a64-s1a `0aacb76b8`), so that S1A imports this one definition and
  deletes its local copy (with its copy of `TabKeep.ofW`, now in MdbArmTab). It is the pair MdbArmTab's
  `PoolOff.ofTab` / `PoolNamed.ofTab` / `PoolIdx.ofTab` read.
* **`TabKeep.refl`**, **`TabKeep.trans`**.

The a64 wrappers export it: `ArmQI.ofWK` (MdbArmTab), `ArmQI.ofDFK` (MdbArmDf), `ArmQI.ofDFBK` (MdbArmDfB),
`ArmQI.ofDMK` (MdbArmDm) and their `…_armQIK` tops, and the CNode top `cnode_armQIK` (MdbCnArmQ).

Named premises: none. Case facts: none.
-/
import Fl4ProofsA64.P1.QueueUnmD
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable (st) in
/-- **The block base and every ASID-table entry kept** (module docstring). -/
def TabKeep (s s' : S) : Prop :=
  L.ksb s' = L.ksb s ∧ ∀ j, L.mem s' (wa (L.ksb s') (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j))

theorem TabKeep.refl (s : S) : TabKeep st s s := ⟨rfl, fun _ => rfl⟩

theorem TabKeep.trans {s1 s2 s3 : S} (h1 : TabKeep st s1 s2) (h2 : TabKeep st s2 s3) : TabKeep st s1 s3 :=
  ⟨h2.1.trans h1.1, fun j => (h2.2 j).trans (h1.2 j)⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
