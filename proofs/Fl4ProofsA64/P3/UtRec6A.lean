/-
P3 (aarch64, A64-P3 Untyped): **TEMPORARY record facts, until record edit #6** (`UtRec6A`). The facts are read at
any state satisfying the unified record, so each use becomes a field projection once the edit lands.

* `utWin` (Architect-approved for #6): every RAM `Untyped` cap of `OS` lies in `[PPTR_BASE, PPTR_BASE + 2^44)`
  (preservation of `heapWin` at a creation).
* `vcBack`, `runBack`, `vcDeadRun` (NOT yet ruled): a VCPU's `TCB` word is answered by that thread's VCPU word; a
  thread's `RUN_VCPU` word by that VCPU's `RUN_CALLER`; a VCPU no cap names has no run caller. The drop of a region
  needs them for `VcRunA.vtcb` / `VcRunA.run`.

[J] `UtRec6A`. New definitions only.
-/
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.Stage3J7A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- Every RAM `Untyped` cap of `OS` lies in the kernel window. -/
def UtWinCapA (OS : Set U64) (s : S) : Prop :=
  ∀ u ∈ OS, ∀ p sb fi, capA st s u = .Untyped p sb fi false →
    layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ sb.val ≤ layout.PPTR_BASE.val + 2 ^ 44

/-- The facts of record edit #6 at one state (module docstring). -/
structure UtRec6FactsA (Z : XSetsA) (OS : Set U64) (s : S) : Prop where
  utWin : UtWinCapA st OS s
  vcBack : ∀ v ∈ Z.V, L.mem s v ≠ 0#u64 → L.mem s (wa (L.mem s v) 3664#u64) = v
  runBack : ∀ t ∈ Z.T, L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (wa (L.mem s (runVcpuA t)) 24#u64) = t
  vcDeadRun : ∀ v ∈ Z.V, DeadA st OS .vcpu s v → L.mem s (wa v 24#u64) = 0#u64

/-- **[J] TEMPORARY** (module docstring): the facts of record edit #6 hold wherever the unified record does. -/
def UtRec6A {A : Type} (ar : machine.Arch A) (nA : U64) : Prop :=
  ∀ (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (n : Nat) (s : S)
    (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState),
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m →
      UtRec6FactsA st Z OS s

end Fl4ProofsA64.P3
