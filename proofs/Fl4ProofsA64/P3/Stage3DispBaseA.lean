/-
P3 (aarch64, A64-P3 Stage 3, T3 dispatch): **the shape of the dispatch top** (after x86 `VEAnyX.outerS3`).

* `A64RelS3`: the Stage-3 record at some ghost sets (the post relation; `JStage3A` is its introduction).
* `DispPostA`: what one system-call invocation gives. FL4's `decode_invocation`, **at the cap the invoked slot
  holds** (`capA st s slot`), returns; the spec outcome `Out` holds of some spec state; the record holds there.

A group of lifted arms is an inductive scope predicate (`VsScopeA`, `CnScopeA`) with a `sound` theorem into
`DispPostA`; the top (`Stage3DispTopA`) is their disjunction. A new group adds a module and a disjunct.

Only the state relation is carried: the post does not re-establish `JSyscallA`'s exit facts (`Sched.exit_spec`,
`JSyscallA.ofSchedExit`).

Named premises: none here.
-/
import Fl4ProofsA64.P3.Stage3FinA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The post relation** (module docstring). -/
def A64RelS3 (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop :=
  ∃ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (n : Nat),
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m

/-- **One invocation's result** (module docstring). -/
def DispPostA (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (s : S) (a : A) (m : Fl4SpecA64.McState)
    (lbl len slot : U64) (blk call don fp : Bool) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (Out : Fl4SpecA64.State Unit → Prop) : Prop :=
  ∃ (r : core.result.Result Unit error.Exc) (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit),
    syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra = ok (r, s', a') ∧
      Out σ' ∧ A64RelS3 st AR ar nA s' a' σ' m

variable {st}

theorem A64RelS3.ofJ {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m) :
    A64RelS3 st AR ar nA s a σ m :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, J⟩

end

end Fl4ProofsA64.P3
