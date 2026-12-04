/-
P3 (aarch64, A64-P3 Stage 3, T3 dispatch): **the shape of the dispatch top** (after x86 `VEAnyX.outerS3`).

* `A64RelS3`: **the record at a body's end** (the `KRec` of `P3/Stage3KEntryTopA`): the Stage-3 record at some ghost
  sets whose cores are `Cs`, with the body-end facts `BodyOKA` (`P3/Stage3BodyOKA`). `AR` is arbitrary: a line that
  also tracks a machine relation instantiates it (`withMRA AR0 MR ms`).
* `DispPostA`: what one system-call invocation gives. FL4's `decode_invocation`, **at the cap the invoked slot
  holds** (`capA st s slot`), returns; the spec outcome `Out` holds of some spec state; the current thread word is
  kept; `A64RelS3` holds there.

A group of lifted arms is an inductive scope predicate (`VsScopeA`, `CnScopeA`) with a `sound` theorem into
`DispPostA`; the top (`Stage3DispTopA`) is their disjunction. A new group adds a module and a disjunct.

The post does not re-establish `JSyscallA`: `syscall.finish` does, from `A64RelS3`.

`InvSpecA` is the spec side of one invocation, the shape each group discharges from its arms (`<Group>.invSpecA`,
e.g. `Stage3InvSpecIpcA`).

Named premises: none here.
-/
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3BodyOKA
import Fl4SpecA64.Ext.Invocation
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

open Fl4Spec Fl4SpecA64 Classical in
/-- [J] **The spec side of one invocation** (module docstring). `done` is `false` for a preempted perform. -/
def InvSpecA (calling blocking donate done : Bool) (label : Fl4SpecA64.Data) (args : List Fl4SpecA64.Data)
    (cptr : Fl4SpecA64.CapRef) (slot : Fl4SpecA64.CslotPtr) (cap : Fl4SpecA64.Cap)
    (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef)
    (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  ∃ oper σ1, (fl4DecodeInvocation (Z := Unit) calling false label args cptr slot cap excaps buffer).run σ =
      ({(.ok oper, σ)}, False) ∧
    setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    if done then
      ∃ reply, (.ok reply, σ') ∈ ((fl4PerformInvocation (Z := Unit) blocking calling donate oper).run σ1).1 ∧
        ∀ x, σ'.kheap σ.curThread = some (.tcb x) → x.tcbState = .restart → reply = []
    else (.error (), σ') ∈ ((fl4PerformInvocation (Z := Unit) blocking calling donate oper).run σ1).1

variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The record at a body's end** (module docstring). `n` is the core bound (`finish` uses
`fl4A64Platform.numNodes`); `Cs` the entry's kernel cores (`XSetsA.Cs`, which no body changes). -/
def A64RelS3 (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop :=
  ∃ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64),
    Z.Cs = Cs ∧
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m ∧
    Sched.BodyOKA σ m

/-- **One invocation's result** (module docstring). -/
def DispPostA (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (m : Fl4SpecA64.McState) (lbl len slot : U64) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (Out : Fl4SpecA64.State Unit → Prop) : Prop :=
  ∃ (r : core.result.Result Unit error.Exc) (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit),
    syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra = ok (r, s', a') ∧
      Out σ' ∧ L.curW s' = L.curW s ∧ A64RelS3 st AR ar nA n Cs s' a' σ' m

variable {st}

theorem A64RelS3.ofJ {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {Cs : Set U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (B : Sched.BodyOKA σ m) (hCs : Z.Cs = Cs := by rfl) : A64RelS3 st AR ar nA n Cs s a σ m :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCs, J, B⟩

end

end Fl4ProofsA64.P3
