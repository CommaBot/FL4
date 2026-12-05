/-
P3 (AArch64, delete hooks W3 Reply): **the caller of a reply is blocked on reply or on receive** (A64 P1's
`ReplyInv0.back`, in the record's `BXI`), so the final Reply arm of `finalise_cap_object` for a thread in any other
state is unreachable.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BA
import Fl4ProofsA64.P3.DelEpRecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The caller of a reply** (module docstring). -/
theorem JStage3BA.replyCallerA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hH : H p = some .reply) (h0 : L.mem s (Endp.rTcbA p) ≠ 0#u64) :
    L.mem s (Endp.rTcbA p) ∈ Z.T ∧
      (L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_REPLY ∨
        L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_RECV) := by
  have blk := J.blkA
  have R := blk.2.2.1.2.1
  have hp : p ∈ H.replies := hH
  have b := R.back p hp h0
  have ht : L.mem s (Endp.rTcbA p) ∈ H.tcbs := b.2.1
  exact ⟨J.tcbs ▸ ht, b.2.2.2⟩

/-- `JStage3BA.replyCallerA` at `JStage3TA`. -/
theorem JStage3TA.replyCallerA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : U64} (hH : H p = some .reply) (h0 : L.mem s (Endp.rTcbA p) ≠ 0#u64) :
    L.mem s (Endp.rTcbA p) ∈ Z.T ∧
      (L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_REPLY ∨
        L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_RECV) :=
  J.toBA.replyCallerA hH h0

end

end

end Fl4ProofsA64.P3
