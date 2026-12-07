/-
P4 (DESIGN.md §9), S4 (VmFacts line), AArch64: **`VmFin` from the stage-3 record** (`vmFin_of_rec`): at any state `σ` with the
record `JStage3A` (the post-body state `τp` of every top, not only the entry state) `FinK σ` (`FinK.ofEntry`), `FrameNoWrapA`
(its `frame`), and `BoundSym`/`boundN` (both from `tcbBound_of`: a TCB's bound notification names that TCB back) hold.
Premise [P] `hl`: the platform bound `armGicvcpuNumlistregs ≤ 64` (`w1`/`w1r`: 20). New module.
-/
import Fl4ProofsA64.P4.AcVmAct
import Fl4ProofsA64.P4.AcInvQBridgeA

namespace Fl4ProofsA64.P4

open Aeneas Aeneas.Std fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4SpecA64
open Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`VmFin` at every state with the stage-3 record** (`hl` [P]: `numListRegs ≤ 64`). -/
theorem vmFin_of_rec
    (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hl : σ.archState.armGicvcpuNumlistregs ≤ 64) : VmFin σ :=
  ⟨{ lr := le_trans hl (by decide)
     bound := fun n x t tc u tu hu hb hn hx ht => by
       obtain ⟨y, hy, hyb⟩ := tcbBound_of X hu hb
       rw [hn] at hy
       cases hy
       rw [hx] at hyb
       cases hyb
       rw [hu] at ht
       cases ht
       exact hb
     boundN := fun p t n y hp hb hn => by
       obtain ⟨y', hy, hyb⟩ := tcbBound_of X hp hb
       rw [hn] at hy
       cases hy
       rw [hyb]; simp
     frame := (FinK.ofEntry X).frame }, FinK.ofEntry X⟩

end

end Fl4ProofsA64.P4
