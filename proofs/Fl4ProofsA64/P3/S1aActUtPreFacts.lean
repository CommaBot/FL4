import Fl4ProofsA64.P3.S1aActUtTcbNew
import Fl4ProofsA64.P3.S1aActUtPreFi

/-!
P3 (aarch64, Wave 36 slot 5 for slot 1): **the TCB facts of a retype's creation end** (`S1aRtEnd.tcbFacts`).

For the creation end `E : S1aRtEnd …` of a retype of one TCB (`dev = false`, `nt = 1`, `win = 1`; the kept heap is `H`): destination slot `djA dest off 0` of the end state `q` holds `Thread aligned`, is one of the end slots;
`H'` has the `Tcb` at `aligned` (nothing there in `H`), agrees with `H` elsewhere, `H'.tcbs = insert aligned H.tcbs`; `aligned` is a `TcbAddr` with `p + fi ≤ aligned` and `aligned + 2^12 ≤ p + 2^sb`
(`tcbHeap`/`tcbAddr`/`tcbWin` of `S1aActUtTcbNew`, `newSlot`, and `UtArgs.arithA` for `p + fi ≤ aligned`).
Premises: hypotheses only (`hch`: the source slot has a CDT child, so the decode does not reset; it is `TcbTgt.child`). No [S]/[J]/[W]. Not covered: other types or a larger window. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64}
  {OS Vc Ub U0 Ac0 OS1 Ac' : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {H' : Heap}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- **The TCB facts of the creation end** (module docstring). -/
theorem S1aRtEnd.tcbFacts
    (E : S1aRtEnd st H Cs OS Vc Ub U0 Ac0 s ia ie slot p sb fi false extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) (hwin : win.val = 1)
    (hch : ∀ v, cdt.ensure_no_children st s slot ≠ ok (core.result.Result.Ok v)) :
    capA st q (djA dest off 0) = .Thread aligned ∧ djA dest off 0 ∈ s1aRtSlots OS1 false nt us aligned win ∧
    H' aligned = some .tcb ∧ H aligned = none ∧ (∀ x, x ≠ aligned → H' x = H x) ∧ H'.tcbs = insert aligned H.tcbs ∧
    TcbAddr aligned ∧ p.val + fi.val ≤ aligned.val ∧ aligned.val + 2 ^ 12 ≤ p.val + 2 ^ sb.val := by
  obtain ⟨hT, hN, hS, hTs⟩ := S1aRtEnd.tcbHeap E rfl hnt hwin
  obtain ⟨hp, hw, -⟩ := S1aRtEnd.tcbWin E rfl hnt hwin
  have total := E.rt.creation.A.aw.trans E.rt.creation.A.pf
  have b0 : bjA aligned (zA nt.val us) 0 = aligned :=
    UScalar.eq_of_val_eq ((bj_facts (j := 0) (win := win.val) (by omega) total).1.trans (by simp))
  obtain ⟨hmem, hcap⟩ := E.rt.newSlot (j := 0) (by omega)
  have hA0 : p.val + fi.val ≤ aligned.val := by
    rcases E.rt.window with h | ⟨reset, args⟩
    · omega
    · have R := UtDecP.of_live E.rt.pre E.rt.sys.sys E.rt.place E.rt.source E.rt.sys.ln E.rt.sys.vr E.rt.sys.ly
      obtain ⟨-, -, -, hA0, -⟩ := UtArgs.arithA R.ty R.ext R.cap R.utv args
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hrst, -⟩ := args
      have hr : reset = false := by
        cases hb : reset
        · rfl
        · exact absurd (hrst.mp hb) (by rintro ⟨v, hv⟩; exact hch v hv)
      simpa [hr] using hA0
  refine ⟨?_, hmem, hT, hN, hS, hTs, S1aRtEnd.tcbAddr E rfl hnt hwin, hA0, hw⟩
  rw [hcap, b0, hnt]
  simp [newCapA]

end Fl4ProofsA64.P1.W7.R.ST
