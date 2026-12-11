import Fl4ProofsA64.P1.S1aActUtEnd

/-!
P3 (aarch64, Wave 36 slot 5 for slot 1): **where the new TCB sits and how the heap changes** (`RunCtx.grow`'s facts for the TCB retype step).

For the creation end `E : S1aRtEnd …` of a retype of one `Tcb` (`dev = false`, `nt = 1`, `win = 1`; the kept heap is the start heap `H`):
* **`S1aRtEnd.tcbHeap`**: `H'` has a `Tcb` at `aligned`, `H` had nothing there (the hole), `H'` and `H` agree elsewhere (`grow` and `ex`), so `H'.tcbs = insert aligned H.tcbs`.
* **`S1aRtEnd.tcbAddr`**: `aligned` is a `TcbAddr` (`SchedQueuesInv.tcbs` at `H'`).
* **`S1aRtEnd.tcbWin`**: the object lies in the source's range `[p, p + 2^sb)` (`CrtA.pa/aw`), 4096-aligned.
Premises: hypotheses only. No [S]/[J]/[W]. Not covered: other object types or a larger window. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64}
  {OS Vc Ub U0 Ac0 OS1 Ac' : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {H' : Heap}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- **The new TCB's heap** (module docstring). -/
theorem S1aRtEnd.tcbHeap
    (E : S1aRtEnd st H Cs OS Vc Ub U0 Ac0 s ia ie slot p sb fi dev extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win)
    (hdev : dev = false) (hnt : nt.val = 1) (hwin : win.val = 1) :
    H' aligned = some .tcb ∧ H aligned = none ∧ (∀ x, x ≠ aligned → H' x = H x) ∧ H'.tcbs = insert aligned H.tcbs := by
  have U := E.rt.creation
  have z12 : (zA nt.val us).val = 12 := by rw [hnt]; exact zA_1 us
  have total := U.A.aw.trans U.A.pf
  have b0 : bjA aligned (zA nt.val us) 0 = aligned :=
    UScalar.eq_of_val_eq ((bj_facts (j := 0) (win := win.val) (by omega) total).1.trans (by simp))
  have newT : H' aligned = some .tcb := by
    have := U.hn hdev 0 (by omega) .tcb (by rw [hnt]; simp [newKind])
    rwa [b0] at this
  have none0 : H aligned = none := by
    cases hH : H aligned with
    | none => rfl
    | some k =>
      exfalso
      have h1 := U.hole aligned k hH
      have h2 := U.whR hdev
      rw [hwin, z12] at h2
      have := Nat.two_pow_pos k.bits
      omega
  have same : ∀ x, x ≠ aligned → H' x = H x := fun x hx => by
    cases hH : H x with
    | some k => exact U.grow x k hH
    | none =>
      cases hH' : H' x with
      | none => rfl
      | some k' =>
        exfalso
        rcases U.ex x k' hH' with h | ⟨-, j, hj, rfl, -⟩
        · exact absurd (h.symm.trans hH) (by simp)
        · have : j = 0 := by omega
          subst this
          exact hx b0
  refine ⟨newT, none0, same, ?_⟩
  ext t
  simp only [Heap.tcbs, Set.mem_setOf_eq, Set.mem_insert_iff]
  by_cases h : t = aligned
  · subst h; simp [newT]
  · simp [h, same t h]

/-- **The new TCB is a `TcbAddr`** (module docstring). -/
theorem S1aRtEnd.tcbAddr
    (E : S1aRtEnd st H Cs OS Vc Ub U0 Ac0 s ia ie slot p sb fi dev extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win)
    (hdev : dev = false) (hnt : nt.val = 1) (hwin : win.val = 1) : TcbAddr aligned := by
  obtain ⟨newT, -⟩ := S1aRtEnd.tcbHeap E hdev hnt hwin
  obtain ⟨⟨Q, R, h⟩, -⟩ := E.blk
  exact h.tcbs aligned newT

/-- **The new TCB lies in the source's range**, 4096-aligned (module docstring). -/
theorem S1aRtEnd.tcbWin
    (E : S1aRtEnd st H Cs OS Vc Ub U0 Ac0 s ia ie slot p sb fi dev extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win)
    (hdev : dev = false) (hnt : nt.val = 1) (hwin : win.val = 1) :
    p.val ≤ aligned.val ∧ aligned.val + 2 ^ 12 ≤ p.val + 2 ^ sb.val ∧ aligned.val % 4096 = 0 := by
  have U := E.rt.creation
  have z12 : (zA nt.val us).val = 12 := by rw [hnt]; exact zA_1 us
  have aw := U.A.aw
  rw [hwin, z12] at aw
  exact ⟨U.A.pa, by omega, (S1aRtEnd.tcbAddr E hdev hnt hwin).align⟩
end Fl4ProofsA64.P1.W7.R.ST
