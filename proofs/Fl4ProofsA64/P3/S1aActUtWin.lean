import Fl4ProofsA64.P3.S1aActUtPlaceWit

/-!
P3 (aarch64, Wave 33 slot 4): **`SysPlace` over the grown heap for a Notification too, from the record field `utWin`.**

"A RAM Untyped lies in the kernel window" is `UtWinCapA` (`Stage3A`), the field `utWin` of the joint record `JStage3A`. It is not a fact of P1's chain.

* **`S1aRtIn.sysPlace_win`**: `sysPlace_ep` for an Endpoint **or** a Notification, given `UtWinCapA` at the start.
* **`ut_utWin`**: `UtWinCapA` at the Retype state, from the witness's joint record.

[V?] `sysPlace_win` at `new_type = 3`: its `UtWinCapA` premise is witnessed (`ut_utWin`), but no witness state creates a Notification.
Premises of `ut_utWin`: [P] `Wit2.OpaqueWA`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

theorem _root_.Fl4ProofsA64.P1.W7.R.ST.S1aRtIn.sysPlace_win {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 2 ∨ nt.val = 3) (h1 : H1 = H) (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q) (uw : UtWinCapA st OS s) :
    SysPlace st H' Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q extra slot := by
  have eOS := E.slots_en hnt h1 hsp
  have eT := E.tcbs_en hnt h1
  have source := E.sourceCap
  rw [hd] at source
  have inWin := uw slot E.place.src p sb fi source
  have omegaWin : ∀ b ∈ H'.omega, layout.PPTR_BASE.val ≤ b.val ∧ b.val < layout.PPTR_TOP.val := by
    rintro b ⟨al, t, k, obj, kind, inside⟩
    rcases E.creation.ex t k obj with old | ⟨-, j, hj, base, new⟩
    · rw [h1] at old
      exact E.place.win.omega b ⟨al, t, k, old, kind, inside⟩
    have bits := newKind_bitsA new E.creation.A.hn E.kept.us64
    have at_j := bj_facts hj (E.creation.A.aw.trans E.creation.A.pf)
    rw [← base] at at_j
    unfold InObj at inside
    rw [bits] at inside
    have low := E.creation.A.pa
    have high := E.creation.A.aw
    have top : layout.PPTR_BASE.val + 2 ^ 44 ≤ layout.PPTR_TOP.val := by
      rw [layout.PPTR_BASE.val_eq, layout.PPTR_TOP.val_eq]; norm_num
    omega
  have ty := E.slotTy_en hnt h1 hd hsp B
  rw [eOS] at ty ⊢
  exact
    { heap := E.heapOK
      os :=
        { slot := fun x hx => E.slotW_en hnt h1 (E.place.os.slot x hx)
          fit := E.place.os.fit
          disj := E.place.os.disj
          nz := E.place.os.nz }
      win := ⟨fun t ht => E.place.win.tcb t (by rw [eT] at ht; exact ht), omegaWin⟩
      ty := ty
      core0 := E.place.core0
      ext := E.place.ext
      src := E.place.src
      slotw := by
        rw [eT]
        exact ⟨E.place.slotw.1, fun o a b => (E.place.slotw.2 o a b).imp id fun g =>
          ⟨E.omega_en h1 g.1, fun f => g.2 (E.frame_en h1 g.1 f)⟩⟩
      wu := by rw [E.ksb]; exact E.place.wu }

/-- **Closed**: the RAM Untypeds of the Retype state lie in the kernel window. -/
theorem ut_utWin (O : Wit2.OpaqueWA) {r mt sl : U64} {uw : U64 → U64} (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : Wit2.WA) :
    UtWinCapA bst (w1OS KB IB 1) (witSu r wNow mt sl uw) :=
  (wit_JU (mt := mt) (uw := uw) O hsl hr a).utWin

end Fl4ProofsA64.P3.Wit
