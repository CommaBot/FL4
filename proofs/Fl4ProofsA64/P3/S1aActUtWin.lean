import Fl4ProofsA64.P3.S1aActUtPlaceWit
import Fl4ProofsA64.P1.S1aActUtPlaceN

/-!
P3 (aarch64, Wave 33 slot 4): **`SysPlace` over the grown heap for a Notification too, from the record field `utWin`.**

"A RAM Untyped lies in the kernel window" is `UtWinCapA` (`Stage3A`), the field `utWin` of the joint record `JStage3A`. It is not a fact of P1's chain.

* **`S1aRtIn.sysPlace_win`**: `sysPlace_ep` for an Endpoint **or** a Notification, given `UtWinCapA` at the start.
* **`ut_utWin`**: `UtWinCapA` at the Retype state, from the witness's joint record.

Wave 35: the proof is `S1aRtIn.sysPlace_inWin` (`P1/S1aActUtPlaceN`), which takes the window fact for the invoked Untyped alone.

[V?] `sysPlace_win` at `new_type = 3`: its `UtWinCapA` premise is witnessed (`ut_utWin`), but no witness state creates a Notification.
Premises of `ut_utWin`: [P] `Wit2.OpaqueWA`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`.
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
    SysPlace st H' Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q extra slot :=
  E.sysPlace_inWin hnt h1 hd hsp B (by
    have source := E.sourceCap
    rw [hd] at source
    exact uw slot E.place.src p sb fi source)

/-- **`RtWin` is `UtWinCapA`'s window** (Wave 36: `RtWin` / `RtEN` / `RtFam` of `P1/S1aActUtPlaceN` carry the same constant, not a copy of `PPTR_BASE + 2^44`): a RAM Untyped cap of `OS` satisfies `RtWin p sb`. -/
theorem rtWin_of_utWinCapA {S : Type} {st : machine.Store S} [L : LawfulStore st] {OS : Set U64} {s : S}
    (uw : UtWinCapA st OS s) {u p sb fi : U64} (hu : u ∈ OS) (h : capA st s u = .Untyped p sb fi false) :
    RtWin p sb := uw u hu p sb fi h

/-- **Closed**: the RAM Untypeds of the Retype state lie in the kernel window. -/
theorem ut_utWin (O : Wit2.OpaqueWA) {r mt sl : U64} {uw : U64 → U64} (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : Wit2.WA) :
    UtWinCapA bst (w1OS KB IB 1) (witSu r wNow mt sl uw) :=
  (wit_JU (mt := mt) (uw := uw) O hsl hr a).utWin

end Fl4ProofsA64.P3.Wit
