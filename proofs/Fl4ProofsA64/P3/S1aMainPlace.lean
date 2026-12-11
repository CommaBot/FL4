import Fl4ProofsA64.P1.MdbLive

/-!
P3 (aarch64, W36 slot 4): **`SysPlace.reslot`: the same placement at another `(extra, slot)` pair** (a pure change of the two lookup parameters).

`SysPlace` has nine fields; only `ext` (the extra-cap slots), `src` (the invoked slot is an `OS` slot) and `slotw` (`CapSlotW`) mention `extra` / `slot`. So from `SysPlace … extra slot` and the three facts for `(extra', slot')`
(every nonzero extra slot of `extra'` is in `OS`, `slot' ∈ OS`, `CapSlotW … slot'`) the same record holds at `(extra', slot')`. Used on the main line: step 3's `Post3.place` is stated at that step's `(extra, slot)`; steps 4 and 5 need it at their own.
Premises: hypotheses only. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

theorem SysPlace.reslot {H : Heap} {Cs Sg Rp Nt OS : Set U64} {s : S}
    {extra extra' : Aeneas.Std.Array obj.Slot 3#usize} {slot slot' : U64}
    (P : SysPlace st H Cs Sg Rp Nt OS s extra slot)
    (he : ∀ x ∈ extra'.val, x ≠ 0#u64 → x ∈ OS) (hs : slot' ∈ OS) (hw : CapSlotW H.tcbs H.omega H.frame slot') :
    SysPlace st H Cs Sg Rp Nt OS s extra' slot' :=
  { heap := P.heap, os := P.os, win := P.win, ty := P.ty, core0 := P.core0, ext := he, src := hs, slotw := hw, wu := P.wu }

end Fl4ProofsA64.P1.W7.R.ST
