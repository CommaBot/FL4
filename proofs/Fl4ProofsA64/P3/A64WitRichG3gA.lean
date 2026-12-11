/-
P3 (aarch64, A64 P7, line `rich`, E1 part 10): **`RichG3` at `w1r`** (the VSpace group of the whole-record witness):
assembled from `rich_s1`, `rich_tabOff`, `rich_tabExt`, `rich_unmPt`, `rich_vsOk`, `rich_bufVs`, `rich_bufOff` and
`rich_vsVc`. Hypotheses: `BootLayA`, `BootKsA`, `BootLay1`, `W1W`. New module.
-/
import Fl4ProofsA64.P3.A64WitRichG3fA
import Fl4ProofsA64.P3.A64WitRichG3cA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp

noncomputable section
open Classical

section g3g
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)

include hL hK P in
/-- **`RichG3` at `w1r`.** -/
theorem rich_g3 {A : Type} {AR : A → HwRootA → Prop} {U Ac : Set U64} {ia ie : Nat} {N E Rp : Set U64}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA BS} {a : A}
    (hW : W1W kb ib nc r now mt sl uw) :
    RichG3 bst AR (richZA kb ib nc) (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) U Ac w1Pp w1Tb w1Lv ia ie N E Rp
      w1BfA stack κ n J5 J7 (richS kb ib nc r now mt sl uw) a (richSA kb ib nc now mt sl) (richMA ib nc) where
  pp := rfl
  s1 := fun q h => rich_s1 h
  tabS1 := fun q h => rich_tabOff hL hK P hW (rich_s1 h)
  tabExt := rich_tabExt hL hK P hW
  unmPt := rich_unmPt hL hK P hW
  vsOk := rich_vsOk P
  bufVs := rich_bufVs P
  bufOff := rich_bufOff P hW
  vsVc := rich_vsVc P

end g3g
end
end Fl4ProofsA64.P3.Wit
