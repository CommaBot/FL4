import Fl4ProofsA64.P3.S1aActUtPreStep3
import Fl4ProofsA64.P3.S1aMainInv
import Fl4ProofsA64.P3.S1aCfgStep
import Fl4ProofsA64.P3.S1aRunUser2

/-!
P3 (aarch64, W36 slot 4): **the definitions of main-line step 3**: the slot conventions `mainCf` and the form of `MainInv` at its exit (`MainInv3Stmt`). The step itself is `step3_leaf_g`, entered in the run by `main_run_3_of` (`S1aMainRun3Y2`).

Premises: none (definitions only).
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **The main line's slot conventions of step 3**: source Untyped in root slot `53`, destination slot `1001`, the extra cap (the root CNode cap) in slot `2`, the Untyped of size bits `20`. -/
abbrev mainCf : Tcb3Cfg where
  k := 53#u64
  d := 1001#u64
  x := 2#u64
  sb := 20#u64
  klt := by simp
  dlt := by simp
  xlt := by simp

/-- **The obligation: `MainInv` at the exit of step 3** (the statement of `main_inv_3`, as a `Prop`).
From the old part before the step (`MainOld` at the state after the prefix, `rcPre s4 c`), the write set `W3` and `Post3`, and the layout facts that hold for the new TCB `t` (`MainDisj`, `IdlDisj`, `KsDisj`: from `Post3.addr` and the boot layout),
`MainInv g'.H p y` holds with the step-3 values `MainP.AtExit3 p` of the changing words. `H.tcbs` of `MainInv.tcbs` is the exit side `g'.H.tcbs` (the entry set `{idl, r}` plus `t`), the same set `Post3.heap` gives. -/
def MainInv3Stmt : Prop :=
  ∀ {g1 g' : S1aG BS} {s4 y : BS} {extra : Aeneas.Std.Array obj.Slot 3#usize} {p : MainP} {UT nfi : U64},
    p.AtExit3 → MainOld g1.H p (rcPre s4 p.r) →
    WritesIn bst (rcPre s4 p.r) y (W3 s4 p.r p.cn p.t mainCf g1.H) → Post3 g1 g' s4 y extra p.r p.cn UT nfi p.t mainCf →
    (∀ x ∈ g1.H.tcbs, x = p.idl ∨ x = p.r) →
    MainDisj bst y p.r p.t p.rsc p.cn → MainDisj bst y p.r p.t p.sc p.cn →
    IdlDisj bst y p.idl p.r p.t p.rsc p.cn → IdlDisj bst y p.idl p.r p.t p.sc p.cn →
    KsDisj (wa (bL.ksb y) layout.ks.DOMAIN_TIME) p.idl p.r p.t p.cn → KsDisj (wa (bL.ksb y) layout.ks.CUR_DOMAIN) p.idl p.r p.t p.cn →
    MainInv g'.H p y

end

end Fl4ProofsA64.P3
