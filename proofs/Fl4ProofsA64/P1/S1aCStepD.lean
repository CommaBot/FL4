/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c0'): **the S1a step post of a non-decode step built from `DMD` steps**.

* **`RpW.keepPost`**: S1aCReplyW's bundle `RpW s0 s` with every `OS` slot kept gives the `*_armSAt` shape
  `ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK ∧ OSKeep` (MdbXferQ's `ArmQIAt.ofXC`), no `DecPre` needed.
* **`S1aKeep.ofDMD`**: one `DMD p` step from a `BlkOK` state with `SysL ∧ SymL` (`p` named or in the idle area) gives
  that shape.
* **`S1aStepR2K.ofRpW`**: the S1a step post at the end of such a walk (S1aCAll's `S1aStepR2K.ofKeep'`).

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aBootDel1
import Fl4ProofsA64.P1.S1aCAll

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt Pp Tb Hr Te Kt Uq : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}

/-- **A kept-slot walk gives the `*_armSAt` shape** (module docstring). -/
theorem RpW.keepPost {s0 s : S} (R : RpW st H Cs OS Vc ia ie Ac s0 s) (k : OSKeep st OS s0 s) :
    ArmQIAt st H Cs OS Vc ia ie s0 s ∧ TabKeepOrZero st s0 s ∧ ArmVsK st H OS Vc s0 s ∧ OSKeep st OS s0 s :=
  (fun h => ⟨h.1, h.2, R.xv.1, k⟩) (ArmQIAt.ofXC ⟨R.sys, R.sym⟩ ⟨Ac, R.blk⟩ R.xc R.xv.1.toVs)

/-- **One `DMD p` step gives the `*_armSAt` shape** (module docstring). -/
theorem S1aKeep.ofDMD {Vc' Ub Pt : Set U64} {p : U64} {s s' : S} (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS) (hc0 : 0#u64 ∈ Cs)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hp : ∀ k, H p = some k → ¬ (ia ≤ p.val ∧ p.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (d : DMD st H Cs p s s') (b : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s') :
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' :=
  have R := (RpW.start (Vc := Vc) B Y h).dmdK hH hO hSA hc0 hvr hks hp d b
  R.1.keepPost R.2

/-- **The S1a step post at the end of a kept-slot walk.** -/
theorem S1aStepR2K.ofRpW {s q : S} (R : RpW st H Cs OS Vc ia ie Ac s q) (k : OSKeep st OS s q)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s) Pt) (fu : FrUb st Uq OS s)
    (vcc : VcCap st Vc OS s) (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s)
    (Df : DevFrAl st OS s) (R2 : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (KC : S1aHiK st OS Kt KLv s) :
    S1aStepR2K st Cs Ub Kt KLv ia ie n q :=
  S1aStepR2K.ofKeep' (R.keepPost k) vr fu vcc C Kc Df R2 sep KC

end Fl4ProofsA64.P1.W7.R.ST
