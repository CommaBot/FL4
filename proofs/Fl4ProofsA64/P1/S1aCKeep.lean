/-
P1 (aarch64, A64-P1 completion, stage 1, c0): **the generic export of a cap-keeping arm or step**.

A `decode_invocation` arm that keeps every capability slot exports
`ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK ∧ OSKeep` (the `*_armSAt` shape). `S1aStepR2K.ofKeep` turns that, with the entry
columns of `s1aStepR2K`, into `S1aStepR2K` at the end state.

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aStepR2K

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}

/-- **A cap-keeping arm or step keeps the whole S1a step post.** -/
theorem S1aStepR2K.ofKeep {s q : S}
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ OSKeep st OS s q)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (fu : FrUb st Ub OS s)
    (vcc : VcCap st Vc OS s) (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s)
    (Df : DevFrAl st OS s) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (KC : S1aHiK st OS Kt KLv s) :
    S1aStepR2K st Cs Ub Kt KLv ia ie n q := by
  obtain ⟨arm, tab, mem, slots⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Ub Pt vr fu
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    R.ofImage mem.1 vs (.ofSame R.capRefs.refs fun _ hy => Or.inl (slots.capA hy))
  obtain ⟨Ub', hsub, hC, hK⟩ := (S1aColU.of arm.1 (S1aArmCol.ofTZ tab C))
  have kc' := S1aCapCol.ofOSK slots Kc
  have col : S1aHiK st OS Kt KLv q := KC.keep ⟨EdgeKeepOn.ofVsKeep R vs, arm.hiRoots R.highHeaders⟩
  exact ⟨H, OS, Vc, Ub', Pt, ⟨arm.1, arm.2.1, hsub, arm.2.2.2.1 vcc, hC, hK, arm.ptCap R.pageTables,
    arm.hvPt R.hvPt, R.footprint, arm.devFr Df, R'.highHeaders, arm.eptPlaced R.eptRoots,
    arm.ptCap R.pageObjects, arm.hvObjects R.highObjects⟩, sep.keep slots, R'.ex, col⟩

end Fl4ProofsA64.P1.W7.R.ST
