/-
P1 (aarch64, E0.5d): **the entry facts after `DeriveSubframe`, once** — what `decodeFinA` reads from `s1aStepEntAll` /
`s1aStepFix` / `fixHeap` / `poolNamedFix` for the heap-keeping arms, for the new arm.

* **`S1aStepFix.ofSub`**: `S1aStepFix.ofKeep` with `SubSlots` for `OSKeep` (as `S1aStepR2K.ofSub`).
* **`syscall.decode_invocation.subFin`**: `deriveSub_armSAt`, then `S1aStepR2K`, `S1aStepEnt`, `S1aStepFix` and
  `PoolNamed` at the post state.

Named premises: none new.
-/
import Fl4ProofsA64.P1.S1aSubTop
import Fl4ProofsA64.P1.S1aStepFix
import Fl4ProofsA64.P1.S1aStepPool
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **`S1aStepFix.ofKeep` with `SubSlots` for `OSKeep`** (module docstring). -/
theorem S1aStepFix.ofSub {s q : S}
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ SubSlots st OS s q)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (fu : FrUb st Ub OS s)
    (vcc : VcCap st Vc OS s) (C : S1aArmCol st H Cs OS Vc Ub s)
    (Df : DevFrAl st OS s) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (KC : S1aHiK st OS Kt KLv s) :
    S1aStepFix st H Cs OS Vc Ub Pt Kt KLv ia ie n q := by
  obtain ⟨arm, tab, mem, slots⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Ub Pt vr fu
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    R.ofImage mem.1 vs (.ofSame R.capRefs.refs fun y hy => (slots y hy).elim Or.inl fun ⟨e0, p, r, e1⟩ =>
      Or.inr ⟨by rw [e0]; intro h; exact h, by rw [e1]; intro h; cases h⟩)
  have col : S1aHiK st OS Kt KLv q := KC.keep ⟨EdgeKeepOn.ofVsKeep R vs, arm.hiRoots R.highHeaders⟩
  exact S1aStepFix.mk arm.1 arm.2.1 (S1aArmCol.ofTZ tab C) (arm.frUb fu) (arm.2.2.2.1 vcc) (arm.ptCap R.pageTables)
    (arm.hvPt R.hvPt) R.footprint (arm.devFr Df) R'.highHeaders (arm.eptPlaced R.eptRoots)
    (arm.ptCap R.pageObjects) (arm.hvObjects R.highObjects) (sep.subSlots slots) R'.ex col

/-- **The entry facts after the `DeriveSubframe` decode** (module docstring). -/
theorem syscall.decode_invocation.subFin {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (Df : DevFrAl st OS s)
    (a : A) {lbl : U64} (hc : DecArmS1aSub cap lbl)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s)
    (hPN : PoolNamed st OS s) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aStepR2K st Cs Ub Kt KLv ia ie n s' ∧ S1aStepEnt st H Cs OS U ia ie s' ∧
        S1aStepFix st H Cs OS Vc Ub Pt Kt KLv ia ie n s' ∧ PoolNamed st OS s' ∧ L.ksb s' = L.ksb s ⦄ := by
  obtain ⟨fp0, fsz, fr, fd, fm, fe, fa, fv, rfl, rfl⟩ := hc
  refine WP.spec_mono (syscall.decode_invocation.deriveSub_armSAt I D P B Y hcap a len blk call don fp buf)
    fun r d => ?_
  obtain ⟨_, s', _⟩ := r
  have k := S1aStepR2K.ofSub d I.del.vr I.fu I.vcc C Kc Df R sep KC
  obtain ⟨Ac', bk⟩ := d.1.2.2.1
  exact ⟨k, ⟨d.1.1, I.del.heap, ⟨Ac', BlkOK.bxi bk⟩, I.del.os, D.user.ksb d.2.1.1, k.vsTy, d.1.1.ly.ksw⟩,
    S1aStepFix.ofSub d I.del.vr I.fu I.vcc C Df R sep KC, d.1.2.2.2.2.2.1 hPN, d.2.1.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
