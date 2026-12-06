/-
P1 (aarch64, E0.4): **a `Frame` cap at `ARMPageDeriveSubframe`: the decode's label chain, then `derive_subframe`**
(`syscall.decode_invocation` → `vspace.decode` → `vspace.decode_frame`), and the S1a step over it.

* **`syscall.decode_invocation.deriveSub_armSAt`**: `ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK ∧ SubSlots`.
* **`S1aKtUt.subSlots`**, **`S1aStepR2K.ofSub`** (`S1aStepR2K.ofKeep'` with `SubSlots` for `OSKeep`: the new caps are
  unmapped `Small` frame caps, which R2 does not read and the untyped / KT separation does not constrain).
* **`DecArmS1aSub`** and **`syscall.decode_invocation.s1aStepR2Sub`**: the S1a step for the new arm, a sibling of
  `s1aStepR2All` (whose `DecArmS1aAll` is unchanged).

Named premises: none new.
-/
import Fl4ProofsA64.P1.S1aSubArm
import Fl4ProofsA64.P1.S1aCAll
import Fl4ProofsA64.P1.S1aKtUtArms
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt Pp Tb Hr Te Kt Uq : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The decode's label chain -/

/-- **A `Frame` cap at `ARMPageDeriveSubframe` to `ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK ∧ SubSlots`** (module docstring). -/
theorem syscall.decode_invocation.deriveSub_armSAt {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {fp : U64} {fsz : capability.FrameSize} {fr : U64}
    {fd fm fe : Bool} {fa fv : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame fp fsz fr fd fm fe fa fv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok (.Frame fp fsz fr fd fm fe fa fv)) (a : A)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageDeriveSubframe len slot
      (.Frame fp fsz fr fd fm fe fa fv) blk call don fp' buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧
        SubSlots st OS s s' ⦄ := by
  have h1 : fl4_abi.label.ARMPageDeriveSubframe ≠ fl4_abi.label.ARMPageMap := lbl_ne_of_val (by
    simp [fl4_abi.label.ARMPageDeriveSubframe, fl4_abi.label.ARMPageMap])
  have h2 : fl4_abi.label.ARMPageDeriveSubframe ≠ fl4_abi.label.ARMPageUnmap := lbl_ne_of_val (by
    simp [fl4_abi.label.ARMPageDeriveSubframe, fl4_abi.label.ARMPageUnmap])
  have h3 : fl4_abi.label.ARMPageDeriveSubframe ≠ fl4_abi.label.ARMPageGetAddress := lbl_ne_of_val (by
    simp [fl4_abi.label.ARMPageDeriveSubframe, fl4_abi.label.ARMPageGetAddress])
  have h4 : fl4_abi.label.ARMPageDeriveSubframe ≠ fl4_abi.label.ARMPageTestAndClearAccessed := lbl_ne_of_val (by
    simp [fl4_abi.label.ARMPageDeriveSubframe, fl4_abi.label.ARMPageTestAndClearAccessed])
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vspace.decode
  step with sched.cur_thread.spec as ⟨ct', _⟩
  try dsimp only
  unfold vspace.decode_frame
  simp only [vspace.as_frame, bind_ok]
  step with sched.cur_thread.spec as ⟨ct'', ect⟩
  have e : ct'' = L.curW s := ect
  subst e
  refine spec_ite (fun hc => absurd hc h1) (fun _ => ?_)
  refine spec_ite (fun hc => absurd hc h2) (fun _ => ?_)
  rw [vspace.is_cache_label.derive, bind_ok]
  refine spec_ite (fun hc => absurd hc Bool.false_ne_true) (fun _ => ?_)
  refine spec_ite (fun hc => absurd hc h3) (fun _ => ?_)
  refine spec_ite (fun hc => absurd hc h4) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun hc => absurd trivial hc)
  refine WP.spec_bind (vspace.derive_subframe.armSAt I D P B Y hcap len buf) fun r hr => ?_
  obtain ⟨r1, s1⟩ := r
  first
    | exact (WP.spec_ok _).2 hr
    | (simp only [WP.uncurry'_pair]; exact (WP.spec_ok _).2 hr)

/-! ## The S1a step -/

theorem S1aKtUt.subSlots {s q : S} (h : S1aKtUt st OS Kt s) (sl : SubSlots st OS s q) : S1aKtUt st OS Kt q :=
  h.slots fun y hy => (sl y hy).imp id fun ⟨_, p, r, e⟩ p' b j d cap => by rw [e] at cap; cases cap

/-- **`S1aStepR2K.ofKeep'` with `SubSlots` for `OSKeep`** (module docstring). -/
theorem S1aStepR2K.ofSub {s q : S}
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ SubSlots st OS s q)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s) Pt) (fu : FrUb st Uq OS s)
    (vcc : VcCap st Vc OS s) (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s)
    (Df : DevFrAl st OS s) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (KC : S1aHiK st OS Kt KLv s) :
    S1aStepR2K st Cs Ub Kt KLv ia ie n q := by
  obtain ⟨arm, tab, mem, slots⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Uq Pt vr fu
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    R.ofImage mem.1 vs (.ofSame R.capRefs.refs fun y hy => (slots y hy).elim Or.inl fun ⟨e0, p, r, e1⟩ =>
      Or.inr ⟨by rw [e0]; intro h; exact h, by rw [e1]; intro h; cases h⟩)
  obtain ⟨Ub', hsub, hC, hK⟩ := (S1aColU.of arm.1 (S1aArmCol.ofTZ tab C))
  have col : S1aHiK st OS Kt KLv q := KC.keep ⟨EdgeKeepOn.ofVsKeep R vs, arm.hiRoots R.highHeaders⟩
  exact ⟨H, OS, Vc, Ub', Pt, ⟨arm.1, arm.2.1, hsub, arm.2.2.2.1 vcc, hC, hK, arm.ptCap R.pageTables,
    arm.hvPt R.hvPt, R.footprint, arm.devFr Df, R'.highHeaders, arm.eptPlaced R.eptRoots,
    arm.ptCap R.pageObjects, arm.hvObjects R.highObjects⟩, sep.subSlots slots, R'.ex, col⟩

/-- **The invocation `DeriveSubframe` on a `Frame` cap** (the arm beside `DecArmS1aAll`). -/
def DecArmS1aSub (cap : capability.Cap) (lbl : U64) : Prop :=
  ∃ fp fsz fr fd fm fe fa fv, cap = .Frame fp fsz fr fd fm fe fa fv ∧ lbl = fl4_abi.label.ARMPageDeriveSubframe

/-- **The S1a step over `DeriveSubframe`** (module docstring): `s1aStepR2K`'s hypotheses, its post. -/
theorem syscall.decode_invocation.s1aStepR2Sub {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (Df : DevFrAl st OS s)
    (a : A) {lbl : U64} (hc : DecArmS1aSub cap lbl)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := by
  obtain ⟨fp0, fsz, fr, fd, fm, fe, fa, fv, rfl, rfl⟩ := hc
  refine WP.spec_mono (syscall.decode_invocation.deriveSub_armSAt I D P B Y hcap a len blk call don fp buf)
    fun r d => ?_
  obtain ⟨_, s', _⟩ := r
  exact S1aStepR2K.ofSub d I.del.vr I.fu I.vcc C Kc Df R sep KC

end ST
end R
end W7

end

end Fl4ProofsA64.P1
