/-
P4 (DESIGN.md §9), S2a, AArch64: **`capSwap` keeps `Integrity` and `PasRefined`** (l4v `cap_swap_integrity`,
`cap_swap_pas_refined`). Authority premises: both slots are in objects of the subject's label; each cap written is
authority-derived from the cap currently in the other slot. No other premises.
-/
import Fl4ProofsA64.P4.AcCsMove

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The CDT with the children of `s1` and `s2` exchanged (`capSwap`'s `cdt'`). -/
def swapC (c : Cdt) (s1 s2 : CslotPtr) : Cdt := fun n =>
  if c n = some s1 then some s2 else if c n = some s2 then some s1 else c n

theorem swap_edge {σ : State Z} (hp : PasRefined aag σ) {s1 s2 : CslotPtr} (h1 : aag.objAbs s1.1 = aag.subject)
    (h2 : aag.objAbs s2.1 = aag.subject) {w s s' : CslotPtr} (hw : swapC σ.cdt s1 s2 w = some s)
    (hlab : w = s' ∨ (aag.objAbs w.1 = aag.subject ∧ aag.objAbs s'.1 = aag.subject)) : CdtEdgeOk aag s s' := by
  unfold swapC at hw
  have hs' : aag.objAbs s'.1 = aag.subject → True := fun _ => trivial
  by_cases c1 : σ.cdt w = some s1
  · rw [if_pos c1] at hw
    have : s2 = s := Option.some.inj hw
    subst this
    refine CdtEdgeOk.owned hp h2 ?_
    rcases hlab with rfl | ⟨_, h⟩
    · exact hp.cdt_child_owned c1 h1
    · exact h
  rw [if_neg c1] at hw
  by_cases c2 : σ.cdt w = some s2
  · rw [if_pos c2] at hw
    have : s1 = s := Option.some.inj hw
    subst this
    refine CdtEdgeOk.owned hp h1 ?_
    rcases hlab with rfl | ⟨_, h⟩
    · exact hp.cdt_child_owned c2 h2
    · exact h
  rw [if_neg c2] at hw
  refine CdtEdgeOk.old hp hw rfl ?_
  rcases hlab with rfl | ⟨a, b⟩
  · rfl
  · rw [a, b]

/-- The CDT step of `capSwap`. -/
theorem cdtSwap_step {σ : State Z} {s1 s2 : CslotPtr} {x : Unit × State Z} (hp : PasRefined aag σ)
    (h1 : aag.objAbs s1.1 = aag.subject) (h2 : aag.objAbs s2.1 = aag.subject)
    (h : x ∈ ((setCdt (Function.update (Function.update (swapC σ.cdt s1 s2) s1 (swapC σ.cdt s1 s2 s2)) s2
        (swapC σ.cdt s1 s2 s1)) : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep σ x.2 := by
  refine setCdt_step hp ?_ ?_ h
  · intro q hq
    by_cases hq2 : q = s2
    · subst hq2; exact h2
    by_cases hq1 : q = s1
    · subst hq1; exact h1
    simp only [Function.update_of_ne hq1, Function.update_of_ne hq2, swapC] at hq
    by_cases c1 : σ.cdt q = some s1
    · exact hp.cdt_child_owned c1 h1
    by_cases c2 : σ.cdt q = some s2
    · exact hp.cdt_child_owned c2 h2
    simp [c1, c2] at hq
  · intro s s' hs'
    by_cases hq2 : s' = s2
    · subst hq2
      simp only [Function.update_self] at hs'
      exact swap_edge hp h1 h2 hs' (Or.inr ⟨h1, h2⟩)
    by_cases hq1 : s' = s1
    · subst hq1
      simp only [Function.update_of_ne hq2, Function.update_self] at hs'
      exact swap_edge hp h1 h2 hs' (Or.inr ⟨h2, h1⟩)
    simp only [Function.update_of_ne hq1, Function.update_of_ne hq2] at hs'
    exact swap_edge hp h1 h2 hs' (Or.inl rfl)

/-- **`capSwap`** (module docstring). -/
theorem capSwap_step {σ : State Z} {cap1 cap2 : Cap} {s1 s2 : CslotPtr} {x : Unit × State Z}
    (hp : PasRefined aag σ) (h1 : aag.objAbs s1.1 = aag.subject) (h2 : aag.objAbs s2.1 = aag.subject)
    (hd1 : ∃ c1, capsOfState σ s1 = some c1 ∧ AuthDerived cap1 c1)
    (hd2 : ∃ c2, capsOfState σ s2 = some c2 ∧ AuthDerived cap2 c2)
    (h : x ∈ ((capSwap cap1 s1 cap2 s2 : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨p1, c1⟩ := s1
  obtain ⟨p2, c2⟩ := s2
  dsimp only at h1 h2
  unfold capSwap at h
  obtain ⟨c1', hs1, hdv1⟩ := hd1
  obtain ⟨c2', hs2, hdv2⟩ := hd2
  obtain ⟨⟨u1, t1⟩, hy1, h1'⟩ := bind_mem h
  have hpol1 : CapPolicyOk aag σ p1 cap2 :=
    ((CapPolicyOk.of_slot hp hs2).of_derived hdv2 (ReplyKeep.refl σ)).relabel (x := p2) (x' := p1) (by rw [h1, h2])
  obtain ⟨I1, P1, R1, -, -, C1⟩ := setCap_step hp h1 hpol1 hy1
  simp only at I1 P1 R1
  obtain ⟨⟨u2, t2⟩, hy2, h2'⟩ := bind_mem h1'
  have hpol2 : CapPolicyOk aag t1 p2 cap1 :=
    ((CapPolicyOk.of_slot hp hs1).of_derived hdv1 R1).relabel (x := p1) (x' := p2) (by rw [h1, h2])
  obtain ⟨I2, P2, R2, -, -, C2⟩ := setCap_step P1 h2 hpol2 hy2
  simp only at I2 P2 R2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2'
  have e3 := (show y3 = (t2.cdt (p1, c1), t2) from hy3)
  subst e3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := (show y4 = (t2.cdt (p2, c2), t2) from hy4)
  subst e4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have e5 := (show y5 = (t2.cdt, t2) from hy5)
  subst e5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  have e6 := pure_mem hy6
  subst e6
  obtain ⟨⟨u7, t7⟩, hy7, h7⟩ := bind_mem h6
  obtain ⟨I7, P7, R7⟩ := cdtSwap_step P2 h1 h2 hy7
  simp only at I7 P7 R7
  obtain ⟨⟨u8, t8⟩, hy8, h8⟩ := bind_mem h7
  obtain ⟨I8, P8, R8⟩ := doExtendedOp_step P7 hy8
  simp only at I8 P8 R8
  obtain ⟨y9, hy9, h9⟩ := bind_mem h8
  have e9 := (show y9 = (t8.isOriginalCap, t8) from hy9)
  subst e9
  obtain ⟨⟨u10, t10⟩, hy10, h10⟩ := bind_mem h9
  obtain ⟨I10, P10, R10⟩ := setOriginal_step P8 h1 hy10
  simp only at I10 P10 R10
  obtain ⟨I11, P11, -⟩ := setOriginal_step P10 h2 h10
  exact ⟨Integrity.trans I1 (Integrity.trans I2 (Integrity.trans I7 (Integrity.trans I8
    (Integrity.trans I10 I11)))), P11⟩

end

end Fl4ProofsA64.P4
