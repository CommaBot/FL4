/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, RO1): **the class-generic "unmapped table cap is unique" step obligation**
(`rootOnce`, A′, and its page-table twin). A *class* is a pair `K U` of predicates `r → cap → Prop` (`K r c`: `c` is a
cap of the class naming `r`; `U r c`: an unmapped one), with `U ⊆ K`, no `Null` and no `Untyped` cap in `K`.
* `UClosed K U th mem mem'`: an unmapped `K`-cap of `r` after the step was one before (at `y0`), and every other `K`-cap
  of `r` after is `y` or has a `K`-source other than `y0` before (impossible by the uniqueness at `y0`).
* `UClosedE`: the same with the escape "`y` is the only holder of `r` after" (the unmap of the unique mapped holder).
* Lemmas written once: `refl`, `of_cap`, `pos`, `of_set`, `of_perm`, `of_exch`, `of_swapC`, `of_mv`, `of_copy`, `trans`,
  `UClosed.toE`, `UClosedE.of_set_esc`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.StateRelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64

noncomputable section

/-- A class of table caps (module docstring). -/
structure UCls (K U : U64 → capability.Cap → Prop) : Prop where
  uk : ∀ r c, U r c → K r c
  kn : ∀ r, ¬ K r .Null
  ku : ∀ r p b i e, ¬ K r (.Untyped p b i e)

section
variable {K U : U64 → capability.Cap → Prop} {th : TypedHeapA} {mem mem' : U64 → U64}

def UClosed (K U : U64 → capability.Cap → Prop) (th : TypedHeapA) (mem mem' : U64 → U64) : Prop :=
  ∀ y, IsSlotA th y → ∀ r, U r (capAtA mem' y) →
    ∃ y0, IsSlotA th y0 ∧ U r (capAtA mem y0) ∧
      ∀ z, IsSlotA th z → K r (capAtA mem' z) →
        z = y ∨ ∃ s, IsSlotA th s ∧ K r (capAtA mem s) ∧ s ≠ y0

/-- `UClosed` with the escape "`y` is the only `K`-holder of `r` after". -/
def UClosedE (K U : U64 → capability.Cap → Prop) (th : TypedHeapA) (mem mem' : U64 → U64) : Prop :=
  ∀ y, IsSlotA th y → ∀ r, U r (capAtA mem' y) →
    (∃ y0, IsSlotA th y0 ∧ U r (capAtA mem y0) ∧
      ∀ z, IsSlotA th z → K r (capAtA mem' z) →
        z = y ∨ ∃ s, IsSlotA th s ∧ K r (capAtA mem s) ∧ s ≠ y0) ∨
    ∀ z, IsSlotA th z → K r (capAtA mem' z) → z = y

theorem UClosed.toE (h : UClosed K U th mem mem') : UClosedE K U th mem mem' :=
  fun y hy r hu => Or.inl (h y hy r hu)

theorem UClosed.refl (th : TypedHeapA) (mem : U64 → U64) : UClosed K U th mem mem :=
  fun y hy r h => ⟨y, hy, h, fun z hz hk => by
    by_cases e : z = y
    · exact Or.inl e
    · exact Or.inr ⟨z, hz, hk, e⟩⟩

theorem UClosed.of_cap (C : UCls K U)
    (hc : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y ∨ ∀ r, ¬ K r (capAtA mem' y)) : UClosed K U th mem mem' :=
  fun y hy r h => by
    rcases hc y hy with e | e
    · refine ⟨y, hy, e ▸ h, fun z hz hk => ?_⟩
      by_cases ez : z = y
      · exact Or.inl ez
      · rcases hc z hz with e' | e'
        · exact Or.inr ⟨z, hz, e' ▸ hk, ez⟩
        · exact (e' r hk).elim
    · exact (e r (C.uk _ _ h)).elim

theorem UClosed.trans {m0 m1 m2 : U64 → U64} (h1 : UClosed K U th m0 m1) (h2 : UClosed K U th m1 m2) :
    UClosed K U th m0 m2 := by
  intro y hy r h
  obtain ⟨y1, hy1, hu1, k1⟩ := h2 y hy r h
  obtain ⟨y0, hy0, hu0, k0⟩ := h1 y1 hy1 r hu1
  refine ⟨y0, hy0, hu0, fun z hz hk => ?_⟩
  rcases k1 z hz hk with e | ⟨s1, hs1, hk1, hne⟩
  · exact Or.inl e
  · rcases k0 s1 hs1 hk1 with e | ⟨s, hs, hks, hne0⟩
    · exact absurd e hne
    · exact Or.inr ⟨s, hs, hks, hne0⟩

theorem UClosed.pos
    (hU : ∀ y, IsSlotA th y → ∀ r, U r (capAtA mem' y) → U r (capAtA mem y))
    (hK : ∀ y, IsSlotA th y → ∀ r, K r (capAtA mem' y) → K r (capAtA mem y)) : UClosed K U th mem mem' :=
  fun y hy r h => ⟨y, hy, hU y hy r h, fun z hz hk => by
    by_cases e : z = y
    · exact Or.inl e
    · exact Or.inr ⟨z, hz, hK z hz r hk, e⟩⟩

theorem UClosed.of_set {x : U64} {c : capability.Cap}
    (hcx : capAtA mem' x = c) (hco : ∀ y, IsSlotA th y → y ≠ x → capAtA mem' y = capAtA mem y)
    (hk : ∀ r, K r c → K r (capAtA mem x)) (hu : ∀ r, U r c → U r (capAtA mem x)) : UClosed K U th mem mem' :=
  UClosed.pos
    (fun y hy r h => by
      by_cases e : y = x
      · subst e; rw [hcx] at h; exact hu r h
      · rwa [hco y hy e] at h)
    (fun y hy r h => by
      by_cases e : y = x
      · subst e; rw [hcx] at h; exact hk r h
      · rwa [hco y hy e] at h)

theorem UClosed.of_perm (C : UCls K U) {π : U64 → U64}
    (hπ : ∀ y, IsSlotA th y → IsSlotA th (π y) ∧ ∀ r, K r (capAtA mem' y) → capAtA mem' y = capAtA mem (π y))
    (hinj : ∀ y z, IsSlotA th y → IsSlotA th z → π y = π z → y = z) : UClosed K U th mem mem' := by
  intro y hy r h
  obtain ⟨hs, he⟩ := hπ y hy
  have hy' := he r (C.uk _ _ h)
  refine ⟨π y, hs, hy' ▸ h, fun z hz hk => ?_⟩
  obtain ⟨hs', he'⟩ := hπ z hz
  by_cases e : z = y
  · exact Or.inl e
  · exact Or.inr ⟨π z, hs', (he' r hk) ▸ hk, fun h' => e (hinj z y hz hy h')⟩

theorem UClosed.of_swapC (C : UCls K U) {a b : U64} {c1 c2 : capability.Cap}
    (ha : IsSlotA th a) (hb : IsSlotA th b)
    (h1 : capAtA mem' a = c2) (h2 : capAtA mem' b = c1)
    (ho : ∀ y, IsSlotA th y → y ≠ a → y ≠ b → capAtA mem' y = capAtA mem y)
    (hk1 : ∀ r, K r c1 → c1 = capAtA mem a) (hk2 : ∀ r, K r c2 → c2 = capAtA mem b) :
    UClosed K U th mem mem' := by
  refine UClosed.of_perm C (π := Equiv.swap a b) (fun y hy => ?_)
    (fun y z _ _ h => (Equiv.swap a b).injective h)
  by_cases ya : y = a
  · subst ya; rw [Equiv.swap_apply_left]; exact ⟨hb, fun r h => by rw [h1] at h ⊢; exact hk2 r h⟩
  · by_cases yb : y = b
    · subst yb; rw [Equiv.swap_apply_right]; exact ⟨ha, fun r h => by rw [h2] at h ⊢; exact hk1 r h⟩
    · rw [Equiv.swap_apply_of_ne_of_ne ya yb]; exact ⟨hy, fun _ _ => ho y hy ya yb⟩

theorem UClosed.of_exch (C : UCls K U) {a b : U64} (ha : IsSlotA th a) (hb : IsSlotA th b)
    (h1 : capAtA mem' a = capAtA mem b) (h2 : capAtA mem' b = capAtA mem a)
    (ho : ∀ y, IsSlotA th y → y ≠ a → y ≠ b → capAtA mem' y = capAtA mem y) : UClosed K U th mem mem' := by
  refine UClosed.of_perm C (π := Equiv.swap a b) (fun y hy => ?_) (fun y z _ _ h => (Equiv.swap a b).injective h)
  by_cases ya : y = a
  · subst ya; rw [Equiv.swap_apply_left]; exact ⟨hb, fun _ _ => h1⟩
  · by_cases yb : y = b
    · subst yb; rw [Equiv.swap_apply_right]; exact ⟨ha, fun _ _ => h2⟩
    · rw [Equiv.swap_apply_of_ne_of_ne ya yb]; exact ⟨hy, fun _ _ => ho y hy ya yb⟩

theorem UClosed.of_mv (C : UCls K U) {ss sd : U64} {nc : capability.Cap}
    (h1 : capAtA mem' ss = .Null) (h2 : capAtA mem' sd = nc) (hss : IsSlotA th ss)
    (ho : ∀ y, IsSlotA th y → y ≠ ss → y ≠ sd → capAtA mem' y = capAtA mem y)
    (hk : ∀ r, K r nc → K r (capAtA mem ss))
    (hu : ∀ r, U r nc → U r (capAtA mem ss)) : UClosed K U th mem mem' := by
  intro y hy r h
  by_cases eys : y = ss
  · subst eys; rw [h1] at h; exact (C.kn r (C.uk _ _ h)).elim
  by_cases eyd : y = sd
  · subst eyd
    rw [h2] at h
    refine ⟨ss, hss, hu r h, fun z hz hz' => ?_⟩
    by_cases ezs : z = ss
    · subst ezs; rw [h1] at hz'; exact (C.kn r hz').elim
    by_cases ezd : z = y
    · exact Or.inl ezd
    · exact Or.inr ⟨z, hz, (ho z hz ezs ezd ▸ hz'), ezs⟩
  · have hy0 : capAtA mem' y = capAtA mem y := ho y hy eys eyd
    refine ⟨y, hy, hy0 ▸ h, fun z hz hz' => ?_⟩
    by_cases ezy : z = y
    · exact Or.inl ezy
    by_cases ezs : z = ss
    · subst ezs; rw [h1] at hz'; exact (C.kn r hz').elim
    by_cases ezd : z = sd
    · subst ezd; rw [h2] at hz'
      exact Or.inr ⟨ss, hss, hk r hz', fun e => eys e.symm⟩
    · exact Or.inr ⟨z, hz, (ho z hz ezs ezd ▸ hz'), ezy⟩

theorem UClosed.of_copy (C : UCls K U) {nc : capability.Cap}
    (hcs : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y ∨ capAtA mem' y = nc ∨
      ∃ p b i e, capAtA mem' y = .Untyped p b i e)
    (hn : ∀ r, ¬ U r nc)
    (hs : ∀ r, K r nc → ∃ s0, IsSlotA th s0 ∧ K r (capAtA mem s0) ∧ ¬ U r (capAtA mem s0)) :
    UClosed K U th mem mem' := by
  intro y hy r h
  have hy0 : capAtA mem' y = capAtA mem y := by
    rcases hcs y hy with e | e | ⟨p, b, i, e', e⟩
    · exact e
    · exact absurd (e ▸ h) (hn r)
    · exact absurd (e ▸ C.uk _ _ h) (C.ku r p b i e')
  refine ⟨y, hy, hy0 ▸ h, fun z hz hk => ?_⟩
  by_cases ez : z = y
  · exact Or.inl ez
  · rcases hcs z hz with e | e | ⟨p, b, i, e', e⟩
    · exact Or.inr ⟨z, hz, e ▸ hk, ez⟩
    · obtain ⟨s0, hs0, hk0, hnu⟩ := hs r (e ▸ hk)
      refine Or.inr ⟨s0, hs0, hk0, fun e0 => hnu ?_⟩
      rw [e0, ← hy0]; exact h
    · exact absurd (e ▸ hk) (C.ku r p b i e')

/-- **A rotation** `sd ← sp ← ss ← Null` (three distinct slots), the others kept; a `K`-cap of the new `np` / `ns` is
the cap it came from. -/
theorem UClosed.of_rot (C : UCls K U) {sd sp ss : U64} {np ns : capability.Cap}
    (hdS : IsSlotA th sd) (hpS : IsSlotA th sp) (hsS : IsSlotA th ss)
    (hdp : sd ≠ sp) (hds : sd ≠ ss) (hps : sp ≠ ss)
    (cd : capAtA mem' sd = np) (cp : capAtA mem' sp = ns) (cs : capAtA mem' ss = .Null)
    (co : ∀ y, IsSlotA th y → y ≠ sd → y ≠ sp → y ≠ ss → capAtA mem' y = capAtA mem y)
    (hrp : ∀ r, K r np → np = capAtA mem sp) (hrs : ∀ r, K r ns → ns = capAtA mem ss) :
    UClosed K U th mem mem' := by
  refine UClosed.of_perm C (π := fun y => Equiv.swap sd sp (Equiv.swap sp ss y))
    (fun y hy => ?_) (fun y z _ _ e => (Equiv.swap _ _).injective ((Equiv.swap _ _).injective e))
  beta_reduce
  by_cases eyd : y = sd
  · subst y
    rw [Equiv.swap_apply_of_ne_of_ne hdp hds, Equiv.swap_apply_left]
    exact ⟨hpS, fun r hk => by rw [cd] at hk ⊢; exact hrp r hk⟩
  by_cases eyp : y = sp
  · subst y
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hds.symm hps.symm]
    exact ⟨hsS, fun r hk => by rw [cp] at hk ⊢; exact hrs r hk⟩
  by_cases eys : y = ss
  · subst y
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    exact ⟨hdS, fun r hk => by rw [cs] at hk; exact (C.kn r hk).elim⟩
  · rw [Equiv.swap_apply_of_ne_of_ne eyp eys, Equiv.swap_apply_of_ne_of_ne eyd eyp]
    exact ⟨hy, fun r hk => co y hy eyd eyp eys⟩

/-- **The unmap of the unique holder**: slot `x` is rewritten to `c`, the others kept; a `K`-cap of `c` was one at `x`
(`hk`), and when `c` is unmapped no other slot holds a `K`-cap of its `r` (`hesc`, from finality). -/
theorem UClosedE.of_set_esc {x : U64} {c : capability.Cap}
    (hcx : capAtA mem' x = c) (hco : ∀ y, IsSlotA th y → y ≠ x → capAtA mem' y = capAtA mem y)
    (hk : ∀ r, K r c → K r (capAtA mem x)) (hu : ∀ r, U r c → ∀ y, IsSlotA th y → y ≠ x → ¬ K r (capAtA mem y)) :
    UClosedE K U th mem mem' := by
  intro y hy r h
  by_cases e : y = x
  · subst e
    rw [hcx] at h
    refine Or.inr fun z hz hk' => ?_
    by_cases ez : z = y
    · exact ez
    · exfalso; rw [hco z hz ez] at hk'; exact hu r h z hz ez hk'
  · refine Or.inl ⟨y, hy, by rw [← hco y hy e]; exact h, fun z hz hk' => ?_⟩
    by_cases ez : z = y
    · exact Or.inl ez
    · by_cases ezx : z = x
      · subst ezx; rw [hcx] at hk'
        exact Or.inr ⟨z, hz, hk r hk', ez⟩
      · rw [hco z hz ezx] at hk'; exact Or.inr ⟨z, hz, hk', ez⟩

end

end

end Fl4ProofsA64.P3
