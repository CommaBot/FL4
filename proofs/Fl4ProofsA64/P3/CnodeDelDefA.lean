/-
P3 (AArch64, A64-P3 CNode wave 2): **FL4's `finalise_slot_deferred` refines l4v `finalise_slot slot False`** (x86
`P3/DelDef.deferred_loopZG`). Each round finalises the cap; a zombie that is not removable and not cyclic is swapped
into its first slot (`reduce_zombie slot False`), then the preemption point. The fuel never runs out: each such round
strictly decreases the measure `psiDA` (`P3/CnodeDelInvA`).

* `psi_swapA`, `psiD_finA`, `psiDA_sameA`: the measure across the swap, a finalisation, a state with the same caps.
* `ChgOKA` / `StrictChgA`: how the caps of the other slots changed and when the measure fell (x86 `ChgOK`,
  `StrictChg`); the loop's callers (Wave 3) need them.
* **`deferred_loopZGA`** (`DefInvGA` → `DefPostGA`): over a spec finaliser `Fn` and the hypotheses `DelHypsA`. The
  loop's zombie write, swap (null or non-null first slot, `cap_swap_for_delete_hsA`) and preemption are exactly those
  of `P3/CnodeDelRoundA` / `CnodeDelStepA` / `CnodeDelSwapA`.

Not carried (x86's `MdbStep`): no A64 consumer asks for it; the ghost relation is `DStateA`'s.
Named premises: none new (`DelHypsA`'s hooks; `DStateA`'s [J] facts).
-/
import Fl4ProofsA64.P3.CnodeDelRoundA
import Fl4ProofsA64.P3.CnodeDelSwapA
import Fl4ProofsA64.P3.CnodeDelZombieA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {th : TypedHeapA} {OS : Set U64}

/-! ## The measure -/

theorem nnSA_renA (G : MdbGhostA) (x1 x2 : U64) : nnSA (swGA G x1 x2) = (nnSA G).image (Equiv.swap x1 x2) := by
  classical
  ext y
  simp only [nnSA, swGA, renG, ← List.map_flatten, List.mem_toFinset, List.mem_map, Finset.mem_image, swap_eq_swp]

/-- **The measure across a swap of a zombie into its first slot** (x86 `psi_swap`). -/
theorem psi_swapA {s s' : S} {G : MdbGhostA} {p x : U64} (hM : MdbLk st OS G.chains s)
    (hM' : MdbLk st OS (swGA G p x).chains s')
    (hcap : ∀ y ∈ OS, capA st s' y = if y = x then capA st s p else if y = p then capA st s x else capA st s y)
    (hxs : x ∈ OS) (hpx : p ≠ x) {zt n : U64} (hz : capA st s x = .Zombie p zt n) (hnh : ¬ HomeZA st s p) :
    psiDA st s' (swGA G p x) < psiDA st s G ∧ (nnSA (swGA G p x)).card = (nnSA G).card := by
  classical
  have hcard : (nnSA (swGA G p x)).card = (nnSA G).card := by
    rw [nnSA_renA]; exact Finset.card_image_of_injective _ (Equiv.injective _)
  refine ⟨?_, hcard⟩
  unfold psiDA
  rw [hcard]
  have hxm : x ∈ mzSA st s G := by
    rw [mem_mzSA hM]
    refine ⟨hxs, (by rw [hz]; exact fun e => by cases e), ?_⟩
    rintro ⟨zt', n', h⟩; rw [hz] at h; cases h; exact hpx rfl
  have hsub : mzSA st s' (swGA G p x) ⊆ ((mzSA st s G).erase x).image (Equiv.swap p x) := by
    intro z hz'
    have hz1 : z ∈ nnSA (swGA G p x) := (Finset.mem_filter.1 hz').1
    have hz2 : ¬ HomeZA st s' z := (Finset.mem_filter.1 hz').2
    rw [nnSA_renA, Finset.mem_image] at hz1
    obtain ⟨y, hy, rfl⟩ := hz1
    have hys : y ∈ OS := ((mem_nnSA hM y).1 hy).1
    refine Finset.mem_image.2 ⟨y, Finset.mem_erase.2 ⟨?_, ?_⟩, rfl⟩
    · rintro rfl
      apply hz2
      rw [Equiv.swap_apply_right]
      refine ⟨zt, n, ?_⟩
      rw [hcap p ((mem_nnSA hM' _).1 (by rw [nnSA_renA]; exact Finset.mem_image.2 ⟨y, hy, by rw [Equiv.swap_apply_right]⟩)).1,
        if_neg hpx, if_pos rfl, hz]
    · rw [mem_mzSA hM]
      refine ⟨hys, ((mem_nnSA hM y).1 hy).2, ?_⟩
      by_cases hyp : y = p
      · subst hyp; exact hnh
      · by_cases hyx : y = x
        · subst hyx; rintro ⟨zt', n', h⟩; rw [hz] at h; cases h; exact hpx rfl
        · rw [Equiv.swap_apply_of_ne_of_ne hyp hyx] at hz2
          intro hh; apply hz2
          obtain ⟨zt', n', h⟩ := hh
          exact ⟨zt', n', by rw [hcap y hys, if_neg hyx, if_neg hyp, h]⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := (mzSA st s G).erase x) (f := Equiv.swap p x)
  have h3 := Finset.card_erase_of_mem hxm
  have h4 : 0 < (mzSA st s G).card := Finset.card_pos.2 ⟨x, hxm⟩
  omega

/-- **The measure after a finalisation** (x86 `psiD_fin`). -/
theorem psiD_finA {s s' : S} {G G' : MdbGhostA} (hM : MdbLk st OS G.chains s) (hM' : MdbLk st OS G'.chains s')
    {x : U64} (hx : capA st s' x = capA st s x)
    (hch : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y ∨ (capA st s' y = .Null ∧ ¬ IsZombieA (capA st s y))) :
    psiDA st s' G' ≤ psiDA st s G ∧ (nnSA G').card ≤ (nnSA G).card := by
  have hnn : ∀ y ∈ OS, capA st s' y ≠ .Null → capA st s y ≠ .Null := by
    intro y hy h
    by_cases hyx : y = x
    · rw [hyx, ← hx]; rw [hyx] at h; exact h
    · rcases hch y hy hyx with e | ⟨e, -⟩
      · rw [← e]; exact h
      · exact absurd e h
  have hmz : ∀ y ∈ OS, capA st s' y ≠ .Null → ¬ HomeZA st s' y → ¬ HomeZA st s y := by
    intro y hy h hh hz
    apply hh
    by_cases hyx : y = x
    · subst hyx; unfold HomeZA at hz ⊢; rw [hx]; exact hz
    · rcases hch y hy hyx with e | ⟨e, -⟩
      · unfold HomeZA at hz ⊢; rw [e]; exact hz
      · exact absurd e h
  refine ⟨psiDA_le hM hM' hnn hmz, Finset.card_le_card fun y hy => ?_⟩
  rw [mem_nnSA hM'] at hy; rw [mem_nnSA hM]; exact ⟨hy.1, hnn y hy.1 hy.2⟩

/-- A state with the same caps has the same measure. -/
theorem psiDA_sameA {s s' : S} {G : MdbGhostA} (hM : MdbLk st OS G.chains s) (hM' : MdbLk st OS G.chains s')
    (hc : ∀ y ∈ OS, capA st s' y = capA st s y) : psiDA st s' G = psiDA st s G := by
  apply le_antisymm
  · exact psiDA_le hM hM' (fun y hy h => by rw [← hc y hy]; exact h)
      (fun y hy _ h => by unfold HomeZA at h ⊢; rw [hc y hy] at h; exact h)
  · exact psiDA_le hM' hM (fun y hy h => by rw [hc y hy]; exact h)
      (fun y hy _ h => by unfold HomeZA at h ⊢; rw [← hc y hy] at h; exact h)

/-! ## Changes come with a smaller measure -/

/-- How the cap of an other slot changed: kept, or emptied / turned into a home zombie (x86 `ChgOK`). -/
def ChgOKA (st : machine.Store S) [L : LawfulStore st] (s0 s : S) (y : U64) : Prop :=
  capA st s y = capA st s0 y ∨ ((capA st s y = .Null ∨ HomeZA st s y) ∧ ¬ HomeZA st s0 y)

theorem ChgOKA.refl (s : S) (y : U64) : ChgOKA st s s y := Or.inl rfl

theorem ChgOKA.trans {s0 s1 s2 : S} {y : U64} (h1 : ChgOKA st s0 s1 y) (h2 : ChgOKA st s1 s2 y) :
    ChgOKA st s0 s2 y := by
  rcases h1 with e1 | ⟨h1, n1⟩
  · rcases h2 with e2 | ⟨h2, n2⟩
    · exact Or.inl (e2.trans e1)
    · exact Or.inr ⟨h2, fun ⟨zt, n, h⟩ => n2 ⟨zt, n, by rw [e1]; exact h⟩⟩
  · rcases h2 with e2 | ⟨h2, -⟩
    · refine Or.inr ⟨?_, n1⟩
      rcases h1 with h | ⟨zt, n, h⟩
      · exact Or.inl (e2.trans h)
      · exact Or.inr ⟨zt, n, e2.trans h⟩
    · exact Or.inr ⟨h2, n1⟩

theorem chgOKA_of_fin {s0 s : S} {y : U64}
    (h : capA st s y = capA st s0 y ∨ (capA st s y = .Null ∧ ¬ IsZombieA (capA st s0 y))) : ChgOKA st s0 s y := by
  rcases h with h | ⟨h, hz⟩
  · exact Or.inl h
  · exact Or.inr ⟨Or.inl h, fun ⟨zt, n, e⟩ => hz ⟨y, zt, n, e⟩⟩

/-- Every slot whose cap changed (other than `x`, or `x` too if it held a zombie) comes with a strictly smaller
measure (x86 `StrictChg`). -/
def StrictChgA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s0 s : S) (G0 G : MdbGhostA)
    (x : U64) : Prop :=
  ∀ y ∈ OS, capA st s y ≠ capA st s0 y → (y ≠ x ∨ IsZombieA (capA st s0 x)) → psiDA st s G < psiDA st s0 G0

theorem StrictChgA.refl (s : S) (G : MdbGhostA) (x : U64) : StrictChgA st OS s s G G x :=
  fun _ _ h => absurd rfl h

theorem StrictChgA.trans {s0 s1 s2 : S} {G0 G1 G2 : MdbGhostA} {x : U64}
    (h1 : StrictChgA st OS s0 s1 G0 G1 x) (h2 : StrictChgA st OS s1 s2 G1 G2 x)
    (hl1 : psiDA st s1 G1 ≤ psiDA st s0 G0) (hl2 : psiDA st s2 G2 ≤ psiDA st s1 G1) :
    StrictChgA st OS s0 s2 G0 G2 x := by
  intro y hy hne hc
  by_cases e : capA st s1 y = capA st s0 y
  · have hne' : capA st s2 y ≠ capA st s1 y := by rw [e]; exact hne
    have hc' : y ≠ x ∨ IsZombieA (capA st s1 x) := by
      rcases hc with h | h
      · exact Or.inl h
      · by_cases hyx : y = x
        · subst hyx; rw [e]; exact Or.inr h
        · exact Or.inl hyx
    have := h2 y hy hne' hc'
    omega
  · have := h1 y hy e hc
    omega

theorem StrictChgA.of_lt {s0 s1 : S} {G0 G1 : MdbGhostA} {x : U64} (h : psiDA st s1 G1 < psiDA st s0 G0) :
    StrictChgA st OS s0 s1 G0 G1 x := fun _ _ _ _ => h

/-- After a finalisation that only empties other slots (x86 `StrictChg.fin`). -/
theorem StrictChgA.fin {s0 s1 : S} {G0 G1 : MdbGhostA} (hM : MdbLk st OS G0.chains s0)
    (hM1 : MdbLk st OS G1.chains s1) {x : U64} (hx : capA st s1 x = capA st s0 x)
    (hch : ∀ y ∈ OS, y ≠ x → capA st s1 y = capA st s0 y ∨ (capA st s1 y = .Null ∧ ¬ IsZombieA (capA st s0 y))) :
    StrictChgA st OS s0 s1 G0 G1 x := by
  intro y hy hne _
  have hyx : y ≠ x := fun e => hne (by rw [e, hx])
  rcases hch y hy hyx with e | ⟨e, -⟩
  · exact absurd e hne
  · have hnn : ∀ z ∈ OS, capA st s1 z ≠ .Null → capA st s0 z ≠ .Null := by
      intro z hz h
      by_cases hzx : z = x
      · rw [hzx, ← hx]; rw [hzx] at h; exact h
      · rcases hch z hz hzx with e' | ⟨e', -⟩
        · rw [← e']; exact h
        · exact absurd e' h
    have hmz : ∀ z ∈ OS, capA st s1 z ≠ .Null → ¬ HomeZA st s1 z → ¬ HomeZA st s0 z := by
      intro z hz h hh hz0
      apply hh
      by_cases hzx : z = x
      · subst hzx; unfold HomeZA at hz0 ⊢; rw [hx]; exact hz0
      · rcases hch z hz hzx with e' | ⟨e', -⟩
        · unfold HomeZA at hz0 ⊢; rw [e']; exact hz0
        · exact absurd e' h
    refine psiDA_lt_nn hM hM1 hnn hmz (z := y) ((mem_nnSA hM y).2 ⟨hy, fun h => hne (by rw [e, h])⟩) ?_
    rw [mem_nnSA hM1]; rintro ⟨-, h⟩; exact h e

/-! ## Small facts -/

/-- The `Zombie` remainder of `finalise_cap` comes from a thread, a CNode or the same zombie. -/
theorem finRemA_zombie {c : capability.Cap} {f : Bool} {p zt n : U64} (h : finRemA c f = .Zombie p zt n) :
    (∃ q, c = .Thread q) ∨ (∃ q r gs g, c = .CNode q r gs g) ∨ (∃ m, c = .Zombie p zt m ∧ m = n) := by
  cases c with
  | Thread t => exact Or.inl ⟨t, rfl⟩
  | CNode q r gs g => exact Or.inr (Or.inl ⟨q, r, gs, g, rfl⟩)
  | Zombie q t m =>
    simp only [finRemA, capability.Cap.Zombie.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    subst e1 e2 e3
    exact Or.inr (Or.inr ⟨m, rfl, rfl⟩)
  | _ => simp [finRemA] at h

theorem assertOpt_oneA {α : Type} {o : Option α} {a : α} (h : o = some a) (σ : Fl4SpecA64.State Unit) :
    (NonDet.assertOpt o : NonDet (Fl4SpecA64.State Unit) α) σ = ({(a, σ)}, False) := by
  subst h; simp [NonDet.assertOpt]; rfl

/-- **The spec's `get_cap` of a typed slot has one outcome**, related to FL4's cap there. -/
theorem getCap_oneA {mem : U64 → U64} {σ : Fl4SpecA64.State Unit} (hR : StateRelA th mem σ) {sl : CslotPtr}
    (hs : AbsSlotA th sl) :
    ∃ c, getCap (Z := Unit) sl σ = ({(c, σ)}, False) ∧ CapRelA (capAtA mem (cslotAddrA sl)) c := by
  obtain ⟨o, idx⟩ := sl
  obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := hs
  · simp only at e1 hc; subst e1
    obtain ⟨cs, hk, hwf, hr⟩ := hR.cnode p _ hc
    obtain ⟨c, hc', hrel⟩ := hr idx rfl
    refine ⟨c, ?_, hrel⟩
    have h2 : (NonDet.assert (wellFormedCnodeN idx.length cs) : NonDet (Fl4SpecA64.State Unit) Unit) σ =
        ({((), σ)}, False) := by simp [NonDet.assert, hwf]
    unfold getCap
    show (getObject _ >>= _) σ = _
    rw [nd_bind_singleA (getObject_oneA hk)]
    dsimp only
    simp only [nd_bind_singleA h2, nd_pure_bindA]
    exact assertOpt_oneA hc' σ
  · simp only at e1 e2; subst e1 e2
    obtain ⟨x, hk, hr⟩ := hR.tcb p ht
    obtain ⟨c, hc', hrel⟩ := hr i hi
    refine ⟨c, ?_, ?_⟩
    · unfold getCap
      show (getObject _ >>= _) σ = _
      rw [nd_bind_singleA (getObject_oneA hk)]
      show ((pure (tcbCnodeMap x) : NonDet (Fl4SpecA64.State Unit) _) >>=
        fun caps => NonDet.assertOpt (caps (tcbCnodeIndex i))) σ = _
      rw [nd_pure_bindA]
      exact assertOpt_oneA hc' σ
    · unfold cslotAddrA; rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]; exact hrel

/-- The spec's `get_cap` of a typed slot: its one outcome `ac`, related to the concrete cap by `CapEqA` (equal to
`absCapA` except at a mapped Stage-2 `PageTable` cap; Architect ruling 2026-12-02 22:35Z). -/
theorem getCapOne_eqA {s : S} {σ : Fl4SpecA64.State Unit} (hR : StateRelA th (L.mem s) σ) {sl : CslotPtr}
    (hA : AbsSlotA th sl) :
    ∃ ac, getCap (Z := Unit) sl σ = ({(ac, σ)}, False) ∧ CapEqA (capA st s (cslotAddrA sl)) ac := by
  obtain ⟨b, hg, hcb⟩ := getCap_oneA hR hA
  exact ⟨b, hg, hcb.2⟩

theorem capRemoveable_zombieA {kb : U64} (hP : PlaceA th kb) {p zt n : U64} (h : ZOKA th p zt n) {sl : CslotPtr}
    (hs : AbsSlotA th sl) :
    capRemoveable (absCapA (.Zombie p zt n)) sl ↔ n.val = 0 ∨ (n.val = 1 ∧ p = cslotAddrA sl) := by
  show (n.val = 0 ∨ (n.val = 1 ∧ homeSlA p zt = sl)) ↔ _
  rw [home_iffA hP h hs]

theorem swp_capA {α : Type} {p x : U64} (hpx : p ≠ x) (f : U64 → α) (y : U64) :
    f (swp p x y) = if y = x then f p else if y = p then f x else f y := by
  unfold swp
  by_cases h1 : y = p
  · subst h1; simp [hpx]
  · by_cases h2 : y = x
    · subst h2; simp [h1]
    · simp [h1, h2]

end

/-! ## The deferred loop -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- The outcome of the loop is `WPostA`: `W` unless preempted (x86 `WPost`). -/
def WPostA {α : Type} (W Wp : DelWA S A) (r : core.result.Result α error.Exc) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) : Prop :=
  match r with
  | .Err .Preempted => Wp s a σ G
  | _ => W s a σ G

variable (st) in
/-- **The deferred loop's invariant** over a spec finaliser `Fn`, from `s0` / `σ0` / `G0` (x86 `DefInvG`). -/
def DefInvGA (Fn : FinFnA) (W : DelWA S A) (th : TypedHeapA) (OS : Set U64) (sl : CslotPtr) (s0 : S)
    (σ0 : Fl4SpecA64.State Unit) (G0 : MdbGhostA) (x : S × A × U64) : Prop :=
  ∃ σ G, DStateA st th OS x.1 σ G ∧ psiDA st x.1 G < x.2.2.val ∧ (nnSA G).card ≤ (nnSA G0).card ∧
    psiDA st x.1 G ≤ psiDA st s0 G0 ∧
    (∀ y, RDGA Fn (.finaliseSlotCall sl false) σ y → RDGA Fn (.finaliseSlotCall sl false) σ0 y) ∧
    (∀ y ∈ OS, y ≠ cslotAddrA sl → ChgOKA st s0 x.1 y) ∧
    StrictChgA st OS s0 x.1 G0 G (cslotAddrA sl) ∧ W x.1 x.2.1 σ G

variable (st) in
/-- **What the deferred loop ends with** (x86 `DefPostG`). -/
def DefPostGA (Fn : FinFnA) (W Wx Wp : DelWA S A) (Rd : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop)
    (th : TypedHeapA) (OS : Set U64) (sl : CslotPtr) (s0 : S) (σ0 : Fl4SpecA64.State Unit) (G0 : MdbGhostA)
    (res : core.result.Result cdt.Finalised error.Exc × S × A) : Prop :=
  ∃ σ' G', DStateA st th OS res.2.1 σ' G' ∧ (nnSA G').card ≤ (nnSA G0).card ∧
    psiDA st res.2.1 G' ≤ psiDA st s0 G0 ∧
    (∀ y ∈ OS, y ≠ cslotAddrA sl → ChgOKA st s0 res.2.1 y) ∧
    StrictChgA st OS s0 res.2.1 G0 G' (cslotAddrA sl) ∧
    ((∃ f, res.1 = .Ok f ∧ CleanCapA f.cleanup ∧ CapWfA f.cleanup ∧
        (∀ i, f.cleanup = .IrqHandler i → ∀ y ∈ OS, y ≠ cslotAddrA sl → capA st res.2.1 y ≠ .IrqHandler i) ∧
        (f.success = false → HomeZA st res.2.1 (cslotAddrA sl)) ∧
        (f.success = true → capA st res.2.1 (cslotAddrA sl) ≠ .Null →
          Rd res.2.1 res.2.2 σ' G' (cslotAddrA sl)) ∧
        (f.success = false ∨ capA st res.2.1 (cslotAddrA sl) = .Null → W res.2.1 res.2.2 σ' G') ∧
        RDGA Fn (.finaliseSlotCall sl false) σ0
          (.ok (f.success, if f.success then absCapA f.cleanup else .nullCap), σ')) ∨
      (res.1 = .Err .Preempted ∧ RDGA Fn (.finaliseSlotCall sl false) σ0 (.error (), σ'))) ∧
    WPostA Wx Wp res.1 res.2.1 res.2.2 σ' G'


/-! ## The loop -/

theorem absCapA_ne_null {c : capability.Cap} (hcn : c ≠ .Null) (hwf : CapWfA c) : absCapA c ≠ .nullCap := by
  cases c <;> first | exact absurd rfl hcn | (intro h; simp [absCapA] at h; done) | (exfalso; simp [CapWfA] at hwf; done)

/-- `is_final_cap'` of a cap related by `CapEqA` is that of its abstraction (it reads only the object references). -/
theorem isFinalCap'_eqA {c : capability.Cap} {a : Fl4SpecA64.Cap} (h : CapEqA c a) (σ : Fl4SpecA64.State Unit) :
    isFinalCap' a σ ↔ isFinalCap' (absCapA c) σ := by
  unfold isFinalCap'; rw [h.genObjRefs_eq]

/-- The cap related by `CapEqA` to a non-null well-formed cap is not null. -/
theorem CapEqA.ne_null {c : capability.Cap} {a : Fl4SpecA64.Cap} (h : CapEqA c a) (hcn : c ≠ .Null)
    (hwf : CapWfA c) : a ≠ .nullCap := by
  rcases h.eq_or_pt with e | ⟨_, _, _, e⟩
  · rw [e]; exact absCapA_ne_null hcn hwf
  · rw [e]; intro h; cases h

theorem finRemA_cases (c : capability.Cap) (f : Bool) :
    finRemA c f = .Null ∨ ∃ p zt n, finRemA c f = .Zombie p zt n := by
  cases c with
  | CNode p r gs g => by_cases hf : f <;> simp [finRemA, hf]
  | Thread t => by_cases hf : f <;> simp [finRemA, hf]
  | Zombie p t n => exact Or.inr ⟨p, t, n, rfl⟩
  | _ => exact Or.inl rfl

theorem rd_reduce_zombieA {Fn : FinFnA} {p zt n : U64} {sl : CslotPtr} {σ σ' : Fl4SpecA64.State Unit}
    (hne : homeSlA p zt ≠ sl) (hn : 1 ≤ n.val)
    (hsw : ((), σ') ∈ (capSwapForDelete (Z := Unit) (homeSlA p zt) sl σ).1) :
    ∃ v, RDGA Fn (.reduceZombieCall (absCapA (.Zombie p zt n)) sl false) σ (.ok v, σ') := by
  obtain ⟨n1, hn1⟩ : ∃ n1, n.val = n1 + 1 := ⟨n.val - 1, by omega⟩
  have habs : absCapA (.Zombie p zt n) = .zombie (specPtr p) (zombieBitsA zt) (n1 + 1) := by
    rw [← hn1]; rfl
  rw [habs]
  have e : firstCslotOf (Cap.zombie (specPtr p) (zombieBitsA zt) (n1 + 1)) = homeSlA p zt := rfl
  have hne' : firstCslotOf (Cap.zombie (specPtr p) (zombieBitsA zt) (n1 + 1)) ≠ sl := by rw [e]; exact hne
  have hsw' : ((), σ') ∈ (capSwapForDelete (Z := Unit)
      (firstCslotOf (Cap.zombie (specPtr p) (zombieBitsA zt) (n1 + 1))) sl σ).1 := by rw [e]; exact hsw
  exact rd_reduce_falseGA (Fn := Fn) (ptr := specPtr p) (bits := zombieBitsA zt) (n := n1) (sl := sl) hne' hsw'

section
open Classical

set_option maxHeartbeats 4000000 in
/-- **FL4's deferred finalisation loop refines `finalise_slot slot False`** (module docstring; x86
`deferred_loopZG`). `hsl`: the slot's address is a canonical (`sext48`-fixed) pointer (the decode site's lookup). -/
theorem deferred_loopZGA {ar : machine.Arch A} {T Ω Sg OS : Set U64} {th : TypedHeapA}
    (hO : OSOK T Ω Sg OS) {Fn : FinFnA} {W Wx Wp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (H : DelHypsA st ar T th OS Fn W Wx Wp Rd Rz)
    (sl : CslotPtr) (hA : AbsSlotA th sl) (hsl : obj.sext48 (cslotAddrA sl) = ok (cslotAddrA sl))
    (s0 : S) (σ0 : Fl4SpecA64.State Unit) (G0 : MdbGhostA) (s : S) (a : A) (fuel : U64)
    (hinv : DefInvGA st Fn W th OS sl s0 σ0 G0 (s, a, fuel)) :
    cdt.finalise_slot_deferred_loop st ar s a (cslotAddrA sl) fuel ⦃ res =>
      DefPostGA st Fn W Wx Wp Rd th OS sl s0 σ0 G0 res ⦄ := by
  unfold cdt.finalise_slot_deferred_loop
  refine loop.spec_decr_nat (fun x => x.2.2.val) (DefInvGA st Fn W th OS sl s0 σ0 G0) _ _ _ ?_ hinv
  rintro ⟨s, a, fuel⟩ ⟨σ, G, hDS, hlt, hcd, hps, htr, hch, hsc, hW⟩
  replace hlt : psiDA st s G < fuel.val := hlt
  replace hps : psiDA st s G ≤ psiDA st s0 G0 := hps
  unfold cdt.finalise_slot_deferred_loop.body
  have hf : fuel > 0#u64 := by scalar_tac
  obtain ⟨fuel1, hv, hv1⟩ := spec_existsA (U64.sub_spec (x := fuel) (y := 1#u64) (by scalar_tac))
  have hv1' : fuel1.val + 1 = fuel.val := by scalar_tac
  simp only [hf, ↓reduceIte, hv, bind_ok, capA_eq]
  have hxO := hDS.mem_slot hA
  obtain ⟨ac, hg, hace⟩ := getCapOne_eqA hDS.rel hA
  obtain ⟨c, hc⟩ : ∃ c, capA st s (cslotAddrA sl) = c := ⟨_, rfl⟩
  rw [hc] at hace ⊢
  try simp only [bind_ok]
  by_cases hcn : c = .Null
  · subst hcn
    have hacn : ac = Fl4SpecA64.Cap.nullCap := (hace.eq_abs fun _ _ _ e => by cases e).symm
    rw [hacn] at hg
    rw [cap_is_null_nullA]; simp only [bind_ok, ↓reduceIte, WP.spec_ok]
    exact ⟨σ, G, hDS, hcd, hps, hch, hsc, Or.inl ⟨_, rfl, trivial, trivial, (fun _ h => by cases h), fun h => by simp at h,
      fun _ h => absurd hc h, fun _ => hW, htr _ (rd_fin_nullGA hg)⟩, H.wx _ _ _ _ hW⟩
  rw [cap_is_null_neA hcn]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  have hcan : ac ≠ .nullCap := hace.ne_null hcn (hc ▸ hDS.wf hxO)
  obtain ⟨bf, hbf1, hbf2a⟩ : ∃ bf : Bool, cdt.is_final_capability_with_cap st s (cslotAddrA sl) c = ok bf ∧
      (NeedsFinCA c → (bf = true ↔ isFinalCap' (absCapA c) σ)) := by
    by_cases hN : NeedsFinCA c
    · obtain ⟨⟨b, hb, e⟩, -⟩ := finalHypA th OS G.chains s σ sl c hDS.toFinStA hA hc hN
      exact ⟨b, hb, fun _ => e⟩
    · obtain ⟨b, hb, -⟩ := spec_existsA (P0.cdt.is_final_capability_with_cap.p0 st s (cslotAddrA sl) c L.total)
      exact ⟨b, hb, fun h => absurd h hN⟩
  rw [hbf1]; simp only [bind_ok]
  have hbf2 : NeedsFinCA c → (bf = true ↔ isFinalCap' ac σ) := fun h => (hbf2a h).trans (isFinalCap'_eqA hace σ).symm
  apply WP.spec_bind (fin_stepA H hDS hW hA hc hcn hg hace hbf2)
  rintro ⟨⟨rem, cl⟩, s1, a1⟩ ⟨hrem, hcl, hclw, σ1, G1, ⟨d, hd, hfc⟩, D1, hx1, hch1, hWF, hRd1, hRz1, hirq1⟩
  try simp only [uncurry_apply_pair] at hrem hcl hclw hx1 hch1 hWF hRd1 hRz1 hfc D1 ⊢
  try dsimp only at hrem hcl hclw hx1 hch1 hWF hRd1 hRz1 hfc D1 ⊢
  have hdd : d = decide (isFinalCap' ac σ) := Bool.eq_iff_iff.2 (hd.trans decide_eq_true_iff.symm)
  have hfc' : ((absCapA rem, absCapA cl), σ1) ∈ (Fn ac (decide (isFinalCap' ac σ)) σ).1 := by
    rw [← hdd]; exact hfc
  have hx1' : capA st s1 (cslotAddrA sl) = capA st s (cslotAddrA sl) := hx1.trans hc.symm
  obtain ⟨hps1, hcd1⟩ := psiD_finA hDS.lk D1.lk hx1' hch1
  have hsc1 : StrictChgA st OS s0 s1 G0 G1 (cslotAddrA sl) :=
    hsc.trans (StrictChgA.fin hDS.lk D1.lk hx1' hch1) hps hps1
  have hch1' : ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgOKA st s0 s1 y :=
    fun y hy hyx => (hch y hy hyx).trans (chgOKA_of_fin (hch1 y hy hyx))
  have hnoW : ∀ h : capA st s1 (cslotAddrA sl) = .Null, False := fun h => hcn (hx1.symm.trans h)
  rcases finRemA_cases c bf with hN | ⟨p, zt, n, hZ⟩
  · have hN' : rem = .Null := hrem.trans hN
    subst hN'
    simp only [cdt.cap_removable, bind_ok, ↓reduceIte, WP.spec_ok]
    exact ⟨σ1, G1, D1, le_trans hcd1 hcd, le_trans hps1 hps, hch1', hsc1, Or.inl ⟨_, rfl, hcl, hclw, hirq1,
      fun h => by simp at h, fun _ _ => hRd1 (Or.inl rfl),
      fun h => h.elim (fun e => by simp at e) (fun e => absurd (hx1.symm.trans e) hcn),
      htr _ (rd_fin_removableGA hg hcan hfc' trivial)⟩, hWF.2 (Or.inl rfl)⟩
  -- a zombie remains
  have hZ' : rem = .Zombie p zt n := hrem.trans hZ
  subst hZ'
  obtain ⟨hcanp, hwfz, hzok, hRk, hpc, hcls, hu⟩ := zombie_factsA hDS hA hc hbf2a hZ
    (fun y hy hne => (hch1 y hy hne).imp_right And.left)
  obtain ⟨b, hrm, hrmS⟩ := cap_removable_zombieA hDS.place hzok hA
  have hrmv' := capRemoveable_zombieA hDS.place hzok hA
  rw [hrm]; simp only [bind_ok]
  by_cases hb : b = true
  · rw [if_pos hb]
    simp only [WP.spec_ok]
    have hrmv : n.val = 0 ∨ (n.val = 1 ∧ p = cslotAddrA sl) := hrmv'.1 (hrmS.1 hb)
    exact ⟨σ1, G1, D1, le_trans hcd1 hcd, le_trans hps1 hps, hch1', hsc1, Or.inl ⟨_, rfl, hcl, hclw, hirq1,
      fun h => by simp at h, fun _ _ => hRd1 (Or.inr ⟨p, zt, n, rfl, hrmv⟩),
      fun h => h.elim (fun e => by simp at e) (fun e => absurd (hx1.symm.trans e) hcn),
      htr _ (rd_fin_removableGA hg hcan hfc' (hrmv'.2 hrmv))⟩, hWF.2 (Or.inr ⟨p, zt, n, rfl, hrmv⟩)⟩
  rw [if_neg hb]
  have hrmv : ¬ (n.val = 0 ∨ (n.val = 1 ∧ p = cslotAddrA sl)) := fun h => hb (hrmS.2 (hrmv'.2 h))
  have hnrm : ¬ capRemoveable (absCapA (.Zombie p zt n)) sl := fun h => hrmv (hrmv'.1 h)
  have hW1 := hWF.1 (fun h => by
    rcases h with e | ⟨p', zt', n', e, h⟩
    · cases e
    · cases e; exact hrmv h)
  have hxn1 : capA st s1 (cslotAddrA sl) ≠ .Null := by rw [hx1]; exact hcn
  have hsame : ∀ p' zt' n', capA st s1 (cslotAddrA sl) = .Zombie p' zt' n' → p' = p ∧ zt' = zt ∧ n' = n := by
    intro p' zt' n' hq
    have hc' : c = .Zombie p' zt' n' := hx1.symm.trans hq
    have hZ2 := hZ
    rw [hc'] at hZ2
    simp only [finRemA, capability.Cap.Zombie.injEq] at hZ2
    exact hZ2
  have hshape : ∀ p' zt' n', capA st s1 (cslotAddrA sl) = .Zombie p' zt' n' → p' = p ∧ zt' = zt ∧
      (n'.val = n.val ∨ (n'.val = n.val + 1 ∧
        capA st s1 (cslotAddrA (specPtr p, natToCref (zombieCteBits (zombieBitsA zt)) n.val)) = .Null)) := by
    intro p' zt' n' hq
    obtain ⟨e1, e2, e3⟩ := hsame p' zt' n' hq
    exact ⟨e1, e2, Or.inl (by rw [e3])⟩
  have hsrc := finRemA_zombie hZ
  have hnz : ¬ IsZombieA (capA st s1 (cslotAddrA sl)) → (∃ q, capA st s1 (cslotAddrA sl) = .Thread q) ∨
      ∃ q r gs g, capA st s1 (cslotAddrA sl) = .CNode q r gs g := by
    intro hnz
    rcases hsrc with ⟨q, hq⟩ | ⟨q, r, gs, g, hq⟩ | ⟨m, hq, -⟩
    · exact Or.inl ⟨q, by rw [hx1, hq]⟩
    · exact Or.inr ⟨q, r, gs, g, by rw [hx1, hq]⟩
    · exact absurd ⟨p, zt, m, by rw [hx1, hq]⟩ hnz
  apply WP.spec_bind (set_zombie_sA hO D1 hA hcanp hwfz hzok (by rw [hx1]; exact hRk) (by rw [hx1]; exact hpc)
    (by rw [hx1]; exact hcls) (hu.imp_right fun ⟨n0, h⟩ => ⟨n0, by rw [hx1]; exact h⟩))
  rintro s2 ⟨hwp, cx, co, σ2, hset, hSS2, D2, hZm⟩
  have hW2 : W s2 a1 σ2 G1 := H.zomb s1 s2 a1 σ1 σ2 G1 sl p zt n hW1
    (fun q hq => hRz1 q (hx1.symm.trans hq) p zt n rfl) hshape hnz D1 D2 hwp hSS2 hset hA hxn1 cx co hZm
  have hps2 : psiDA st s2 G1 ≤ psiDA st s1 G1 := by
    refine psiDA_le D1.lk D2.lk (fun y hy h => ?_) (fun y hy _ hh => ?_)
    · by_cases e : y = cslotAddrA sl
      · rw [e]; exact hxn1
      · rw [← co y hy e]; exact h
    · by_cases e : y = cslotAddrA sl
      · subst e
        rintro ⟨zt', n', hq⟩
        obtain ⟨e1, e2, -⟩ := hsame _ zt' n' hq
        exact hh ⟨zt, n, by rw [cx, ← e1]⟩
      · rintro ⟨zt', n', hq⟩
        exact hh ⟨zt', n', by rw [co y hy e]; exact hq⟩
  have hsc2 : StrictChgA st OS s0 s2 G0 G1 (cslotAddrA sl) := by
    refine hsc1.trans (fun y hy hne hcnd => ?_) (le_trans hps1 hps) hps2
    by_cases hyx : y = cslotAddrA sl
    · subst hyx
      exfalso
      rcases hcnd with h | ⟨p', zt', n', h⟩
      · exact h rfl
      · obtain ⟨e1, e2, e3⟩ := hsame _ _ _ h
        apply hne; rw [cx, h, e1, e2, e3]
    · exact absurd (co y hy hyx) hne
  have hch2 : ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgOKA st s0 s2 y :=
    fun y hy hyx => (hch1' y hy hyx).trans (Or.inl (co y hy hyx))
  obtain ⟨hcy, hcyS⟩ := cap_cyclic_zombieA hDS.place hzok hA
  rw [hcy]; simp only [bind_ok]
  by_cases hpx : p = cslotAddrA sl
  · rw [if_pos (decide_eq_true hpx)]
    simp only [WP.spec_ok]
    exact ⟨σ2, G1, D2, le_trans hcd1 hcd, le_trans hps2 (le_trans hps1 hps), hch2, hsc2,
      Or.inl ⟨_, rfl, hcl, hclw,
        fun i hi y hy hne => by rw [co y hy hne]; exact hirq1 i hi y hy hne, fun _ => ⟨zt, n, by rw [cx, hpx]⟩, fun h => by simp at h, fun _ => hW2,
        htr _ (rd_fin_cyclicGA hg hcan hfc' hnrm (hcyS.2 hpx) hset)⟩, H.wx _ _ _ _ hW2⟩
  rw [if_neg (by simp [hpx])]
  -- swap the zombie into its first slot
  have hpO : p ∈ OS := by
    have h := D2.mem_slot hzok.absSlot
    rwa [hzok.addr] at h
  have hne' : homeSlA p zt ≠ _ := fun e => hpx ((home_iffA hDS.place hzok hA).1 e)
  have hxn2 : capA st s2 (cslotAddrA sl) ≠ .Null := by rw [cx]; exact fun e => by cases e
  have hs1 : obj.sext48 (cslotAddrA (homeSlA p zt)) = ok (cslotAddrA (homeSlA p zt)) := by
    rw [hzok.addr]; exact hcanp.sx
  have hsw := cap_swap_for_delete_hsA hO D2 (sa := homeSlA p zt) hzok.absSlot hA hne' hxn2 hs1 hsl
  rw [hzok.addr] at hsw
  apply WP.spec_bind hsw
  rintro s3 ⟨hw3, hcap3, σ3, hsw3, hSS3, D3, hSw⟩
  have hcap3' : ∀ y ∈ OS, capA st s3 y = if y = cslotAddrA sl then capA st s2 p
      else if y = p then capA st s2 (cslotAddrA sl) else capA st s2 y :=
    fun y hy => (hcap3 y hy).trans (swp_capA hpx (capA st s2) y)
  have hnh : ¬ HomeZA st s2 p := by
    rintro ⟨zt', n', h⟩
    exact (D2.zu hpO hxO hpx h cx) rfl
  obtain ⟨hlt3, hcd3⟩ := psi_swapA D2.lk D3.lk hcap3' hxO hpx cx hnh
  have hn1 : 1 ≤ n.val := by
    by_contra h; exact hrmv (Or.inl (by omega))
  have hW3 := H.swap s2 s3 a1 σ2 σ3 G1 sl p zt n hW2 hn1 D2 D3 hw3 hSS3 hsw3 hA cx hpx hcap3' hSw
  have hsc3 : StrictChgA st OS s0 s3 G0 (swGA G1 p (cslotAddrA sl)) (cslotAddrA sl) :=
    hsc2.trans (StrictChgA.of_lt hlt3) (le_trans hps2 (le_trans hps1 hps)) hlt3.le
  have hch3 : ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgOKA st s2 s3 y := by
    intro y hy hyx
    by_cases hyp : y = p
    · rw [hyp]
      refine Or.inr ⟨Or.inr ⟨zt, n, ?_⟩, hnh⟩
      rw [hcap3' p hpO, if_neg hpx, if_pos rfl, cx]
    · left; rw [hcap3' y hy, if_neg hyx, if_neg hyp]
  have hch3' : ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgOKA st s0 s3 y :=
    fun y hy hyx => (hch2 y hy hyx).trans (hch3 y hy hyx)
  obtain ⟨v, hrz⟩ := rd_reduce_zombieA (Fn := Fn) (σ := σ2) hne' hn1 hsw3
  have hcy' : ¬ (capCyclicZombie (absCapA (.Zombie p zt n)) sl ∧ false = false) :=
    fun h => hpx (hcyS.1 h.1)
  apply WP.spec_bind (H.pp s3 a1 σ3 _ D3 hW3)
  rintro ⟨r4, s4, a4⟩ ⟨hk4, σ4, D4, hcase⟩
  simp only at hk4 D4 hcase ⊢
  have hps4 : psiDA st s4 (swGA G1 p (cslotAddrA sl)) = psiDA st s3 (swGA G1 p (cslotAddrA sl)) :=
    psiDA_sameA D3.lk D4.lk hk4
  have hch4 : ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgOKA st s0 s4 y :=
    fun y hy hyx => (hch3' y hy hyx).trans (Or.inl (hk4 y hy))
  have hle3 : psiDA st s3 (swGA G1 p (cslotAddrA sl)) ≤ psiDA st s0 G0 :=
    le_trans hlt3.le (le_trans hps2 (le_trans hps1 hps))
  have hsc4 : StrictChgA st OS s0 s4 G0 (swGA G1 p (cslotAddrA sl)) (cslotAddrA sl) :=
    hsc3.trans (fun y hy hne _ => absurd (hk4 y hy) hne) hle3 (le_of_eq hps4)
  have hcdle : (nnSA (swGA G1 p (cslotAddrA sl))).card ≤ (nnSA G0).card :=
    le_trans hcd3.le (le_trans hcd1 hcd)
  rcases hcase with ⟨rfl, hpm, hW4⟩ | ⟨rfl, hpm, hW4⟩
  · simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
    refine ⟨⟨σ4, _, D4, ?_, hcdle, ?_, fun y hy => htr _ (rd_fin_reduceGA hg hcan hfc' hnrm hcy' hset hrz hpm hy),
      hch4, hsc4, hW4⟩, (by show fuel1.val < fuel.val; omega)⟩
    · dsimp only
      rw [hps4]
      have hf1 : psiDA st s G ≤ fuel1.val := by omega
      exact lt_of_lt_of_le hlt3 (le_trans hps2 (le_trans hps1 hf1))
    · dsimp only
      rw [hps4]; exact hle3
  · simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok, bind_tc_ok, WP.spec_ok]
    exact ⟨σ4, _, D4, hcdle, by rw [hps4]; exact hle3, hch4, hsc4,
      Or.inr ⟨rfl, htr _ (rd_fin_pp_errGA hg hcan hfc' hnrm hcy' hset hrz hpm)⟩, hW4⟩

end

end

end

end Fl4ProofsA64.P3
