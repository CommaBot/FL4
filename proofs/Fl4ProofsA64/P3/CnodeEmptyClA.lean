/-
P3 (AArch64, A64-P3 CNode wave 2 end): **`empty_slot` with a cleanup cap** and **FL4's `delete_deferred` refines
`cte_delete slot False`** (x86 `P3/DelEmpty`, `P3/DelDelete`).

* `empty_slot_splitA`: FL4's `empty_slot slot cl` of a non-null slot is `empty_slot slot Null` then
  `post_cap_deletion cl`; `emptySlot_clA`: the same on the spec side.
* **`empty_slot_clA`** (`EmptyPostWA`): `empty_slot` of a typed slot with a cleanup cap (`Null` or `IrqHandler`):
  the slot emptied (`empty_slot_sA`, `DelHypsA.empty`), then the cleanup (`DelHypsA.post`, producer the IRQ line);
  the measure falls when the slot held a cap.
* **`delete_deferred_refinesGA`** (`DDPostGA`): `finalise_slot_deferred` (`deferred_loopZGA`), then `empty_slot` when
  it succeeded; the spec's `rec_del (CTEDeleteCall slot False)`.

Named premises: none new (`DelHypsA`'s hooks; `DStateA`'s [J] facts).
-/
import Fl4ProofsA64.P3.CnodeDelDefA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

/-! ## The spec's `empty_slot` with a cleanup cap -/

theorem emptySlot_null_memA {σ : Fl4SpecA64.State Unit} {slot : CslotPtr} (info : Cap)
    (hg : getCap (Z := Unit) slot σ = ({(.nullCap, σ)}, False)) :
    ((), σ) ∈ (emptySlot (Z := Unit) slot info σ).1 := by
  unfold emptySlot
  refine mem_bindA.2 ⟨(.nullCap, σ), by rw [hg]; rfl, ?_⟩
  dsimp only
  rw [if_pos rfl]
  rfl

/-- **The spec's `empty_slot slot cl`** is `empty_slot slot NullCap` then `post_cap_deletion cl` (x86 `emptySlot_cl`). -/
theorem emptySlot_clA {σ σ1 σ2 : Fl4SpecA64.State Unit} {slot : CslotPtr} {c cl : Cap}
    (hg : getCap (Z := Unit) slot σ = ({(c, σ)}, False)) (hcn : c ≠ .nullCap)
    (h1 : ((), σ1) ∈ (emptySlot (Z := Unit) slot .nullCap σ).1)
    (h2 : ((), σ2) ∈ (postCapDeletion (Z := Unit) cl σ1).1) :
    ((), σ2) ∈ (emptySlot (Z := Unit) slot cl σ).1 := by
  unfold emptySlot at h1 ⊢
  obtain ⟨x, hx, h1⟩ := mem_bindA.1 h1
  rw [hg] at hx
  obtain rfl : x = (c, σ) := hx
  refine mem_bindA.2 ⟨(c, σ), by rw [hg]; rfl, ?_⟩
  dsimp only at h1 ⊢
  rw [if_neg hcn] at h1 ⊢
  iterate 7
    obtain ⟨x, hx, h1⟩ := mem_bindA.1 h1
    refine mem_bindA.2 ⟨x, hx, ?_⟩
  have e : ((), σ1) = ((), x.2) := h1
  have e2 : σ1 = x.2 := congrArg Prod.snd e
  rw [← e2]
  exact h2

/-! ## FL4's `empty_slot` with a cleanup cap -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- `empty_slot`'s work before `post_cap_deletion`, on a slot with a cap (x86 `emptyPre`). -/
def emptyPreA (st : machine.Store S) (s : S) (slot : obj.Slot) : Result S := do
  let prev ← obj.Slot.prev st slot s
  let next ← obj.Slot.next st slot s
  let fb ← obj.Slot.first_badged st slot s
  let b1 ← obj.Slot.is_null prev
  let s1 ← if b1 then ok s else obj.Slot.set_next st prev s next
  let b2 ← obj.Slot.is_null next
  let s2 ← if b2 then ok s1 else do
      let s3 ← obj.Slot.set_prev st next s1 prev
      let nfb ← obj.Slot.first_badged st next s3
      if nfb then obj.Slot.set_first_badged st next s3 true
      else obj.Slot.set_first_badged st next s3 fb
  obj.Slot.clear st slot s2

theorem empty_slot_nullA (ar : machine.Arch A) {s : S} (a : A) {x : U64} (cl : capability.Cap)
    (h : capA st s x = .Null) : cdt.empty_slot st ar s a x cl = ok (s, a) := by
  unfold cdt.empty_slot
  rw [capA_eq, h]
  simp only [bind_ok, cap_is_null_nullA, ↓reduceIte]

theorem empty_slot_preA (ar : machine.Arch A) (s : S) (a : A) (x : U64) (cl : capability.Cap)
    (hcn : capA st s x ≠ .Null) :
    cdt.empty_slot st ar s a x cl = (do let s3 ← emptyPreA st s x; objects.post_cap_deletion st ar s3 a cl) := by
  unfold cdt.empty_slot emptyPreA
  rw [capA_eq]
  simp only [bind_ok, cap_is_null_neA hcn, Bool.false_eq_true, ↓reduceIte]
  simp only [Std.bind_assoc]

/-- **FL4's `empty_slot slot cl`** of a non-null slot: `empty_slot slot Null`, then `post_cap_deletion cl`. -/
theorem empty_slot_splitA (ar : machine.Arch A) (s : S) (a : A) (x : U64) (cl : capability.Cap)
    (hcn : capA st s x ≠ .Null) :
    cdt.empty_slot st ar s a x cl =
      (do let p ← cdt.empty_slot st ar s a x .Null; objects.post_cap_deletion st ar p.1 p.2 cl) := by
  rw [empty_slot_preA ar s a x cl hcn, empty_slot_preA ar s a x .Null hcn]
  simp only [Std.bind_assoc]
  congr 1
  funext y
  show _ = (do let p ← ok (y, a); objects.post_cap_deletion st ar p.1 p.2 cl)
  rw [bind_tc_ok]

end

/-! ## `empty_slot` at the deletion's states -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {T Ω Sg OS : Set U64} {th : TypedHeapA}

variable (st) in
/-- **What emptying the slot gives**, with `W` after (x86 `EmptyPostW`). -/
def EmptyPostWA (W : DelWA S A) (th : TypedHeapA) (OS : Set U64) (s : S) (σ : Fl4SpecA64.State Unit)
    (G : MdbGhostA) (sl : CslotPtr) (cl : capability.Cap) (r : S × A) : Prop :=
  ∃ σ' G', ((), σ') ∈ (emptySlot (Z := Unit) sl (absCapA cl) σ).1 ∧ DStateA st th OS r.1 σ' G' ∧
    capA st r.1 (cslotAddrA sl) = .Null ∧
    (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st r.1 y = capA st s y) ∧
    psiDA st r.1 G' ≤ psiDA st s G ∧ (nnSA G').card ≤ (nnSA G).card ∧
    (capA st s (cslotAddrA sl) ≠ .Null → (nnSA G').card < (nnSA G).card ∧ psiDA st r.1 G' < psiDA st s G) ∧
    W r.1 r.2 σ' G'

/-- **`empty_slot slot cl`** of a typed slot with a cleanup cap (x86 `empty_stepWR'`): `Wx` before, `W` when the slot
is already empty, the slot ready (`Rd`) when not. -/
theorem empty_slot_clA {ar : machine.Arch A} (hO : OSOK T Ω Sg OS) {W Wx : DelWA S A}
    {Rd : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (hE : EmptyHypA st T th OS W Wx Rd) (hPD : PostDelHypA st ar th OS W)
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA} (D : DStateA st th OS s σ G)
    (hWx : Wx s a σ G) {sl : CslotPtr} (hWn : capA st s (cslotAddrA sl) = .Null → W s a σ G)
    (hA : AbsSlotA th sl) (hRd : capA st s (cslotAddrA sl) ≠ .Null → Rd s a σ G (cslotAddrA sl))
    {cl : capability.Cap} (hcl : CleanCapA cl) (hclw : CapWfA cl)
    (hclu : ∀ i, cl = .IrqHandler i → ∀ y ∈ OS, y ≠ cslotAddrA sl → capA st s y ≠ .IrqHandler i) :
    cdt.empty_slot st ar s a (cslotAddrA sl) cl ⦃ r => EmptyPostWA st W th OS s σ G sl cl r ⦄ := by
  obtain ⟨ac, hg, hace⟩ := getCapOne_eqA (st := st) D.rel hA
  have hxO := D.mem_slot hA
  by_cases hcn : capA st s (cslotAddrA sl) = .Null
  · rw [empty_slot_nullA ar a cl hcn, WP.spec_ok]
    refine ⟨σ, G, ?_, D, hcn, fun _ _ _ => rfl, le_refl _, le_refl _, fun h => absurd hcn h, hWn hcn⟩
    rw [hcn] at hace
    rw [(hace.eq_abs fun _ _ _ e => by cases e).symm] at hg
    exact emptySlot_null_memA _ hg
  rw [empty_slot_splitA ar s a _ cl hcn]
  apply WP.spec_bind (empty_slot_sA (ar := ar) (a := a) hO D hA hcn)
  rintro ⟨s1, a1⟩ ⟨ha1, hfr, hx1, hoth, σ1, hes, hSS, D1, hMw⟩
  dsimp only at ha1 hfr hx1 hoth hes hSS D1 ⊢
  subst a1
  have hW1 := hE s s1 a σ σ1 G sl hWx (hRd hcn) D D1 hfr hSS hes hA hcn hx1 hoth hMw
  have hnn : ∀ y ∈ OS, capA st s1 y ≠ .Null → capA st s y ≠ .Null := fun y hy h => by
    by_cases e : y = cslotAddrA sl
    · rw [e]; exact hcn
    · rw [← hoth y hy e]; exact h
  have hmz : ∀ y ∈ OS, capA st s1 y ≠ .Null → ¬ HomeZA st s1 y → ¬ HomeZA st s y := fun y hy h hh hz => by
    apply hh
    by_cases e : y = cslotAddrA sl
    · rw [e] at h; exact absurd hx1 h
    · obtain ⟨zt, n, hz⟩ := hz; exact ⟨zt, n, by rw [hoth y hy e]; exact hz⟩
  have hxm : cslotAddrA sl ∈ nnSA G := (mem_nnSA D.lk _).2 ⟨hxO, hcn⟩
  have hxm1 : cslotAddrA sl ∉ nnSA (remGA G (cslotAddrA sl)) := by
    rw [mem_nnSA D1.lk]; rintro ⟨-, h⟩; exact h hx1
  have hps1 := psiDA_le D.lk D1.lk hnn hmz
  have hpslt := psiDA_lt_nn D.lk D1.lk hnn hmz hxm hxm1
  have hcd : (nnSA (remGA G (cslotAddrA sl))).card < (nnSA G).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun y hy => ?_, fun e => hxm1 (e ▸ hxm)⟩)
    rw [mem_nnSA D1.lk] at hy; rw [mem_nnSA D.lk]; exact ⟨hy.1, hnn y hy.1 hy.2⟩
  have hacn : ac ≠ .nullCap := hace.ne_null hcn (D.wf hxO)
  by_cases hcln : cl = .Null
  · subst hcln
    rw [show objects.post_cap_deletion st ar s1 a .Null = ok (s1, a) from rfl, WP.spec_ok]
    exact ⟨σ1, _, hes, D1, hx1, hoth, hps1, hcd.le, fun _ => ⟨hcd, hpslt⟩, hW1⟩
  have hclu1 : ∀ i, cl = .IrqHandler i → ∀ y ∈ OS, capA st s1 y ≠ .IrqHandler i := fun i hi y hy => by
    by_cases e : y = cslotAddrA sl
    · rw [e, hx1]; simp
    · rw [hoth y hy e]; exact hclu i hi y hy e
  refine WP.spec_mono (hPD s1 a σ1 _ cl D1 hW1 hcl hcln hclw hclu1) ?_
  rintro ⟨s2, a2⟩ ⟨hk2, σ2, hpd, D2, hW2⟩
  dsimp only at hk2 hpd D2 hW2 ⊢
  have hps2 := psiDA_sameA D1.lk D2.lk hk2
  refine ⟨σ2, _, emptySlot_clA hg hacn hes hpd, D2, by rw [hk2 _ hxO]; exact hx1,
    fun y hy hyx => by rw [hk2 y hy]; exact hoth y hy hyx, by rw [hps2]; exact hps1, hcd.le,
    fun _ => ⟨hcd, by rw [hps2]; exact hpslt⟩, hW2⟩

end

/-! ## `delete_deferred` -/

/-- A `let` of a pair (x86 `TcbCtl.let_pair2`). -/
theorem let_pairDA {α β γ : Type} (x : α) (y : β) (f : α → β → Result γ) (Q : γ → Prop)
    (h : f x y ⦃ res => Q res ⦄) : (let (s1, a1) := (x, y); f s1 a1) ⦃ res => Q res ⦄ := h

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable (st) in
/-- **What `delete_deferred` ends with** (x86 `DDPostG`). -/
def DDPostGA (Fn : FinFnA) (W Wp : DelWA S A) (th : TypedHeapA) (OS : Set U64) (s : S) (σ : Fl4SpecA64.State Unit)
    (G : MdbGhostA) (sl : CslotPtr) (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  ∃ σ' G', DStateA st th OS res.2.1 σ' G' ∧ (nnSA G').card ≤ (nnSA G).card ∧
    psiDA st res.2.1 G' ≤ psiDA st s G ∧
    (∀ y ∈ OS, y ≠ cslotAddrA sl → ChgOKA st s res.2.1 y) ∧
    StrictChgA st OS s res.2.1 G G' (cslotAddrA sl) ∧
    ((res.1 = .Ok () ∧ (∃ v, RDGA Fn (.cTEDeleteCall sl false) σ (.ok v, σ')) ∧
        (capA st res.2.1 (cslotAddrA sl) = .Null ∨ HomeZA st res.2.1 (cslotAddrA sl))) ∨
      (res.1 = .Err .Preempted ∧ RDGA Fn (.cTEDeleteCall sl false) σ (.error (), σ'))) ∧
    WPostA W Wp res.1 res.2.1 res.2.2 σ' G'

/-- **FL4's `delete_deferred` refines `cte_delete slot False`** (module docstring; x86 `delete_deferred_refinesZG`). -/
theorem delete_deferred_refinesGA {ar : machine.Arch A} {T Ω Sg OS : Set U64} {th : TypedHeapA}
    (hO : OSOK T Ω Sg OS) {Fn : FinFnA} {W Wx Wp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (H : DelHypsA st ar T th OS Fn W Wx Wp Rd Rz)
    (sl : CslotPtr) (hA : AbsSlotA th sl) (hsl : obj.sext48 (cslotAddrA sl) = ok (cslotAddrA sl))
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) (D : DStateA st th OS s σ G) (hW : W s a σ G) :
    cdt.delete_deferred st ar s a (cslotAddrA sl) ⦃ res => DDPostGA st Fn W Wp th OS s σ G sl res ⦄ := by
  unfold cdt.delete_deferred cdt.finalise_slot_deferred
  have hWF : layout.WALK_FUEL.val = 2 ^ 64 - 1 := by simp [layout.WALK_FUEL, U64.rMax]
  apply WP.spec_bind (deferred_loopZGA hO H sl hA hsl s σ G s a layout.WALK_FUEL
    ⟨σ, G, D, by show psiDA st s G < layout.WALK_FUEL.val; rw [hWF]; exact muFuelA D, le_refl _, le_refl _,
      fun _ h => h, fun _ _ _ => ChgOKA.refl _ _, StrictChgA.refl _ _ _, hW⟩)
  rintro ⟨r, s1, a1⟩ ⟨σ1, G1, D1, hcd1, hps1, hch1, hsc1, hres, hW1⟩
  simp only [uncurry_apply_pair] at D1 hcd1 hps1 hch1 hsc1 hres hW1 ⊢
  rcases hres with ⟨f, rfl, hcl, hclw, hclu, hsf, hRd1, hWn1, hrd⟩ | ⟨rfl, hrd⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases hs : f.success
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      rw [hs] at hrd
      obtain ⟨v, hv⟩ := rd_cte_okGA (σ2 := σ1) hrd (by simp only [Bool.false_eq_true, or_self]; rfl)
      exact ⟨σ1, G1, D1, hcd1, hps1, hch1, hsc1, Or.inl ⟨rfl, ⟨v, hv⟩, Or.inr (hsf hs)⟩, hWn1 (Or.inl hs)⟩
    · simp only [↓reduceIte]
      rw [hs] at hrd
      simp only [↓reduceIte] at hrd
      have hWx1 : Wx s1 a1 σ1 G1 := hW1
      apply WP.spec_bind (empty_slot_clA hO H.empty H.post D1 hWx1 (fun h => hWn1 (Or.inr h)) hA (hRd1 hs) hcl hclw hclu)
      rintro ⟨s2, a2⟩ ⟨σ2, G2, hes, D2, hx2, hoth2, hps2, hcd2, hlt2, hW2⟩
      dsimp only at hes D2 hx2 hoth2 hps2 hcd2 hlt2 hW2 ⊢
      refine let_pairDA s2 a2 (fun s2 a2 => ok (core.result.Result.Ok (), s2, a2)) _ ?_
      rw [WP.spec_ok]
      obtain ⟨v, hv⟩ := rd_cte_okGA (σ2 := σ2) hrd (by simp only [or_true, NonDet.when, ↓reduceIte]; exact hes)
      refine ⟨σ2, G2, D2, le_trans hcd2 hcd1, le_trans hps2 hps1,
        fun y hy hyx => (hch1 y hy hyx).trans (Or.inl (hoth2 y hy hyx)), ?_, Or.inl ⟨rfl, ⟨v, hv⟩, Or.inl hx2⟩, hW2⟩
      refine hsc1.trans (fun y hy hne _ => ?_) hps1 hps2
      by_cases hyx : y = cslotAddrA sl
      · subst hyx
        by_cases hn : capA st s1 (cslotAddrA sl) = .Null
        · rw [hx2, hn] at hne; exact absurd rfl hne
        · exact (hlt2 hn).2
      · exact absurd (hoth2 y hy hyx) hne
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok, bind_tc_ok, WP.spec_ok]
    exact ⟨σ1, G1, D1, hcd1, hps1, hch1, hsc1, Or.inr ⟨rfl, rd_cte_errGA hrd⟩, hW1⟩

end

end

end Fl4ProofsA64.P3
