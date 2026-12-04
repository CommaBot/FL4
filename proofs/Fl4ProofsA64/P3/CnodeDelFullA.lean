/-
P3 (AArch64, A64-P3 CNode wave 3): **FL4's `cdt::delete(slot, true)` refines `cte_delete slot True`** (x86
`P3/DelFull`): `finalise_slot_immediate` (`P3/CnodeDelImmA`), then an unconditional `empty_slot` with the cleanup cap
(`P3/CnodeEmptyClA`); and the spec's `cap_delete` (`fl4_cap_delete` at `Fn = fl4FinaliseCap`).

* **`delete_exposedGA`** (`DelPostGA`): the joint post over `Fn` / `DelHypsA`: the slot emptied on `Ok`, the measure
  strictly lower when it held a cap (the revoke loop's measure), the other slots kept, emptied or turned into zombies
  at home, `W` on `Ok`, `Wp` on preemption.
* **`delete_exposed_capDeleteA`**: the same with the spec outcome of `capDeleteGA Fn slot` (`cap_delete`).

`hCan`: every `OS` slot is canonical (P1 `DCan OS`, from `OSOK.canon` / `WinOK`; Stage-3 ledger). Named premises: none
new (`DelHypsA`'s hooks; `DStateA`'s [J] facts).
-/
import Fl4ProofsA64.P3.CnodeDelImmA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable (st) in
/-- **What `cdt::delete(slot, true)` ends with** (x86 `DelPost`). -/
def DelPostGA (Fn : FinFnA) (W Wp : DelWA S A) (th : TypedHeapA) (OS : Set U64) (s : S) (σ : Fl4SpecA64.State Unit)
    (G : MdbGhostA) (sl : CslotPtr) (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  ∃ σ' G', DStateA st th OS res.2.1 σ' G' ∧ (nnSA G').card ≤ (nnSA G).card ∧ psiDA st res.2.1 G' ≤ psiDA st s G ∧
    ((res.1 = .Ok () ∧ (∃ v, RDGA Fn (.cTEDeleteCall sl true) σ (.ok v, σ')) ∧
        capA st res.2.1 (cslotAddrA sl) = .Null ∧
        (capA st s (cslotAddrA sl) ≠ .Null → psiDA st res.2.1 G' < psiDA st s G) ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sl → ChgZA st s res.2.1 y)) ∨
      (res.1 = .Err .Preempted ∧ RDGA Fn (.cTEDeleteCall sl true) σ (.error (), σ'))) ∧
    WPostA W Wp res.1 res.2.1 res.2.2 σ' G'

/-- **FL4's exposed delete refines `cte_delete slot True`** (module docstring; x86 `delete_full`). -/
theorem delete_exposedGA {ar : machine.Arch A} {T Ω Sg OS : Set U64} {th : TypedHeapA}
    (hO : OSOK T Ω Sg OS) (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {Fn : FinFnA} {W Wx Wp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (H : DelHypsA st ar T th OS Fn W Wx Wp Rd Rz) (sl : CslotPtr) (hA : AbsSlotA th sl)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) (D : DStateA st th OS s σ G) (hW : W s a σ G) :
    cdt.delete st ar s a (cslotAddrA sl) true ⦃ res => DelPostGA st Fn W Wp th OS s σ G sl res ⦄ := by
  unfold cdt.delete
  simp only [↓reduceIte]
  apply WP.spec_bind (finalise_slot_immediate_refinesGA hO hCan H sl hA s a σ G D hW)
  rintro ⟨r1, s1, a1⟩ ⟨σ1, G1, D1, hcd1, hps1, hnul1, hres, hW1⟩
  simp only [uncurry_apply_pair] at D1 hcd1 hps1 hnul1 hres hW1 ⊢
  rcases hres with ⟨f, rfl, hcl, hclw, hclu, hrd, hcz1, hRd1, hWn1⟩ | ⟨rfl, hrd⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hWx1 : Wx s1 a1 σ1 G1 := hW1
    apply WP.spec_bind (empty_slot_clA hO H.empty H.post D1 hWx1 hWn1 hA hRd1 hcl hclw hclu)
    rintro ⟨s2, a2⟩ ⟨σ2, G2, hes, D2, hx2, hoth2, hps2, hcd2, hlt2, hW2⟩
    simp only [uncurry_apply_pair] at hes D2 hx2 hoth2 hps2 hcd2 hlt2 hW2 ⊢
    refine let_pairDA s2 a2 (fun s2 a2 => ok (core.result.Result.Ok (), s2, a2)) _ ?_
    rw [WP.spec_ok]
    obtain ⟨v, hv⟩ := rd_cte_okGA (σ2 := σ2) hrd (by simp only [or_true, NonDet.when, ↓reduceIte]; exact hes)
    refine ⟨σ2, G2, D2, le_trans hcd2 hcd1, le_trans hps2 hps1, Or.inl ⟨rfl, ⟨v, hv⟩, hx2, fun h0 => ?_,
      fun y hy hyx => (hcz1 y hy hyx).trans (ChgZA.of_eq (hoth2 y hy hyx))⟩, hW2⟩
    by_cases hn1 : capA st s1 (cslotAddrA sl) = .Null
    · exact lt_of_le_of_lt hps2 (hnul1 h0 hn1)
    · exact lt_of_lt_of_le (hlt2 hn1).2 hps1
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok, bind_tc_ok, WP.spec_ok]
    exact ⟨σ1, G1, D1, hcd1, hps1, Or.inr ⟨rfl, rd_cte_errGA hrd⟩, hW1⟩

/-- **The exposed delete against the spec's `cap_delete`** (`capDeleteGA Fn`; `fl4_cap_delete` at
`Fn = fl4FinaliseCap`). -/
theorem delete_exposed_capDeleteA {ar : machine.Arch A} {T Ω Sg OS : Set U64} {th : TypedHeapA}
    (hO : OSOK T Ω Sg OS) (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {Fn : FinFnA} {W Wx Wp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (H : DelHypsA st ar T th OS Fn W Wx Wp Rd Rz) (sl : CslotPtr) (hA : AbsSlotA th sl)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) (D : DStateA st th OS s σ G) (hW : W s a σ G) :
    cdt.delete st ar s a (cslotAddrA sl) true ⦃ res => ∃ σ' G', DStateA st th OS res.2.1 σ' G' ∧
      ((res.1 = .Ok () ∧ (.ok (), σ') ∈ ((capDeleteGA Fn sl).run σ).1) ∨
        (res.1 = .Err .Preempted ∧ (.error (), σ') ∈ ((capDeleteGA Fn sl).run σ).1)) ∧
      WPostA W Wp res.1 res.2.1 res.2.2 σ' G' ⦄ := by
  refine WP.spec_mono (delete_exposedGA hO hCan H sl hA s a σ G D hW) ?_
  rintro r ⟨σ', G', D', -, -, hres, hW'⟩
  rcases hres with ⟨h1, ⟨v, hv⟩, -⟩ | ⟨h1, hv⟩
  · exact ⟨σ', G', D', Or.inl ⟨h1, capDeleteGA_ok hv⟩, hW'⟩
  · exact ⟨σ', G', D', Or.inr ⟨h1, capDeleteGA_err hv⟩, hW'⟩

end

end

end Fl4ProofsA64.P3
