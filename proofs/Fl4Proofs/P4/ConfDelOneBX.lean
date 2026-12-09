/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, `capDeleteOne`** (l4v `cap_delete_one_reads_respects`; port of the A64 `ConfInvDelOne`).

`capDeleteOne slot` reads the cap, decides finality, runs `fastFinalise cap final` (nothing for a non-final cap) and `emptySlot`.
Premises: `[S] FinalAgree` (finality of a readable slot's cap agrees in the two runs, `ConfHoareX`); `hF`, the outcome of the final-cap
`fastFinalise` arm in these two runs (reply, endpoint, notification), to be discharged by `ConfFinCapX1`/`X2`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfDelOneX
import Fl4Proofs.P4.ConfHoareX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- A non-final cap is not finalised. -/
theorem fastFinalise_false {cap : Cap} {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((fastFinalise cap false : SMonad DetExt Unit) σ).1) : x = ((), σ) := by
  cases cap with
  | nullCap => exact pure_mem h
  | endpointCap p b r => exact h
  | notificationCap p b r => exact h
  | replyCap r rr => exact h
  | _ => exact absurd h (Set.notMem_empty x)

/-- **One run of `capDeleteOne`**: nothing for a null cap, else `fastFinalise` with the finality flag and `emptySlot`. -/
theorem capDeleteOne_decomp {σ : State DetExt} {slot : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((capDeleteOne slot : SMonad DetExt Unit) σ).1) :
    ∃ cap, capsOfState σ slot = some cap ∧
      ((cap = .nullCap ∧ x = ((), σ)) ∨ (cap ≠ .nullCap ∧
        ∃ s4, ((), s4) ∈ ((fastFinalise cap (decide (isFinalCap' cap σ)) : SMonad DetExt Unit) σ).1 ∧
          x ∈ ((emptySlot slot .nullCap : SMonad DetExt Unit) s4).1)) := by
  unfold capDeleteOne at h
  obtain ⟨⟨cap, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hsc, e1⟩ := getCap_memC hy1
  simp only at hsc e1
  have e1' := e1.symm
  subst e1'
  refine ⟨cap, hsc, ?_⟩
  unfold NonDet.unless at h1
  split at h1
  · rename_i hn
    exact Or.inl ⟨by simpa using hn, pure_mem h1⟩
  · rename_i hn
    refine Or.inr ⟨by simpa using hn, ?_⟩
    obtain ⟨⟨f, s2⟩, h2, h3⟩ := bind_mem h1
    have e2 : (f, s2) = (decide (isFinalCap' cap σ), σ) := h2
    obtain ⟨ef, es⟩ := Prod.mk.inj e2
    subst ef es
    obtain ⟨⟨u4, s4⟩, h4, h5⟩ := bind_mem h3
    exact ⟨s4, h4, h5⟩

/-- **`capDeleteOne` at an observed slot** (module docstring). -/
theorem capDeleteOne_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {slot : CslotPtr} (hsl : aag.canRead slot.1) (hs : CdtLab aag s) (ht : CdtLab aag t) (hfin : FinalAgree aag s t)
    (hF : ∀ cap, capsOfState s slot = some cap → isFinalCap' cap s →
      ∀ x ∈ ((fastFinalise cap true : SMonad DetExt Unit) s).1, ∀ y ∈ ((fastFinalise cap true : SMonad DetExt Unit) t).1,
        ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ CdtLab aag x.2 ∧ CdtLab aag y.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((capDeleteOne slot : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((capDeleteOne slot : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨cap, hc, hx'⟩ := capDeleteOne_decomp hx
  obtain ⟨cap', hc', hy'⟩ := capDeleteOne_decomp hy
  have hkh : s.kheap slot.1 = t.kheap slot.1 := xcl_kheap hI hA (Or.inl hsl)
  have hcaps : capsOfState s slot = capsOfState t slot := by unfold capsOfState; rw [hkh]
  have ecap : cap = cap' := by
    rw [hcaps] at hc
    exact Option.some.inj (hc.symm.trans hc')
  subst ecap
  rcases hx' with ⟨hn, ex⟩ | ⟨hn, s4, h4, hx4⟩ <;> rcases hy' with ⟨hn', ey⟩ | ⟨hn', t4, h4', hy4⟩
  · rw [ex, ey]; exact ⟨hI, hA⟩
  · exact absurd hn hn'
  · exact absurd hn' hn
  · have hag := hfin slot cap hsl hc
    by_cases hf : isFinalCap' cap s
    · rw [decide_eq_true hf] at h4
      rw [decide_eq_true (hag.mp hf)] at h4'
      obtain ⟨hI4, hA4, hs4, ht4⟩ := hF cap hc hf _ h4 _ h4'
      exact emptySlot_rr hI4 hA4 hsl hs4 ht4 hx4 hy4
    · rw [decide_eq_false hf] at h4
      rw [decide_eq_false (fun h => hf (hag.mpr h))] at h4'
      have e1 : s4 = s := (Prod.mk.inj (fastFinalise_false h4)).2
      have e2 : t4 = t := (Prod.mk.inj (fastFinalise_false h4')).2
      rw [e1] at hx4
      rw [e2] at hy4
      exact emptySlot_rr hI hA hsl hs ht hx4 hy4

end

end Fl4Proofs.P4
