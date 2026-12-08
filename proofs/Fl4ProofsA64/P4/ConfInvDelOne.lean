/-
P4 (DESIGN.md §9), confidentiality **C4, `capDeleteOne`** (l4v `cap_delete_one_reads_respects`).

`capDeleteOne slot` reads the cap, decides finality (`isFinalCap_agree`, under `[P] FinalObs`), runs `fastFinalise cap final` (a no-op for a non-final cap; for a final cap
the reply / endpoint / notification arm, supplied by the premise `hF`, discharged arm by arm in the following modules) and `emptySlot`. Between the two the CDT and every cap
are kept (`fastFinalise_false`; the final arms by `hC`), so `emptySlot_rr` applies to the intermediate states.

Named premises: `[P] FinalObs` (see `ConfInvFinal1`); `hF`, the final-cap `fastFinalise` outcome; `hC` [W], `fastFinalise` keeps the CDT (its P3 `SPresA` proof is `State Unit` only). No `sorry`.
-/
import Fl4ProofsA64.P4.ConfInvFinal2
import Fl4ProofsA64.P4.ConfInvCdtList
import Fl4ProofsA64.P4.AcFinCaps
import Fl4ProofsA64.P4.AcIpcPush
import Fl4ProofsA64.P3.DelEpRecA
import Fl4ProofsA64.P3.DelNtfnUnlinkA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- A non-final cap is not finalised: `fastFinalise cap false` leaves the state alone (or has no outcome). -/
theorem fastFinalise_false {cap : Cap} {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((fastFinalise cap false : SMonad DetExt Unit) σ).1) : x = ((), σ) := by
  cases cap with
  | nullCap => unfold fastFinalise at h; exact pure_mem h
  | endpointCap p b r =>
    unfold fastFinalise at h
    rcases when_memS h with ⟨hc, -⟩ | ⟨-, e⟩
    · exact absurd hc (by decide)
    · exact e
  | notificationCap p b r =>
    unfold fastFinalise at h
    rcases when_memS h with ⟨hc, -⟩ | ⟨-, e⟩
    · exact absurd hc (by decide)
    · exact e
  | replyCap r rr =>
    unfold fastFinalise at h
    rcases when_memS h with ⟨hc, -⟩ | ⟨-, e⟩
    · exact absurd hc (by decide)
    · exact e
  | _ => unfold fastFinalise at h; simp [NonDet.fail] at h

/-- **One run of `capDeleteOne`**: it reads the cap, and either does nothing (null cap) or finalises (`fastFinalise` with the finality flag) and empties the slot. -/
theorem capDeleteOne_decomp {σ : State DetExt} {slot : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((capDeleteOne slot : SMonad DetExt Unit) σ).1) :
    ∃ cap, capsOfState σ slot = some cap ∧
      ((cap = .nullCap ∧ x = ((), σ)) ∨ (cap ≠ .nullCap ∧ ∃ s4, ((), s4) ∈ ((fastFinalise cap (decide (isFinalCap' cap σ)) : SMonad DetExt Unit) σ).1 ∧
        x ∈ ((emptySlot slot .nullCap : SMonad DetExt Unit) s4).1)) := by
  unfold capDeleteOne at h
  obtain ⟨⟨cap, s1⟩, w2, v2⟩ := bind_mem h
  obtain ⟨hsc, es⟩ := getCap_memC w2
  have es' : s1 = σ := es
  rw [es'] at v2
  refine ⟨cap, hsc, ?_⟩
  unfold NonDet.unless at v2
  split at v2
  · rename_i hn
    left
    exact ⟨by simpa using hn, pure_mem v2⟩
  · rename_i hn
    right
    refine ⟨by simpa using hn, ?_⟩
    obtain ⟨⟨f, s2⟩, w3, v3⟩ := bind_mem v2
    have e3 : (f, s2) = (decide (isFinalCap' cap σ), σ) := w3
    obtain ⟨hf1, hf2⟩ := Prod.mk.inj e3
    subst hf1 hf2
    obtain ⟨⟨u4, s4⟩, w4, v4⟩ := bind_mem v3
    exact ⟨s4, w4, v4⟩

/-- `emptySlot` with a non-IRQ cleanup cap keeps the CDT labelled. -/
theorem emptySlot_cdtLab {aag : PASA L} {σ : State DetExt} {slot : CslotPtr} {cl : Cap} (hcl : ∀ irq, cl ≠ .irqHandlerCap irq) (h : CdtLab aag σ)
    {x : Unit × State DetExt} (hx : x ∈ ((emptySlot slot cl : SMonad DetExt Unit) σ).1) : CdtLab aag x.2 := by
  obtain ⟨cap, -, hx'⟩ := emptySlot_decomp hx
  rcases hx' with ⟨-, rfl⟩ | ⟨-, s2, h2, hz⟩
  · exact h
  · have hpc := postCapDeletion_none hcl s2
    rw [hpc] at hz
    have e : x = ((), s2) := Set.mem_singleton_iff.mp hz
    rw [e]
    obtain ⟨c2, -⟩ := setCap_cdt h2
    intro a b hab
    have hab' : s2.cdt a = some b := hab
    rw [c2] at hab'
    exact (h.emS slot) a b hab'

/-- `capDeleteOne` keeps the CDT labelled (given that `fastFinalise` keeps the CDT). -/
theorem capDeleteOne_cdtLab {aag : PASA L} {σ : State DetExt} {slot : CslotPtr}
    (hC : ∀ (σ : State DetExt) (cap : Cap) (z : Unit × State DetExt), z ∈ ((fastFinalise cap true : SMonad DetExt Unit) σ).1 → z.2.cdt = σ.cdt)
    (h : CdtLab aag σ) {x : Unit × State DetExt} (hx : x ∈ ((capDeleteOne slot : SMonad DetExt Unit) σ).1) : CdtLab aag x.2 := by
  obtain ⟨cap, -, hx'⟩ := capDeleteOne_decomp hx
  rcases hx' with ⟨-, rfl⟩ | ⟨-, s4, h4, hx4⟩
  · exact h
  · have hnl : ∀ irq, Cap.nullCap ≠ .irqHandlerCap irq := fun _ h => by cases h
    have h4' : CdtLab aag s4 := by
      by_cases hf : isFinalCap' cap σ
      · rw [decide_eq_true hf] at h4
        intro a b hab
        have hab' : s4.cdt a = some b := hab
        rw [hC σ cap ((), s4) h4] at hab'
        exact h a b hab'
      · rw [decide_eq_false hf] at h4
        have e1 := fastFinalise_false h4
        have : s4 = σ := (Prod.mk.inj e1).2
        rw [this]; exact h
    exact emptySlot_cdtLab hnl h4' hx4


/-- **`capDeleteOne` at an observed slot** (l4v `cap_delete_one_reads_respects`). `hF`: the final-cap `fastFinalise` arms respect the equivalence (the reply / endpoint /
notification arms, proved separately); a non-final cap changes nothing. -/
theorem capDeleteOne_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {slot : CslotPtr}
    (hsl : aag.canRead slot.1) (hcs : CdtSame aag s slot) (hct : CdtSame aag t slot)
    (hps : CdtParentSame aag s slot) (hpt : CdtParentSame aag t slot)
    (hfs : ∀ cap, capsOfState s slot = some cap → FinalObs aag s cap) (hft : ∀ cap, capsOfState t slot = some cap → FinalObs aag t cap)
    (hC : ∀ (σ : State DetExt) (cap : Cap) (z : Unit × State DetExt), z ∈ ((fastFinalise cap true : SMonad DetExt Unit) σ).1 → z.2.cdt = σ.cdt)
    (hF : ∀ cap, capsOfState s slot = some cap → isFinalCap' cap s → ∀ x ∈ ((fastFinalise cap true : SMonad DetExt Unit) s).1,
      ∀ y ∈ ((fastFinalise cap true : SMonad DetExt Unit) t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((capDeleteOne slot : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((capDeleteOne slot : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨cap, hc, hx'⟩ := capDeleteOne_decomp hx
  obtain ⟨cap', hc', hy'⟩ := capDeleteOne_decomp hy
  have hkh : s.kheap slot.1 = t.kheap slot.1 := kheap_eq_of_obs hI hA (Or.inl hsl)
  have hcaps : capsOfState s slot = capsOfState t slot := by unfold capsOfState; rw [hkh]
  obtain rfl : cap = cap' := by
    rw [hcaps] at hc
    exact Option.some.inj (hc.symm.trans hc')
  rcases hx' with ⟨hn, rfl⟩ | ⟨hn, s4, h4, hx4⟩ <;> rcases hy' with ⟨hn', rfl⟩ | ⟨hn', t4, h4', hy4⟩
  · exact ⟨hI, hA⟩
  · exact absurd hn hn'
  · exact absurd hn' hn
  · have hag := isFinalCap_agree hI hA cap (hfs cap hc) (hft cap hc')
    have hnl : ∀ irq, Cap.nullCap ≠ .irqHandlerCap irq := fun _ h => by cases h
    by_cases hfin : isFinalCap' cap s
    · have hfin' : isFinalCap' cap t := hag.mp hfin
      rw [decide_eq_true hfin] at h4
      rw [decide_eq_true hfin'] at h4'
      obtain ⟨hI4, hA4⟩ := hF cap hc hfin _ h4 _ h4'
      have hcd1 : s4.cdt = s.cdt := hC s cap ((), s4) h4
      have hcd2 : t4.cdt = t.cdt := hC t cap ((), t4) h4'
      exact emptySlot_rr aag l hI4 hA4 hsl hnl (fun z hz => hcs z (by rw [← hcd1]; exact hz)) (fun z hz => hct z (by rw [← hcd2]; exact hz))
        (fun z hz => hps z (by rw [← hcd1]; exact hz)) (fun z hz => hpt z (by rw [← hcd2]; exact hz)) hx4 hy4
    · have hfin' : ¬ isFinalCap' cap t := fun h => hfin (hag.mpr h)
      rw [decide_eq_false hfin] at h4
      rw [decide_eq_false hfin'] at h4'
      have e1 := fastFinalise_false h4
      have e2 := fastFinalise_false h4'
      have e1' : s4 = s := (Prod.mk.inj e1).2
      have e2' : t4 = t := (Prod.mk.inj e2).2
      subst e1' e2'
      exact emptySlot_rr aag l hI hA hsl hnl hcs hct hps hpt hx4 hy4

end

end Fl4ProofsA64.P4
