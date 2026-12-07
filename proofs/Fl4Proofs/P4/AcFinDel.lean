/-
P4 (DESIGN.md §9), S2f, AArch64: **`capDeleteOne` of a slot of the subject, under the loop invariant** (the restated `del`
hook of `ArmEnv`): `fastFinalise` of the slot's cap (the reply, endpoint and notification arms, `fastFinalise_fin`), then
`emptySlot`. Unguarded the hook is false: an endpoint queue may hold a thread that is not blocked on it (L2's
non-vacuity gate). `FinK''` is the guard; it holds at every kernel entry (`FinK''.ofEntry`) and is kept. No premise beyond
`aag.mayEditReadyQueues`.
-/
import Fl4Proofs.P4.AcFinThread

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] [FpuBankP] {aag : PASX L}

/-- **`del`**: `capDeleteOne sl` for a slot of the subject keeps `Integrity`, `PasRefined` and the loop invariant. -/
theorem capDeleteOne_guarded (hm : aag.mayEditReadyQueues) {σ : State Unit} {sl : CslotPtr} {x : Unit × State Unit}
    (hp : PasRefined aag σ) (hk : FinK'' σ) (ho : aag.objAbs sl.1 = aag.subject)
    (h : x ∈ ((capDeleteOne sl : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ FinK'' x.2 := by
  unfold capDeleteOne at h
  obtain ⟨⟨cap, s1⟩, w2, v2⟩ := bind_mem h
  have a := getCap_avail w2
  have hh := getCap_holder w2
  obtain ⟨hcs, es⟩ := getCap_memC w2
  dsimp only at es v2 a hh hcs
  have es' : s1 = σ := es
  rw [es'] at v2
  unfold NonDet.unless at v2
  split at v2
  · have e := pure_mem v2
    rw [e]; exact ⟨Integrity.refl _ _, hp, hk⟩
  · obtain ⟨⟨f, s2⟩, w3, v3⟩ := bind_mem v2
    have e3 : (f, s2) = (decide (isFinalCap' cap σ), σ) := w3
    obtain ⟨hf1, hf2⟩ := Prod.mk.inj e3
    obtain ⟨⟨u4, s4⟩, w4, v4⟩ := bind_mem v3
    rw [hf2] at w4
    obtain ⟨I1, P1⟩ := fastFinalise_fin hm hp hk hh hcs ho (hf := fun hfin => by
      rw [hf1] at hfin; exact of_decide_eq_true hfin) w4
    obtain ⟨I2, P2⟩ := emptySlot_fin P1 ho CleanupOk.null v4
    exact ⟨Integrity.trans I1 I2, P2,
      ⟨⟨(fastFinalise_K schedKeepK hk.k a w4).emptySlot v4,
        (KB.kq (KB.emptySlot _ _)) _ (KQ.fastFinalise schedKeepB cap f σ hk.blk _ w4) _ v4⟩,
        (Links.fastFinalise schedKeepB hk.links a w4).of_BRL (KB.emptySlot _ _ _ x v4)⟩⟩

end

end Fl4Proofs.P4
