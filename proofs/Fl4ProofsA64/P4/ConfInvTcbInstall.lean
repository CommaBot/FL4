/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `checkCapAt`** (the cap-slot test inside `installTcbCap`; first piece of `threadControlCaps` / `threadControlSched`).

`checkCapAt cap slot m` reads the cap at `slot` and runs `m` when `sameObjectAs cap cap'`. At a readable slot both runs read the same cap and keep their states, so the same branch is taken
(`checkCapAt_rr`): the equivalences of `m` are those of the whole. The `installTcbCap` composition (`capDelete_rr`, `checkCapAt_rr`, `capInsert_rrD`) is next. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvCdtList
import Fl4ProofsA64.P4.ConfInvCapInsert

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-- **`checkCapAt` at a readable slot.** -/
theorem checkCapAt_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {cap : Cap}
    {slot : CslotPtr} (hsl : aag.canRead slot.1) {m : SMonad DetExt Unit}
    (hm : ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((checkCapAt cap slot m : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((checkCapAt cap slot m : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold checkCapAt at hx hy
  obtain ⟨⟨c1, s1⟩, h1, hx1⟩ := bind_mem hx
  obtain ⟨⟨c2, t1⟩, g1, hy1⟩ := bind_mem hy
  obtain ⟨hc, hs1, ht1⟩ := getCap_pair hI hA hsl h1 g1
  simp only at hc hs1 ht1
  subst hc hs1 ht1
  unfold NonDet.when at hx1 hy1
  by_cases hsame : sameObjectAs cap c1
  · rw [if_pos hsame] at hx1 hy1
    exact hm x hx1 y hy1
  · rw [if_neg hsame] at hx1 hy1
    obtain rfl := pure_mem hx1
    obtain rfl := pure_mem hy1
    exact ⟨hI, hA⟩

end

end Fl4ProofsA64.P4
