/-
P3 (AArch64, delete hooks E4, Architect ruling E2′ / Option P, condition 2): **`empty_slot` restores R2 over every
slot** from the slot-pinned `Rd`: once the pending slot holds a capability R2 does not read, the VSpace words are kept
and the other slots keep their capabilities (or hold ones R2 does not read), `J7R2A` holds again (A64 P1's
`S1aDelPn.restore`). `J7LA.restoreA` is the same on the whole J7 slot, given how its other fields move.
Named premises: none. New module.
-/
import Fl4ProofsA64.P3.DelRdXA
import Fl4ProofsA64.P1.S1aR2Loop
import Fl4ProofsA64.P1.S1aKtUtArms
import Fl4ProofsA64.P1.S1aKtLvCol
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **R2 over every slot, from R2 over the other slots** (module docstring). -/
theorem J7R2xA.restoreA {Z Z' : XSetsA} {H : Heap} {OS Pt : Set U64} {ipa x : U64} {s r : S} {σ σ' : State Unit}
    {m m' : McState} (h : J7R2xA st ar ipa x Pt Z H OS s σ m) (base : L.ksb r = L.ksb s)
    (mem : VsKeep st (L.ksb s) Pt s r) (other : ∀ y ∈ OS, y ≠ x → S1aCapSame st s r y)
    (unread : ¬ S1aR2Reads (capA st r x))
    (ut : ∀ y ∈ OS, capA st r y = capA st s y ∨ ∀ p b i d, capA st r y ≠ .Untyped p b i d)
    (roots : ∀ y ∈ OS, ∀ R m a, capA st r y = .HighVSpace R m a → R ∈ HvRt st (OS \ {x}) s) :
    J7R2A st ar ipa Pt Z' H OS r σ' m' := by
  obtain ⟨Pp, Tb, Te, Kt, Lv, Re, bits, pending, sep, kt, KLv, ktK, hik⟩ := h
  have hik' : S1aHiK st OS Kt KLv r := S1aHiK.keep hik ⟨EdgeKeepOn.ofVsKeep pending mem, roots⟩
  exact ⟨Pp, Tb, _, Te, Kt, Lv, Re, bits, S1aDelPn.restore pending base mem other unread, sep.slots ut, kt,
    KLv, ktK, hik'⟩

/-- **J7 restored** (module docstring): `keep` moves the fields other than the R2 slot to the new state. -/
theorem J7LA.restoreA {Z Z' : XSetsA} {H : Heap} {OS : Set U64} {ipa x : U64} {s r : S} {σ σ' : State Unit}
    {m m' : McState} (J : J7LA st (J7R2xA st ar ipa x) Z H OS s σ m)
    (keep : ∀ R' : Set U64 → JSlotA S, (∀ Pt, J7R2xA st ar ipa x Pt Z H OS s σ m →
      (∀ Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt → R' Pt Z' H OS r σ' m')) →
      J7LA st R' Z' H OS r σ' m')
    (base : L.ksb r = L.ksb s)
    (mem : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      VsKeep st (L.ksb s) Pt s r)
    (other : ∀ y ∈ OS, y ≠ x → S1aCapSame st s r y) (unread : ¬ S1aR2Reads (capA st r x))
    (ut : ∀ y ∈ OS, capA st r y = capA st s y ∨ ∀ p b i d, capA st r y ≠ .Untyped p b i d)
    (roots : ∀ y ∈ OS, ∀ R m a, capA st r y = .HighVSpace R m a → R ∈ HvRt st (OS \ {x}) s) :
    J7LA st (J7R2A st ar ipa) Z' H OS r σ' m' :=
  keep _ fun Pt h Ub vr => h.restoreA base (mem Pt Ub vr) other unread ut roots

end

end

end Fl4ProofsA64.P3
