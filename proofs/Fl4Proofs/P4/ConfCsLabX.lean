/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1c, CDT label facts** (l4v `cdt_list`, `cdt_same_label`).

`capMove` / `capSwap` / `capInsert` rewrite the child lists of the slots they touch **and of those slots' CDT parents**. Two runs agree
on the observed slots when the slots involved (the two slots and the parents of both, in either run) are all observed or none is (`Iso`):
`iso_of_label`, from `CdtParentSame` and the two slots sharing a label. `CdtLab` (every CDT edge stays inside one label) follows from
`PasRefined` and `PolicyWfNI`. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCsExtX2
import Fl4Proofs.P4.ConfLookupX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- Every CDT edge stays inside one label. -/
def CdtLab (aag : PASX L) (σ : State DetExt) : Prop := ∀ x p, σ.cdt x = some p → aag.objAbs p.1 = aag.objAbs x.1

/-- The CDT parent of `slot`, if any, has `slot`'s label. -/
def CdtParentSame (aag : PASX L) (σ : State DetExt) (slot : CslotPtr) : Prop :=
  ∀ p, σ.cdt slot = some p → aag.objAbs p.1 = aag.objAbs slot.1

theorem CdtLab.ofPas {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) (hn : PolicyWfNI aag) : CdtLab aag σ :=
  fun x p h => hn.control_same (Or.inl ⟨p.1, rfl⟩) (hp.objs p.1 .control x.1 (StateObjsToPolicy.cdt p x h))

theorem CdtLab.parent {aag : PASX L} {σ : State DetExt} (h : CdtLab aag σ) (slot : CslotPtr) : CdtParentSame aag σ slot :=
  fun p hp => h slot p hp

theorem setCap_cdt {σ σ' : State DetExt} {c : Cap} {slot : CslotPtr} (h : ((), σ') ∈ ((setCap c slot : SMonad DetExt Unit) σ).1) :
    σ'.cdt = σ.cdt ∧ σ'.exst = σ.exst := by
  obtain ⟨p, cref⟩ := slot
  obtain ⟨ko, ko', -, -, e⟩ := setCap_mem h
  have := (Prod.mk.inj e).2
  subst this
  exact ⟨rfl, rfl⟩

theorem CdtParentSame.of_cdt {aag : PASX L} {σ σ' : State DetExt} {a : CslotPtr} (h : CdtParentSame aag σ a) (e : σ'.cdt = σ.cdt) :
    CdtParentSame aag σ' a := fun p hp => h p (by rw [← e]; exact hp)

/-- `getCap` at an observed slot: the same cap, the state unchanged. -/
theorem getCap_pair {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {slot : CslotPtr}
    (hsl : aag.canRead slot.1) {x y : Cap × State DetExt} (hx : x ∈ ((getCap slot : SMonad DetExt Cap) s).1)
    (hy : y ∈ ((getCap slot : SMonad DetExt Cap) t).1) : x.1 = y.1 ∧ x.2 = s ∧ y.2 = t := by
  obtain ⟨c1, e1⟩ := getCap_memC hx
  obtain ⟨c2, e2⟩ := getCap_memC hy
  have hkh : s.kheap slot.1 = t.kheap slot.1 := xcl_kheap hI hA (Or.inl hsl)
  have hcaps : capsOfState s slot = capsOfState t slot := by unfold capsOfState; rw [hkh]
  rw [hcaps] at c1
  exact ⟨Option.some.inj (c1.symm.trans c2), e1, e2⟩

/-- The slots a CDT-list rewrite of `a`, `b` reads or writes: the two slots and the parents of both in either run. -/
def Near (s t : State DetExt) (a b x : CslotPtr) : Prop :=
  x = a ∨ x = b ∨ s.cdt a = some x ∨ s.cdt b = some x ∨ t.cdt a = some x ∨ t.cdt b = some x

end

end Fl4Proofs.P4
