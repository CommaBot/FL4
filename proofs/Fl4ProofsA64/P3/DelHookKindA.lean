/-
P3 (AArch64, delete hooks W0; Architect D10, 2026-12-03 04:41Z): **the object-finaliser hook split by cap kind**.

`FinHookKA k` is `P3/CnodeDelHookA`'s `FinHookA` restricted to the caps of kind `k` (**`finKindA`**), and
**`finHookA_of_kinds`** assembles `FinHookA` from the thirteen of them; `FinHookA` itself is unchanged.

No named premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.CnodeDelHookA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

/-- The thirteen kinds of `FinObjKindA`. -/
inductive FinKindA where
  | frame | pageTable | pml4 | highVSpace | ept | asidPool
  | endpoint | notification | reply | irqHandler
  | thread | schedContext | vcpu
  deriving DecidableEq

/-- The kind of an object cap; `none` for the caps the CSpace alone sees. -/
def finKindA : capability.Cap → Option FinKindA
  | .Frame .. => some .frame
  | .PageTable .. => some .pageTable
  | .Pml4 .. => some .pml4
  | .HighVSpace .. => some .highVSpace
  | .Ept .. => some .ept
  | .AsidPool .. => some .asidPool
  | .Endpoint .. => some .endpoint
  | .Notification .. => some .notification
  | .Reply .. => some .reply
  | .IrqHandler _ => some .irqHandler
  | .Thread _ => some .thread
  | .SchedContext .. => some .schedContext
  | .Vcpu .. => some .vcpu
  | _ => none

theorem finObjKindA_iff_kind (c : capability.Cap) : FinObjKindA c ↔ ∃ k, finKindA c = some k := by
  cases c <;> simp [FinObjKindA, finKindA]

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The finaliser hook of one kind**: `FinHookA` with `FinObjKindA c` replaced by `finKindA c = some k`. -/
def FinHookKA (k : FinKindA) (ar : machine.Arch A) (th : TypedHeapA) (OS : Set U64) (Fn : FinFnA) (W Wx : DelWA S A)
    (Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop) : Prop :=
  ∀ (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) (sl : CslotPtr) (c : capability.Cap)
    (ac : Fl4SpecA64.Cap) (f : Bool),
    DStateA st th OS s σ G → W s a σ G → AbsSlotA th sl → capA st s (cslotAddrA sl) = c → finKindA c = some k →
    getCap (Z := Unit) sl σ = ({(ac, σ)}, False) → CapEqA c ac →
    (NeedsFinCA c → (f = true ↔ isFinalCap' ac σ)) →
    objects.finalise_cap st ar s a c f false ⦃ r =>
      r.1.1 = finRemA c f ∧ CleanCapA r.1.2 ∧ CapWfA r.1.2 ∧
      ∃ σ' G', (∃ d : Bool, (d = true ↔ isFinalCap' ac σ) ∧
          ((absCapA r.1.1, absCapA r.1.2), σ') ∈ (Fn ac d σ).1) ∧
        DStateA st th OS r.2.1 σ' G' ∧ capA st r.2.1 (cslotAddrA sl) = c ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st r.2.1 y = capA st s y ∨
          (capA st r.2.1 y = .Null ∧ ¬ IsZombieA (capA st s y))) ∧
        WFA W Wx r.1.1 (cslotAddrA sl) r.2.1 r.2.2 σ' G' ∧
        (RmOKA r.1.1 (cslotAddrA sl) → Rd r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ∧
        (∀ p zt n, r.1.1 = .Zombie p zt n → Rz r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ⦄

variable {st}
variable {ar : machine.Arch A} {th : TypedHeapA} {OS : Set U64} {Fn : FinFnA} {W Wx : DelWA S A}
  {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}

/-- **`FinHookA` from its kinds.** -/
theorem finHookA_of_kinds (H : ∀ k, FinHookKA st k ar th OS Fn W Wx Rd Rz) : FinHookA st ar th OS Fn W Wx Rd Rz := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  obtain ⟨k, hk'⟩ := (finObjKindA_iff_kind c).1 hk
  exact H k s a σ G sl c ac f D hW hsl hc hk' hg hac hf

/-- Each kind's hook is part of `FinHookA`. -/
theorem FinHookA.kind (H : FinHookA st ar th OS Fn W Wx Rd Rz) (k : FinKindA) :
    FinHookKA st k ar th OS Fn W Wx Rd Rz := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  exact H s a σ G sl c ac f D hW hsl hc ((finObjKindA_iff_kind c).2 ⟨k, hk⟩) hg hac hf

end

end

end Fl4ProofsA64.P3
