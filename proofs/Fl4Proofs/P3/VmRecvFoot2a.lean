/-
P3 (line mmuAD, Stage 3 step 3, `RecvSenderPrefixes` leaves): **`RecvFootPost`**, the post of a receive from a waiting sender with its
footprint: `SendFootPost` (P3/P3JSendFootBase) with the base state's `Ac`, `Lst`, `D` existential (a receive that pushes a reply first
removes the reply from the dead set, `JAtZB.undeadC`, so its base `JAtZB` is at `D \ {rv}`). Native-only imports (the footprint twins
`P3/VmRecvFootB/C/D` import this file; the VM cone shadows native names). No named premise. New file.
-/
import Fl4Proofs.P3.P3JSendFootBase
import Fl4Proofs.P3.NatFoot
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

noncomputable section

section
open fl4_core Classical
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D : Set U64} {Lst : U64 → List U64}

/-- **The post of a receive from a waiting sender with its footprint** (module docstring). -/
def RecvFootPost (arI : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64)
    (Lst : U64 → List U64) (D : Set U64) (s : S) (a : A) (σ : Fl4Spec.State Unit) (r : S × A)
    (σ' : Fl4Spec.State Unit) : Prop :=
  ∃ (y : S) (σy : Fl4Spec.State Unit) (G' : MdbGhost) (Ac0 : Set U64) (Lst0 : U64 → List U64) (D0 : Set U64),
    XferBase (L := L) Z s y σ σy G' ∧ Ipc.CnK σ σy ∧
    JAtZB (L := L) arI AR (Z.mv G' Z.vs) H Cs Ac0 Lst0 D0 y a σy ∧
    ∃ (V2 : XVs) (Ac2 : Set U64) (Lst2 : U64 → List U64) (D2 : Set U64),
      JAtZB (L := L) arI AR (Z.mv G' V2) H Cs Ac2 Lst2 D2 r.1 r.2 σ' ∧
      NatFoot (L := L) (Z.mv G' Z.vs) y σy r.1 σ'

end

end

end Fl4Proofs.P3
