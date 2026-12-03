/-
P3 (line mmuAD, Stage 3 Wave 2, IPC-transfer bridge): **the native pieces the footprint twins of the waiting-send tops share**
(a file of its own, importing nothing VM-side, so the twins' names resolve as in the originals): `natK_dnSt` (the
donation's spec step is a native step), `SendFootPost` (the post of a send to a waiting receiver with its footprint),
`JAtZB.natFoot_post` (the footprint of the post-base phases). No named premise. New file.
-/
import Fl4Proofs.P3.XTopJointXferGB
import Fl4Proofs.P3.NatFoot
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical

noncomputable section

/-- **The donation's spec step (`dnSt`) is a native step** (the caller's TCB, the SC, the receiver's TCB, in place). -/
theorem natK_dnSt {σ : Fl4Spec.State Unit} {t d p : Fl4Spec.ObjRef} {xt xd : Fl4Spec.Tcb} {y : Fl4Spec.SchedContext}
    {n : Nat} (hkt : σ.kheap t = some (.tcb xt)) (hkd : σ.kheap d = some (.tcb xd))
    (hkp : σ.kheap p = some (.schedContext y n)) (htd : t ≠ d) (hpt : p ≠ t) (hpd : p ≠ d) :
    NatK σ (dnSt σ t d p xt xd y n) := by
  refine natK_kh (R := fun _ o o' => ZvChg o o') (fun _ _ _ h => h) fun q => ?_
  by_cases e1 : q = t
  · subst e1; exact Or.inr ⟨_, _, hkt, dn_kt htd hpt, zvChg_tcb (fun h => h)⟩
  · by_cases e2 : q = d
    · subst e2; exact Or.inr ⟨_, _, hkd, dn_kd, zvChg_tcb (fun h => h)⟩
    · by_cases e3 : q = p
      · subst e3; exact Or.inr ⟨_, _, hkp, dn_kp hpd, zvChg_sc⟩
      · exact Or.inl (dn_ko e1 e2 e3)


section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D : Set U64} {Lst : U64 → List U64}

/-- **The post of a send to a waiting receiver with its footprint** (Stage 3, the IPC-transfer bridge): the
transfer's base step `(y, σy)` (`XferBase`), the joint relation there, and at the end the joint relation with the
native footprint `NatFoot` from the base. -/
def SendFootPost (arI : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64)
    (Lst : U64 → List U64) (D : Set U64) (s : S) (a : A) (σ : Fl4Spec.State Unit) (r : S × A)
    (σ' : Fl4Spec.State Unit) : Prop :=
  ∃ (y : S) (σy : Fl4Spec.State Unit) (G' : MdbGhost), XferBase (L := L) Z s y σ σy G' ∧ Ipc.CnK σ σy ∧
    JAtZB (L := L) arI AR (Z.mv G' Z.vs) H Cs Ac Lst D y a σy ∧
    ∃ (V2 : XVs) (Ac2 : Set U64) (Lst2 : U64 → List U64) (D2 : Set U64),
      JAtZB (L := L) arI AR (Z.mv G' V2) H Cs Ac2 Lst2 D2 r.1 r.2 σ' ∧
      NatFoot (L := L) (Z.mv G' Z.vs) y σy r.1 σ'

open Fl4Proofs.P3.Ipc in
/-- **The footprint of the post-base phases of a send** from the base state `(y, σy)`: the buffer rebase's
footprint, then the `CnW` writes `su → s5` (and the spec's `NatK`). -/
theorem JAtZB.natFoot_post {y su s5 : S} {a : A} {σy σu σ5 : Fl4Spec.State Unit}
    (Jy : JAtZB (L := L) arI AR Z H Cs Ac Lst D y a σy)
    (Fsu : NatFoot (L := L) Z y σy su σu)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64}
    (Ju : JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' su a σu)
    (hWu : P1.WritesIn st su s5 (CnW (st := st) Z.T Z.N Z.C Z.E Z.R Z.c su σu)) (hK : NatK σu σ5) :
    NatFoot (L := L) Z y σy s5 σ5 := by
  have hIu := Ju.xtop.irelK Ju.ks Ju.buf
  exact Jy.natTrans Fsu (NatFoot.ofW Ju.xtop hWu (fun b hb => CnW.oobj hIu.2.2.1 hb) (fun b hb => Ju.cnW_nv hb)
    (fun b hb => Ju.cnW_nh hb) hK)

end

end

end Fl4Proofs.P3
