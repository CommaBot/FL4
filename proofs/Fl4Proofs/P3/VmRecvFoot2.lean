/-
P3 (line mmuAD, Stage 3 step 3, `RecvSenderPrefixes` leaves): **the post of a receive from a waiting sender with its footprint**.

`RecvFootPost` is `SendFootPost` (P3/P3JSendFootBase) with the base state's `Ac`, `Lst`, `D` existential (a receive that pushes a
reply first removes the reply from the dead set, `JAtZB.undeadC`, so its base `JAtZB` is at `D \ {rv}`). `VmEptState.xferBaseV'`
is `VmEptState.xferBaseV` for a base `JAtZB` at any `Ac' Lst' D'` (the no-insert case by `VmEptState.ofNat` across `NatFoot.refl`),
`VmEptState.recvFootV` is `VmEptState.sendFootV` for it. No named premise. New file; no existing statement changed.
-/
import Fl4Proofs.P3.VmEntryS3Xfer
import Fl4Proofs.P3.VmEntryS3SendF
import Fl4Proofs.P3.VmRecvFoot2a
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P1 Vs Notif Endp Ipc Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- **`VmEptState.xferBaseV` for a base `JAtZB` at any `Ac' Lst' D'`** (module docstring). -/
theorem VmEptState.xferBaseV' (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {y : S} {σy : Fl4Spec.State Unit} {G' : MdbGhost} {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64}
    (Jy : JAtZB (L := L) arI AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' y a σy)
    (hB : XferBase (L := L) Z s y σ σy G') (hcn : Ipc.CnK σ σy) :
    VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' y a σy := by
  rcases hB with ⟨rfl, rfl, rfl⟩ | ⟨hmS, hw, hT, cv, c', x, d, hx, hd, hxd, hxv, hdv, hdc, hxc, hoth, hvt⟩
  · exact J.ofNat (V' := Z.vs) Jy (NatFoot.refl _ _ _)
  · exact J.ofCn Jy hw (cnVtx_ins hx hd hxd hxv hdv hdc hxc hoth hvt) hmS
      (eptSlotStep_of_tcb fun t ht => hT 5 (by decide) t ht) hcn

/-- **`RecvFootPost` gives the record** (module docstring). -/
theorem VmEptState.recvFootV [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {r : S × A}
    {σ' : Fl4Spec.State Unit} (h : RecvFootPost (L := L) arI AR Z H Cs Ac Lst D s a σ r σ') :
    VEAnyX (L := L) arI AR r.1 r.2 σ' := by
  obtain ⟨y, σy, G', Ac0, Lst0, D0, hB, hcn, Jy, V2, Ac2, Lst2, D2, J', F⟩ := h
  exact ((J.xferBaseV' Jy hB hcn).ofNat (V' := V2) J' F).anyX arI

end

end

end Fl4Proofs.P3
