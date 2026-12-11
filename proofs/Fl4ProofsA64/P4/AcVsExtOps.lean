/-
P4 (DESIGN.md §9), S4c, AArch64: **the cache and derive invocations of FL4's frames and roots**.

* `.flush i` (`performExtVSpace`): l4v's `perform_vspace_invocation` (`performFlush`: cache maintenance through
  `machineOpLift`, which keeps the integrity-visible machine state; no kernel object changes): `Integrity ∧ PasRefined`
  from `PIV`.
* `performDeriveSubframe` (l4h 0029): `capInsert` of the `i`-th 4 KiB frame cap of the source frame into the `i`-th
  destination slot. Each new cap is `AuthDerived` from the source cap in the source slot (decoder: the range and rights are
  the source's or less) and every destination is in a subject-owned object; the inserted cap's policy edges do not depend
  on the state (`CapPolicyOk.stateFree`), so `capInsert_step_pol` applies at every state of the loop.
No premises.
-/
import Fl4ProofsA64.P4.AcVsExtPerform
import Fl4ProofsA64.P4.AcTcbInst
import Fl4ProofsA64.P4.AcTcbFpu

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem doFlush_mkp (type : FlushType) (a b c : Word) : MKp (doFlush type a b c) := by
  cases type with
  | clean => exact MKp.machineOpLift _
  | invalidate => exact MKp.machineOpLift _
  | cleanInvalidate => exact MKp.machineOpLift _
  | unify =>
    exact MKp.bind (MKp.machineOpLift _) fun _ => MKp.bind (MKp.machineOpLift _) fun _ =>
      MKp.bind (MKp.machineOpLift _) fun _ => MKp.bind (MKp.machineOpLift _) fun _ => MKp.machineOpLift _

theorem performFlush_piv (type : FlushType) (vs ve : VSpaceRef) (ps : Paddr) (sp : ObjRef) (asid : Asid) :
    PIV aag (performFlush type vs ve ps sp asid : SMonad Z Unit) := by
  unfold performFlush
  exact PIV.bind (PIV.pure _) fun _ => PIV.bind (PIV.pure _) fun _ => PIV.when _ fun _ => PIV.doMachineOp (doFlush_mkp _ _ _ _)

theorem performVspaceInvocation_piv (iv : VSpaceInvocation) : PIV aag (performVspaceInvocation iv : SMonad Z Unit) := by
  cases iv with
  | vspaceNothing => exact PIV.pure _
  | vspaceFlush type s e ps sp asid => exact performFlush_piv type s e ps sp asid

/-- **`performExtVSpace .flush`**: cache maintenance only. -/
theorem performExtFlush_step {σ : State Z} (hp : PasRefined aag σ) (i : VSpaceInvocation) {x : List Data × State Z}
    (h : x ∈ ((performExtVSpace (.flush i) : SMonad Z (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have h' : x ∈ ((performVspaceInvocation i >>= fun _ => (pure ([] : List Data) : SMonad Z (List Data)) :
    SMonad Z (List Data)) σ).1 := h
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem h'
  obtain ⟨i1, p1⟩ := performVspaceInvocation_piv i σ hp (u, s1) h1
  have e : x = ([], s1) := pure_mem h2
  rw [e]
  exact ⟨i1, p1⟩

/-- **A loop of `capInsert`s of derived caps into subject-owned slots** keeps `Integrity` and `PasRefined`. -/
theorem mapMx_capInsert {src : CslotPtr} (hs : aag.objAbs src.1 = aag.subject) {f : Nat × CslotPtr → Cap}
    {P : Nat × CslotPtr → Prop}
    (hpol : ∀ d : Nat × CslotPtr, P d → aag.objAbs d.2.1 = aag.subject → ∀ σ' : State Z, CapPolicyOk aag σ' d.2.1 (f d)) :
    ∀ (l : List (Nat × CslotPtr)) {σ : State Z} {x : Unit × State Z}, (∀ d ∈ l, P d) → PasRefined aag σ →
      (∀ d ∈ l, aag.objAbs d.2.1 = aag.subject) →
      x ∈ ((NonDet.mapMx (fun d : Nat × CslotPtr => capInsert (f d) src d.2) l : SMonad Z Unit) σ).1 →
      Integrity aag σ x.2 ∧ PasRefined aag x.2
  | [], σ, x, _, hp, _, h => by
    have e : x = ((), σ) := h
    rw [e]
    exact ⟨Integrity.refl _ _, hp⟩
  | a :: rest, σ, x, hP, hp, ho, h => by
    obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem (show x ∈ ((capInsert (f a) src a.2 >>= fun _ =>
      NonDet.mapMx (fun d : Nat × CslotPtr => capInsert (f d) src d.2) rest : SMonad Z Unit) σ).1 from h)
    obtain ⟨i1, p1⟩ := capInsert_step_pol hp hs (ho a (List.mem_cons_self ..)) (fun σ' => hpol a (hP a (List.mem_cons_self ..)) (ho a (List.mem_cons_self ..)) σ') h1
    obtain ⟨i2, p2⟩ := mapMx_capInsert hs hpol rest (fun d hd => hP d (List.mem_cons_of_mem _ hd)) p1 (fun d hd => ho d (List.mem_cons_of_mem _ hd)) h2
    exact ⟨Integrity.trans i1 i2, p2⟩

/-- **`performDeriveSubframe`**: the derived frame caps are `AuthDerived` from the source cap, the destinations are the
subject's. -/
theorem performDeriveSubframe_step {σ : State Z} (hp : PasRefined aag σ) (iv : Fl4SubframeInvocation) {srcCap : Cap}
    (hs : aag.objAbs iv.src.1 = aag.subject) (hsrc : capsOfState σ iv.src = some srcCap)
    (hder : ∀ n < iv.dests.length, AuthDerived (.archObjectCap (.frameCap (iv.base + BitVec.ofNat 64 (n * 4096)) iv.rights
      .armSmallPage false none)) srcCap)
    (hd : ∀ d ∈ iv.dests, aag.objAbs d.1 = aag.subject) {x : Unit × State Z}
    (h : x ∈ ((performDeriveSubframe iv : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold performDeriveSubframe at h
  refine mapMx_capInsert (f := fun d => .archObjectCap (.frameCap (iv.base + BitVec.ofNat 64 (d.1 * 4096)) iv.rights
    .armSmallPage false none)) (P := fun d => d.1 < iv.dests.length) hs (fun d hlt hdo σ' => ?_) _
    (fun d hdm => List.mem_range.1 (List.of_mem_zip hdm).1) hp (fun d hdm => ?_) h
  · have h0 : CapPolicyOk aag σ iv.src.1 srcCap := CapPolicyOk.of_slot hp hsrc
    have h1 := CapPolicyOk.of_derived h0 (hder d.1 hlt) (fun _ _ h => h)
    have h2 : CapPolicyOk aag σ d.2.1 (.archObjectCap (.frameCap (iv.base + BitVec.ofNat 64 (d.1 * 4096)) iv.rights
        .armSmallPage false none)) := CapPolicyOk.relabel h1 (by rw [hdo, hs])
    exact CapPolicyOk.stateFree h2 (fun r r' e => by cases e) σ'
  · exact hd d.2 (List.of_mem_zip hdm).2

end

end Fl4ProofsA64.P4
