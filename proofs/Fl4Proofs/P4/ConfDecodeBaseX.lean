/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e decode, base** (l4v `decode_invocation_reads_respects`' helpers; port of AArch64
`ConfDecodeBase`).

A decoder is read-only and deterministic, so its `reads_respects` is `NdSimE (decodeX …) s s'` for two related states: the same result or
error in both. What it reads besides the slots it walks is derived here from the caps the subject holds, with no extra premise:
`controlRead`; `heldThread_read`, `heldSc_read`, `heldNtfn_read`, `irqControl_read`; and for x86_64 the two global tables a decoder scans:
`asidTable_eq` (the ASID control cap confers `control` over every ASID, so the whole `x64AsidTable` agrees: `makePool`) and `ioPorts_eq`
(the I/O port control cap does so for every port: `isIoportRangeFree`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfLookupX
import Fl4Proofs.P4.ConfHoareX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem NdSimE.unlessE {S ε : Type} {P : Prop} [Decidable P] {m : NonDetE S ε Unit} {s s' : S} (h : ¬P → NdSimE m s s') :
    NdSimE (NonDetE.unlessE P m) s s' := by
  unfold NonDetE.unlessE
  by_cases hP : P
  · rw [if_pos hP]; exact NdSim.pure _ s s'
  · rw [if_neg hP]; exact h hP

theorem xdb_gets {S α : Type} {f : S → α} {s s' : S} (h : f s = f s') : NdSim (NonDet.gets f) s s' := by
  have e : (NonDet.gets f : NonDet S α) = NonDet.getsThe (fun σ => some (f σ)) := rfl
  rw [e]
  exact NdSim.getsThe (congrArg some h)

theorem NdSimE.bind_ret {S ε α β : Type} {a : α} {f : α → NonDetE S ε β} {s s' : S} (h : NdSimE (f a) s s') :
    NdSimE (NonDetE.returnOk a >>= f) s s' :=
  NdSimE.bind (NdSimE.returnOk a s s') (fun b hb => by
    have e : (Except.ok b, s) = (Except.ok a, s) := hb
    obtain rfl := Except.ok.inj (Prod.mk.inj e).1
    exact h)

macro "xnd_when" : tactic => `(tactic| refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ _ _) (fun _ _ => ?_))
macro "xnd_unless" : tactic => `(tactic| refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ _ _) (fun _ _ => ?_))
macro "xnd_ret" : tactic => `(tactic| refine NdSimE.bind (NdSimE.returnOk _ _ _) (fun _ _ => ?_))
macro "xnd_sub" : tactic => `(tactic| (refine NdSimE.bind_ret ?_; try dsimp only))
macro "xnd_fin" : tactic => `(tactic| first | exact NdSimE.returnOk _ _ _ | exact NdSimE.throwError _ _ _)

/-- `getCap` of a slot of an owned object. -/
theorem xdb_getCap (aag : PASX L) (l : L) {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    {slot : CslotPtr} (hown : aag.objAbs slot.1 = aag.subject) : NdSim (getCap slot : SMonad DetExt Cap) s s' :=
  NdSim.ofGetCap slot (xcl_kheap hI hA (Or.inl (canRead_of_owned hown)))

theorem ensureEmpty_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    {slot : CslotPtr} (hown : aag.objAbs slot.1 = aag.subject) : NdSimE (ensureEmpty slot : SEMonad DetExt Unit) s s' := by
  unfold ensureEmpty
  exact NdSimE.bind (NdSimE.liftE (xdb_getCap aag l hI hA hown)) (fun _ _ => NdSimE.whenE fun _ => NdSimE.throwError _ s s')

theorem rangeCheck_sim {s s' : State DetExt} (v a b : Word) : NdSimE (rangeCheck v a b : SEMonad DetExt Unit) s s' :=
  NdSimE.unlessE fun _ => NdSimE.throwError _ s s'

/-- **`control ⇒ read`**: what the subject controls is in the subject's label (`PolicyWf`'s first clause), which it reads. -/
theorem controlRead {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) {y : ObjRef}
    (h : (aag.subject, Auth.control, aag.objAbs y) ∈ aag.policy) : aag.canRead y := by
  show SubjectReads aag.policy aag.subject (aag.objAbs y)
  rw [← hp.wf.1 _ h]
  exact SubjectReads.lrefl

/-- The edge a held cap gives. -/
theorem heldCap_edge {aag : PASX L} {s : State DetExt} (hp : PasRefined aag s) {ptr : CslotPtr} {c : Cap}
    (hown : aag.objAbs ptr.1 = aag.subject) (hcs : capsOfState s ptr = some c) {y : ObjRef} {a : Auth}
    (hy : y ∈ objRefsAc c) (ha : a ∈ capAuthConferred c) : (aag.subject, a, aag.objAbs y) ∈ aag.policy := by
  have := hp.objs ptr.1 a y (StateObjsToPolicy.caps ptr c y a hcs hy ha)
  rwa [hown] at this

theorem heldThread_read {aag : PASX L} {s : State DetExt} (hp : PasRefined aag s) {ptr : CslotPtr} {t : ObjRef}
    (hown : aag.objAbs ptr.1 = aag.subject) (hcs : capsOfState s ptr = some (.threadCap t)) : aag.canRead t :=
  controlRead hp (heldCap_edge hp hown hcs (by simp [objRefsAc, objRefs]) (by simp [capAuthConferred]))

theorem heldSc_read {aag : PASX L} {s : State DetExt} (hp : PasRefined aag s) {ptr : CslotPtr} {sc : ObjRef} {b : Nat}
    (hown : aag.objAbs ptr.1 = aag.subject) (hcs : capsOfState s ptr = some (.schedContextCap sc b)) : aag.canRead sc :=
  controlRead hp (heldCap_edge hp hown hcs (by simp [objRefsAc, objRefs]) (by simp [capAuthConferred]))

theorem heldNtfn_read {aag : PASX L} {s : State DetExt} (hp : PasRefined aag s) {ptr : CslotPtr} {n : ObjRef} {b : Badge} {r : CapRights}
    (hown : aag.objAbs ptr.1 = aag.subject) (hcs : capsOfState s ptr = some (.notificationCap n b r)) : aag.canRead n :=
  SubjectReads.ntfnBind (heldCap_edge hp hown hcs (a := .ntfnBind) (by simp [objRefsAc, objRefs])
    (by simp [capAuthConferred, capRightsToAuth]))

/-- Holding the IRQ control cap gives `control` over every IRQ label. -/
theorem irqControl_read {aag : PASX L} {s : State DetExt} (hp : PasRefined aag s) {ptr : CslotPtr}
    (hown : aag.objAbs ptr.1 = aag.subject) (hcs : capsOfState s ptr = some .irqControlCap) (irq : Irq) : aag.canReadIrq irq := by
  have h := hp.irqs _ _ _ (StateIrqsToPolicy.controlled ptr .irqControlCap irq hcs (by simp [capIrqsControlled]))
  rw [hown] at h
  show SubjectReads aag.policy aag.subject (aag.irqAbs irq)
  rw [← hp.wf.1 _ h]
  exact SubjectReads.lrefl

/-- **The whole ASID table agrees** for a holder of the ASID control cap: every table index is the high part of a nonzero ASID. -/
theorem asidTable_eq {aag : PASX L} {s s' : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s s') {ptr : CslotPtr}
    (hown : aag.objAbs ptr.1 = aag.subject) (hcs : capsOfState s ptr = some (.archObjectCap .asidControlCap)) :
    s.archState.x64AsidTable = s'.archState.x64AsidTable := by
  funext hi
  have ex : ∀ h : AsidHighIndex, ((ucast asidRepLen h <<< asidLowBits) ||| 1 : Asid) ≠ 0 ∧
      asidHighBitsOf ((ucast asidRepLen h <<< asidLowBits) ||| 1) = h := by decide
  obtain ⟨ne, hb⟩ := ex hi
  have e := (CapPolicyOk.of_slot hp hcs).asid .asidControlCap ((ucast asidRepLen hi <<< asidLowBits) ||| 1) rfl
    (by simp [acapAsid])
  rw [hown] at e
  have rd : SubjectReads aag.policy aag.subject (aag.asidAbs ((ucast asidRepLen hi <<< asidLowBits) ||| 1)) := by
    rw [← hp.wf.1 _ e]; exact SubjectReads.lrefl
  have h := ((hI.states _ rd).asids _ ne rfl).1
  rwa [hb] at h

/-- **Every port's allocation agrees** for a holder of the I/O port control cap. -/
theorem ioPorts_eq {aag : PASX L} {s s' : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s s') {ptr : CslotPtr}
    (hown : aag.objAbs ptr.1 = aag.subject) (hcs : capsOfState s ptr = some (.archObjectCap .ioPortControlCap)) :
    s.archState.x64AllocatedIoPorts = s'.archState.x64AllocatedIoPorts := by
  funext q
  have e := (CapPolicyOk.of_slot hp hcs).ioCtl rfl q
  rw [hown] at e
  have rd : SubjectReads aag.policy aag.subject (HasIoAbs.ioAbs q) := by
    rw [← hp.wf.1 _ e]; exact SubjectReads.lrefl
  exact (hI.states _ rd).ioPorts q rfl

end

end Fl4Proofs.P4
