/-
P4 (DESIGN.md §9), confidentiality **C4 decode, base** (l4v `decode_invocation_reads_respects`' helpers): the combinators and leaves
every decoder uses beyond C3i's.

A decoder (`decodeX args cap …`, `SEMonad`) is read-only and deterministic, so its `reads_respects` is `NdSimE (decodeX …) s s'` for two
`ReadsEquiv`-related states (as the CSpace lookups of C3i): the same result or error in both. The invoking thread's arguments and the caps it
passes are the same in both runs (registers of an owned thread; caps read from its owned slots), the premises of each decoder say so
(`hcap`, `hex`: as in the integrity side, `decodeCnodeInvocation_auth`). What a decoder **reads** besides the slots it walks is the target
object of the cap it was given: `controlRead` derives "the subject controls `y` ⇒ the subject reads `y`" from `PolicyWf` (control stays in one
label), with no extra premise.

* `NdSimE.unlessE`, `getCap_sim` (a slot of an owned object), `ensureEmpty_sim`, `NdSimE.opt` (a pure `Option` throw);
* `controlRead`: `(subject, control, objAbs y) ∈ policy → canRead y` under `PolicyWfNI`.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfDerive
import Fl4ProofsA64.P4.ConfLookup

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

theorem NdSimE.unlessE {S ε : Type} {P : Prop} [Decidable P] {m : NonDetE S ε Unit} {s s' : S} (h : ¬P → NdSimE m s s') :
    NdSimE (NonDetE.unlessE P m) s s' := by
  unfold NonDetE.unlessE
  by_cases hP : P
  · rw [if_pos hP]; exact NdSim.pure _ s s'
  · rw [if_neg hP]; exact h hP

theorem NdSim.gets {S α : Type} {f : S → α} {s s' : S} (h : f s = f s') : NdSim (NonDet.gets f) s s' :=
  NdSim.of_det (r := f) (fun _ => rfl) h

/-- Closes (or reduces to the real reads) a decoder made of pure steps: `returnOk`, `throwError`, `whenE`, `unlessE`, `if`, `match`. -/
macro "nd_pure" : tactic => `(tactic| repeat' (first
  | exact NdSimE.returnOk _ _ _
  | exact NdSimE.throwError _ _ _
  | refine NdSimE.bind (NdSimE.returnOk _ _ _) (fun _ _ => ?_)
  | refine NdSimE.bind (NdSimE.whenE fun _ => ?_) (fun _ _ => ?_)
  | refine NdSimE.bind (NdSimE.unlessE fun _ => ?_) (fun _ _ => ?_)
  | refine NdSimE.whenE fun _ => ?_
  | refine NdSimE.unlessE fun _ => ?_
  | refine NdSimE.ite (fun _ => ?_) (fun _ => ?_)
  | refine NdSimE.bind ?_ (fun _ _ => ?_)
  | split))

/-- **`FinalAgree`** [S]: whether a cap held in a readable slot is the last one naming its object (`isFinalCap'`, a scan of **every** slot, so it can depend
on other labels' slots) is the same in the two runs. l4v gets this from `silc_inv` (dropped from `PolicyWfNI`, `ConfPolicy` header: the C4 open obligation). Used by
the decoders that ask `slotCapLongRunningDelete` (`setSpace`, `configure` via `decodeCvSpace`) and, on the invoke side, by `finaliseCap` / `capDelete` / `capRevoke`. -/
def FinalAgree {L : Type} (aag : PASA L) (s s' : State Unit) : Prop :=
  ∀ ptr c, aag.canRead ptr.1 → capsOfState s ptr = some c → (isFinalCap' c s ↔ isFinalCap' c s')

/-- `getCap` of a slot of an owned object. -/
theorem getCap_sim (aag : PASA L) (l : L) {s s' : State Unit} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') {slot : CslotPtr}
    (hown : aag.objAbs slot.1 = aag.subject) : NdSim (getCap slot : SMonad Unit Cap) s s' :=
  NdSim.ofGetCap slot (kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown)))

theorem ensureEmpty_sim (aag : PASA L) (l : L) {s s' : State Unit} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') {slot : CslotPtr}
    (hown : aag.objAbs slot.1 = aag.subject) : NdSimE (ensureEmpty (Z := Unit) slot : SEMonad Unit Unit) s s' := by
  unfold ensureEmpty
  exact NdSimE.bind (NdSimE.liftE (getCap_sim aag l hI hA hown)) (fun _ _ => NdSimE.whenE fun _ => NdSimE.throwError _ s s')

/-- **`control ⇒ read`**: what the subject controls is in the subject's label (`PolicyWf`'s first clause), which it reads. Two lines, no premise. -/
theorem controlRead {aag : PASA L} {σ : State Unit} (hp : PasRefined aag σ) {y : ObjRef}
    (h : (aag.subject, Auth.control, aag.objAbs y) ∈ aag.policy) : aag.canRead y := by
  show SubjectReads aag.policy aag.subject (aag.objAbs y)
  rw [← hp.wf.1 _ h]
  exact SubjectReads.lrefl

macro "nd_when" : tactic => `(tactic| refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ _ _) (fun _ _ => ?_))
macro "nd_unless" : tactic => `(tactic| refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ _ _) (fun _ _ => ?_))
macro "nd_ret" : tactic => `(tactic| refine NdSimE.bind (NdSimE.returnOk _ _ _) (fun _ _ => ?_))
theorem NdSimE.bind_ret {S ε α β : Type} {a : α} {f : α → NonDetE S ε β} {s s' : S} (h : NdSimE (f a) s s') :
    NdSimE (NonDetE.returnOk a >>= f) s s' :=
  NdSimE.bind (NdSimE.returnOk a s s') (fun b hb => by
    have e : (Except.ok b, s) = (Except.ok a, s) := hb
    obtain rfl := Except.ok.inj (Prod.mk.inj e).1
    exact h)

/-- A `returnOk` binder, replaced by its value. -/
macro "nd_sub" : tactic => `(tactic| (refine NdSimE.bind_ret ?_; try dsimp only))
macro "nd_fin" : tactic => `(tactic| first | exact NdSimE.returnOk _ _ _ | exact NdSimE.throwError _ _ _)

theorem rangeCheck_sim {s s' : State Unit} (v a b : Word) : NdSimE (Fl4SpecA64.rangeCheck v a b : SEMonad Unit Unit) s s' :=
  NdSimE.unlessE fun _ => NdSimE.throwError _ s s'

/-- The edge a held cap gives: the subject holds `c` in an owned slot, so it has the authority `c` confers over the objects `c` names. -/
theorem heldCap_edge {aag : PASA L} {s : State Unit} (hp : PasRefined aag s) {ptr : CslotPtr} {c : Cap}
    (hown : aag.objAbs ptr.1 = aag.subject) (hcs : capsOfState s ptr = some c) {y : ObjRef} {a : Auth}
    (hy : y ∈ objRefsAc c) (ha : a ∈ capAuthConferred c) : (aag.subject, a, aag.objAbs y) ∈ aag.policy := by
  have := hp.objs ptr.1 a y (StateObjsToPolicy.caps ptr c y a hcs hy ha)
  rwa [hown] at this

/-- A held thread cap confers `control`: the thread is readable. -/
theorem heldThread_read {aag : PASA L} {s : State Unit} (hp : PasRefined aag s) {ptr : CslotPtr} {t : ObjRef}
    (hown : aag.objAbs ptr.1 = aag.subject) (hcs : capsOfState s ptr = some (.threadCap t)) : aag.canRead t :=
  controlRead hp (heldCap_edge hp hown hcs (by simp [objRefsAc, objRefs]) (by simp [capAuthConferred]))

/-- **`hirq` derived**: holding the IRQ control cap gives `control` over every IRQ label (`StateIrqsToPolicy.controlled`), which stays in the subject's label
(`PolicyWf`'s first clause), which it reads. -/
theorem irqControl_read {aag : PASA L} {s : State Unit} (hp : PasRefined aag s) {ptr : CslotPtr}
    (hown : aag.objAbs ptr.1 = aag.subject) (hcs : capsOfState s ptr = some .irqControlCap) (irq : Irq) : aag.canReadIrq irq := by
  have h := hp.irqs _ _ _ (StateIrqsToPolicy.controlled ptr .irqControlCap irq hcs (by simp [capIrqsControlled]))
  rw [hown] at h
  show SubjectReads aag.policy aag.subject (aag.irqAbs irq)
  rw [← hp.wf.1 _ h]
  exact SubjectReads.lrefl

/-- A held scheduling-context cap confers `control`. -/
theorem heldSc_read {aag : PASA L} {s : State Unit} (hp : PasRefined aag s) {ptr : CslotPtr} {sc : ObjRef} {b : Nat}
    (hown : aag.objAbs ptr.1 = aag.subject) (hcs : capsOfState s ptr = some (.schedContextCap sc b)) : aag.canRead sc :=
  controlRead hp (heldCap_edge hp hown hcs (by simp [objRefsAc, objRefs]) (by simp [capAuthConferred]))

/-- A held notification cap confers `ntfnBind` unconditionally (`capRightsToAuth`), and `SubjectReads.ntfnBind` (C0) reads the notification. -/
theorem heldNtfn_read {aag : PASA L} {s : State Unit} (hp : PasRefined aag s) {ptr : CslotPtr} {n : ObjRef} {b : Badge} {r : CapRights}
    (hown : aag.objAbs ptr.1 = aag.subject) (hcs : capsOfState s ptr = some (.notificationCap n b r)) : aag.canRead n :=
  SubjectReads.ntfnBind (heldCap_edge hp hown hcs (a := .ntfnBind) (by simp [objRefsAc, objRefs]) (by simp [capAuthConferred, capRightsToAuth]))

end

end Fl4ProofsA64.P4
