/-
P4 (DESIGN.md §9), S2f, x86 W9: **the untyped, cnode and arch arms are not vacuous** (experiment skeleton).
-/
import Fl4Proofs.P4.AcInvUt
import Fl4Proofs.P3.FrontEndLabel
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P3.CnodeRotate
import Fl4Proofs.P3.Lookup
import Fl4Proofs.P3.UntypedSpec

namespace Fl4Proofs.P4

open Aeneas Aeneas.Std Result
open fl4_core Fl4AcBase Fl4Spec
open Classical

noncomputable section

instance : HasIoAbs Unit := ⟨fun _ => ()⟩

/-- The single-label witness policy: one label owns everything, the policy is total. -/
def witAagU : PASX Unit :=
  { objAbs := fun _ => (), asidAbs := fun _ => (), irqAbs := fun _ => (), policy := Set.univ, subject := (),
    mayActivate := True, mayEditReadyQueues := True, maySendIrqs := True, mayFireTimers := True,
    mayChangeDomains := False, domainAbs := fun _ => Set.univ, replyGrantLabels := Set.univ }

theorem witAagU_wf : witAagU.PolicyWf := by
  unfold PAS.PolicyWf
  simp [witAagU]

theorem witAagU_refined (σ : State Unit) : PasRefined witAagU σ where
  wf := witAagU_wf
  irqMap := fun _ => rfl
  domMap := fun _ _ _ => Set.mem_univ _
  replyCapLabel := fun _ _ _ _ => rfl
  replyGrantLabel := fun _ _ _ _ _ => Set.mem_univ _
  recvReplyLabel := fun _ _ _ _ _ _ _ => rfl
  objs := fun _ _ _ _ => Set.mem_univ _
  asids := fun _ _ _ _ => Set.mem_univ _
  irqs := fun _ _ _ _ => Set.mem_univ _
  io := fun _ _ _ _ => Set.mem_univ _

def cU : ObjRef := 0x200000#64
def pU : ObjRef := 0x400000#64
def csU : CnodeContents := fun l =>
  if l = [false, false] then some (.untypedCap false pU 12 0) else if l.length = 2 then some .nullCap else none
def σU : State Unit := { (initASt : State Unit) with kheap := Function.update initKheap cU (some (.cnode 2 csU)) }

theorem csU_wf : wellFormedCnodeN 2 csU := by
  unfold wellFormedCnodeN dom
  ext l
  by_cases h : l = [false, false]
  · subst h; simp [csU]
  · by_cases h2 : l.length = 2 <;> simp [csU, h, h2]

theorem σU_kheap : σU.kheap cU = some (.cnode 2 csU) := by simp [σU]

theorem σU_getCap {l : List Bool} {a : Cap} (h : csU l = some a) : getCap (Z := Unit) (cU, l) σU = ({(a, σU)}, False) :=
  Fl4Proofs.P3.getCap_cnode σU_kheap csU_wf h

theorem σU_slot : capsOfState σU (cU, [false, false]) = some (.untypedCap false pU 12 0) := by
  simp [capsOfState, σU_kheap, csU, capOf]

section
open Fl4Proofs.P3
variable {σ ε β : Type}

@[simp] theorem run_bind_returnOk {α : Type} (a : α) (f : α → NonDetE σ ε β) (s : σ) :
    ((NonDetE.returnOk a >>= f : NonDetE σ ε β).run s) = (f a).run s :=
  run_bind_ok (run_returnOk a s) f

@[simp] theorem run_bind_whenE_false {P : Prop} [Decidable P] (h : ¬ P) (m : NonDetE σ ε Unit) (f : Unit → NonDetE σ ε β)
    (s : σ) : ((NonDetE.whenE P m >>= f : NonDetE σ ε β).run s) = (f ()).run s :=
  run_bind_ok (run_whenE_false h m s) f

@[simp] theorem run_bind_unlessE_true {P : Prop} [Decidable P] (h : P) (m : NonDetE σ ε Unit) (f : Unit → NonDetE σ ε β)
    (s : σ) : ((NonDetE.unlessE P m >>= f : NonDetE σ ε β).run s) = (f ()).run s :=
  run_bind_ok (run_unlessE_true h m s) f

@[simp] theorem the_some' {α : Type} [Nonempty α] (a : α) : the (some a) = a := rfl

end

theorem run_bind_dataToObjType_two {Z β : Type} [StateExt Z] {t : Data} (h : dataToNat t = 2)
    (f : ApiObjectType → SEMonad Z β) (s : State Z) :
    (((dataToObjType t : SEMonad Z ApiObjectType) >>= f : SEMonad Z β).run s) = (f .endpointObject).run s := by
  have e : (dataToObjType (Z := Z) t).run s = ({(.ok .endpointObject, s)}, False) := by
    unfold dataToObjType
    simp [h]
  exact Fl4Proofs.P3.run_bind_ok e f

theorem lab1 : genInvocationType fl4_abi.label.UntypedRetype.bv = .untypedRetype :=
  (Fl4Proofs.P3.genInvocationType_untyped_iff _).2 rfl

def argsU : List Data := [2, 0, 0, 0, 1, 1]

theorem run_bind_mapMEx_empty {slots : List CslotPtr} (h : ∀ sl ∈ slots, sl.1 = cU ∧ sl.2.length = 2 ∧ sl.2 ≠ [false, false])
    {β : Type} (f : Unit → SEMonad Unit β) :
    ((NonDetE.mapMEx (ensureEmpty (Z := Unit)) slots >>= f : SEMonad Unit β).run σU) = (f ()).run σU := by
  have e := Fl4Proofs.P3.mapMEx_ensureEmpty_run σU (fun _ => .nullCap) slots (fun sl hsl => by
    obtain ⟨h1, h2, h3⟩ := h sl hsl
    obtain ⟨o, l⟩ := sl
    simp only at h1 h2 h3
    subst h1
    exact σU_getCap (by simp [csU, h3, h2]))
  rw [Fl4Proofs.P3.run_bind_ok (a := ()) (by rw [e]; simp)]

def uiU : UntypedInvocation :=
  .retype (cU, [false, false]) true pU pU .endpointObject 0 [(cU, [false, true])] false

theorem decU (hfan : 1 ≤ unat retypeFanOutLimit) : ((fl4DecodeUntypedInvocation fl4_abi.label.UntypedRetype.bv argsU
    (cU, [false, false]) (.untypedCap false pU 12 0) [.cnodeCap cU 2 []] : SEMonad Unit UntypedInvocation).run σU) =
      ({(Except.ok uiU, σU)}, False) := by
  unfold fl4DecodeUntypedInvocation decodeUntypedInvocationWith
  rw [run_bind_unlessE_true lab1]
  rw [run_bind_whenE_false (by simp [argsU])]
  rw [run_bind_whenE_false (by simp)]
  rw [run_bind_returnOk]
  simp only [argsU, List.getElem?_cons_zero, List.getElem?_cons_succ, the_some']
  rw [run_bind_dataToObjType_two (by simp [dataToNat])]
  rw [run_bind_returnOk, run_bind_returnOk]
  rw [run_bind_unlessE_true (by simp [dataToNat, fl4ObjBitsApi, objBitsApi, objBits, endpointBits, untypedMaxBits, wordBits])]
  rw [run_bind_whenE_false (by simp), run_bind_whenE_false (by simp), run_bind_whenE_false (by simp)]
  rw [run_bind_returnOk, run_bind_returnOk]
  rw [if_pos (by simp [dataToNat])]
  rw [run_bind_returnOk]
  rw [if_pos (by simp [isCnodeCap]), run_bind_returnOk]
  rw [run_bind_returnOk, run_bind_returnOk, run_bind_returnOk, run_bind_returnOk]
  rw [run_bind_whenE_false (by simp [dataToNat, bitsOf])]
  rw [run_bind_whenE_false (by simp [dataToNat]; omega)]
  rw [run_bind_whenE_false (by simp [dataToNat, bitsOf])]
  rw [run_bind_returnOk, run_bind_returnOk, run_bind_returnOk]
  rw [run_bind_mapMEx_empty (by simp [natToCref, dataToNat, objRefOf, bitsOf, List.range', cU] <;> decide)]
  rw [Fl4Proofs.P3.run_bind_ok (Fl4Proofs.P3.run_liftE (Fl4Proofs.P3.constOnFailure_run σU _))]
  have hcdt : decide (¬ ∃ x, σU.cdt x = some (cU, [false, false])) = true := by simp [σU, initASt, initCdt]
  rw [hcdt, if_pos rfl]
  rw [run_bind_returnOk, run_bind_returnOk, run_bind_returnOk, run_bind_returnOk, run_bind_returnOk]
  rw [run_bind_whenE_false (by simp [objSize, fl4ObjBitsApi, objBitsApi, objBits, endpointBits, dataToNat, unat] <;> decide)]
  rw [run_bind_returnOk, run_bind_returnOk]
  rw [run_bind_whenE_false (by simp)]
  rw [Fl4Proofs.P3.run_returnOk]
  simp [uiU, alignUp, getFreeRef, natToCref, objRefOf, bitsOf, dataToNat, fl4ObjBitsApi, objBitsApi, objBits, endpointBits, wordBits, pU] <;> decide

theorem carryRefl (c : ObjRef) (σ : State Unit) : Carry c σ σ where
  other _ _ _ _ := Iff.rfl
  scF _ s _ h := ⟨s, h, ChargeEq.refl _⟩
  scB _ s _ h := ⟨s, h, ChargeEq.refl _⟩
  tcbF _ t h := ⟨t.tcbState, by simpa using h, Or.inl rfl⟩
  tcbB _ t h := ⟨t, h, t.tcbState, by simp, Or.inl rfl⟩
  caps := rfl
  cur := rfl
  arch := rfl

/-- **The untyped arm is not vacuous**: at `σU` every premise of `untyped_decode_perform` but the perform run (`hinv`) holds together. -/
theorem wit_untyped (hfan : 1 ≤ unat retypeFanOutLimit) (hcb : 3 ≤ resetChunkBits) :
    (UtValid pU 12 0 ∧ capsOfState σU (cU, [false, false]) = some (.untypedCap false pU 12 0)) ∧
    (Except.ok uiU, σU) ∈ ((fl4DecodeUntypedInvocation fl4_abi.label.UntypedRetype.bv argsU (cU, [false, false])
      (.untypedCap false pU 12 0) [.cnodeCap cU 2 []] : SEMonad Unit UntypedInvocation) σU).1 :=
  ⟨⟨⟨by decide, by decide, by decide, by decide⟩, σU_slot⟩, Fl4Proofs.P3.mem_of_run (decU hfan)⟩

end

end Fl4Proofs.P4
