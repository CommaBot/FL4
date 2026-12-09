/-
P3x (aarch64, a64p8 W4-p3x V2 S3b): **`NE` across the invocation decode** (`fl4DecodeInvocation`): every `ok` outcome
from a state with `NE`, with the invoked cap and the extra caps not extension caps, is a state with `NE` and an
invocation the perform half keeps `NE` for (`epd_InvOk`).

* `epd_InvOk iv`: the CNode arm is `epc_CnodeOk`, the IRQ handler arm `epc_IrqHandlerOk`, the TCB arm `ept_TcbOk`, the
  Untyped arm `epr_OffInv`, the arch arm produces no VCPU or extension-VSpace invocation; the other arms `True`.
* `epd_decodeCnode`, `epd_decodeIrqHandler`, `epd_decodeUntyped`, ...: each decode function, by the value-tracking `HE`.

Named premises: **[S]** the invoked cap and the extra caps are not extension caps (`epd_CapsOk`), and the retype type
word is off `{0, 12, 13, 14}` (`epd_TypeOff`). No [J] / [P] / [W]. New module.
-/
import Fl4ProofsA64.P3.ExtPresVmA
import Fl4ProofsA64.P3.ExtPresArchA
import Fl4ProofsA64.P3.ExtPresTcbA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section
open Classical

/-! ## Cap transformers -/

theorem epd_maskCap (r : CapRights) {c : Cap} (h : ¬ IsExtCap c) : ¬ IsExtCap (maskCap r c) := by
  unfold maskCap
  generalize capRights c ∩ r = r'
  cases c with
  | archObjectCap a =>
    cases a <;> first | exact absurd trivial h | simp [capRightsUpdate, acapRightsUpdate, IsExtCap]
  | _ => simp [capRightsUpdate, IsExtCap]

theorem epd_badgeUpdate (w : Badge) {c : Cap} (h : ¬ IsExtCap c) : ¬ IsExtCap (badgeUpdate w c) := by
  unfold badgeUpdate
  split <;> first | exact h | (intro h'; exact h')

theorem epd_archUpdate (p : Bool) (w : Data) {a : ArchCap} (h : ¬ IsExtCap (.archObjectCap a)) :
    ¬ IsExtCap (archUpdateCapData p w a) := by
  unfold archUpdateCapData
  split_ifs <;> first | exact h | (intro h'; exact h')

theorem epd_updateCapData (p : Bool) (w : Data) {c : Cap} (h : ¬ IsExtCap c) : ¬ IsExtCap (updateCapData p w c) := by
  unfold updateCapData
  split_ifs
  · exact epd_badgeUpdate w h
  · intro h'; exact h'
  · exact epd_badgeUpdate w h
  · intro h'; exact h'
  · split <;> split <;> split_ifs <;> exact fun h' => h'
  · cases c with
    | archObjectCap a => exact epd_archUpdate p w h
    | _ => exact absurd ‹isArchCap _ = true› (by simp [isArchCap])
  · exact h

/-! ## The CNode decode -/

instance (c : Cap) (i : CapRef) (b : Nat) : PIE NeR (lookupTargetSlot (Z := Unit) c i b) :=
  ⟨(epv_lookupSlotForCnodeOp false c i b).pres⟩
instance (c : Cap) (i : CapRef) (b : Nat) : PIE NeR (lookupSourceSlot (Z := Unit) c i b) :=
  ⟨(epv_lookupSlotForCnodeOp true c i b).pres⟩
instance (c : Cap) (i : CapRef) (b : Nat) : PIE NeR (lookupPivotSlot (Z := Unit) c i b) :=
  ⟨(epv_lookupSlotForCnodeOp true c i b).pres⟩
instance (s : CslotPtr) : PIE NeR (ensureEmpty (Z := Unit) s) := ⟨by unfold ensureEmpty; epie⟩

/-- One untracked step of a decode. -/
local macro "hs" : tactic => `(tactic| refine HE.bind (HE.of_pres (by epie)) (fun _ _ => ?_))

theorem epd_ucdMatch (isMove : Bool) (capData : Option Data) {c : Cap} (h : ¬ IsExtCap c) :
    ¬ IsExtCap (match capData with | some w => updateCapData isMove w c | none => c) := by
  cases capData with
  | none => exact h
  | some w => exact epd_updateCapData isMove w h

theorem epd_decodeCnode (label : Data) (args : List Data) (cap : Cap) (excaps : List Cap) :
    HE epc_CnodeOk (decodeCnodeInvocation (Z := Unit) label args cap excaps) := by
  unfold decodeCnodeInvocation
  hs; hs; hs; hs; hs; hs
  refine HE.ite' ?_ (HE.ite' ?_ (HE.ite' ?_ (HE.ite' ?_ (HE.ite' ?_ (HE.throw _)))))
  · hs; hs; hs; hs; hs; hs
    refine HE.bind (HE.lift (getCap_noExt _)) (fun srcCap hc => ?_)
    hs; hs
    rename_i r _
    obtain ⟨rights, capData, isMove⟩ := r
    dsimp only
    refine HE.bind (HE.pure (epd_maskCap rights hc)) (fun srcCap' hc' => ?_)
    have hx := epd_ucdMatch isMove capData hc'
    cases isMove
    · dsimp only
      refine HE.bind (HE.bind (HE.pure hx) (fun x hx' => epv_deriveCap _ x hx')) (fun newCap hn => ?_)
      hs
      exact HE.pure hn
    · dsimp only
      refine HE.bind (HE.pure hx) (fun newCap hn => ?_)
      hs
      exact HE.pure hn
  · exact HE.pure (by unfold epc_CnodeOk; trivial)
  · exact HE.pure (by unfold epc_CnodeOk; trivial)
  · hs; hs
    exact HE.pure (by unfold epc_CnodeOk; trivial)
  · hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs
    refine HE.bind (HE.lift (getCap_noExt _)) (fun srcCap hc1 => ?_)
    hs
    refine HE.bind (HE.lift (getCap_noExt _)) (fun pivotCap hc2 => ?_)
    hs
    refine HE.bind (HE.pure (epd_updateCapData true _ hc1)) (fun _ h1 => ?_)
    refine HE.bind (HE.pure (epd_updateCapData true _ hc2)) (fun _ h2 => ?_)
    hs; hs
    exact HE.pure ⟨h1, h2⟩

end

end Fl4ProofsA64.P3.Sched
