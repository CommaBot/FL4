/-
P3x (aarch64, a64p8 W4-p3x V2 S3b, **partial**): **`NE` across the invocation decode**, value-tracking `HE` proofs that
the decoders hand the perform half invocations it keeps `NE` for, from a state with `NE`, with the invoked cap and the
extra caps not extension caps.

Proved here:
* cap transformers keep "no extension cap": `epd_maskCap`, `epd_updateCapData` (`epd_badgeUpdate`, `epd_archUpdate`);
* **CNode**: `epd_decodeCnode`: every `ok` outcome of `decodeCnodeInvocation` satisfies `epc_CnodeOk` (all six arms;
  the caps come from `getCap` of an `NE` state, `maskCap`, `updateCapData`, `deriveCap`);
* **IRQ handler**: `epd_decodeIrqHandler` (`epc_IrqHandlerOk`, from the extra caps);
* **Untyped**: `epd_decodeUntyped` / `epd_decodeUntypedVirt` (`epr_OffInv`), from **[S]** `epd_TypeOff`: the retype type
  word is none of `0` (Untyped, `epr_OffExt .untyped = False`), `12` (VCPU), `13`, `14` (the extension VSpaces)
  (`epd_dataToObjType`, `epd_fl4DataToObjType`).

Not yet (the file stops here, see the report): the TCB decoders (`ept_TcbOk`), the arch decoders (`epa_Fl4ArchOk`) and
the glue over `fl4DecodeInvocation`.

Named premises: [S] as above and the non-extension invoked cap / extra caps. No [J] / [P] / [W]. New module.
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
    try dsimp only
    refine HE.bind (HE.pure (Q := fun c => ¬ IsExtCap c) (epd_maskCap rights hc)) (fun srcCap' hc' => ?_)
    have hx := epd_ucdMatch isMove capData hc'
    cases isMove
    · try dsimp only
      simp only [↓reduceIte, Bool.false_eq_true]
      refine HE.bind (epv_deriveCap _ _ hx) (fun newCap hn => ?_)
      hs
      exact HE.pure hn
    · try dsimp only
      refine HE.bind (HE.pure (Q := fun c => ¬ IsExtCap c) hx) (fun newCap hn => ?_)
      hs
      exact HE.pure hn
  · exact HE.pure (by unfold epc_CnodeOk; trivial)
  · exact HE.pure (by unfold epc_CnodeOk; trivial)
  · hs; hs
    exact HE.pure (by unfold epc_CnodeOk; trivial)
  · hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs
    refine HE.bind (HE.lift (getCap_noExt _)) (fun srcCap hc1 => ?_)
    hs
    refine HE.bind (HE.lift (getCap_noExt _)) (fun pivotCap hc2 => ?_)
    hs
    refine HE.bind (HE.pure (Q := fun c => ¬ IsExtCap c) (epd_updateCapData true _ hc1)) (fun _ h1 => ?_)
    refine HE.bind (HE.pure (Q := fun c => ¬ IsExtCap c) (epd_updateCapData true _ hc2)) (fun _ h2 => ?_)
    hs; hs
    exact HE.pure ⟨h1, h2⟩

/-! ## The IRQ handler decode -/

theorem epd_headMem {α : Type} [Nonempty α] (l : List α) (h : l ≠ []) : the l.head? ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => exact List.mem_cons_self ..

theorem epd_decodeIrqHandler (label : Data) (irq : Irq) (cps : List (Cap × CslotPtr))
    (hc : ∀ x ∈ cps, ¬ IsExtCap x.1) :
    HE epc_IrqHandlerOk (decodeIrqHandlerInvocation (Z := Unit) label irq cps) := by
  unfold decodeIrqHandlerInvocation
  split_ifs with h1 h2 h3 h4
  all_goals first
    | exact HE.throw _
    | (refine HE.pure ?_
       first
         | (unfold epc_IrqHandlerOk; trivial)
         | (show ¬ IsExtCap _; exact hc _ (epd_headMem cps ‹cps ≠ []›)))
    | (have hm := hc _ (epd_headMem cps ‹cps ≠ []›)
       generalize the cps.head? = hd at hm ⊢
       obtain ⟨cap, slot⟩ := hd
       dsimp only at hm ⊢
       split_ifs
       · exact HE.pure (Q := epc_IrqHandlerOk) hm
       · exact HE.throw _)

/-! ## The untyped decode -/

/-- **[S]** the retype type word is none of `0` (Untyped), `12` (VCPU), `13`, `14` (the extension VSpaces). -/
def epd_TypeOff (type : Data) : Prop :=
  dataToNat type ≠ 0 ∧ dataToNat type ≠ 12 ∧ dataToNat type ≠ 13 ∧ dataToNat type ≠ 14

theorem epd_dataToObjType (type : Data) (h : epd_TypeOff type) :
    HE epr_OffExt (dataToObjType (Z := Unit) type) := by
  unfold dataToObjType
  refine HE.bind (HE.pure (Q := fun n => n = dataToNat type) rfl) (fun n hn => ?_)
  obtain ⟨h0, h12, -, -⟩ := h
  split_ifs with a0 a1 a2 a3 a4 a5 a6
  · exact absurd (hn ▸ a0) h0
  all_goals first | (refine HE.pure ?_; show True; trivial) | skip
  rcases hm : archDataToObjType (n - 7) with _ | tp
  · exact HE.throw _
  · refine HE.pure ?_
    have key : tp = .vcpuObj → False := by
      intro e
      subst e
      unfold archDataToObjType at hm
      split_ifs at hm <;> first | omega | simp at hm
    cases tp <;> first | exact absurd rfl key | (show True; trivial) | (exfalso; unfold archDataToObjType at hm; split_ifs at hm <;> simp at hm)

theorem epd_fl4DataToObjType (type : Data) (h : epd_TypeOff type) :
    HE epr_OffExt (fl4DataToObjType (Z := Unit) type) := by
  unfold fl4DataToObjType
  obtain ⟨h0, h12, h13, h14⟩ := h
  split_ifs with a b
  · exact absurd (by simpa [ExtAObjectType.num] using a) h13
  · exact absurd (by simpa [ExtAObjectType.num] using b) h14
  · exact epd_dataToObjType type ⟨h0, h12, h13, h14⟩

theorem epd_mapMEx {ε α : Type} {f : α → NonDetE (State Unit) ε Unit} (hf : ∀ a, PresE NeR (f a)) :
    ∀ l : List α, PresE NeR (NonDetE.mapMEx f l)
  | [] => by unfold NonDetE.mapMEx; exact PresE.pure ()
  | a :: tl => by
    unfold NonDetE.mapMEx
    exact PresE.bind (hf a) (fun _ => epd_mapMEx hf tl)

instance (l : List CslotPtr) : PIE NeR (NonDetE.mapMEx (ensureEmpty (Z := Unit)) l) :=
  ⟨epd_mapMEx (fun a => (inferInstance : PIE NeR (ensureEmpty (Z := Unit) a)).pres) l⟩

theorem epd_decodeUntyped (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap) (excaps : List Cap)
    (h : epd_TypeOff (the args[0]?)) :
    HE epr_OffInv (fl4DecodeUntypedInvocation (Z := Unit) label args slot cap excaps) := by
  unfold fl4DecodeUntypedInvocation decodeUntypedInvocationWith
  hs; hs; hs; hs
  refine HE.bind (epd_fl4DataToObjType _ h) (fun newType hnt => ?_)
  hs; hs; hs; hs; hs; hs; hs; hs
  hs
  dsimp only
  refine HE.ite' ?_ ?_
  · hs
    try dsimp only
    hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs; hs
    try dsimp only
    split
    · hs
      try dsimp only
      hs
      refine HE.pure ?_
      intro _ _ _ _ nt _ _ _ e
      cases e
      exact hnt
    · exact HE.bind (P := fun _ => False) (HE.lift (Q := fun _ => False)
        (fun σ hN x hx => absurd hx (Set.notMem_empty _))) (fun _ h => h.elim)
  · exact HE.bind (P := fun _ => False) (HE.throw _) (fun _ h => h.elim)

theorem epd_decodeUntypedVirt (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap) (excaps : List Cap)
    (h : epd_TypeOff (the args[0]?)) :
    HE epr_OffInv (fl4DecodeUntypedInvocationVirt (Z := Unit) label args slot cap excaps) := by
  unfold fl4DecodeUntypedInvocationVirt
  split_ifs
  · exact HE.throw _
  · exact epd_decodeUntyped label args slot cap excaps h

end

end Fl4ProofsA64.P3.Sched
