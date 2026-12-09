/-
P4 (DESIGN.md §9), confidentiality **W11-B2a-2, AArch64: the Send entry — the CNode Copy decode frame** (`ConfEntrySendDecA`, over `ConfEntrySendA`).

`CesAgE` frames of the functions the CNode Copy decode runs after the front: `ensureNoChildren`, `ensureEmpty`, `deriveCap` (every arm, including FL4's
`ExtArchCap.deriveWith`), `lookupSlotForCnodeOp`, `maskCap` (keeps a CNode cap's object), and the Copy arm of `decodeCnodeInvocation` (the label, the
argument lengths and the extra cap are arguments of the lemma: values the P3 witness fixes). New module.
-/
import Fl4ProofsA64.P4.ConfEntrySendA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Wit Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST.BootWit
open Classical

noncomputable section

section
variable {IsCn : ObjRef → Prop}

theorem cesd_ensureNoChildren (slot : CslotPtr) :
    CesAgE (CesQ IsCn) (CesQ IsCn) (fun _ => True) (ensureNoChildren slot : SEMonad Unit Unit) := by
  unfold ensureNoChildren
  refine CesAgE.bind (R := fun _ => True) (CesAgE.lift (CesAg.gets (fun s t h => ?_) (fun _ _ h => h) (fun _ _ _ => trivial)))
    (fun _ _ h => h) fun cdt _ => ?_
  · obtain ⟨o, rfl⟩ := h.1; rfl
  · exact CesAgE.whenE _ (fun _ _ h => h) trivial (CesAgE.throw _ (fun _ _ h => h))

theorem cesd_ensureEmpty {slot : CslotPtr} (hs : IsCn slot.1) :
    CesAgE (CesQ IsCn) (CesQ IsCn) (fun _ => True) (ensureEmpty slot : SEMonad Unit Unit) := by
  obtain ⟨o, c⟩ := slot
  unfold ensureEmpty
  refine CesAgE.bind (R := CesRC IsCn) (CesAgE.lift (ces_getCap (fun s h => h.cn_ne hs) c)) (fun _ _ h => h) fun cap _ => ?_
  exact CesAgE.whenE _ (fun _ _ h => h) trivial (CesAgE.throw _ (fun _ _ h => h))

theorem cesd_maskCap (r : CapRights) {c : Cap} (hc : CesRC IsCn c) : CesRC IsCn (maskCap r c) := by
  intro o b g h
  cases c <;> first | exact hc o b g h | (simp [maskCap, capRightsUpdate] at h)

theorem cesd_deriveCap (slot : CslotPtr) (cap : Cap) (hc : CesRC IsCn cap) :
    CesAgE (CesQ IsCn) (CesQ IsCn) (CesRC IsCn) (deriveCap slot cap : SEMonad Unit Cap) := by
  have hn : ∀ c : Cap, (∀ o b g, c ≠ Cap.cnodeCap o b g) → CesRC IsCn c := fun c h o b g e => absurd e (h o b g)
  have hp : ∀ c : ArchCap, CesAgE (CesQ IsCn) (CesQ IsCn) (CesRC IsCn) (NonDetE.returnOk (.archObjectCap c) : SEMonad Unit Cap) :=
    fun c => CesAgE.pure _ (fun _ _ h => h) (hn _ (fun o b g => by simp))
  unfold deriveCap
  split
  all_goals first
    | exact CesAgE.pure _ (fun _ _ h => h) hc
    | exact CesAgE.pure _ (fun _ _ h => h) (hn _ (fun o b g => by simp))
    | exact CesAgE.bind (R := fun _ => True) (cesd_ensureNoChildren slot) (fun _ _ h => h) fun _ _ =>
        CesAgE.pure _ (fun _ _ h => h) hc
    | (unfold archDeriveCap
       split
       all_goals first
         | exact hp _
         | exact CesAgE.throw _ (fun _ _ h => h)
         | (rename_i e; cases e <;> simp only [ExtArchCap.deriveWith] <;> (try split) <;> first | exact hp _ | exact CesAgE.throw _ (fun _ _ h => h)))

theorem cesd_lookupSlotForCnodeOp (isSource : Bool) {croot : Cap} (hcr : CesRC IsCn croot) (ptr : CapRef) (depth : Nat) :
    CesAgE (CesQ IsCn) (CesQ IsCn) (fun slot : CslotPtr => IsCn slot.1)
      (lookupSlotForCnodeOp isSource croot ptr depth : SEMonad Unit CslotPtr) := by
  unfold lookupSlotForCnodeOp
  split
  · refine CesAgE.bind (R := fun _ => True) (CesAgE.whenE _ (fun _ _ h => h) trivial (CesAgE.throw _ (fun _ _ h => h)))
      (fun _ _ h => h) fun _ _ => ?_
    unfold lookupErrorOnFailure
    refine CesAgE.handleE_throw _ ?_
    refine CesAgE.bind (R := fun _ => True) (CesAgE.pure _ (fun _ _ h => h) trivial) (fun _ _ h => h) fun _ _ => ?_
    unfold resolveAddressBits
    refine CesAgE.bind (ces_resolve _ _ rfl hcr) (fun _ _ h => h) fun r hr => ?_
    obtain ⟨slot, rem⟩ := r
    cases rem
    · exact CesAgE.pure _ (fun _ _ h => h) hr
    · exact CesAgE.throw _ (fun _ _ h => h)
  · exact CesAgE.throw _ (fun _ _ h => h)


theorem cesd_unlessE_pos {σ ε : Type} {Q : σ → σ → Prop} {R : Unit → Prop} {P : Prop} [Decidable P] (h : P)
    (m : NonDetE σ ε Unit) (hR : R ()) : CesAgE Q Q R (NonDetE.unlessE P m) := by
  unfold NonDetE.unlessE; rw [if_pos h]; exact CesAgE.pure _ (fun _ _ h => h) hR

theorem cesd_whenE_neg {σ ε : Type} {Q : σ → σ → Prop} {R : Unit → Prop} {P : Prop} [Decidable P] (h : ¬ P)
    (m : NonDetE σ ε Unit) (hR : R ()) : CesAgE Q Q R (NonDetE.whenE P m) := by
  unfold NonDetE.whenE; rw [if_neg h]; exact CesAgE.pure _ (fun _ _ h => h) hR

/-- **The CNode Copy arm of `decodeCnodeInvocation` agrees off the idle SC**; an `insertCall` it returns has a `CesRC` cap and `IsCn` slots. -/
theorem cesd_decodeCnodeCopy (label : Data) (args : List Data) (cap : Cap) (excaps : List Cap)
    (hcap : CesRC IsCn cap) (hex : ∀ c ∈ excaps, CesRC IsCn c)
    (hlab : genInvocationType label = GenInvocationLabels.cnodeCopy) (hL : 5 ≤ args.length) (hexl : 0 < excaps.length) :
    CesAgE (CesQ IsCn) (CesQ IsCn)
      (fun inv : CnodeInvocation => ∀ c s d, inv = .insertCall c s d → CesRC IsCn c ∧ IsCn s.1 ∧ IsCn d.1)
      (decodeCnodeInvocation label args cap excaps : SEMonad Unit CnodeInvocation) := by
  have hm1 : genInvocationType label ∈ GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate := by rw [hlab]; decide
  have hm2 : genInvocationType label ∈ GenInvocationLabels.uptoEnum .cnodeCopy .cnodeMutate := by rw [hlab]; decide
  have hl2 : ¬ args.length < 2 := by omega
  unfold decodeCnodeInvocation
  refine CesAgE.bind (R := fun _ => True) (cesd_unlessE_pos hm1 _ trivial) (fun _ _ h => h) fun _ _ => ?_
  refine CesAgE.bind (R := fun _ => True) (cesd_whenE_neg hl2 _ trivial) (fun _ _ h => h) fun _ _ => ?_
  refine CesAgE.bind (R := fun _ => True) (CesAgE.pure _ (fun _ _ h => h) trivial) (fun _ _ h => h) fun index _ => ?_
  refine CesAgE.bind (R := fun _ => True) (CesAgE.pure _ (fun _ _ h => h) trivial) (fun _ _ h => h) fun bits _ => ?_
  refine CesAgE.bind (R := fun a => a = args.drop 2) (CesAgE.pure _ (fun _ _ h => h) rfl) (fun _ _ h => h) fun args1 h1 => ?_
  subst h1
  refine CesAgE.bind (R := fun s : CslotPtr => IsCn s.1) (cesd_lookupSlotForCnodeOp false hcap _ _) (fun _ _ h => h)
    fun destSlot hd => ?_
  have hc : (args.drop 2).length ≥ 2 ∧ excaps.length > 0 ∧ genInvocationType label ∈ GenInvocationLabels.uptoEnum .cnodeCopy .cnodeMutate :=
    ⟨by simp [List.length_drop]; omega, hexl, hm2⟩
  rw [if_pos hc]
  refine CesAgE.bind (R := fun _ => True) (CesAgE.pure _ (fun _ _ h => h) trivial) (fun _ _ h => h) fun srcIndex _ => ?_
  refine CesAgE.bind (R := fun _ => True) (CesAgE.pure _ (fun _ _ h => h) trivial) (fun _ _ h => h) fun srcDepth _ => ?_
  refine CesAgE.bind (R := fun a => a = (args.drop 2).drop 2) (CesAgE.pure _ (fun _ _ h => h) rfl) (fun _ _ h => h) fun args2 h2 => ?_
  subst h2
  refine CesAgE.bind (R := fun c => c = the excaps[0]?) (CesAgE.pure _ (fun _ _ h => h) rfl) (fun _ _ h => h) fun srcRootCap h3 => ?_
  subst h3
  have hrc : CesRC IsCn (the excaps[0]?) := by
    obtain ⟨c, l, e⟩ := List.exists_cons_of_length_pos hexl
    subst e
    simpa [the] using hex c (List.mem_cons_self ..)
  refine CesAgE.bind (R := fun _ => True) (cesd_ensureEmpty hd) (fun _ _ h => h) fun _ _ => ?_
  refine CesAgE.bind (R := fun s : CslotPtr => IsCn s.1) (cesd_lookupSlotForCnodeOp true hrc _ _) (fun _ _ h => h) fun srcSlot hs => ?_
  obtain ⟨so, sc⟩ := srcSlot
  refine CesAgE.bind (R := CesRC IsCn) (CesAgE.lift (ces_getCap (fun s h => h.cn_ne hs) _)) (fun _ _ h => h) fun srcCap hsc => ?_
  refine CesAgE.bind (R := fun _ => True) (CesAgE.whenE _ (fun _ _ h => h) trivial (CesAgE.throw _ (fun _ _ h => h)))
    (fun _ _ h => h) fun _ _ => ?_
  obtain ⟨w, l, e⟩ := List.exists_cons_of_length_pos (show 0 < ((args.drop 2).drop 2).length by simp [List.length_drop]; omega)
  rw [e]
  simp only [hlab]
  refine CesAgE.bind (R := fun t : CapRights × Option Data × Bool => t.2.1 = none ∧ t.2.2 = false)
    (CesAgE.bind (R := fun _ => True) (CesAgE.pure _ (fun _ _ h => h) trivial) (fun _ _ h => h)
      fun _ _ => CesAgE.pure _ (fun _ _ h => h) ⟨rfl, rfl⟩) (fun _ _ h => h) fun t ht => ?_
  obtain ⟨rights, capData, isMove⟩ := t
  obtain ⟨hcd, him⟩ := ht
  simp only at hcd him
  subst hcd; subst him
  refine CesAgE.bind (R := fun c => c = maskCap rights srcCap) (CesAgE.pure _ (fun _ _ h => h) rfl) (fun _ _ h => h) fun srcCap' h4 => ?_
  subst h4
  simp only [Bool.false_eq_true, if_false]
  refine CesAgE.bind (R := CesRC IsCn) (cesd_deriveCap _ _ (cesd_maskCap rights hsc)) (fun _ _ h => h) fun newCap hnc => ?_
  refine CesAgE.bind (R := fun _ => True) (CesAgE.whenE _ (fun _ _ h => h) trivial (CesAgE.throw _ (fun _ _ h => h)))
    (fun _ _ h => h) fun _ _ => ?_
  refine CesAgE.pure _ (fun _ _ h => h) ?_
  intro c s d hh
  simp only [Bool.false_eq_true, if_false, CnodeInvocation.insertCall.injEq] at hh
  obtain ⟨rfl, rfl, rfl⟩ := hh
  exact ⟨hnc, hs, hd⟩


/-- **FL4's `decode_invocation` on a CNode cap at a Copy label agrees off the idle SC** (second phase). -/
theorem cesd_fl4Decode (calling : Bool) (label : Data) (args : List Data) (capIndex : CapRef) (slot : CslotPtr) (p : ObjRef) (n : Nat)
    (g : List Bool) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (hcap : CesRC IsCn (Cap.cnodeCap p n g))
    (hex : ∀ e ∈ excaps, CesRC IsCn e.1)
    (hlab : genInvocationType (specLabelWord (fl4LabelOf label)) = GenInvocationLabels.cnodeCopy) (hL : 5 ≤ args.length)
    (hexl : 0 < excaps.length) :
    CesAgE (CesQ IsCn) (CesQ IsCn)
      (fun inv : Fl4Invocation => ∀ c s d, inv = .invokeCNode (.insertCall c s d) → CesRC IsCn c ∧ IsCn s.1 ∧ IsCn d.1)
      (fl4DecodeInvocation calling false label args capIndex slot (Cap.cnodeCap p n g) excaps buffer : SEMonad Unit Fl4Invocation) := by
  unfold fl4DecodeInvocation
  dsimp only
  simp only [Bool.false_eq_true, if_false]
  unfold NonDetE.liftME
  refine CesAgE.bind (R := fun inv : CnodeInvocation => ∀ c s d, inv = .insertCall c s d → CesRC IsCn c ∧ IsCn s.1 ∧ IsCn d.1)
    (cesd_decodeCnodeCopy _ args _ (excaps.map Prod.fst) hcap (fun c hc => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc; exact hex e he) hlab hL (by simpa using hexl)) (fun _ _ h => h) fun inv hinv => ?_
  refine CesAgE.pure _ (fun _ _ h => h) ?_
  intro c s d h
  exact hinv c s d (Fl4Invocation.invokeCNode.inj h)

end

end

end Fl4ProofsA64.P4
