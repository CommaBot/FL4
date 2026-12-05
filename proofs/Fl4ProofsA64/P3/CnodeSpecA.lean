/-
P3 (aarch64, A64-P3 S3 gen 9, ruling 13:20Z item 1): **l4v `decode_cnode_invocation` split at its binds** for the
CNode Copy, Mint, Move and Mutate labels — the A64 twin of x86's `P3/CnodeSpec` (`Fl4SpecA64/Decode`'s
`decodeCnodeInvocation` is the same text as x86's `Fl4Spec/Decode`'s).

`copyTailA`, `copyBodyA` and `copyRestA` are the spec's text after the target slot lookup, after the extra-cap check
and after the source cap read; `cnodeDecode_eqA` says (by `rfl`) that they are the pieces of
`decode_cnode_invocation`; `decode_illegalA` (x86 `CnodeDecode.decode_illegal`) is the non-CNode labels. The lemmas
compute the pieces for the four labels, one outcome each (`finishResA`, `copyRest_*A`, `decode_shortA`,
`decode_lookupA`, `copyTail_shortA`, `copyTail_bodyA`, `ensureEmpty_runA`).

Pure spec; no named premise. New module.
-/
import Fl4ProofsA64.P3.LookupA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Classical Fl4Spec Fl4SpecA64

noncomputable section


/-- The spec after the source cap is read: the per-label arguments, the
new cap, the invocation. -/
def copyRestA (label : Data) (args : List Data) (srcSlot destSlot : CslotPtr) (srcCap : Cap) :
    SEMonad Unit CnodeInvocation := do
    let (rights, capData, isMove) ← (match genInvocationType label, args with
      | .cnodeCopy, rightsWord :: _ => do
        let rights ← NonDetE.returnOk <| dataToRights <| rightsWord
        NonDetE.returnOk <| (rights, none, false)
      | .cnodeMint, rightsWord :: capData :: _ => do
        let rights ← NonDetE.returnOk <| dataToRights <| rightsWord
        NonDetE.returnOk <| (rights, some capData, false)
      | .cnodeMove, _ => NonDetE.returnOk (allRights, none, true)
      | .cnodeMutate, capData :: _ => NonDetE.returnOk (allRights, some capData, true)
      | _, _ => NonDetE.throwError .truncatedMessage : SEMonad Unit (CapRights × Option Data × Bool))
    let srcCap ← NonDetE.returnOk <| maskCap rights srcCap
    let newCap ← (if isMove then NonDetE.returnOk else deriveCap srcSlot) (match capData with
      | some w => updateCapData isMove w srcCap
      | none => srcCap)
    NonDetE.whenE (newCap = .nullCap) <| NonDetE.throwError .illegalOperation
    NonDetE.returnOk <| (if isMove then CnodeInvocation.moveCall else .insertCall) newCap srcSlot destSlot

/-- The spec's Copy/Mint/Move/Mutate branch. -/
def copyBodyA (label : Data) (args : List Data) (excaps : List Cap) (destSlot : CslotPtr) :
    SEMonad Unit CnodeInvocation := do
    let srcIndex ← NonDetE.returnOk <| dataToCptr <| the args[0]?
    let srcDepth ← NonDetE.returnOk <| dataToNat <| the args[1]?
    let args ← NonDetE.returnOk <| args.drop 2
    let srcRootCap ← NonDetE.returnOk <| the excaps[0]?
    ensureEmpty destSlot
    let srcSlot ←
      lookupSourceSlot srcRootCap srcIndex srcDepth
    let srcCap ← NonDetE.liftE <| getCap srcSlot
    NonDetE.whenE (srcCap = .nullCap) <|
      NonDetE.throwError <| .failedLookup true <| .missingCapability srcDepth
    copyRestA label args srcSlot destSlot srcCap

/-- The spec after the target slot lookup. -/
def copyTailA (label : Data) (args : List Data) (excaps : List Cap) (destSlot : CslotPtr) :
    SEMonad Unit CnodeInvocation :=
  if args.length ≥ 2 ∧ excaps.length > 0
        ∧ genInvocationType label ∈ GenInvocationLabels.uptoEnum .cnodeCopy .cnodeMutate then
    copyBodyA label args excaps destSlot
  else if genInvocationType label = .cnodeRevoke then NonDetE.returnOk <| .revokeCall destSlot
  else if genInvocationType label = .cnodeDelete then NonDetE.returnOk <| .deleteCall destSlot
  else if genInvocationType label = .cnodeCancelBadgedSends then do
    let cap ← NonDetE.liftE <| getCap destSlot
    NonDetE.unlessE (hasCancelSendRights cap) <| NonDetE.throwError .illegalOperation
    NonDetE.returnOk <| .cancelBadgedSendsCall cap
  else if genInvocationType label = .cnodeRotate ∧ args.length > 5
          ∧ excaps.length > 1 then
  do
    let pivotNewData ← NonDetE.returnOk <| the args[0]?
    let pivotIndex ← NonDetE.returnOk <| dataToCptr <| the args[1]?
    let pivotDepth ← NonDetE.returnOk <| dataToNat <| the args[2]?
    let srcNewData ← NonDetE.returnOk <| the args[3]?
    let srcIndex ← NonDetE.returnOk <| dataToCptr <| the args[4]?
    let srcDepth ← NonDetE.returnOk <| dataToNat <| the args[5]?
    let pivotRootCap ← NonDetE.returnOk <| the excaps[0]?
    let srcRootCap ← NonDetE.returnOk <| the excaps[1]?

    let srcSlot ← lookupSourceSlot srcRootCap srcIndex srcDepth
    let pivotSlot ← lookupPivotSlot pivotRootCap pivotIndex pivotDepth

    NonDetE.whenE (pivotSlot = srcSlot ∨ pivotSlot = destSlot) <|
      NonDetE.throwError .illegalOperation

    NonDetE.unlessE (srcSlot = destSlot) <| ensureEmpty destSlot

    let srcCap ← NonDetE.liftE <| getCap srcSlot
    NonDetE.whenE (srcCap = .nullCap) <|
      NonDetE.throwError <| .failedLookup true <| .missingCapability srcDepth

    let pivotCap ← NonDetE.liftE <| getCap pivotSlot
    NonDetE.whenE (pivotCap = .nullCap) <|
      NonDetE.throwError <| .failedLookup false <| .missingCapability pivotDepth

    let newSrcCap ← NonDetE.returnOk <| updateCapData true srcNewData srcCap
    let newPivotCap ← NonDetE.returnOk <| updateCapData true pivotNewData pivotCap

    NonDetE.whenE (newSrcCap = .nullCap) <| NonDetE.throwError .illegalOperation
    NonDetE.whenE (newPivotCap = .nullCap) <| NonDetE.throwError .illegalOperation

    NonDetE.returnOk <| .rotateCall newSrcCap newPivotCap srcSlot pivotSlot destSlot
  else
    NonDetE.throwError .truncatedMessage

theorem cnodeDecode_eqA (label : Data) (args : List Data) (cap : Cap) (excaps : List Cap) :
    decodeCnodeInvocation (Z := Unit) label args cap excaps = (do
      NonDetE.unlessE (genInvocationType label ∈ GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate) <|
        NonDetE.throwError .illegalOperation
      NonDetE.whenE (args.length < 2) (NonDetE.throwError .truncatedMessage)
      let index ← NonDetE.returnOk <| dataToCptr <| the args[0]?
      let bits ← NonDetE.returnOk <| dataToNat <| the args[1]?
      let args ← NonDetE.returnOk <| args.drop 2
      let destSlot ← lookupTargetSlot cap index bits
      copyTailA label args excaps destSlot) := rfl

/-! ## Computing the pieces -/

/-- The spec's outcome after the new cap: an error, `IllegalOperation` for
a null cap, or the insert/move invocation. -/
def finishResA (mv : Bool) (srcSlot destSlot : CslotPtr) : Except SyscallError Cap →
    Except SyscallError CnodeInvocation
  | .error e => .error e
  | .ok nc => if nc = Cap.nullCap then .error .illegalOperation
      else .ok ((if mv then CnodeInvocation.moveCall else .insertCall) nc srcSlot destSlot)

theorem run_finishA (m : SEMonad Unit Cap) (mv : Bool) (srcSlot destSlot : CslotPtr) (σ : State Unit)
    {r' : Except SyscallError Cap} (hm : m.run σ = ({(r', σ)}, False)) :
    (do
      let newCap ← m
      NonDetE.whenE (newCap = Cap.nullCap) <| NonDetE.throwError .illegalOperation
      NonDetE.returnOk <| (if mv then CnodeInvocation.moveCall else .insertCall) newCap srcSlot destSlot :
        SEMonad Unit CnodeInvocation).run σ =
      ({(finishResA mv srcSlot destSlot r', σ)}, False) := by
  cases r' with
  | error e => rw [run_bind_errorA hm]; rfl
  | ok nc =>
    rw [run_bind_okA hm]
    by_cases hn : nc = .nullCap
    · simp only [NonDetE.whenE, hn, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]
      simp [finishResA]
    · simp only [NonDetE.whenE, hn, ↓reduceIte, ndE_pure_bindA]
      simp [finishResA, hn]

section
variable (label : Data) (srcSlot destSlot : CslotPtr) (srcCap : Cap) (σ : State Unit)

theorem copyRest_copyA (hgt : genInvocationType label = .cnodeCopy) (w : Data) (rest : List Data)
    {r' : Except SyscallError Cap}
    (hd : (deriveCap (Z := Unit) srcSlot (maskCap (dataToRights w) srcCap)).run σ = ({(r', σ)}, False)) :
    (copyRestA label (w :: rest) srcSlot destSlot srcCap).run σ =
      ({(finishResA false srcSlot destSlot r', σ)}, False) := by
  unfold copyRestA
  simp only [hgt, NonDetE.returnOk, ndE_pure_bindA]
  exact run_finishA _ false _ _ σ hd

theorem copyRest_mintA (hgt : genInvocationType label = .cnodeMint) (w d : Data) (rest : List Data)
    {r' : Except SyscallError Cap}
    (hd : (deriveCap (Z := Unit) srcSlot (updateCapData false d (maskCap (dataToRights w) srcCap))).run σ =
      ({(r', σ)}, False)) :
    (copyRestA label (w :: d :: rest) srcSlot destSlot srcCap).run σ =
      ({(finishResA false srcSlot destSlot r', σ)}, False) := by
  unfold copyRestA
  simp only [hgt, NonDetE.returnOk, ndE_pure_bindA]
  exact run_finishA _ false _ _ σ hd

theorem copyRest_moveA (hgt : genInvocationType label = .cnodeMove) (args : List Data) :
    (copyRestA label args srcSlot destSlot srcCap).run σ =
      ({(finishResA true srcSlot destSlot (.ok (maskCap allRights srcCap)), σ)}, False) := by
  unfold copyRestA
  simp only [hgt, NonDetE.returnOk, ndE_pure_bindA, ↓reduceIte]
  by_cases hn : maskCap allRights srcCap = Cap.nullCap
  · simp only [NonDetE.whenE, hn, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; simp [finishResA]
  · simp only [NonDetE.whenE, hn, ↓reduceIte, ndE_pure_bindA]; simp [finishResA, hn]

theorem copyRest_mutateA (hgt : genInvocationType label = .cnodeMutate) (d : Data) (rest : List Data) :
    (copyRestA label (d :: rest) srcSlot destSlot srcCap).run σ =
      ({(finishResA true srcSlot destSlot (.ok (updateCapData true d (maskCap allRights srcCap))), σ)}, False) := by
  unfold copyRestA
  simp only [hgt, NonDetE.returnOk, ndE_pure_bindA, ↓reduceIte]
  by_cases hn : updateCapData true d (maskCap allRights srcCap) = Cap.nullCap
  · simp only [NonDetE.whenE, hn, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; simp [finishResA]
  · simp only [NonDetE.whenE, hn, ↓reduceIte, ndE_pure_bindA]; simp [finishResA, hn]

theorem copyRest_truncA (args : List Data)
    (h : (genInvocationType label = .cnodeCopy ∧ args = []) ∨
      (genInvocationType label = .cnodeMint ∧ args.length < 2) ∨
      (genInvocationType label = .cnodeMutate ∧ args = [])) :
    (copyRestA label args srcSlot destSlot srcCap).run σ = ({(.error .truncatedMessage, σ)}, False) := by
  unfold copyRestA
  rcases h with ⟨hg, rfl⟩ | ⟨hg, hl⟩ | ⟨hg, rfl⟩
  · simp only [hg, NonDetE.throwError, ndE_throw_bindA]; rfl
  · match args, hl with
    | [], _ => simp only [hg, NonDetE.throwError, ndE_throw_bindA]; rfl
    | [_], _ => simp only [hg, NonDetE.throwError, ndE_throw_bindA]; rfl
  · simp only [hg, NonDetE.throwError, ndE_throw_bindA]; rfl

end

/-! ## Labels -/

/-- The four labels this file covers. -/
def IsCopyLabelA (g : GenInvocationLabels) : Prop :=
  g = .cnodeCopy ∨ g = .cnodeMint ∨ g = .cnodeMove ∨ g = .cnodeMutate

theorem IsCopyLabelA.facts {g : GenInvocationLabels} (h : IsCopyLabelA g) :
    g ∈ GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate ∧
    g ∈ GenInvocationLabels.uptoEnum .cnodeCopy .cnodeMutate ∧
    g ≠ .cnodeRevoke ∧ g ≠ .cnodeDelete ∧ g ≠ .cnodeCancelBadgedSends ∧ g ≠ .cnodeRotate := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-! ## The prefix and the branch -/

section
variable (label : Data) (cap : Cap) (excaps : List Cap) (σ : State Unit)

theorem decode_shortA (h1 : genInvocationType label ∈ GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate)
    (args : List Data) (hl : args.length < 2) :
    (decodeCnodeInvocation (Z := Unit) label args cap excaps).run σ = ({(.error .truncatedMessage, σ)}, False) := by
  rw [cnodeDecode_eqA]
  simp only [NonDetE.unlessE, h1, ↓reduceIte, ndE_pure_bindA, NonDetE.whenE, hl, NonDetE.throwError,
    ndE_throw_bindA]
  rfl

theorem decode_lookupA (h1 : genInvocationType label ∈ GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate)
    (x0 x1 : Data) (rest : List Data) :
    decodeCnodeInvocation (Z := Unit) label (x0 :: x1 :: rest) cap excaps =
      (lookupTargetSlot cap (dataToCptr x0) (dataToNat x1) >>= fun d => copyTailA label rest excaps d) := by
  rw [cnodeDecode_eqA]
  simp [NonDetE.unlessE, h1, NonDetE.whenE, NonDetE.returnOk, the]

theorem copyTail_shortA (hg : IsCopyLabelA (genInvocationType label)) (args : List Data) (d : CslotPtr)
    (h : ¬ (args.length ≥ 2 ∧ excaps.length > 0)) :
    copyTailA label args excaps d = NonDetE.throwError .truncatedMessage := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := hg.facts
  unfold copyTailA
  have : ¬ (args.length ≥ 2 ∧ excaps.length > 0 ∧
      genInvocationType label ∈ GenInvocationLabels.uptoEnum .cnodeCopy .cnodeMutate) :=
    fun ⟨a, b, _⟩ => h ⟨a, b⟩
  simp only [this, h3, h4, h5, false_and, ↓reduceIte, h6]

theorem copyTail_bodyA (hg : IsCopyLabelA (genInvocationType label)) (y0 y1 : Data) (rest : List Data)
    (a0 : Cap) (erest : List Cap) (d : CslotPtr) :
    copyTailA label (y0 :: y1 :: rest) (a0 :: erest) d = (do
      ensureEmpty d
      let srcSlot ← lookupSourceSlot a0 (dataToCptr y0) (dataToNat y1)
      let srcCap ← NonDetE.liftE <| getCap srcSlot
      NonDetE.whenE (srcCap = .nullCap) <|
        NonDetE.throwError <| .failedLookup true <| .missingCapability (dataToNat y1)
      copyRestA label rest srcSlot d srcCap) := by
  obtain ⟨-, h2, -⟩ := hg.facts
  unfold copyTailA copyBodyA
  simp [h2, NonDetE.returnOk, the]

end

theorem ensureEmpty_runA (sl : CslotPtr) (σ : State Unit) {c : Cap} (hc : getCap (Z := Unit) sl σ = ({(c, σ)}, False)) :
    (ensureEmpty (Z := Unit) sl).run σ =
      ({(if c = .nullCap then .ok () else .error .deleteFirst, σ)}, False) := by
  unfold ensureEmpty
  rw [run_bind_okA (run_liftEA hc)]
  by_cases h : c = .nullCap
  · simp only [NonDetE.whenE, h, ne_eq, not_true_eq_false, ↓reduceIte]; rfl
  · simp only [NonDetE.whenE, h, ne_eq, not_false_eq_true, ↓reduceIte]; rfl


theorem decode_illegalA (label : Data) (args : List Data) (cap : Cap) (excaps : List Cap) (σ : State Unit)
    (h1 : genInvocationType label ∉ GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate) :
    (decodeCnodeInvocation (Z := Unit) label args cap excaps).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  rw [cnodeDecode_eqA]
  simp only [NonDetE.unlessE, h1, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]
  rfl

end

end Fl4ProofsA64.P3
