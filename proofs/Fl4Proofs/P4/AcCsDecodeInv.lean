/-
P4 (DESIGN.md §9), S2a, AArch64: **`decodeCnodeInvocation` yields authorised invocations** (l4v
`decode_cnode_invocation_authorised`): from a CNode cap of the subject's label and extra caps held in slots of the
subject's objects, an insert / move / rotate invocation it returns satisfies `CnodeAuth`, and decoding leaves the state
alone.

Premises (the syscall layer, S3, supplies them): the invoked cap is a CNode cap whose object has the subject's label (it was
found through the subject's CSpace); each extra cap is held in a slot of an object of the subject's label
(`lookupExtraCaps`). No other premises.
-/
import Fl4Proofs.P4.AcCsInv

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-! ## Bind lemmas for the decode steps (ok outcomes only) -/

theorem bindE_ret {ε α β : Type} {σ : State Z} {a : α} {f : α → NonDetE (State Z) ε β} {y : Except ε β × State Z}
    (h : y ∈ ((NonDetE.returnOk a >>= f : NonDetE (State Z) ε β) σ).1) : y ∈ ((f a) σ).1 := by
  rcases bindE_mem h with ⟨a', s', h1, h2⟩ | ⟨e, s', h1, h2⟩
  · have := returnOkE_mem h1
    simp at this
    obtain ⟨rfl, rfl⟩ := this
    exact h2
  · have := returnOkE_mem h1
    simp at this

theorem bindE_when {ε β : Type} {σ : State Z} {P : Prop} [Decidable P] {e : ε}
    {f : Unit → NonDetE (State Z) ε β} {b : β} {s' : State Z}
    (h : (Except.ok b, s') ∈ ((NonDetE.whenE P (NonDetE.throwError e) >>= f : NonDetE (State Z) ε β) σ).1) :
    ¬ P ∧ (Except.ok b, s') ∈ ((f ()) σ).1 := by
  rcases bindE_mem h with ⟨a', s1, h1, h2⟩ | ⟨e', s1, h1, h2⟩
  · obtain ⟨hP, rfl⟩ := whenE_throw_ok h1
    exact ⟨hP, h2⟩
  · simp at h2

theorem bindE_unless {ε β : Type} {σ : State Z} {P : Prop} [Decidable P] {e : ε}
    {f : Unit → NonDetE (State Z) ε β} {b : β} {s' : State Z}
    (h : (Except.ok b, s') ∈ ((NonDetE.unlessE P (NonDetE.throwError e) >>= f : NonDetE (State Z) ε β) σ).1) :
    P ∧ (Except.ok b, s') ∈ ((f ()) σ).1 := by
  rcases bindE_mem h with ⟨a', s1, h1, h2⟩ | ⟨e', s1, h1, h2⟩
  · unfold NonDetE.unlessE at h1
    by_cases hP : P
    · rw [if_pos hP] at h1
      have := returnOkE_mem h1
      simp at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨hP, h2⟩
    · rw [if_neg hP] at h1
      have := throwE_mem h1
      simp at this
  · simp at h2

theorem bindE_getCap {ε β : Type} {σ : State Z} {p : CslotPtr} {f : Cap → NonDetE (State Z) ε β} {b : β}
    {s' : State Z} (h : (Except.ok b, s') ∈ ((NonDetE.liftE (getCap p) >>= f : NonDetE (State Z) ε β) σ).1) :
    ∃ c, capsOfState σ p = some c ∧ (Except.ok b, s') ∈ ((f c) σ).1 := by
  rcases bindE_mem h with ⟨a', s1, h1, h2⟩ | ⟨e', s1, h1, h2⟩
  · obtain ⟨c, s2, h3, e3⟩ := liftE_mem h1
    obtain ⟨hc, rfl⟩ := getCap_memC h3
    have e4 : (Except.ok a', s1) = (Except.ok c, s2) := e3
    simp at e4
    obtain ⟨rfl, rfl⟩ := e4
    exact ⟨a', hc, h2⟩
  · simp at h2

theorem bindE_ensureEmpty {β : Type} {σ : State Z} {slot : CslotPtr}
    {f : Unit → NonDetE (State Z) SyscallError β} {b : β}
    {s' : State Z} (h : (Except.ok b, s') ∈ ((ensureEmpty slot >>= f : NonDetE (State Z) SyscallError β) σ).1) :
    (Except.ok b, s') ∈ ((f ()) σ).1 := by
  rcases bindE_mem h with ⟨a', s1, h1, h2⟩ | ⟨e', s1, h1, h2⟩
  · unfold ensureEmpty at h1
    rcases bindE_mem h1 with ⟨a2, s2, h3, h4⟩ | ⟨e2, s2, h3, h4⟩
    · obtain ⟨c, s3, h5, e5⟩ := liftE_mem h3
      obtain ⟨hc, rfl⟩ := getCap_memC h5
      have e6 : (Except.ok a2, s2) = (Except.ok c, s3) := e5
      simp at e6
      obtain ⟨rfl, rfl⟩ := e6
      obtain ⟨-, rfl⟩ := whenE_throw_ok h4
      exact h2
    · simp at h4
  · simp at h2

/-- Slots a lookup returns are in the subject's objects (any root cap whose CNode caps are the subject's). -/
theorem lookupSlotForCnodeOp_owned' {σ : State Z} (hp : PasRefined aag σ) {isSource : Bool} {croot : Cap}
    {ptr : CapRef} {depth : Nat} {slot : CslotPtr} {s' : State Z}
    (hc : ∀ o r g, croot = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (h : (Except.ok slot, s') ∈ ((lookupSlotForCnodeOp isSource croot ptr depth : SEMonad Z CslotPtr) σ).1) :
    s' = σ ∧ aag.objAbs slot.1 = aag.subject := by
  cases croot with
  | cnodeCap o r g => exact lookupSlotForCnodeOp_owned hp ⟨o, r, g, rfl, hc o r g rfl⟩ h
  | _ =>
    exfalso
    unfold lookupSlotForCnodeOp at h
    simp [isCnodeCap] at h
    have := throwE_mem h
    simp at this

theorem bindE_lookup {β : Type} {σ : State Z} (hp : PasRefined aag σ) {isSource : Bool} {croot : Cap}
    {ptr : CapRef} {depth : Nat} {f : CslotPtr → NonDetE (State Z) SyscallError β}
    {b : β} {s' : State Z} (hc : ∀ o r g, croot = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (h : (Except.ok b, s') ∈ ((lookupSlotForCnodeOp isSource croot ptr depth >>= f :
      NonDetE (State Z) SyscallError β) σ).1) :
    ∃ slot, aag.objAbs slot.1 = aag.subject ∧ (Except.ok b, s') ∈ ((f slot) σ).1 := by
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨hs, ho⟩ := lookupSlotForCnodeOp_owned' hp hc h1
    subst hs
    exact ⟨a, ho, h2⟩
  · simp at h2

theorem bindE_throw {ε β : Type} {σ : State Z} {e : ε} {f : β → NonDetE (State Z) ε β} {b : β}
    {s' : State Z} {α : Type} {g : α → NonDetE (State Z) ε β}
    (h : (Except.ok b, s') ∈ ((NonDetE.throwError e >>= g : NonDetE (State Z) ε β) σ).1) : False := by
  rcases bindE_mem h with ⟨a', s1, h1, h2⟩ | ⟨e', s1, h1, h2⟩
  · have := throwE_mem h1
    simp at this
  · simp at h2

theorem the_getElem_mem {α : Type} [Nonempty α] (l : List α) (i : Nat) (h : i < l.length) : the l[i]? ∈ l := by
  rw [List.getElem?_eq_getElem h]
  exact List.getElem_mem h

/-- l4v's `authorised_cnode_inv` for the arms this line covers; revoke, delete and cancel need the target slot to be the subject's. -/
def CnodeAuthOk (aag : PASX L) (σ : State Z) : CnodeInvocation → Prop
  | .insertCall c s d => CnodeAuth aag σ (.insertCall c s d)
  | .moveCall c s d => CnodeAuth aag σ (.moveCall c s d)
  | .rotateCall c1 c2 s1 s2 s3 => CnodeAuth aag σ (.rotateCall c1 c2 s1 s2 s3)
  | .revokeCall d => aag.objAbs d.1 = aag.subject
  | .deleteCall d => aag.objAbs d.1 = aag.subject
  | .cancelBadgedSendsCall c => ∃ s, aag.objAbs s.1 = aag.subject ∧ capsOfState σ s = some c ∧ hasCancelSendRights c

theorem bindE_unlessEmpty {β : Type} {σ : State Z} {P : Prop} [Decidable P] {slot : CslotPtr}
    {f : Unit → NonDetE (State Z) SyscallError β} {b : β} {s' : State Z}
    (h : (Except.ok b, s') ∈ ((NonDetE.unlessE P (ensureEmpty slot) >>= f :
      NonDetE (State Z) SyscallError β) σ).1) : (Except.ok b, s') ∈ ((f ()) σ).1 := by
  unfold NonDetE.unlessE at h
  by_cases hP : P
  · rw [if_pos hP] at h
    exact bindE_ret h
  · rw [if_neg hP] at h
    exact bindE_ensureEmpty h

/-- The tail of the copy / mint / move / mutate branch, once the cap to derive is fixed. -/
theorem decode_tail2 {σ : State Z} {srcSlot destSlot : CslotPtr} {srcCap c : Cap} {isMove : Bool}
    (hs : aag.objAbs srcSlot.1 = aag.subject) (hd : aag.objAbs destSlot.1 = aag.subject)
    (hsc : capsOfState σ srcSlot = some srcCap) (hdm : AuthDerived c srcCap)
    {i : CnodeInvocation} {s' : State Z}
    (h : (Except.ok i, s') ∈ (((if isMove then NonDetE.returnOk else deriveCap srcSlot) c >>= fun newCap => do
        NonDetE.whenE (newCap = .nullCap) <| NonDetE.throwError .illegalOperation
        NonDetE.returnOk <| (if isMove then CnodeInvocation.moveCall else .insertCall) newCap srcSlot destSlot :
        SEMonad Z CnodeInvocation) σ).1) : s' = σ ∧ CnodeAuthOk aag σ i := by
  cases isMove with
  | true =>
    simp only [if_true] at h
    have h2 := bindE_ret h
    obtain ⟨hn, h3⟩ := bindE_when h2
    have := returnOkE_mem h3
    simp at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, CnodeAuth.move _ _ _ hs hd ⟨srcCap, hsc, hdm⟩⟩
  | false =>
    simp only [Bool.false_eq_true, if_false] at h
    rcases bindE_mem h with ⟨nc, s1, h3, h4⟩ | ⟨e, s1, h3, h4⟩
    · obtain ⟨hdv, rfl⟩ := deriveCap_derived h3
      obtain ⟨hn, h5⟩ := bindE_when h4
      have := returnOkE_mem h5
      simp at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨rfl, CnodeAuth.insert _ _ _ hs hd ⟨srcCap, hsc, hdv.trans hdm⟩⟩
    · simp at h4

/-- The tail of the copy / mint / move / mutate branch. -/
theorem decode_tail {σ : State Z} {srcSlot destSlot : CslotPtr} {srcCap : Cap} {rights : CapRights}
    {capData : Option Data} {isMove : Bool} (hs : aag.objAbs srcSlot.1 = aag.subject)
    (hd : aag.objAbs destSlot.1 = aag.subject) (hsc : capsOfState σ srcSlot = some srcCap)
    {i : CnodeInvocation} {s' : State Z}
    (h : (Except.ok i, s') ∈ ((do
        let srcCap' ← NonDetE.returnOk (maskCap rights srcCap)
        let newCap ← (if isMove then NonDetE.returnOk else deriveCap srcSlot) (match capData with
          | some w => updateCapData isMove w srcCap'
          | none => srcCap')
        NonDetE.whenE (newCap = .nullCap) <| NonDetE.throwError .illegalOperation
        NonDetE.returnOk <| (if isMove then CnodeInvocation.moveCall else .insertCall) newCap srcSlot destSlot :
        SEMonad Z CnodeInvocation) σ).1) : s' = σ ∧ CnodeAuthOk aag σ i := by
  have h1 := bindE_ret h
  cases capData with
  | none => exact decode_tail2 hs hd hsc (authDerived_maskCap rights srcCap) h1
  | some w =>
    exact decode_tail2 hs hd hsc ((authDerived_updateCapData isMove w _).trans (authDerived_maskCap rights srcCap)) h1

/-- **`decodeCnodeInvocation` yields an authorised invocation** (module docstring). -/
theorem decodeCnodeInvocation_auth {σ : State Z} (hp : PasRefined aag σ) {label : Data} {args : List Data}
    {cap : Cap} {excaps : List Cap} (hcap : ∀ o r g, cap = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState σ ptr = some c)
    {i : CnodeInvocation} {s' : State Z}
    (h : (Except.ok i, s') ∈ ((decodeCnodeInvocation label args cap excaps : SEMonad Z CnodeInvocation) σ).1) :
    s' = σ ∧ CnodeAuthOk aag σ i := by
  have hroot : ∀ c ∈ excaps, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    intro c hc o r g hcg
    obtain ⟨ptr, hown, hcs⟩ := hex c hc
    subst hcg
    exact hp.cnodeCap_owned hown hcs
  unfold decodeCnodeInvocation at h
  obtain ⟨-, h⟩ := bindE_unless h
  obtain ⟨-, h⟩ := bindE_when h
  have h := bindE_ret h
  have h := bindE_ret h
  have h := bindE_ret h
  obtain ⟨dest, hdest, h⟩ := bindE_lookup hp hcap h
  split_ifs at h with hbig hrev hdel hcan hrot
  · -- copy / mint / move / mutate
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ensureEmpty h
    obtain ⟨src, hsrc, h⟩ := bindE_lookup hp (hroot _ (the_getElem_mem excaps 0 (by have := hbig.2.1; omega))) h
    obtain ⟨srcCap, hsc, h⟩ := bindE_getCap h
    obtain ⟨-, h⟩ := bindE_when h
    rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
    · obtain ⟨rights, capData, isMove⟩ := a
      have hs1 : s1 = σ := by
        generalize genInvocationType label = ty at h1
        generalize List.drop 2 (List.drop 2 args) = al at h1
        rcases al with _ | ⟨w1, _ | ⟨w2, rest⟩⟩ <;> cases ty <;> dsimp only at h1 <;>
          first
          | (have h3 := returnOkE_mem h1; simp at h3; tauto)
          | (have h2 := bindE_ret h1; have h3 := returnOkE_mem h2; simp at h3; tauto)
          | (have h3 := throwE_mem h1; simp at h3)
      subst hs1
      exact decode_tail hsrc hdest hsc h2
    · simp at h2
  · have := returnOkE_mem h
    simp at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, hdest⟩
  · have := returnOkE_mem h
    simp at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, hdest⟩
  · obtain ⟨c, hc, h⟩ := bindE_getCap h
    obtain ⟨hr, h⟩ := bindE_unless h
    have := returnOkE_mem h
    simp at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, dest, hdest, hc, hr⟩
  · -- rotate
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    obtain ⟨src, hsrc, h⟩ := bindE_lookup hp (hroot _ (the_getElem_mem excaps 1 (by have := hrot.2.2; omega))) h
    obtain ⟨piv, hpiv, h⟩ := bindE_lookup hp (hroot _ (the_getElem_mem excaps 0 (by have := hrot.2.2; omega))) h
    obtain ⟨hne, h⟩ := bindE_when h
    have h := bindE_unlessEmpty h
    obtain ⟨srcCap, hsc, h⟩ := bindE_getCap h
    obtain ⟨-, h⟩ := bindE_when h
    obtain ⟨pivCap, hpc, h⟩ := bindE_getCap h
    obtain ⟨-, h⟩ := bindE_when h
    have h := bindE_ret h
    have h := bindE_ret h
    obtain ⟨-, h⟩ := bindE_when h
    obtain ⟨-, h⟩ := bindE_when h
    have := returnOkE_mem h
    simp at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, CnodeAuth.rotate _ _ _ _ _ hsrc hpiv hdest ⟨srcCap, hsc, authDerived_updateCapData _ _ _⟩
      ⟨pivCap, hpc, authDerived_updateCapData _ _ _⟩ (fun e => hne (Or.inl e.symm))⟩
  · have := throwE_mem h
    simp at this

end

end Fl4Proofs.P4
