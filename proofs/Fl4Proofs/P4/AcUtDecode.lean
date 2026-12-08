/-
P4 (DESIGN.md §9), S2b, AArch64: **the authority and range facts of an accepted untyped decode**
(l4v `decode_untyped_invocation_authorised` + the `range_cover` of `valid_untyped_inv`).

`fl4DecodeUntypedInvocation` on the Untyped cap `untypedCap dev p n f` in `slot`, with an accepted outcome
`retype slot reset p retypeBase newType objSz slots dev`, gives: the state is unchanged; `newType` is not the ASID pool
type; every destination slot is in the CNode object `nodeCap` names, which has the subject's label; and every new object
lies in `p .. p+2^n`.

Premises: `UtValid p n f` (the Untyped cap's alignment, size and free-index bound; derived by `AcInvUtA`); every CNode cap in
`excaps[0]` names an object of the subject's label (the extra caps come from the subject's CSpace, as in S2a's root
premise).
-/
import Fl4Proofs.P4.AcUtArith
import Fl4Proofs.P4.AcUtExt
import Fl4Proofs.P4.AcCsDecodeInv
import Fl4Proofs.P3.UntypedSpec

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

theorem ensureEmpty_state {slot : CslotPtr} {σ : State Unit} {y : Except SyscallError Unit × State Unit}
    (h : y ∈ ((ensureEmpty slot : NonDetE (State Unit) SyscallError Unit) σ).1) : y.2 = σ := by
  unfold ensureEmpty at h
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨c, s2, h3, e3⟩ := liftE_mem h1
    obtain ⟨hc, rfl⟩ := getCap_memC h3
    have e4 : (Except.ok a, s1) = (Except.ok c, s2) := e3
    simp at e4
    obtain ⟨rfl, rfl⟩ := e4
    unfold NonDetE.whenE at h2
    by_cases hP : a ≠ Cap.nullCap
    · rw [if_pos hP] at h2
      have := throwE_mem h2
      subst this; rfl
    · rw [if_neg hP] at h2
      have := returnOkE_mem h2
      subst this; rfl
  · obtain ⟨c, s2, h3, e3⟩ := liftE_mem h1
    obtain ⟨hc, rfl⟩ := getCap_memC h3
    have e4 : (Except.error e, s1) = (Except.ok c, s2) := e3
    simp at e4

theorem mapMEx_ensureEmpty_state : ∀ (l : List CslotPtr) {σ : State Unit} {y : Except SyscallError Unit × State Unit},
    y ∈ ((NonDetE.mapMEx ensureEmpty l : NonDetE (State Unit) SyscallError Unit) σ).1 → y.2 = σ
  | [], σ, y, h => by
    have := returnOkE_mem h
    subst this; rfl
  | a :: l, σ, y, h => by
    unfold NonDetE.mapMEx at h
    rcases bindE_mem h with ⟨b, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
    · have := ensureEmpty_state h1
      simp only at this
      subst this
      exact mapMEx_ensureEmpty_state l h2
    · have := ensureEmpty_state h1
      simp only at this
      subst this
      subst h2; rfl

theorem bindE_mapMEx_ensureEmpty {β : Type} {σ : State Unit} {l : List CslotPtr} {f : Unit → NonDetE (State Unit) SyscallError β}
    {b : β} {s' : State Unit}
    (h : (Except.ok b, s') ∈ ((NonDetE.mapMEx ensureEmpty l >>= f : NonDetE (State Unit) SyscallError β) σ).1) :
    (Except.ok b, s') ∈ ((f ()) σ).1 := by
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · have := mapMEx_ensureEmpty_state l h1
    simp only at this
    subst this
    exact h2
  · simp at h2

theorem bindE_toType {β : Type} {σ : State Unit} {x : Data} {f : ApiObjectType → NonDetE (State Unit) SyscallError β} {b : β}
    {s' : State Unit}
    (h : (Except.ok b, s') ∈ ((dataToObjType x >>= f : NonDetE (State Unit) SyscallError β) σ).1) :
    ∃ t, Fl4Proofs.P3.objTypeOf x.toNat = some t ∧ (Except.ok b, s') ∈ ((f t) σ).1 := by
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · have e1 := Fl4Proofs.P3.dataToObjType_run x σ
    have h1' : (Except.ok a, s1) ∈ ((dataToObjType (Z := Unit) x).run σ).1 := h1
    rw [e1] at h1'
    cases hx : Fl4Proofs.P3.objTypeOf x.toNat with
    | none => simp [hx] at h1'
    | some t =>
      simp [hx] at h1'
      obtain ⟨rfl, rfl⟩ := h1'
      exact ⟨_, rfl, h2⟩
  · simp at h2

theorem bindE_constOnFailure {β : Type} {σ : State Unit} {sl : CslotPtr} {f : Bool → NonDetE (State Unit) SyscallError β} {b : β}
    {s' : State Unit}
    (h : (Except.ok b, s') ∈ ((NonDetE.liftE (constOnFailure false
      (do ensureNoChildren sl; NonDetE.returnOk true : SEMonad Unit Bool)) >>= f : NonDetE (State Unit) SyscallError β) σ).1) :
    ∃ r, (Except.ok b, s') ∈ ((f r) σ).1 := by
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨c, s2, h3, e3⟩ := liftE_mem h1
    have e1 := Fl4Proofs.P3.constOnFailure_run σ sl
    rw [e1] at h3
    have h3' : (c, s2) = (decide (¬ ∃ x, σ.cdt x = some sl), σ) := h3
    have e4 : (Except.ok a, s1) = (Except.ok c, s2) := e3
    simp at e4
    obtain ⟨rfl, rfl⟩ := e4
    have := Prod.mk.inj h3'
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨_, h2⟩
  · simp at h2

theorem objTypeOfA_ne_asidPool {n : Nat} {t : ApiObjectType} (h : Fl4Proofs.P3.objTypeOf n = some t) :
    t ≠ .archObject .asidPoolObj := by
  intro ht
  subst ht
  by_cases hn1 : n = 1
  · subst hn1; simp [Fl4Proofs.P3.objTypeOf, archDataToObjType] at h
  · have hn := (Fl4Proofs.P3.objTypeOf_some h hn1 0).1
    interval_cases n <;> simp [Fl4Proofs.P3.objTypeOf, archDataToObjType] at h

theorem extent_ok {p : Word} {n f w ob : Nat} {r : Bool} (hv : UtValid p n f) (hw1 : 1 ≤ w)
    (hmax : w ≤ (((1 : Word) <<< n - BitVec.ofNat 64 (if r = true then 0 else f)) >>> ob).toNat) :
    ∀ k, k < w → ∀ o : Word,
      (ptrAdd (alignUp (p + BitVec.ofNat 64 (if r = true then 0 else f)) ob) (k * 2 ^ ob)).toNat ≤ o.toNat →
      o.toNat < (ptrAdd (alignUp (p + BitVec.ofNat 64 (if r = true then 0 else f)) ob) (k * 2 ^ ob)).toNat + 2 ^ ob →
      p.toNat ≤ o.toNat ∧ o.toNat < p.toNat + 2 ^ n := by
  intro k hk o h1 h2
  have hv' : UtValid p n (if r = true then 0 else f) :=
    ⟨hv.ge3, hv.lt64, hv.aligned, by by_cases hr : r = true <;> simp [hr, hv.fi_le]⟩
  obtain ⟨hob, hlo, hhi⟩ := utRange hv' hw1 hmax
  have hnw := hv.nowrap
  have hk1 : (k + 1) * 2 ^ ob ≤ w * 2 ^ ob := Nat.mul_le_mul_right _ hk
  rw [Nat.add_mul, Nat.one_mul] at hk1
  have hpa : (ptrAdd (alignUp (p + BitVec.ofNat 64 (if r = true then 0 else f)) ob) (k * 2 ^ ob)).toNat =
      (alignUp (p + BitVec.ofNat 64 (if r = true then 0 else f)) ob).toNat + k * 2 ^ ob := by
    unfold ptrAdd
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k * 2 ^ ob < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hpa] at h1 h2
  constructor <;> omega

theorem base_aligned {p : Word} {n f w ob : Nat} {r : Bool} (hv : UtValid p n f) (hw1 : 1 ≤ w)
    (hmax : w ≤ (((1 : Word) <<< n - BitVec.ofNat 64 (if r = true then 0 else f)) >>> ob).toNat) :
    (alignUp (p + BitVec.ofNat 64 (if r = true then 0 else f)) ob).toNat % 2 ^ ob = 0 := by
  have hv' : UtValid p n (if r = true then 0 else f) :=
    ⟨hv.ge3, hv.lt64, hv.aligned, by by_cases hr : r = true <;> simp [hr, hv.fi_le]⟩
  obtain ⟨hob, -, -⟩ := utRange hv' hw1 hmax
  exact alignUp_mod (by have := hv.lt64; omega)

/-- **An accepted untyped decode is authorised** (module docstring). -/
theorem decodeUntyped_ok {σ : State Unit} {label : Data} {args : List Data} {slot : CslotPtr} {dev : Bool} {p : ObjRef}
    {n f : Nat} {excaps : List Cap} {ui : UntypedInvocation} {s' : State Unit} (hp : PasRefined aag σ)
    (hv : UtValid p n f)
    (hroot : ∀ o r g, (the (excaps[0]?)) = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (h : (Except.ok ui, s') ∈ ((fl4DecodeUntypedInvocation label args slot (.untypedCap dev p n f) excaps :
      SEMonad Unit UntypedInvocation) σ).1) :
    s' = σ ∧ ∃ reset retypeBase newType objSz slots,
      ui = .retype slot reset p retypeBase newType objSz slots dev ∧ newType ≠ .archObject .asidPoolObj ∧
      (∀ d ∈ slots, aag.objAbs d.1 = aag.subject) ∧
      (∀ k, k < List.length slots → ∀ o : Word,
        (ptrAdd retypeBase (k * 2 ^ fl4ObjBitsApi newType objSz)).toNat ≤ o.toNat →
        o.toNat < (ptrAdd retypeBase (k * 2 ^ fl4ObjBitsApi newType objSz)).toNat + 2 ^ fl4ObjBitsApi newType objSz →
        p.toNat ≤ o.toNat ∧ o.toNat < p.toNat + 2 ^ n) ∧
      retypeBase.toNat % 2 ^ fl4ObjBitsApi newType objSz = 0 := by
  unfold fl4DecodeUntypedInvocation decodeUntypedInvocationWith at h
  obtain ⟨-, h⟩ := bindE_unless h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨-, h⟩ := bindE_when h
  replace h := bindE_ret h
  obtain ⟨t, ht, h⟩ := bindE_toType h
  replace h := bindE_ret h
  replace h := bindE_ret h
  obtain ⟨-, h⟩ := bindE_unless h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨-, h⟩ := bindE_when h
  replace h := bindE_ret h
  replace h := bindE_ret h
  rcases bindE_mem h with ⟨nc, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · simp at h2
  have hnc : s1 = σ ∧ ∀ o r g, nc = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    by_cases hd : dataToNat (the args[3]?) = 0
    · rw [if_pos hd] at h1
      have := returnOkE_mem h1
      simp at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨rfl, hroot⟩
    · rw [if_neg hd] at h1
      rcases bindE_mem h1 with ⟨sl, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
      · unfold lookupTargetSlot at h3
        obtain ⟨hs2, hown⟩ := lookupSlotForCnodeOp_owned' hp hroot h3
        subst hs2
        obtain ⟨c, s3, h5, e5⟩ := liftE_mem h4
        obtain ⟨hc, rfl⟩ := getCap_memC h5
        have e6 : (Except.ok nc, s1) = (Except.ok c, s3) := e5
        simp at e6
        obtain ⟨rfl, rfl⟩ := e6
        exact ⟨rfl, fun o r g hcn => hp.cnodeCap_owned hown (hcn ▸ hc)⟩
      · simp at h4
  obtain ⟨hs1, hncO⟩ := hnc
  subst hs1
  by_cases hcn : isCnodeCap nc = true
  swap
  · rw [if_neg hcn] at h2
    rcases bindE_mem h2 with ⟨a, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
    · have := throwE_mem h3
      simp at this
    · simp at h4
  rw [if_pos hcn] at h2
  replace h2 := bindE_ret h2
  obtain ⟨o0, r0, g0, hnc0⟩ : ∃ o r g, nc = .cnodeCap o r g := by
    cases nc <;> simp [isCnodeCap] at hcn
    exact ⟨_, _, _, rfl⟩
  have hO := hncO o0 r0 g0 hnc0
  replace h2 := bindE_ret h2
  replace h2 := bindE_ret h2
  replace h2 := bindE_ret h2
  replace h2 := bindE_ret h2
  obtain ⟨-, h2⟩ := bindE_when h2
  obtain ⟨hw1, h2⟩ := bindE_when h2
  obtain ⟨-, h2⟩ := bindE_when h2
  replace h2 := bindE_ret h2
  replace h2 := bindE_ret h2
  replace h2 := bindE_ret h2
  replace h2 := bindE_mapMEx_ensureEmpty h2
  obtain ⟨r, h2⟩ := bindE_constOnFailure h2
  replace h2 := bindE_ret h2
  replace h2 := bindE_ret h2
  replace h2 := bindE_ret h2
  replace h2 := bindE_ret h2
  replace h2 := bindE_ret h2
  obtain ⟨hmax, h2⟩ := bindE_when h2
  replace h2 := bindE_ret h2
  replace h2 := bindE_ret h2
  rcases bindE_mem h2 with ⟨a, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
  swap
  · simp at h4
  have hnot : ¬ (dev = true ∧ ¬isFrameType t = true ∧ t ≠ .untyped) := by
    intro hc
    unfold NonDetE.whenE at h3
    rw [if_pos hc] at h3
    have := throwE_mem h3
    simp at this
  unfold NonDetE.whenE at h3
  rw [if_neg hnot] at h3
  have h3' := returnOkE_mem h3
  simp at h3'
  obtain ⟨-, rfl⟩ := h3'
  have hfin := returnOkE_mem h4
  have hui : ui = _ := (Except.ok.inj (Prod.mk.inj hfin).1)
  have hs' : s' = _ := (Prod.mk.inj hfin).2
  subst hui
  refine ⟨hs', r, _, t, _, _, rfl, objTypeOfA_ne_asidPool ht, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hd
    subst hnc0
    exact hO
  · intro k hk o h1 h2
    have hlen : List.length (List.map (fun cref => (objRefOf nc, cref))
        (List.map (natToCref (bitsOf nc)) (List.range' (dataToNat (the args[4]?))
          (dataToNat (the args[4]?) + dataToNat (the args[5]?) - dataToNat (the args[4]?))))) = dataToNat (the args[5]?) := by
      simp
    rw [hlen] at hk
    have hw1' : 1 ≤ dataToNat (the args[5]?) := by omega
    have hmax' := Nat.not_lt.1 hmax
    exact extent_ok (r := r) hv hw1' hmax' k hk o h1 h2

  · have hlen : List.length (List.map (fun cref => (objRefOf nc, cref))
        (List.map (natToCref (bitsOf nc)) (List.range' (dataToNat (the args[4]?))
          (dataToNat (the args[4]?) + dataToNat (the args[5]?) - dataToNat (the args[4]?))))) = dataToNat (the args[5]?) := by
      simp
    have hw1' : 1 ≤ dataToNat (the args[5]?) := by omega
    exact base_aligned (r := r) hv hw1' (Nat.not_lt.1 hmax)

end

end Fl4Proofs.P4
