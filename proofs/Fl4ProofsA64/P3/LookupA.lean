/-
P3 (aarch64, A64-P3 S3 gen 9, ruling 13:20Z item 1): **FL4's CSpace walk refines the AArch64 spec's** — the A64
twin of x86's `P3/Lookup` (`resolve_address_bits_refines`, `lookup_slot_for_cnode_op_refines`), the first piece of
the CNode decode (FL4's `cspace.rs` is architecture-neutral: the A64 extraction differs from x86's only by the
`HighVSpace` arms, which are not CNode caps; `Fl4SpecA64/CSpace` is a near-copy of x86's).

* Bit lists (x86 `CapRel`'s `bitsOf` facts, for `bitsOfA`): `length_bitsOfA`, `bitsOfA_drop`, `bitsOfA_take`,
  `bitsOfA_eq_iff`, `blvA_bitsOfA`, `ofBl_bitsOfA` (below 64 bits), `toBl_bitsOfA`, `toBl_dropA`; one round's
  guard / offset arithmetic (x86 `guard_bits`, `offset_bits`, `offset_list`).
* The spec's monad (x86 `Lookup`'s `nd_*`, `run_bind_*`, over `Fl4SpecA64.State Unit`) and
  `resolve_address_bits'` unfolded (`rab_*A`), `getCap_cnodeA` (one outcome).
* **`resolve_address_bits_refinesA`** (x86 `resolve_address_bits_refines`): for `StateRelA`, `SlotsValidA` (gen 9:
  `JAtZA.cv`), a `CapRelA`-related root with `CapValidA` and a depth `n ≤ 64`, the spec resolving the low `n` bits
  of `cptr` has exactly one outcome, does not fail and keeps the state (`SingleA`), and FL4's result corresponds to it
  (`WalkRelA`: the same slot and bits left, or the corresponding lookup fault `LookupFaultRelA`; a returned slot is a
  slot of a CNode of `th` reached from the root, `CnRefA`).
* **`lookup_slot_for_cnode_op_refinesA`** (x86 `lookup_slot_for_cnode_op_refines`, hence `lookup_source_slot`,
  `lookup_target_slot`, `lookup_pivot_slot`): against l4v `lookup_slot_for_cnode_op` at `to_bl cptr` and `unat
  depth`, errors `SysErrRelA`-related.

Hypotheses (case hypotheses of the lemmas, no named premise): `StateRelA`, `SlotsValidA` (both `JAtZA` fields), the
root cap's `CapRelA` / `CapValidA` (the invoked cap's, from the decode call site). New module; no existing statement
changed.
-/
import Fl4ProofsA64.P3.EmptyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

/-! ## Bit lists -/

@[simp] theorem bitsOfA_zero (x : Nat) : bitsOfA x 0 = [] := rfl
theorem bitsOfA_succ (x n : Nat) : bitsOfA x (n + 1) = x.testBit n :: bitsOfA x n := rfl

@[simp] theorem length_bitsOfA (x n : Nat) : (bitsOfA x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitsOfA_succ, ih]

theorem bitsOfA_eq_nil {x n : Nat} : bitsOfA x n = [] ↔ n = 0 := by
  constructor
  · intro h; have := congrArg List.length h; simpa using this
  · rintro rfl; rfl

theorem getElem_bitsOfA (x n i : Nat) (h : i < (bitsOfA x n).length) :
    (bitsOfA x n)[i] = x.testBit (n - 1 - i) := by
  induction n generalizing i with
  | zero => simp at h
  | succ n ih =>
    cases i with
    | zero => simp [bitsOfA_succ]
    | succ i =>
      simp only [bitsOfA_succ, List.getElem_cons_succ]
      rw [ih]; congr 1; omega

theorem bitsOfA_drop (x : Nat) {k n : Nat} (hk : k ≤ n) : (bitsOfA x n).drop k = bitsOfA x (n - k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [bitsOfA_succ, List.drop_succ_cons]
    rw [ih (by omega)]
    congr 1; omega

theorem bitsOfA_take (x : Nat) {k n : Nat} (hk : k ≤ n) :
    (bitsOfA x n).take k = bitsOfA (x / 2 ^ (n - k)) k := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, getElem_bitsOfA, Nat.testBit_div_two_pow]
    congr 1
    simp at h1 h2
    omega

theorem bitsOfA_eq_iff (x y n : Nat) : bitsOfA x n = bitsOfA y n ↔ x % 2 ^ n = y % 2 ^ n := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases hi : i < n
    · have := congrArg (fun l => l[n - 1 - i]?) h
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at this
      simp only [Option.some.injEq, getElem_bitsOfA] at this
      have e : n - 1 - (n - 1 - i) = i := by omega
      rw [e] at this
      simp [hi, this]
    · simp [hi]
  · intro h
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [getElem_bitsOfA]
      have := congrArg (fun z => z.testBit (n - 1 - i)) h
      simp only [Nat.testBit_mod_two_pow] at this
      simp at h1
      have hlt : n - 1 - i < n := by omega
      simpa [hlt] using this

theorem blvA_bitsOfA (x : Nat) : ∀ n, blvA (bitsOfA x n) = x % 2 ^ n
  | 0 => by simp [blvA, Nat.mod_one]
  | n + 1 => by
    simp only [bitsOfA_succ, blvA, length_bitsOfA, blvA_bitsOfA x n]
    rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with h | h <;> simp [h] <;> omega

/-- A slot index `bitsOfA v r` as a word (x86 `ofBl_bitsOf_eq`, here below 64 bits). -/
theorem ofBl_bitsOfA (x n : Nat) (hn : n ≤ 64) :
    (ofBl (bitsOfA x n) : BitVec 64) = BitVec.ofNat 64 (x % 2 ^ n) := by
  rw [ofBlA_eq (by simpa using hn), blvA_bitsOfA]

theorem toBl_bitsOfA (w : BitVec 64) : toBl w = bitsOfA w.toNat 64 := by
  apply List.ext_getElem
  · simp [toBl]
  · intro i h1 h2
    simp only [toBl, List.getElem_map, List.getElem_reverse, List.getElem_range,
      getElem_bitsOfA, BitVec.getLsbD, List.length_range]

/-- A 64-bit capability pointer resolved to depth `n` (x86 `toBl_drop`). -/
theorem toBl_dropA (w : BitVec 64) (n : Nat) (hn : n ≤ 64) :
    (toBl w).drop (64 - n) = bitsOfA w.toNat n := by
  rw [toBl_bitsOfA, bitsOfA_drop _ (by omega)]
  congr 1; omega

/-! ## One round's arithmetic (x86 `Lookup`) -/

theorem guard_not_prefixA {c n gs guard : Nat} (h : n < gs) : ¬ bitsOfA guard gs <+: bitsOfA c n := by
  intro hp; have := hp.length_le; simp at this; omega

theorem guard_prefix_iffA {c n gs guard : Nat} (h : gs ≤ n) (hg : guard < 2 ^ gs) :
    bitsOfA guard gs <+: bitsOfA c n ↔ c / 2 ^ (n - gs) % 2 ^ gs = guard := by
  rw [List.prefix_iff_eq_take, length_bitsOfA, bitsOfA_take _ h, bitsOfA_eq_iff, Nat.mod_eq_of_lt hg]
  exact eq_comm

theorem guard_bitsA (c n gs : Nat) (h : gs ≤ n) (hn : n ≤ 64) :
    (c >>> ((n - gs) % 64)) &&& (2 ^ gs - 1) = c / 2 ^ (n - gs) % 2 ^ gs := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  by_cases h64 : n - gs = 64
  · have : gs = 0 := by omega
    subst this; simp [Nat.mod_one]
  · have : (n - gs) % 64 = n - gs := Nat.mod_eq_of_lt (by omega)
    rw [this]

theorem offset_bitsA (c n level radix : Nat) (h : level ≤ n) (h1 : 1 ≤ level) (hn : n ≤ 64) :
    (c >>> ((n - level) % 64)) &&& (2 ^ radix - 1) = c / 2 ^ (n - level) % 2 ^ radix := by
  have : (n - level) % 64 = n - level := Nat.mod_eq_of_lt (by omega)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, this]

theorem offset_listA (c n gs radix : Nat) (h : radix + gs ≤ n) :
    ((bitsOfA c n).drop gs).take radix = bitsOfA (c / 2 ^ (n - (radix + gs))) radix := by
  rw [bitsOfA_drop _ (by omega), bitsOfA_take _ (by omega)]
  congr 3; omega

theorem bv_eq_ofNatA (x : U64) : x.bv = BitVec.ofNat 64 x.val := by
  apply BitVec.eq_of_toNat_eq; simp

/-! ## The spec's monad, one outcome at a time (x86 `Lookup`) -/

section
variable {σ α β ε : Type}
@[simp] theorem nd_pure_applyA (a : α) (s : σ) : (pure a : NonDet σ α) s = ({(a, s)}, False) := rfl
@[simp] theorem nd_bind_applyA (m : NonDet σ α) (f : α → NonDet σ β) (s : σ) :
    (m >>= f) s = ({r | ∃ x ∈ (m s).1, r ∈ (f x.1 x.2).1}, (m s).2 ∨ ∃ x ∈ (m s).1, (f x.1 x.2).2) := rfl
theorem nd_pure_bindA (a : α) (f : α → NonDet σ β) : (pure a >>= f) = f a := by
  funext s
  simp only [nd_bind_applyA, nd_pure_applyA, Set.mem_singleton_iff, exists_eq_left, false_or]
  ext <;> simp
theorem nd_bind_singleA {m : NonDet σ α} {s : σ} {a : α} (h : m s = ({(a, s)}, False)) (f : α → NonDet σ β) :
    (m >>= f) s = f a s := by
  simp only [nd_bind_applyA, h, Set.mem_singleton_iff, exists_eq_left, false_or]
  ext <;> simp
theorem nd_bind_singleA' {m : NonDet σ α} {s : σ} {a : α} (h : m s = ({(a, s)}, False))
    (f : α → NonDet σ β) : NonDet.bind m f s = f a s := nd_bind_singleA h f
@[simp] theorem ndE_pure_bindA (a : α) (f : α → NonDetE σ ε β) : (pure a >>= f) = f a := by
  show ExceptT.mk (pure (Except.ok a) >>= ExceptT.bindCont f) = f a
  rw [nd_pure_bindA]; rfl
@[simp] theorem ndE_throw_bindA (e : ε) (f : α → NonDetE σ ε β) : (throw e >>= f) = throw e := by
  show ExceptT.mk (pure (Except.error e) >>= ExceptT.bindCont f) = ExceptT.mk (pure (Except.error e))
  rw [nd_pure_bindA]; rfl

@[simp] theorem run_returnOkA (a : α) (s : σ) :
    (NonDetE.returnOk a : NonDetE σ ε α).run s = ({(.ok a, s)}, False) := rfl

@[simp] theorem run_throwErrorA (e : ε) (s : σ) :
    (NonDetE.throwError e : NonDetE σ ε α).run s = ({(.error e, s)}, False) := rfl

theorem run_bind_okA {m : NonDetE σ ε α} {s : σ} {a : α} (h : m.run s = ({(.ok a, s)}, False))
    (f : α → NonDetE σ ε β) : (m >>= f).run s = (f a).run s := by
  rw [ExceptT.run_bind, nd_bind_singleA h]

theorem run_bind_errorA {m : NonDetE σ ε α} {s : σ} {e : ε} (h : m.run s = ({(.error e, s)}, False))
    (f : α → NonDetE σ ε β) : (m >>= f).run s = ({(.error e, s)}, False) := by
  rw [ExceptT.run_bind, nd_bind_singleA h]; rfl

theorem run_liftEA {m : NonDet σ α} {s : σ} {a : α} (h : m s = ({(a, s)}, False)) :
    (NonDetE.liftE (ε := ε) m).run s = ({(.ok a, s)}, False) := by
  unfold NonDetE.liftE
  rw [ExceptT.run_lift]
  show (m >>= _) s = _
  rw [nd_bind_singleA h]; rfl
end

/-! ## The spec side: `resolve_address_bits'` unfolded -/

section Spec

theorem rab_noncnodeA (a : Cap) (cref : CapRef) (σ : State Unit) (h : isCnodeCap a = false) :
    (resolveAddressBits' (Z := Unit) (a, cref)).run σ = ({(.error .invalidRoot, σ)}, False) := by
  rw [resolveAddressBits']
  cases a <;> simp [isCnodeCap] at h <;> rfl

theorem rab_guardA (oref : ObjRef) (radix : Nat) (guard : List Bool) (cref : CapRef) (σ : State Unit)
    (h0 : radix + guard.length ≠ 0) (hg : ¬ guard <+: cref) :
    (resolveAddressBits' (Z := Unit) (.cnodeCap oref radix guard, cref)).run σ =
      ({(.error (.guardMismatch cref.length guard), σ)}, False) := by
  rw [resolveAddressBits']
  simp only [h0, _root_.dite_false]
  simp [hg, NonDetE.whenE, NonDetE.throwError]

theorem rab_depthA (oref : ObjRef) (radix : Nat) (guard : List Bool) (cref : CapRef) (σ : State Unit)
    (h0 : radix + guard.length ≠ 0) (hg : guard <+: cref) (hd : cref.length < radix + guard.length) :
    (resolveAddressBits' (Z := Unit) (.cnodeCap oref radix guard, cref)).run σ =
      ({(.error (.depthMismatch cref.length (radix + guard.length)), σ)}, False) := by
  rw [resolveAddressBits']
  simp only [h0, _root_.dite_false]
  simp [hg, hd, NonDetE.whenE, NonDetE.throwError]

theorem rab_lastA (oref : ObjRef) (radix : Nat) (guard : List Bool) (cref : CapRef) (σ : State Unit)
    (h0 : radix + guard.length ≠ 0) (hg : guard <+: cref) (hd : ¬ cref.length < radix + guard.length)
    (hr : cref.drop (radix + guard.length) = []) :
    (resolveAddressBits' (Z := Unit) (.cnodeCap oref radix guard, cref)).run σ =
      ({(.ok ((oref, (cref.drop guard.length).take radix), []), σ)}, False) := by
  rw [resolveAddressBits']
  simp only [h0, _root_.dite_false]
  simp [hg, hd, hr, NonDetE.whenE, NonDetE.returnOk]

theorem rab_nextA (oref : ObjRef) (radix : Nat) (guard : List Bool) (cref : CapRef) (σ : State Unit) (c : Cap)
    (h0 : radix + guard.length ≠ 0) (hg : guard <+: cref) (hd : ¬ cref.length < radix + guard.length)
    (hr : cref.drop (radix + guard.length) ≠ [])
    (hget : getCap (Z := Unit) (oref, (cref.drop guard.length).take radix) σ = ({(c, σ)}, False)) :
    (resolveAddressBits' (Z := Unit) (.cnodeCap oref radix guard, cref)).run σ =
      if isCnodeCap c then (resolveAddressBits' (Z := Unit) (c, cref.drop (radix + guard.length))).run σ
      else ({(.ok ((oref, (cref.drop guard.length).take radix), cref.drop (radix + guard.length)), σ)}, False) := by
  rw [resolveAddressBits']
  simp only [h0, _root_.dite_false]
  have h1 : (Except.ok <$> getCap (Z := Unit) (oref, (cref.drop guard.length).take radix) :
      NonDet (State Unit) (Except LookupFailure Cap)) σ = ({(.ok c, σ)}, False) := by
    show (getCap _ >>= _) σ = _
    rw [nd_bind_singleA hget]; rfl
  simp only [hg, hd, hr, not_true_eq_false, ite_false, _root_.dite_false, NonDetE.whenE, NonDetE.returnOk,
    NonDetE.liftE, ExceptT.run_bind, ExceptT.run_lift, ExceptT.run_pure, nd_pure_bindA]
  rw [nd_bind_singleA h1]
  by_cases h : isCnodeCap c = true <;> simp only [h] <;> rfl

/-- `get_cap` of a CNode slot, as its one outcome (x86 `getCap_cnode`; EmptyA's `getCap_cnode_memA` is the
membership form). -/
theorem getCap_cnodeA {σ : State Unit} {p : ObjRef} {r : Nat} {cs : CnodeContents} {idx : List Bool} {a : Cap}
    (hk : σ.kheap p = some (.cnode r cs)) (hwf : wellFormedCnodeN r cs) (ha : cs idx = some a) :
    getCap (Z := Unit) (p, idx) σ = ({(a, σ)}, False) := by
  unfold getCap
  have h1 : getObject (Z := Unit) p σ = ({(.cnode r cs, σ)}, False) := by
    simp [getObject, NonDet.getsThe, readObject, hk, NonDet.assertOpt]; rfl
  show (getObject p >>= _) σ = _
  rw [nd_bind_singleA h1]
  have h2 : (NonDet.assert (wellFormedCnodeN r cs) : NonDet (State Unit) Unit) σ = ({((), σ)}, False) := by
    simp [NonDet.assert, hwf]
  show (NonDet.assert _ >>= _) σ = _
  rw [nd_bind_singleA h2]
  show ((pure cs : NonDet (State Unit) CnodeContents) >>= _) σ = _
  rw [nd_pure_bindA]
  simp [ha, NonDet.assertOpt]; rfl

end Spec

/-! ## The concrete side -/

section Concrete
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem mask_specA (bits : U64) (h : bits.val < 64) :
    cspace.mask bits ⦃ m => m.val = 2 ^ bits.val - 1 ⦄ := by
  unfold cspace.mask
  have : ¬ (bits ≥ 64#u64) := by scalar_tac
  simp only [this, ite_false, lift, bind_ok]
  step*
  have h63 : (bits &&& 63#u64).val = bits.val := by
    have : (bits &&& 63#u64).val = bits.val % 64 := by
      simp; exact Nat.and_two_pow_sub_one_eq_mod bits.val 6
    omega
  have hp : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have hp1 : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
  have hi : i1.val = 2 ^ bits.val := by rw [i1_post, h63]
  simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits, hi]
  omega

theorem slot_index_specA (p i : U64) : obj.Slot.index p i ⦃ sl => sl = slotAddrA (specPtr p) i.bv ⦄ := by
  rw [slotAddrA_sp]
  unfold obj.Slot.index
  simp only [lift, bind_ok, WP.spec_ok, UScalar.eq_equiv_bv_eq]
  simp [layout.cte.SIZE]

end Concrete

/-! ## The walk refines `resolve_address_bits'` -/

/-- Lookup faults (x86 `LookupFaultRel`; FL4's `bits_left` / `bits_found` are `n ≤ 64`, `CapWfA`'s guard size
`< 64`). -/
def LookupFaultRelA : error.LookupFault → LookupFailure → Prop
  | .InvalidRoot, .invalidRoot => True
  | .MissingCapability bl, .missingCapability bl' => bl' = bl.val
  | .DepthMismatch found left, .depthMismatch left' found' => left' = left.val ∧ found' = found.val
  | .GuardMismatch g left gs, .guardMismatch left' g' => left' = left.val ∧ g' = bitsOfA g.val gs.val ∧
      g.val < 2 ^ gs.val ∧ gs.val < 64 ∧ left.val ≤ 64
  | _, _ => False

/-- **Every slot's CNode / thread cap is valid** (`JAtZA.cv`; x86 `SlotsValid`). -/
abbrev SlotsValidA (th : TypedHeapA) (mem : U64 → U64) : Prop := ∀ y, IsSlotA th y → CapValidA th (capAtA mem y)

/-- The spec's `resolve_address_bits'` run from `σ` (x86 `rab`). -/
abbrev rabA (p : Cap × CapRef) (σ : State Unit) := (resolveAddressBits' (Z := Unit) p).run σ

/-- Results of FL4's walk against outcomes of the spec's (x86 `ResRel`). -/
def ResRelA : core.result.Result cspace.Resolved error.LookupFault → Except LookupFailure (CslotPtr × CapRef) → Prop
  | .Ok r, .ok (sl, rest) => r.slot = cslotAddrA sl ∧ r.bits_left.val = rest.length
  | .Err lf, .error lf' => LookupFaultRelA lf lf'
  | _, _ => False

/-- A cap the walk reaches from the root `c0`: the root, or a cap held in a CNode slot of `th` (x86 `RefCap`). -/
def RefCapA (th : TypedHeapA) (mem : U64 → U64) (c0 c : capability.Cap) : Prop :=
  (∃ p r idx, th p = some (.cnode r) ∧ idx.length = r ∧ capAtA mem (cslotAddrA ((specPtr p), idx)) = c) ∨ c = c0

/-- A CNode named by a cap the walk reaches (x86 `CnRef`). -/
def CnRefA (th : TypedHeapA) (mem : U64 → U64) (c0 : capability.Cap) (p : U64) : Prop :=
  ∃ r gs g, RefCapA th mem c0 (.CNode p r gs g)

/-- A slot the walk returns is a slot of a CNode of `th` reached from the root (x86 `SlotOk`). -/
def SlotOkA (th : TypedHeapA) (mem : U64 → U64) (c0 : capability.Cap) :
    Except LookupFailure (CslotPtr × CapRef) → Prop
  | .ok (sl, _) => ∃ p, sl.1 = (specPtr p) ∧ th p = some (.cnode sl.2.length) ∧ CnRefA th mem c0 p
  | .error _ => True

/-- The walk's results against the spec's outcomes (x86 `WalkRel`). -/
def WalkRelA (th : TypedHeapA) (mem : U64 → U64) (c0 : capability.Cap)
    (r : core.result.Result cspace.Resolved error.LookupFault) (e : Except LookupFailure (CslotPtr × CapRef)) :
    Prop :=
  ResRelA r e ∧ SlotOkA th mem c0 e

/-- A spec computation run from `σ` has exactly one outcome, `e`, with `P e`, keeps the state and cannot fail
(x86 `Single`). -/
def SingleA {α : Type} (m : Set (α × State Unit) × Prop) (σ : State Unit) (P : α → Prop) : Prop :=
  ∃ e, m = ({(e, σ)}, False) ∧ P e

/-- The walk's loop invariant (x86 `WalkInv`). -/
def WalkInvA (th : TypedHeapA) (mem : U64 → U64) (σ : State Unit) (cptr : U64) (c0 : capability.Cap)
    (p0 : Cap × CapRef) (x : capability.Cap × U64 × U64) : Prop :=
  RefCapA th mem c0 x.1 ∧ x.2.1.val ≤ 64 ∧ x.2.1.val < x.2.2.val ∧
  ∃ a, CapRelA x.1 a ∧ CapValidA th x.1 ∧ rabA (a, bitsOfA cptr.val x.2.1.val) σ = rabA p0 σ

/-- Slot `bitsOfA v r` of a related CNode (x86 `StateRel.cnode_slot`): the cap there is related and valid. -/
theorem StateRelA.cnode_slotA {th : TypedHeapA} {mem : U64 → U64} {σ : State Unit} (hR : StateRelA th mem σ)
    (hV : SlotsValidA th mem) {p : U64} {r : Nat} (hp : th p = some (.cnode r)) (hr : r ≤ 64) (v : Nat) :
    ∃ cs a, σ.kheap (specPtr p) = some (.cnode r cs) ∧ wellFormedCnodeN r cs ∧ cs (bitsOfA v r) = some a ∧
      CapRelA (capAtA mem (slotAddrA (specPtr p) (BitVec.ofNat 64 (v % 2 ^ r)))) a ∧
      CapValidA th (capAtA mem (slotAddrA (specPtr p) (BitVec.ofNat 64 (v % 2 ^ r)))) := by
  obtain ⟨cs, hk, hwf, hs⟩ := hR.cnode p r hp
  obtain ⟨a, ha, hca⟩ := hs (bitsOfA v r) (by simp)
  rw [ofBl_bitsOfA _ _ hr] at hca
  exact ⟨cs, a, hk, hwf, ha, hca, hV _ ⟨p, Or.inl ⟨r, hp, v % 2 ^ r, Nat.mod_lt _ (by positivity), rfl⟩⟩⟩

section WalkProof
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- One round of the walk (x86 `body_spec`). -/
theorem body_specA (th : TypedHeapA) (s : S) (σ : State Unit) (hR : StateRelA th (L.mem s) σ)
    (hV : SlotsValidA th (L.mem s)) (cptr : U64) (c0 : capability.Cap) (p0 : Cap × CapRef)
    (cap : capability.Cap) (n fuel : U64) (hx : WalkInvA th (L.mem s) σ cptr c0 p0 (cap, n, fuel)) :
    cspace.resolve_address_bits_loop.body st s cptr cap n fuel ⦃ r =>
      match r with
      | .done y => SingleA (rabA p0 σ) σ (WalkRelA th (L.mem s) c0 y)
      | .cont x' => WalkInvA th (L.mem s) σ cptr c0 p0 x' ∧ x'.2.1.val < n.val ⦄ := by
  obtain ⟨hrf, hn, hf, a, ⟨hwf, heq⟩, hcv, hrab⟩ := hx
  simp only at hn hf hrab hcv hwf hrf heq ⊢
  rw [← hrab]
  cases cap
  case CNode ptr radix gs guard =>
    subst heq
    obtain ⟨hr, hgs, hg⟩ := hwf
    obtain ⟨hth, hr0⟩ := hcv
    unfold cspace.resolve_address_bits_loop.body
    have h0 : radix.val + (bitsOfA guard.val gs.val).length ≠ 0 := by simp; omega
    step as ⟨level, hlev⟩
    have hl : level.val = radix.val + gs.val := by
      subst hlev
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits]
      omega
    split
    · exfalso; rename_i h; subst h; simp at hl; omega
    split
    · exfalso; rename_i h; subst h; simp at hf
    step as ⟨fuel1, hf1, hf1'⟩
    step as ⟨i, hi⟩
    step as ⟨shift, hsh, hsh'⟩
    step as ⟨i1, hi1, hi1'⟩
    step with mask_specA as ⟨i2, hi2⟩
    step as ⟨g, hgv, hgv'⟩
    split
    · -- not enough bits for the guard
      rename_i hgn
      simp only [WP.spec_ok]
      have hlt : n.val < gs.val := by scalar_tac
      refine ⟨_, rab_guardA _ _ _ _ _ h0 (guard_not_prefixA hlt), ?_⟩
      simp [WalkRelA, ResRelA, SlotOkA, LookupFaultRelA, hg, hgs, hn]
    have hgsn : gs.val ≤ n.val := by rename_i h; scalar_tac
    have hgval : g.val = cptr.val / 2 ^ (n.val - gs.val) % 2 ^ gs.val := by
      have hiv : i.val = n.val - gs.val := by
        have : n.val < 2 ^ 64 := by scalar_tac
        subst hi
        simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits]
        omega
      have hshv : shift.val = (n.val - gs.val) % 64 := by
        rw [hsh, ← hiv]; simp; exact Nat.and_two_pow_sub_one_eq_mod i.val 6
      rw [hgv]; simp only [UScalar.val_and]; rw [hi1, hi2, hshv]
      exact guard_bitsA _ _ _ hgsn hn
    have hpre : bitsOfA guard.val gs.val <+: bitsOfA cptr.val n.val ↔ g = guard := by
      rw [guard_prefix_iffA hgsn hg, ← hgval, UScalar.eq_equiv]
    split
    · -- guard mismatch
      rename_i hne
      simp only [WP.spec_ok]
      have hne' : g ≠ guard := by simpa using hne
      refine ⟨_, rab_guardA _ _ _ _ _ h0 (fun h => hne' (hpre.1 h)), ?_⟩
      simp [WalkRelA, ResRelA, SlotOkA, LookupFaultRelA, hg, hgs, hn]
    have hp : bitsOfA guard.val gs.val <+: bitsOfA cptr.val n.val :=
      hpre.2 (by rename_i h; exact UScalar.eq_of_val_eq (by simpa using h))
    split
    · -- not enough bits for the level
      rename_i hgt
      simp only [WP.spec_ok]
      have : n.val < level.val := by scalar_tac
      refine ⟨_, rab_depthA _ _ _ _ _ h0 hp (by simp; omega), ?_⟩
      simp [WalkRelA, ResRelA, SlotOkA, LookupFaultRelA, hl]
    have hln : level.val ≤ n.val := by rename_i h; scalar_tac
    step as ⟨i3, hi3, hi3'⟩
    step as ⟨i4, hi4, hi4'⟩
    step as ⟨i5, hi5, hi5'⟩
    step with mask_specA as ⟨i6, hi6⟩
    step as ⟨offset, hoff, hoff'⟩
    step with slot_index_specA as ⟨slot, hslot⟩
    have hofv : offset.val = cptr.val / 2 ^ (n.val - (radix.val + gs.val)) % 2 ^ radix.val := by
      have hi4v : i4.val = (n.val - level.val) % 64 := by
        rw [hi4, ← hi3]; simp; exact Nat.and_two_pow_sub_one_eq_mod _ 6
      rw [hoff]; simp only [UScalar.val_and]; rw [hi5, hi6, hi4v, ← hl]
      exact offset_bitsA _ _ _ _ hln (by omega) hn
    have hoffL : ((bitsOfA cptr.val n.val).drop (bitsOfA guard.val gs.val).length).take radix.val =
        bitsOfA (cptr.val / 2 ^ (n.val - (radix.val + gs.val))) radix.val := by
      rw [length_bitsOfA]; exact offset_listA _ _ _ _ (by omega)
    have hslotN : slot = slotAddrA (specPtr ptr)
        (BitVec.ofNat 64 (cptr.val / 2 ^ (n.val - (radix.val + gs.val)) % 2 ^ radix.val)) := by
      rw [hslot, bv_eq_ofNatA offset, hofv]
    have hslot' : slot = cslotAddrA ((specPtr ptr), bitsOfA (cptr.val / 2 ^ (n.val - (radix.val + gs.val))) radix.val) := by
      rw [hslotN, cslotAddrA, ofBl_bitsOfA _ _ (by omega)]
    split
    · -- all bits resolved
      rename_i heq
      simp only [WP.spec_ok]
      have hnl : n.val = level.val := by rw [heq]
      have hr' : (bitsOfA cptr.val n.val).drop (radix.val + (bitsOfA guard.val gs.val).length) = [] := by
        rw [length_bitsOfA, bitsOfA_drop _ (by omega), bitsOfA_eq_nil]; omega
      refine ⟨_, rab_lastA _ _ _ _ _ h0 hp (by simp; omega) hr', ?_⟩
      simp only [WalkRelA, ResRelA, SlotOkA]; rw [hoffL]
      exact ⟨⟨hslot', by simp⟩, ptr, rfl, by simpa using hth, radix, gs, guard, hrf⟩
    have hlt : level.val < n.val := by
      rename_i h; have : n.val ≠ level.val := fun e => h (UScalar.eq_of_val_eq e); omega
    obtain ⟨cs, a', hk, hwf, hca', hrel, hval⟩ :=
      hR.cnode_slotA hV hth (by omega) (cptr.val / 2 ^ (n.val - (radix.val + gs.val)))
    rw [← hslotN] at hrel hval
    have hget : getCap (Z := Unit) ((specPtr ptr),
        ((bitsOfA cptr.val n.val).drop (bitsOfA guard.val gs.val).length).take radix.val) σ = ({(a', σ)}, False) := by
      rw [hoffL]; exact getCap_cnodeA hk hwf hca'
    have hrest : (bitsOfA cptr.val n.val).drop (radix.val + (bitsOfA guard.val gs.val).length) =
        bitsOfA cptr.val i3.val := by
      rw [length_bitsOfA, bitsOfA_drop _ (by omega), hi3, hl]
    have hnil : (bitsOfA cptr.val n.val).drop (radix.val + (bitsOfA guard.val gs.val).length) ≠ [] := by
      rw [hrest, ne_eq, bitsOfA_eq_nil]; omega
    have hstep := rab_nextA (specPtr ptr) radix.val (bitsOfA guard.val gs.val) (bitsOfA cptr.val n.val) σ a' h0 hp
      (by simp; omega) hnil hget
    rw [hrest, hoffL] at hstep
    have hdone : isCnodeCap a' = false →
        SingleA (rabA (absCapA (.CNode ptr radix gs guard), bitsOfA cptr.val n.val) σ) σ
          (WalkRelA th (L.mem s) c0 (.Ok { slot := slot, bits_left := i3 })) := by
      intro hc
      refine ⟨.ok (((specPtr ptr), bitsOfA (cptr.val / 2 ^ (n.val - (radix.val + gs.val))) radix.val),
        bitsOfA cptr.val i3.val), ?_, ?_⟩
      · show (resolveAddressBits' _).run σ = _
        rw [show absCapA (.CNode ptr radix gs guard) = .cnodeCap (specPtr ptr) radix.val (bitsOfA guard.val gs.val) from rfl,
          hstep, hc]
        rfl
      · exact ⟨⟨hslot', by simp⟩, ptr, rfl, by simpa using hth, radix, gs, guard, hrf⟩
    have hcont : isCnodeCap a' = true → rabA (a', bitsOfA cptr.val i3.val) σ = rabA p0 σ := by
      intro hc
      rw [← hrab]
      show _ = (resolveAddressBits' _).run σ
      rw [show absCapA (.CNode ptr radix gs guard) = .cnodeCap (specPtr ptr) radix.val (bitsOfA guard.val gs.val) from rfl,
        hstep, hc]
      rfl
    rw [capA_eq, bind_ok]
    have ha' := hrel.2
    have hsl : capAtA (L.mem s) (cslotAddrA ((specPtr ptr), bitsOfA (cptr.val / 2 ^ (n.val - (radix.val + gs.val)))
        radix.val)) = capA st s slot := by rw [← hslot']; rfl
    generalize hnx : capA st s slot = next at hsl
    have hnx' : capAtA (L.mem s) slot = next := hnx
    rw [hnx'] at hrel hval ha'
    cases next
    case CNode p' r' gs' g' =>
      simp only [WP.spec_ok]
      exact ⟨⟨Or.inl ⟨ptr, radix.val, _, by simpa using hth, by simp, hsl⟩, show i3.val ≤ 64 by omega,
        show i3.val < fuel1.val by omega, a', hrel, hval, hcont (by rw [← ha']; rfl)⟩, show i3.val < n.val by omega⟩
    all_goals
      simp only [WP.spec_ok]
      exact hdone (by rw [ha'.isCnode_eq]; rfl)
  all_goals
    unfold cspace.resolve_address_bits_loop.body
    simp only [WP.spec_ok]
    exact ⟨_, rab_noncnodeA _ _ _ (by rw [heq.isCnode_eq]; rfl), trivial, trivial⟩

/-- **FL4's `resolve_address_bits` refines l4v `resolve_address_bits'`** (x86 `resolve_address_bits_refines`;
module docstring). -/
theorem resolve_address_bits_refinesA (th : TypedHeapA) (s : S) (σ : State Unit)
    (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s))
    (c : capability.Cap) (a : Cap) (hc : CapRelA c a) (hcv : CapValidA th c)
    (cptr n : U64) (hn : n.val ≤ 64) :
    cspace.resolve_address_bits st s c cptr n ⦃ r =>
      SingleA (rabA (a, bitsOfA cptr.val n.val) σ) σ (WalkRelA th (L.mem s) c r) ⦄ := by
  unfold cspace.resolve_address_bits cspace.resolve_address_bits_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.1.val)
    (inv := WalkInvA th (L.mem s) σ cptr c (a, bitsOfA cptr.val n.val))
  · rintro ⟨c1, n1, f1⟩ hx
    have h := body_specA th s σ hR hV cptr c _ c1 n1 f1 hx
    convert h using 2
    rename_i r; cases r <;> rfl
  · exact ⟨Or.inr rfl, hn, by simp; omega, a, hc, hcv, rfl⟩

end WalkProof

/-! ## `lookup_slot_for_cnode_op` -/

/-- What `lookup_slot_for_cnode_op` makes of the walk's outcome (x86 `cnodeOpOutcome`). -/
def cnodeOpOutcomeA (b : Bool) : Except LookupFailure (CslotPtr × CapRef) → Except SyscallError CslotPtr
  | .ok (sl, []) => .ok sl
  | .ok (_, rem) => .error (.failedLookup b (.depthMismatch rem.length 0))
  | .error lf => .error (.failedLookup b lf)

theorem lsfco_noncnodeA (b : Bool) (croot : Cap) (ptr : CapRef) (depth : Nat) (σ : State Unit)
    (h : isCnodeCap croot = false) :
    (lookupSlotForCnodeOp (Z := Unit) b croot ptr depth).run σ =
      ({(.error (.failedLookup b .invalidRoot), σ)}, False) := by
  unfold lookupSlotForCnodeOp; simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl

theorem lsfco_rangeA (b : Bool) (croot : Cap) (ptr : CapRef) (depth : Nat) (σ : State Unit)
    (h : isCnodeCap croot = true) (hd : depth < 1 ∨ depth > wordBits) :
    (lookupSlotForCnodeOp (Z := Unit) b croot ptr depth).run σ =
      ({(.error (.rangeError 1 (BitVec.ofNat 64 wordBits)), σ)}, False) := by
  unfold lookupSlotForCnodeOp
  simp only [h, NonDetE.whenE, hd, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; rfl

theorem lsfco_walkA (b : Bool) (croot : Cap) (ptr : CapRef) (depth : Nat) (σ : State Unit)
    (h : isCnodeCap croot = true) (hd : ¬ (depth < 1 ∨ depth > wordBits)) {e}
    (hw : (resolveAddressBits' (Z := Unit) (croot, ptr.drop (ptr.length - depth))).run σ = ({(e, σ)}, False)) :
    (lookupSlotForCnodeOp (Z := Unit) b croot ptr depth).run σ = ({(cnodeOpOutcomeA b e, σ)}, False) := by
  unfold lookupSlotForCnodeOp; simp only [h, NonDetE.whenE, hd, ↓reduceIte, ndE_pure_bindA]
  unfold lookupErrorOnFailure NonDetE.handleE NonDetE.returnOk resolveAddressBits
  rw [ndE_pure_bindA]
  have hm : ∃ e', (resolveAddressBits' (Z := Unit) (croot, ptr.drop (ptr.length - depth)) >>= fun __x =>
      match __x.2 with
      | [] => (pure __x.1 : LFMonad Unit CslotPtr)
      | _ => NonDetE.throwError (LookupFailure.depthMismatch __x.2.length 0)).run σ = ({(e', σ)}, False) ∧
      cnodeOpOutcomeA b e = (match e' with | .ok a => .ok a | .error lf => .error (.failedLookup b lf)) := by
    cases e with
    | ok v =>
      obtain ⟨sl, rem⟩ := v
      rw [run_bind_okA hw]
      cases rem with
      | nil => exact ⟨.ok sl, rfl, rfl⟩
      | cons r rs => exact ⟨.error (.depthMismatch (r :: rs).length 0), rfl, rfl⟩
    | error lf => exact ⟨.error lf, run_bind_errorA hw _, rfl⟩
  obtain ⟨e', he', hout⟩ := hm
  rw [ExceptT.run_mk]
  refine (nd_bind_singleA' (a := e') ?_ _).trans ?_
  · exact he'
  · rw [hout]; cases e' <;> rfl

/-- Syscall errors (x86 `SysErrRel`: the cases `lookup_slot_for_cnode_op` and the CNode invocations produce). -/
def SysErrRelA : error.Exc → SyscallError → Prop
  | .Sys (.RangeError mn mx), .rangeError mn' mx' => mn' = mn.bv ∧ mx' = mx.bv
  | .Sys (.FailedLookup src lf), .failedLookup src' lf' => src' = src ∧ LookupFaultRelA lf lf'
  | .Sys .IllegalOperation, .illegalOperation => True
  | .Sys .AlignmentError, .alignmentError => True
  | .Sys (.InvalidArgument n), .invalidArgument n' => n' = n.val
  | .Sys (.NotEnoughMemory b), .notEnoughMemory b' => b' = b.bv
  | .Sys .TruncatedMessage, .truncatedMessage => True
  | .Sys .DeleteFirst, .deleteFirst => True
  | .Sys .RevokeFirst, .revokeFirst => True
  | _, _ => False

/-- `lookup_slot_for_cnode_op` results (x86 `SlotResRel`): the slot's address, a slot of a CNode of `th` reached
from the root, or the corresponding syscall error. -/
def SlotResRelA (th : TypedHeapA) (mem : U64 → U64) (root : capability.Cap) :
    core.result.Result obj.Slot error.Exc → Except SyscallError CslotPtr → Prop
  | .Ok sl, .ok sl' => sl = cslotAddrA sl' ∧ ∃ p, sl'.1 = (specPtr p) ∧ th p = some (.cnode sl'.2.length) ∧
      CnRefA th mem root p
  | .Err e, .error e' => SysErrRelA e e'
  | _, _ => False

section LookupProof
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **FL4's `lookup_slot_for_cnode_op` refines l4v `lookup_slot_for_cnode_op`** (x86
`lookup_slot_for_cnode_op_refines`; module docstring). -/
theorem lookup_slot_for_cnode_op_refinesA (th : TypedHeapA) (s : S) (σ : State Unit)
    (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (b : Bool)
    (root : capability.Cap) (a : Cap) (hc : CapRelA root a) (hcv : CapValidA th root)
    (cptr depth : U64) :
    cspace.lookup_slot_for_cnode_op st s b root cptr depth ⦃ r =>
      SingleA ((lookupSlotForCnodeOp (Z := Unit) b a (toBl cptr.bv) depth.val).run σ) σ
        (SlotResRelA th (L.mem s) root r) ⦄ := by
  obtain ⟨hwf, heq⟩ := hc
  unfold cspace.lookup_slot_for_cnode_op
  cases root
  case CNode ptr radix gs guard =>
    subst heq
    have hcn : isCnodeCap (absCapA (.CNode ptr radix gs guard)) = true := rfl
    simp only [bind_ok, ↓reduceIte]
    by_cases h1 : depth < 1#u64
    · simp only [h1, ↓reduceIte, WP.spec_ok]
      refine ⟨_, lsfco_rangeA _ _ _ _ σ hcn (Or.inl (by scalar_tac)), ?_⟩
      simp [SlotResRelA, SysErrRelA, cspace.WORD_BITS, wordBits]
    by_cases h2 : depth > cspace.WORD_BITS
    · simp only [h1, h2, ↓reduceIte, WP.spec_ok]
      refine ⟨_, lsfco_rangeA _ _ _ _ σ hcn (Or.inr ?_), ?_⟩
      · simp [cspace.WORD_BITS] at h2; simp [wordBits]; scalar_tac
      · simp [SlotResRelA, SysErrRelA, cspace.WORD_BITS, wordBits]
    simp only [h1, h2, ↓reduceIte]
    have hd : depth.val ≤ 64 := by simp [cspace.WORD_BITS] at h2; scalar_tac
    have hd' : ¬ (depth.val < 1 ∨ depth.val > wordBits) := by
      simp [wordBits]; constructor
      · scalar_tac
      · omega
    step with resolve_address_bits_refinesA th s σ hR hV _ _ ⟨hwf, rfl⟩ hcv cptr depth hd as ⟨r, hr⟩
    obtain ⟨e, he, hrel, hok⟩ := hr
    have hlen : (toBl cptr.bv).length = 64 := by simp [toBl_bitsOfA]
    rw [lsfco_walkA _ _ _ _ σ hcn hd' (e := e) (by rw [hlen, toBl_dropA _ _ hd]; exact he)]
    cases r with
    | Ok r1 =>
      cases e with
      | error lf => exact hrel.elim
      | ok v =>
        obtain ⟨sl, rest⟩ := v
        obtain ⟨hsl, hbl⟩ := hrel
        by_cases hz : r1.bits_left = 0#u64
        · have hrest : rest = [] := by
            rw [← List.length_eq_zero_iff, ← hbl, hz]; rfl
          subst hrest
          simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact ⟨_, rfl, hsl, hok⟩
        · have hne : (r1.bits_left != 0#u64) = true := by simpa using hz
          simp only [hne, ↓reduceIte, WP.spec_ok]
          cases rest with
          | nil => exact absurd (UScalar.eq_of_val_eq (by simpa using hbl)) hz
          | cons x xs =>
            refine ⟨_, rfl, ?_⟩
            simp [SlotResRelA, SysErrRelA, LookupFaultRelA, cnodeOpOutcomeA, hbl]
    | Err lf =>
      cases e with
      | ok v => exact hrel.elim
      | error lf' =>
        simp only [WP.spec_ok]
        exact ⟨_, rfl, rfl, hrel⟩
  all_goals
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨_, lsfco_noncnodeA _ _ _ _ σ (by rw [heq.isCnode_eq]; rfl), rfl, trivial⟩

end LookupProof

end

end Fl4ProofsA64.P3
