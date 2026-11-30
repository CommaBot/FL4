/-
P3 (aarch64, A64-P3 VS gen 1): **the first VSpace lookup's correspondence** — FL4's `find_asid_raw` / `find_asid`
(`vspace.rs` 229–251; `find_vspace_for_asid` is `find_asid`) against l4v's `vspace_for_asid` / `find_vspace_for_asid`
(`AARCH64/VSpace`), under `VsRelA`. The twin of x86's `find_asid_native_rel` (`P3/VsRel`).

* `specVsA σ a` and **`vspaceForAsid_posA`**: l4v's `vspace_for_asid` of a nonzero ASID, the reader-option binds
  written out (pool of the high bits, entry of the low bits, its `ap_vspace`);
* **`find_asid_rawA`**: for a nonzero 16-bit ASID, FL4's raw lookup errs iff l4v's `vspace_for_asid` is `None`, and
  an `Ok w` is l4v's root untagged (`untagA w`), nonzero, of the kind its tag says (`EntKindA`);
* **`find_asid_findA`** (`find_asid` = `find_vspace_for_asid`): an `Ok w` is l4v's `vspace_for_asid` and a Stage-1
  root (`rootKindAt σ w = stage1`, `Ext/Stage2`); an `Err` is l4v's `None` or a root of another kind (a Stage-2 root
  or a high window: FL4's tag check, which l4v's `find_vspace_for_asid` leaves to `set_vm_root`'s `pt ≠ pt'` and
  `ArmHighVSpace`'s own lookup). The Stage-2 roots' objects are taken from `Stage2CoreA.obj` (`hX`).

No named premise (`hX` is `Stage2CoreA.obj` of the joint relation). No `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.VsRelA
import Mathlib.Tactic.NormNum
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

/-! ## The spec's lookup -/

/-- l4v's `vspace_for_asid` past its `0 < asid` assertion (module docstring). -/
def specVsA (σ : Fl4SpecA64.State Unit) (a : Fl4SpecA64.Asid) : Option Fl4SpecA64.ObjRef :=
  Option.bind (Option.bind (σ.archState.armAsidTable (Fl4SpecA64.asidHighBitsOf a)) fun p =>
    Option.bind (Fl4SpecA64.asidPoolsOf σ p) fun pool => pool (Fl4SpecA64.asidLowBitsOf a)) fun e => some e.apVspace

theorem vspaceForAsid_posA {σ : Fl4SpecA64.State Unit} {a : Fl4SpecA64.Asid} (h : 0 < a) :
    Fl4SpecA64.vspaceForAsid a σ = specVsA σ a := by
  unfold Fl4SpecA64.vspaceForAsid Fl4Spec.Lookup.oassert
  rw [if_pos h]
  rfl

theorem asidPoolsOf_eqA {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {f : Fl4SpecA64.AsidPool}
    (hk : σ.kheap p = some (.archObj (.asidPool f))) : Fl4SpecA64.asidPoolsOf σ p = some f := by
  unfold Fl4SpecA64.asidPoolsOf Fl4SpecA64.aobjsOf Fl4Spec.optMap
  rw [hk] <;> rfl

theorem specVsA_eqA {σ : Fl4SpecA64.State Unit} {a : Fl4SpecA64.Asid} {p : Fl4SpecA64.ObjRef}
    {f : Fl4SpecA64.AsidPool} (ht : σ.archState.armAsidTable (Fl4SpecA64.asidHighBitsOf a) = some p)
    (hk : σ.kheap p = some (.archObj (.asidPool f))) :
    specVsA σ a = Option.bind (f (Fl4SpecA64.asidLowBitsOf a)) fun e => some e.apVspace := by
  unfold specVsA
  rw [ht]
  show Option.bind (Option.bind (Fl4SpecA64.asidPoolsOf σ p) fun pool => pool (Fl4SpecA64.asidLowBitsOf a))
    (fun e => some e.apVspace) = _
  rw [asidPoolsOf_eqA hk] <;> rfl

theorem asidHi_eqA {v : Nat} (hv : v < 65536) :
    Fl4SpecA64.asidHighBitsOf (BitVec.ofNat 16 v) = BitVec.ofNat 7 (v / 512) := by
  apply BitVec.eq_of_toNat_eq
  simp [Fl4SpecA64.asidHighBitsOf, Fl4SpecA64.asidLowBits, Fl4SpecA64.asidLowLen, Fl4SpecA64.asidHighLen,
    Fl4SpecA64.asidRepLen, Fl4SpecA64.asidLen, Fl4SpecA64.ucast, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow] <;> omega

theorem asidLo_eqA {v : Nat} (hv : v < 65536) :
    Fl4SpecA64.asidLowBitsOf (BitVec.ofNat 16 v) = BitVec.ofNat 9 (v % 512) := by
  apply BitVec.eq_of_toNat_eq
  simp [Fl4SpecA64.asidLowBitsOf, Fl4SpecA64.asidLowLen, Fl4SpecA64.asidRepLen, Fl4SpecA64.asidLen,
    Fl4SpecA64.ucast] <;> omega

/-! ## Words -/

theorem optRefA_zero : optRefA 0#u64 = none := by unfold optRefA; rw [if_pos rfl]

theorem optRefA_ne {w : U64} (h : w ≠ 0#u64) : optRefA w = some w.bv := by unfold optRefA; rw [if_neg h]

theorem poolEntA_zero : poolEntA 0#u64 = none := by unfold poolEntA; rw [if_pos rfl]

theorem poolEntA_ne {w : U64} (h : w ≠ 0#u64) : poolEntA w = some (.asidPoolVSpace (untagA w).bv) := by
  unfold poolEntA; rw [if_neg h]

theorem shrA (x k : U64) (d : Nat) (hk : k.val < 64) (hd : 2 ^ k.val = d) :
    ∃ i : U64, x >>> k = ok i ∧ i.val = x.val / d :=
  ⟨_, CapRt.shr_u64_eq x k hk, by
    show (x.bv >>> k.val).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hd] <;> rfl⟩

theorem and_maskA (x : U64) (k : Nat) (K : U64) (hK : K.val = 2 ^ k - 1) : (x &&& K).val = x.val % 2 ^ k := by
  rw [UScalar.val_and, hK, Nat.and_two_pow_sub_one_eq_mod]

theorem and3_valA (w : U64) : (w &&& 3#u64).val = w.val % 4 := and_maskA w 2 _ rfl

theorem tag_iffA (w : U64) : w &&& 3#u64 = 0#u64 ↔ tagA w = 0 := by
  unfold tagA
  constructor
  · intro h
    have := congrArg UScalar.val h
    rw [and3_valA] at this
    exact this.trans rfl
  · intro h
    apply UScalar.eq_of_val_eq
    rw [and3_valA]
    exact h.trans rfl

theorem nat_and_hi2A (n : Nat) (hn : n < 2 ^ 64) : n &&& (2 ^ 64 - 1 - (2 ^ 2 - 1)) = 2 ^ 2 * (n / 2 ^ 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (2 ^ 64 - 1 - (2 ^ 2 - 1) : Nat) = 2 ^ 2 * (2 ^ 62 - 1) by norm_num,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : 2 ≤ i
  · have : i - 2 + 2 = i := by omega
    rw [this]
    by_cases h2 : i < 64
    · simp [h, show i - 2 < 62 by omega]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h, this]
  · simp [h]

/-- A tag-0 entry is its own root. -/
theorem untagA_of {w : U64} (h : tagA w = 0) : untagA w = w := by
  apply UScalar.eq_of_val_eq
  unfold untagA
  rw [UScalar.val_and, show (18446744073709551612#u64 : U64).val = 2 ^ 64 - 1 - (2 ^ 2 - 1) from rfl,
    nat_and_hi2A w.val w.bv.isLt]
  unfold tagA at h
  have e : (2 : Nat) ^ 2 = 4 := rfl
  rw [e]; omega

/-! ## The kinds of roots -/

theorem rootKind_ptA {σ : Fl4SpecA64.State Unit} {r : Fl4SpecA64.ObjRef} {t : Fl4SpecA64.PT}
    (hk : σ.kheap r = some (.archObj (.pageTable t))) : Fl4SpecA64.rootKindAt σ r = .stage1 := by
  simp [Fl4SpecA64.rootKindAt, Fl4SpecA64.extObjAt, hk]

theorem rootKind_s2A {σ : Fl4SpecA64.State Unit} {r : Fl4SpecA64.ObjRef} {es : Fin 1024 → Fl4SpecA64.PTE}
    (hk : σ.kheap r = some (.archObj (.ext (.stage2Root es)))) : Fl4SpecA64.rootKindAt σ r = .stage2 := by
  simp [Fl4SpecA64.rootKindAt, Fl4SpecA64.extObjAt, hk]

theorem rootKind_highA {σ : Fl4SpecA64.State Unit} {r : Fl4SpecA64.ObjRef} {l1 : Fin 512 → Fl4SpecA64.PTE}
    (hk : σ.kheap r = some (.archObj (.ext (.highVSpace l1)))) : Fl4SpecA64.rootKindAt σ r = .high := by
  simp [Fl4SpecA64.rootKindAt, Fl4SpecA64.extObjAt, hk]

/-! ## FL4's lookups -/

/-- What `find_asid_raw`'s result says of l4v's `vspace_for_asid` (module docstring). -/
def RawRelA (Tb : Set U64) (Lv : U64 → Nat) (X Y : Set U64) (σ : Fl4SpecA64.State Unit) (a : Fl4SpecA64.Asid) :
    core.result.Result U64 error.LookupFault → Prop
  | .Ok w => Fl4SpecA64.vspaceForAsid a σ = some (untagA w).bv ∧ w ≠ 0#u64 ∧ EntKindA Tb Lv X Y w
  | .Err _ => Fl4SpecA64.vspaceForAsid a σ = none

/-- What `find_asid`'s (`find_vspace_for_asid`'s) result says of l4v's (module docstring). -/
def FindRelA (σ : Fl4SpecA64.State Unit) (a : Fl4SpecA64.Asid) :
    core.result.Result U64 error.LookupFault → Prop
  | .Ok w => Fl4SpecA64.vspaceForAsid a σ = some w.bv ∧ Fl4SpecA64.rootKindAt σ w.bv = .stage1
  | .Err _ => ∀ p, Fl4SpecA64.vspaceForAsid a σ = some p → Fl4SpecA64.rootKindAt σ p ≠ .stage1

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit}

theorem asidBitsA : vspace.ASID_BITS = 16#u64 := by unfold vspace.ASID_BITS; rfl
theorem asidLowA : vspace.ASID_LOW_BITS = 9#u64 := by unfold vspace.ASID_LOW_BITS; rfl

set_option maxHeartbeats 2000000 in
/-- **`find_asid_raw` against l4v's `vspace_for_asid`** (module docstring). -/
theorem find_asid_rawA {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) {asid : U64}
    (h16 : asid.val < 65536) (h0 : asid ≠ 0#u64) :
    vspace.find_asid_raw st s asid ⦃ r => RawRelA Tb Lv X Y σ (BitVec.ofNat 16 asid.val) r ⦄ := by
  have hpos : (0 : Fl4SpecA64.Asid) < BitVec.ofNat 16 asid.val := by
    have : asid.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
    rw [BitVec.lt_def]
    simp [Fl4SpecA64.asidRepLen, Fl4SpecA64.asidLen]
    omega
  have hspec := vspaceForAsid_posA (σ := σ) hpos
  unfold vspace.find_asid_raw
  obtain ⟨i, ei, vi⟩ := shrA asid 16#u64 65536 (by decide) rfl
  rw [asidBitsA, ei]
  simp only [bind_ok]
  have hi0 : i = 0#u64 := UScalar.eq_of_val_eq (by rw [vi]; exact (Nat.div_eq_of_lt h16).trans rfl)
  subst hi0
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨i1, e1, v1⟩ := shrA asid 9#u64 512 (by decide) rfl
  rw [asidLowA, e1]
  simp only [bind_ok]
  rw [asid_table_eq]
  simp only [bind_ok]
  have hv127 : (i1 &&& 127#u64).val = asid.val / 512 := by
    rw [and_maskA i1 7 _ rfl, v1]
    have e : (2 : Nat) ^ 7 = 128 := rfl
    rw [e]; omega
  have hlt : (i1 &&& 127#u64).val < 128 := by omega
  have ht := hR.table _ hlt
  rw [hv127, ← asidHi_eqA h16] at ht
  obtain ⟨pool, hpool⟩ : ∃ p, L.mem s (atAF (L.ksb s) (i1 &&& 127#u64)) = p := ⟨_, rfl⟩
  have hP0 := hR.tmem _ hlt
  rw [hpool] at ht hP0 ⊢
  by_cases hp : pool = 0#u64
  · rw [if_pos hp]
    refine (WP.spec_ok _).2 ?_
    show Fl4SpecA64.vspaceForAsid _ σ = none
    rw [hspec]
    unfold specVsA
    rw [ht, hp, optRefA_zero] <;> rfl
  · rw [if_neg hp]
    simp only [lift, bind_ok, L.read_eq]
    have hP := hP0 hp
    obtain ⟨f, hk, hf⟩ := hR.pool pool hP
    have hlov : (asid &&& 511#u64).val = asid.val % 512 := by
      rw [and_maskA asid 9 _ rfl] <;> rfl
    have hlo : (asid &&& 511#u64).val < 512 := by omega
    have he := hf _ hlo
    have hkd := hR.kind pool hP _ hlo
    rw [hlov, ← asidLo_eqA h16] at he
    obtain ⟨root, hroot⟩ : ∃ r, L.mem s (peAF pool (asid &&& 511#u64)) = r := ⟨_, rfl⟩
    rw [hroot] at he hkd
    have hs : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ =
        Option.bind (poolEntA root) fun e => some e.apVspace := by
      rw [hspec, specVsA_eqA (by rw [ht, optRefA_ne hp]) hk, he]
    rw [show core.num.U64.wrapping_add pool (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64) =
      peAF pool (asid &&& 511#u64) from rfl, hroot]
    by_cases hr : root = 0#u64
    · rw [if_pos hr]
      refine (WP.spec_ok _).2 ?_
      show Fl4SpecA64.vspaceForAsid _ σ = none
      rw [hs, hr, poolEntA_zero] <;> rfl
    · rw [if_neg hr]
      refine (WP.spec_ok _).2 ⟨?_, hr, hkd⟩
      rw [hs, poolEntA_ne hr] <;> rfl

set_option maxHeartbeats 2000000 in
/-- **`find_asid` (`find_vspace_for_asid`) against l4v's** (module docstring). -/
theorem find_asid_findA {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap r.bv = some (.archObj (.ext (.stage2Root es)))) {asid : U64}
    (h16 : asid.val < 65536) (h0 : asid ≠ 0#u64) :
    vspace.find_asid st s asid ⦃ r => FindRelA σ (BitVec.ofNat 16 asid.val) r ⦄ := by
  unfold vspace.find_asid
  refine WP.spec_bind (find_asid_rawA hR h16 h0) fun r hr => ?_
  rcases r with w | e
  · obtain ⟨hs, hw0, hk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, rtag, rs1]
    split
    · rename_i hne
      have hne' : w &&& 3#u64 ≠ 0#u64 := by simpa using hne
      have ht0 : tagA w ≠ 0 := fun h => hne' ((tag_iffA w).2 h)
      refine (WP.spec_ok _).2 ?_
      show ∀ p, Fl4SpecA64.vspaceForAsid _ σ = some p → Fl4SpecA64.rootKindAt σ p ≠ .stage1
      intro p hp
      rw [hs] at hp
      cases hp
      rcases hk with h | ⟨h, -, -⟩ | ⟨-, hx⟩ | ⟨-, hy⟩
      · exact absurd h hw0
      · exact absurd h ht0
      · obtain ⟨es, hes⟩ := hX _ hx
        rw [rootKind_s2A hes]; decide
      · obtain ⟨l1, hl, -⟩ := hR.high _ hy
        rw [rootKind_highA hl]; decide
    · rename_i hz
      have ht : w &&& 3#u64 = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using hz
      have ht0 : tagA w = 0 := (tag_iffA w).1 ht
      have hu := untagA_of ht0
      refine (WP.spec_ok _).2 ?_
      show Fl4SpecA64.vspaceForAsid _ σ = some w.bv ∧ Fl4SpecA64.rootKindAt σ w.bv = .stage1
      refine ⟨by rw [hs, hu], ?_⟩
      rcases hk with h | ⟨-, hT, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hw0
      · obtain ⟨t, hkt, -⟩ := hR.pt _ hT
        rw [hu] at hkt
        exact rootKind_ptA hkt
      · omega
      · omega
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    refine (WP.spec_ok _).2 ?_
    show ∀ p, Fl4SpecA64.vspaceForAsid _ σ = some p → Fl4SpecA64.rootKindAt σ p ≠ .stage1
    exact fun p hp => by
      have hr' : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none := hr
      rw [hr'] at hp; cases hp

end

end

end Fl4ProofsA64.P3
