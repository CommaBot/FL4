/-
P1 (aarch64, A64-S1A gen 1): **`PlaceA`'s non-user fields at one entry state** (Architect ruling 02:19Z, item 2).

The A64-P3 line's S1b bridges (branch `par/a64-s1b`, `P2/S1bLay.lean`) consume `PlaceA st H OS U Pp s` [J]. Its
non-user fields are `ks`, `slot`, `tslot`, `pool`, `poolNS`; the user fields (`userKs`, `userNt`, `poolU`) are read
at user set `∅` by S1b's `Ub` bridge (S1b gen 6: `PlaceA.nil`), their `Ub` versions are S1b's `UbA` fields.

* **`PlaceNU H OS Pp s`**: the non-user fields **except `ks`** (`slot`, `tslot`, `pool`, `poolNS`), each
  statement **verbatim** S1b's `PlaceA` field (with P2's `InW p n x` spelled out as `p.val ≤ x.val ∧ x.val < p.val +
  n`, its definition in `P2/OwnMap.lean`). The S1b side builds `PlaceA … ∅ Pp s` from it field by field (the three
  user fields are vacuous at `∅`) plus `ks`.
* **`PlaceA.ks` is held** (coordinator, mid-gen): a64 gen 135's `bxi_heapKsOff_false` shows `BXI` at `H.omega` and
  `HeapKsOff` contradict (the kernel-global words are `Ω` words); an x86-shaped `HeapKsOff` awaits the Architect. So
  nothing here combines `HeapKsOff` with `BXI` / `BlkOK`; `ks` stays S1aPlace's `placeA_cases` (`HeapKsOff` as is).
* **`S1aCase st H Cs OS s`**: the record of the entry case facts these fields read (all existing, none new):
  S1aPlace's `SlotPlaced`, `PoolObj` (ruled gen 132), MdbDomQ's `TcbSlotsOS` (`hTS`, ruled gen 109), MdbAsidA's
  `PoolOff` (ruled 2026-11-29 17:09Z).
* **`PoolSet st Pp s`**: the nonzero ASID-table entries of `Pp` (S1aPlace's `vsTy_entries` set at the state's
  block base), so that `EntryInvA.vs` (`vsTy_entries`) and `PlaceA` are stated over the same pool set.
* `atOff_of_off` (every aligned table offset is some `AtOff i`), **`poolNS_of_slotPlaced`** (`poolNS` without
  `OSOK`: a `SlotPlaced` slot is 32-, so 8-aligned, and `PoolW.os` excludes it), **`placeNU_of`** (the four
  fields from `S1aCase`), **`entryNU_of`** (with `SysL` and `BlkOK`: also `EntryInvA.ksw` and `EntryInvA.bxi`).

* **`asW_iff_atAF`**, `asW_set`: a64's `AsW kb` (QueueVsTy) is S1b's `AsidTableW kb` (Architect ruling (a) on gen
  134's finding: `VrOK`'s word set becomes `H.omega ∪ AsW kb`; `PlaceA.ks = HeapKsOff` unchanged by that
  ruling; `ks` then held again, above).
* **`vcH_not_of_words`** (item 1, a stop-first witness): `HeapOK` and `VcTy.obj`'s word clause do not give
  `VcH` (`H v = some (.other 12)`): a 64 KiB `other 16` object at `v` meets both.

Of `SysL ∧ SymL ∧ VcCap ∧ BlkOK` only `SysL.ly.ksw` and `BlkOK.bxi` are read: none of the five `PlaceA` fields
follows from those records at one state (gen 132's table, handoff §136), so each comes from its case fact.

Named premises: none. Case facts: none new (`SlotPlaced`, `PoolObj`, `TcbSlotsOS`, `PoolOff` as ruled).
-/
import Fl4ProofsA64.P1.S1aPlace
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable (st) in
/-- **The entry case facts read by `PlaceA`'s non-user fields** (module docstring; each field an existing ruled
case fact). -/
structure S1aCase (H : Heap) (Cs OS : Set U64) (s : S) : Prop where
  slot : SlotPlaced H OS
  ts : TcbSlotsOS H.tcbs OS
  po : PoolOff st H Cs OS s
  pobj : PoolObj st H s

variable (st) in
/-- **The nonzero ASID-table entries of `Pp`** (S1aPlace's `vsTy_entries` set at the block base of `s`). -/
def PoolSet (Pp : Set U64) (s : S) : Set U64 :=
  {p | p ∈ Pp ∧ ∃ o : U64, 772352 ≤ o.val ∧ o.val < 773376 ∧ o.val % 8 = 0 ∧
    L.mem s (wa (L.ksb s) o) = p ∧ p ≠ 0#u64}

/-- **`PlaceA`'s non-user fields but `ks`** (S1b `P2/S1bLay.lean`, verbatim; `InW` spelled out; `ks` held, module
docstring). -/
structure PlaceNU (H : Heap) (OS Pp : Set U64) (s : S) : Prop where
  slot : ∀ x ∈ OS, x.val % 32 = 0 ∧ ∃ q k, H q = some k ∧ q.val ≤ x.val ∧ x.val + 32 ≤ q.val + 2 ^ k.bits ∧
    (k = .tcb → x.val + 32 ≤ q.val + 224) ∧ (k = .tcb ∨ ∃ z, k = .other z)
  tslot : ∀ t, H t = some .tcb → ∀ i : U64, i.val < 7 → slotIdx t i ∈ OS
  pool : ∀ p ∈ Pp, H p = some (.other 12)
  poolNS : ∀ p ∈ Pp, ∀ x ∈ OS, ¬ (p.val ≤ x.val ∧ x.val < p.val + 4096)

/-- **Every aligned offset of the ASID table is an `AtOff`.** -/
theorem atOff_of_off {o : U64} (h1 : 772352 ≤ o.val) (h2 : o.val < 773376) (h8 : o.val % 8 = 0) :
    ∃ i : U64, AtOff i = o := by
  refine ⟨⟨BitVec.ofNat 64 ((o.val - 772352) / 8)⟩, UScalar.eq_of_val_eq ?_⟩
  have hv : (⟨BitVec.ofNat 64 ((o.val - 772352) / 8)⟩ : U64).val = (o.val - 772352) / 8 := by
    show (BitVec.ofNat 64 _).toNat = _
    simp only [BitVec.toNat_ofNat]; omega
  have hm : ((⟨BitVec.ofNat 64 ((o.val - 772352) / 8)⟩ : U64) &&& 127#u64).val = (o.val - 772352) / 8 := by
    rw [UScalar.val_and, hv, show (127#u64).val = 2 ^ 7 - 1 by simp, Nat.and_two_pow_sub_one_eq_mod]
    omega
  unfold AtOff
  simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq]
  rw [hm]
  simp [U64.size_def, U64.numBits] <;> omega

/-- **`PlaceA.poolNS` from `SlotPlaced`** (no `OSOK`): no `OS` slot starts in a nonzero table entry's pool. -/
theorem poolNS_of_slotPlaced {s : S} (hS : SlotPlaced H OS) (hPO : PoolOff st H Cs OS s) {o : U64}
    (h1 : 772352 ≤ o.val) (h2 : o.val < 773376) (h8 : o.val % 8 = 0) (hne : L.mem s (wa (L.ksb s) o) ≠ 0#u64) :
    ∀ x ∈ OS, ¬ ((L.mem s (wa (L.ksb s) o)).val ≤ x.val ∧ x.val < (L.mem s (wa (L.ksb s) o)).val + 4096) := by
  obtain ⟨i, rfl⟩ := atOff_of_off h1 h2 h8
  intro x hx ⟨a, b⟩
  have hal : Aligned x := by have := (hS x hx).1; unfold Aligned; omega
  exact (PoolOff.word hPO hne hal a b).os x hx ⟨le_refl _, by omega⟩

/-- **`PlaceA`'s non-user fields from the entry case facts**, over the nonzero entries of any pool set. -/
theorem placeNU_of {s : S} (C : S1aCase st H Cs OS s) (Pp : Set U64) : PlaceNU H OS (PoolSet st Pp s) s := by
  refine ⟨C.slot, tslot_of_tcbSlots C.ts, ?_, ?_⟩
  · rintro p ⟨-, o, h1, h2, h8, rfl, hne⟩
    exact pool_of_poolObjO C.pobj h1 h2 h8 hne
  · rintro p ⟨-, o, h1, h2, h8, rfl, hne⟩
    exact poolNS_of_slotPlaced C.slot C.po h1 h2 h8 hne

/-- **The non-user entry facts at one state**: `EntryInvA.ksw` (`SysL`), `EntryInvA.bxi` (`BlkOK`), `EntryInvA.vs`
restricted to the nonzero entries (`vsTy_entries`) and `PlaceNU` over the same pool set. -/
theorem entryNU_of {Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} (B : SysL st H Cs OS ia ie s)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hV : VsTy st (L.ksb s) Pp Tb Lv s) (C : S1aCase st H Cs OS s) :
    (L.ksb s).val + 788736 ≤ 2 ^ 64 ∧
    BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s ∧
    VsTy st (L.ksb s) (PoolSet st Pp s) Tb Lv s ∧ PlaceNU H OS (PoolSet st Pp s) s :=
  ⟨ksw_of_sysL B, hB.bxi, vsTy_entries hV, placeNU_of C Pp⟩

/-! ## The ASID-table words: a64's `AsW` is S1b's `AsidTableW` (Architect ruling: `Ω := H.omega ∪ AsW kb`) -/

/-- **a64's `AsW kb` (QueueVsTy, the aligned offsets 772352..773376 of the block) is S1b's `AsidTableW kb`**
(`P2/S1bUb.lean`: `{b | ∃ hi, hi.val < 128 ∧ b = atAF kb hi}`, VmRootRd's `atAF`). -/
theorem asW_iff_atAF {kb b : U64} : AsW kb b ↔ ∃ hi : U64, hi.val < 128 ∧ b = atAF kb hi := by
  have hm : ∀ hi : U64, hi.val < 128 →
      (wa 772352#u64 (core.num.U64.wrapping_mul hi 8#u64)).val = 772352 + hi.val * 8 := by
    intro hi h
    simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq]
    simp [U64.size_def, U64.numBits]; omega
  constructor
  · rintro ⟨o, h1, h2, h8, rfl⟩
    have hv : (⟨BitVec.ofNat 64 ((o.val - 772352) / 8)⟩ : U64).val = (o.val - 772352) / 8 := by
      show (BitVec.ofNat 64 _).toNat = _
      simp only [BitVec.toNat_ofNat]; omega
    refine ⟨⟨BitVec.ofNat 64 ((o.val - 772352) / 8)⟩, by omega, ?_⟩
    unfold atAF
    congr 1
    apply UScalar.eq_of_val_eq
    rw [hm _ (by omega)]
    omega
  · rintro ⟨hi, h, rfl⟩
    exact ⟨_, by rw [hm hi h]; omega, by rw [hm hi h]; omega, by rw [hm hi h]; omega, rfl⟩

/-- **The set form** of `asW_iff_atAF` (S1b's `AsidTableW kb` unfolded). -/
theorem asW_set (kb : U64) : {b | AsW kb b} = {b | ∃ hi : U64, hi.val < 128 ∧ b = atAF kb hi} :=
  Set.ext fun _ => asW_iff_atAF

/-! ## The a64-owned block facts as a thin bridge (Architect ruling 02:53Z; S1b gen 10 `6115a910a`) -/

variable (st) in
/-- **The kernel-state-block facts owned by the a64 line** (Architect ruling 02:53Z: a64 proves them at boot
and keeps them; S1a only consumes them), each field verbatim its S1b gen-10 target. ([J] in gen 1; since A64-S1A
gen 2 built from a64's `HeapKsOff`, `SlotKs`, `KsU`, `TabOm` by S1aKsBr's `KsBridge.of`, no longer a premise.) A thin bridge premise until a64's
two-region `HeapKsOff`, `slotKs`, `ksU` and the table fact land; it duplicates none of their proofs.
* `ks`, `ksIn` [J] — S1b `PlaceA.ks` / `PlaceA.ksIn` (x86 `JKern.hks` / `hksIn`; a64's restated `HeapKsOff`).
* `slotKs` [J] — S1b `PlaceA.slotKs` (a64's `IrqStApart` widened to offset 0 and the ASID table).
* `ksU` [J] — S1b `UbA.ksU` (user frames untyped-allocated, `UtEnd.heapKsOff` / `KsOffA`).
* `hT` [J] — S1b `omegaUb_eq`'s `hT` (the ASID table a static `other` object of `H`). -/
structure KsBridge (H : Heap) (OS Ub : Set U64) (s : S) : Prop where
  ks : ∀ p k, H p = some k → (∀ z, k ≠ .other z) →
    p.val + 2 ^ k.bits ≤ (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ p.val
  ksIn : ∀ p z, H p = some (.other z) → p.val + 2 ^ z ≤ (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ p.val ∨
    ((L.ksb s).val ≤ p.val ∧ p.val + 2 ^ z ≤ (L.ksb s).val + 223488) ∨
    ((L.ksb s).val + 772352 ≤ p.val ∧ p.val + 2 ^ z ≤ (L.ksb s).val + 773376)
  slotKs : ∀ x ∈ OS, (x.val + 32 ≤ (L.ksb s).val ∨ (L.ksb s).val + 43232 ≤ x.val) ∧
    (x.val + 32 ≤ (L.ksb s).val + 772352 ∨ (L.ksb s).val + 773376 ≤ x.val)
  ksU : ∀ b ∈ Ub, b.val < (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ b.val
  hT : ∀ hi : U64, hi.val < 128 → atAF (L.ksb s) hi ∈ H.omega

/-- **Ruling (a)'s word set collapses under the bridge**: `H.omega ∪ AsW kb = H.omega` (every table word is an `Ω`
word, `hT` via `asW_iff_atAF`). -/
theorem KsBridge.omega_asW {Ub : Set U64} {s : S} (K : KsBridge st H OS Ub s) :
    H.omega ∪ {b | AsW (L.ksb s) b} = H.omega :=
  Set.union_eq_left.2 fun _ hb => by
    obtain ⟨hi, hhi, rfl⟩ := asW_iff_atAF.1 hb
    exact K.hT hi hhi

/-- **`UserKsOff Ub` from the bridge** (S1aPlace's def at the user-frame set: `UbA.ksU`'s shape). -/
theorem KsBridge.userKsOff {Ub : Set U64} {s : S} (K : KsBridge st H OS Ub s) : UserKsOff Ub (L.ksb s) := K.ksU

/-! ## Item 1: `VcH` does not follow from the VCPU typing (stop-first finding, a witness of the heap part) -/

/-- **`VcH` (`∀ v ∈ Vc, H v = some (.other 12)`) is not derivable from `HeapOK` and `VcTy.obj`'s word clause**:
a heap whose only object is a 64 KiB `other 16` object at `v` satisfies `HeapOK` and `VcWords H.omega H.frame v`
(every VCPU word an aligned `Ω` word off `Sg = H.frame`, QueueUnbindB's `VcObj` first conjunct), yet `H v` is not
`other 12`. (The other parts of `VcTy` / `VcOK` / `VcCap` read memory or slot placement, met by zero memory and an
empty or disjoint `OS`.) -/
theorem vcH_not_of_words {v : U64} (hv : v.val % 65536 = 0) (hf : v.val + 65536 ≤ 2 ^ 64) :
    HeapOK (fun p => if p = v then some (.other 16) else none) ∧
    VcWords (Heap.omega (fun p => if p = v then some (.other 16) else none))
      (Heap.frame (fun p => if p = v then some (.other 16) else none)) v ∧
    (fun p => if p = v then some (HKind.other 16) else none) v ≠ some (.other 12) := by
  have hH : ∀ p k, (if p = v then some (HKind.other 16) else none) = some k → p = v ∧ k = .other 16 := by
    intro p k h
    by_cases e : p = v
    · rw [if_pos e] at h; exact ⟨e, (Option.some.inj h).symm⟩
    · rw [if_neg e] at h; cases h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p k h; obtain ⟨rfl, rfl⟩ := hH p k h; simpa [HKind.bits] using hv
  · intro p k h; obtain ⟨rfl, rfl⟩ := hH p k h; simpa [HKind.bits] using hf
  · intro p k h; obtain ⟨rfl, rfl⟩ := hH p k h; simp [HKind.bits]
  · intro p z h; obtain ⟨-, h⟩ := hH p _ h; cases h
  · intro p k q k' h h' hne; exact absurd ((hH p k h).1.trans (hH q k' h').1.symm) hne
  · intro o ho h8
    have hw : (wa v o).val = v.val + o.val := by
      simp only [core.num.U64.wrapping_add_val_eq]; simp [U64.size_def, U64.numBits]; omega
    have hal : Aligned (wa v o) := by unfold Aligned; omega
    refine ⟨hal, ⟨hal, v, .other 16, if_pos rfl, Or.inr (Or.inr (Or.inl ⟨16, rfl⟩)), ?_⟩, ?_⟩
    · unfold InObj; simp only [HKind.bits]; omega
    · rintro ⟨-, p, k, h, hk, -⟩
      obtain ⟨-, rfl⟩ := hH p k h
      rcases hk with h | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
  · simp

end ST
end R
end W7

end

end Fl4ProofsA64.P1
