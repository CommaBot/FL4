/-
P3 (AArch64, A64-P3 CNode wave 1): **finality** — FL4's neighbour test `is_final_capability` (cdt.rs
`is_final_capability_with_cap`) against the spec's `is_final_cap'` (x86 `FinalHyp` / `finalHyp_full`,
`P3/DelRound`).

* **`NeedsFinCA c`**: the caps whose finalisation reads the finality flag: every object cap but a frame (the spec's
  frame finalisation ignores it, `AARCH64/VSpace` `arch_finalise_cap`; FL4 reads it only for the platform's DMA
  retire), and a `Zombie`.
* **`FinStA`**: the state facts used, at one state: the CSpace relation and placement, the converse object coverage
  (`FinCovA`), A64 P1's MDB facts (`MdbLk`, `RngOneA64`, `KindA`, `ClsA`, `ZombiesFinal`), the slot set, and the two
  named premises below.
* **`FinalHypA`**, proved by **`finalHypA`**: at `FinStA`, for a cap that `NeedsFinCA` the neighbour test returns
  `decide (isFinalCap' (absCapA c) σ)`, and a `Zombie` is final (l4v `zombies_final`).

Named premises (Architect ruling of 2026-12-02 18:58Z):

* **[J] `FrBaseApartA`**: no `OS` frame cap shares its base with a non-frame, non-untyped physical cap
  (`RngKeyA`) of an `OS` slot. Producer (Stage 3): boot, S3's `ObjNamedA` / `JointObjectA`, `S1aR2`'s typed-object
  disjointness and the capability operations' frames. It subsumes the entry line's `DevFrDisjA` for finality.
* **[J] `IrqRunA`**: the `IrqHandler i` caps of one IRQ lie in one MDB chain, contiguously (`RngOneA64` for IRQ
  handlers). A P1-MDB / Stage-3 obligation, tracked together with l4v `valid_irq_handlers` (an inactive IRQ has no
  handler cap): the S1A slot discharges it after B2, or the integration if it lands first. It must not survive as a
  top-level premise.
* **[J] `FinCovA`**: the converse object coverage of the frozen heap correspondence; its two fields are, word for
  word, those of the entry line's `SlotHeapCovA th σ` (`P3/SlotCoverageA`, absent on this branch).
-/
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P1.MdbFrUt
import Fl4ProofsA64.P3.FinDefsA
import Fl4ProofsA64.P3.LookupA
import Fl4ProofsA64.P3.EmptyA
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P3.ScSpecA
import Fl4ProofsA64.P1.MdbZF
import Fl4ProofsA64.P1.MdbCovZL

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The caps whose finalisation reads the flag -/

/-- **The caps whose finalisation reads the finality flag, and `Zombie`s** (module docstring; x86 `NeedsFin`). -/
def NeedsFinCA : capability.Cap → Prop
  | .CNode .. | .Thread _ | .Endpoint .. | .Notification .. | .Reply .. | .SchedContext .. | .IrqHandler _
  | .PageTable .. | .Pml4 .. | .Vcpu _ | .Ept .. | .HighVSpace .. | .AsidPool .. | .Zombie .. => True
  | _ => False

/-- A `Zombie` cap. -/
def IsZombieA (c : capability.Cap) : Prop := ∃ p t n, c = .Zombie p t n

/-! ## Range keys by constructor -/

/-- The constructors of `RngKeyA` caps. -/
def keyCtorA : capability.Cap → Bool
  | .Endpoint .. | .Notification .. | .Reply .. | .CNode .. | .Thread _ | .SchedContext .. | .Zombie ..
  | .PageTable .. | .PageDirectory .. | .Pdpt .. | .Pml4 .. | .Vcpu _ | .Ept .. | .AsidPool ..
  | .HighVSpace .. => true
  | _ => false

theorem rngKeyA_iffA (c : capability.Cap) : RngKeyA c ↔ keyCtorA c = true := by
  have h := physA_eq c
  unfold RngKeyA
  cases c <;> simp only [objects.cap_is_physical] at h <;> rw [← okinj h] <;> simp [keyCtorA, isUtA, isFrA]

/-! ## The generic object references of an abstract cap -/

theorem genRefs_keyA {d : capability.Cap} (hk : RngKeyA d) (hw : CapWfA d) :
    genObjRefs (absCapA d) = {GenObjRef.objRef (specPtr (ptrA d))} := by
  have b := ptrA_eq d
  have k := (rngKeyA_iffA d).1 hk
  cases d <;> simp only [keyCtorA, Bool.false_eq_true] at k <;> simp only [CapWfA] at hw <;>
    simp only [capability.Cap.ptr] at b <;> rw [← okinj b] <;>
    simp [genObjRefs, objRefs, capIrqs, capIrqOpt, archCapSetMap, absCapA, aobjRef, ArchCap.acapObj,
      ExtArchCap.objRef, archGenObjRefs]

theorem genRefs_frameA {d : capability.Cap} (hf : isFrA d = true) :
    genObjRefs (absCapA d) = {GenObjRef.objRef (specPtr (ptrA d))} := by
  have b := ptrA_eq d
  cases d <;> simp only [isFrA, Bool.false_eq_true] at hf
  rename_i p sz r dev m ept asid va
  simp only [capability.Cap.ptr] at b
  rw [← okinj b]
  cases ept <;>
    simp [genObjRefs, objRefs, capIrqs, capIrqOpt, archCapSetMap, absCapA, absFrameE, aobjRef, ArchCap.acapObj,
      ExtArchCap.objRef, archGenObjRefs]

theorem genRefs_irqA (i : U64) :
    genObjRefs (absCapA (.IrqHandler i)) = {GenObjRef.iRQRef (BitVec.ofNat 13 i.val)} := by
  have e : capIrqs (absCapA (.IrqHandler i)) = {BitVec.ofNat 13 i.val} := by
    ext x
    show some (BitVec.ofNat 13 i.val) = some x ↔ x = BitVec.ofNat 13 i.val
    exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  have e1 : objRefs (absCapA (.IrqHandler i)) = ∅ := rfl
  have e2 : archGenRefs (absCapA (.IrqHandler i)) = ∅ := rfl
  unfold genObjRefs
  rw [e, e1, e2]
  simp only [Set.image_empty, Set.empty_union, Set.union_empty]
  exact Set.image_singleton

theorem genRefs_noneA {d : capability.Cap} (hk : ¬ RngKeyA d) (hf : isFrA d = false) (hi : ∀ i, d ≠ .IrqHandler i) :
    genObjRefs (absCapA d) = ∅ := by
  rw [rngKeyA_iffA] at hk
  cases d <;> simp only [keyCtorA, isFrA, not_true_eq_false, Bool.true_eq_false] at hk hf <;>
    first
      | exact absurd rfl (hi _)
      | simp [genObjRefs, objRefs, capIrqs, capIrqOpt, archCapSetMap, absCapA, aobjRef, archGenObjRefs]

private theorem inter_singletonA {α : Type} (a : α) (X : Set α) : ({a} : Set α) ∩ X ≠ ∅ ↔ a ∈ X := by
  rw [← Set.nonempty_iff_ne_empty, Set.singleton_inter_nonempty]

/-- The overlap with a cap naming exactly the object `a`. -/
theorem overlap_objA {a : ObjRef} {d : capability.Cap} (hw : CapWfA d) :
    ({GenObjRef.objRef a} : Set GenObjRef) ∩ genObjRefs (absCapA d) ≠ ∅ ↔
      (RngKeyA d ∨ isFrA d = true) ∧ specPtr (ptrA d) = a := by
  rw [inter_singletonA]
  by_cases hk : RngKeyA d
  · rw [genRefs_keyA hk hw, Set.mem_singleton_iff, GenObjRef.objRef.injEq]
    exact ⟨fun e => ⟨Or.inl hk, e.symm⟩, fun e => e.2.symm⟩
  by_cases hf : isFrA d = true
  · rw [genRefs_frameA hf, Set.mem_singleton_iff, GenObjRef.objRef.injEq]
    exact ⟨fun e => ⟨Or.inr hf, e.symm⟩, fun e => e.2.symm⟩
  by_cases hi : ∃ i, d = .IrqHandler i
  · obtain ⟨i, rfl⟩ := hi
    rw [genRefs_irqA]; simp [hk, hf]
  rw [genRefs_noneA hk (by simpa using hf) (fun i e => hi ⟨i, e⟩)]
  simp [hk, hf]

/-- The overlap with an IRQ handler cap. -/
theorem overlap_irqA {i : U64} (hi : CapWfA (.IrqHandler i)) {d : capability.Cap} (hw : CapWfA d) :
    ({GenObjRef.iRQRef (BitVec.ofNat 13 i.val)} : Set GenObjRef) ∩ genObjRefs (absCapA d) ≠ ∅ ↔
      d = .IrqHandler i := by
  rw [inter_singletonA]
  by_cases hk : RngKeyA d
  · rw [genRefs_keyA hk hw]
    refine ⟨fun h => by simp at h, fun h => ?_⟩
    subst h; rw [rngKeyA_iffA] at hk; cases hk
  by_cases hf : isFrA d = true
  · rw [genRefs_frameA hf]
    refine ⟨fun h => by simp at h, fun h => ?_⟩
    subst h; cases hf
  by_cases hd : ∃ j, d = .IrqHandler j
  · obtain ⟨j, rfl⟩ := hd
    rw [genRefs_irqA]
    simp only [Set.mem_singleton_iff, capability.Cap.IrqHandler.injEq]
    have h1 : i.val < 8192 := by
      have : i.val < Fl4SpecA64.fl4IrqCount := hi
      unfold Fl4SpecA64.fl4IrqCount at this; omega
    have h2 : j.val < 8192 := by
      have : j.val < Fl4SpecA64.fl4IrqCount := hw
      unfold Fl4SpecA64.fl4IrqCount at this; omega
    constructor
    · intro e
      have := congrArg BitVec.toNat (GenObjRef.iRQRef.inj e)
      change i.val % 8192 = j.val % 8192 at this
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
      exact (UScalar.eq_of_val_eq this).symm
    · rintro rfl; rfl
  rw [genRefs_noneA hk (by simpa using hf) (fun j e => hd ⟨j, e⟩)]
  exact ⟨fun h => h.elim, fun e => absurd ⟨i, e⟩ hd⟩

/-! ## FL4's `same_object_as` -/

/-- Two caps of one range key kind and class are `same_object_as` each other, `Zombie`s apart. -/
theorem so_keyA {c d : capability.Cap} (hk : RngKeyA c) (hz : ¬ IsZombieA c) (hc : CapWfA c) (hd : CapWfA d)
    (kd : kindA d = kindA c) (cd : clsA d = clsA c) :
    objects.same_object_as c d = ok true ∧ objects.same_object_as d c = ok true := by
  have k := (rngKeyA_iffA c).1 hk
  have e1 := ptrA_of_cls cd
  have e2 := congrArg Prod.snd cd
  simp only [clsA] at e2
  have p1 := ptrA_eq c
  have p2 := ptrA_eq d
  cases c <;> simp only [keyCtorA, Bool.false_eq_true] at k
  case CNode p r g b => exact so_cnode p r g b d kd cd
  case Thread p => exact so_thread p d kd cd
  case Zombie p t n => exact absurd ⟨p, t, n, rfl⟩ hz
  case SchedContext p sb =>
    cases d <;> simp only [kindA] at kd <;> try omega
    rename_i p' sb'
    have s1 := sizeA_eq (.SchedContext p sb)
    have s2 := sizeA_eq (.SchedContext p' sb')
    simp only [objects.cap_size_bits] at s1 s2
    simp only [capability.Cap.ptr] at p1 p2
    rw [← okinj p1, ← okinj p2] at e1
    rw [← okinj s1, ← okinj s2] at e2
    subst e1 e2
    simp [objects.same_object_as, objects.same_region_as]
  case Ept p l m a v =>
    cases d <;> simp only [kindA] at kd <;> try omega
    rename_i p' l' m' a' v'
    simp only [capability.Cap.ptr] at p1 p2
    rw [← okinj p1, ← okinj p2] at e1
    have : l' = l := UScalar.eq_of_val_eq (by rw [hc.1, hd.1])
    subst e1 this
    simp [objects.same_object_as, objects.same_region_as]
  all_goals
    cases d <;> simp only [kindA] at kd <;> try omega
  all_goals
    simp only [capability.Cap.ptr] at p1 p2
    rw [← okinj p1, ← okinj p2] at e1
    subst e1
    simp [objects.same_object_as, objects.same_region_as]

/-- Only a range key cap of the same base is `same_object_as` a range key cap, either way. -/
theorem so_key_falseA {c d : capability.Cap} (hk : RngKeyA c) (h : ¬ (RngKeyA d ∧ ptrA d = ptrA c)) :
    objects.same_object_as d c = ok false ∧ objects.same_object_as c d = ok false := by
  have k := (rngKeyA_iffA c).1 hk
  have p1 := ptrA_eq c
  have p2 := ptrA_eq d
  rw [rngKeyA_iffA] at h
  cases c <;> simp only [keyCtorA, Bool.false_eq_true] at k <;> simp only [capability.Cap.ptr] at p1 <;>
    rw [← okinj p1] at h <;> cases d <;> simp only [capability.Cap.ptr] at p2 <;> (try rw [← okinj p2] at h) <;>
    simp only [keyCtorA, true_and, Bool.false_eq_true, false_and, not_false_eq_true] at h <;>
    first
      | (have h' := Ne.symm h; simp [objects.same_object_as, objects.same_region_as, objects.cap_is_physical, h, h'])
      | simp [objects.same_object_as, objects.same_region_as, objects.cap_is_physical]

/-- Only the IRQ's own handler cap is `same_object_as` an IRQ handler cap, either way. -/
theorem so_irq_falseA {i : U64} {d : capability.Cap} (h : d ≠ .IrqHandler i) :
    objects.same_object_as d (.IrqHandler i) = ok false ∧ objects.same_object_as (.IrqHandler i) d = ok false := by
  cases d <;> simp [objects.same_object_as, objects.same_region_as, objects.cap_is_physical]
  rename_i j
  have : j ≠ i := fun e => h (by rw [e])
  have hv : j.val ≠ i.val := fun e => this (UScalar.eq_of_val_eq e)
  exact ⟨by omega, by omega⟩

theorem so_irqA (i : U64) : objects.same_object_as (.IrqHandler i) (.IrqHandler i) = ok true := by
  simp [objects.same_object_as, objects.same_region_as]

/-! ## The named premises -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (E0.5) The address range of a frame cap that fits: `[q, q + 2^bits)`. -/
theorem frame_rangeA {q r a v bits : U64} {sz : capability.FrameSize} {d m e : Bool}
    (hb : capability.FrameSize.bits sz = ok bits) (hfit : q.val + 2 ^ bits.val ≤ 2 ^ 64) :
    baseA (.Frame q sz r d m e a v) = q.val ∧ topA (.Frame q sz r d m e a v) = q.val + (2 ^ bits.val - 1) := by
  have f := frA_size (ptr := q) (rights := r) (x3 := a) (x4 := v) (dv := d) (x1 := m) (x2 := e) (size := sz) hb
  have h1 : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
  refine ⟨by unfold baseA; rw [f.1], ?_⟩
  unfold topA
  rw [f.1, f.2.1, wa_val, mskA_val f.2.2.1]
  exact Nat.mod_eq_of_lt (by omega)

/-- **[J]** (module docstring) No `OS` frame cap shares its base with a range key cap of an `OS` slot. -/
def FrBaseOnlyA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, ∀ z ∈ OS, isFrA (capA st s y) = true → RngKeyA (capA st s z) → ptrA (capA st s z) ≠ ptrA (capA st s y)

/-- **[J]** (E0.5) No range key cap's base lies strictly inside an `OS` frame cap's range (so a 4 KiB subframe of a
larger frame never shares its base with a range key cap). -/
def FrIntApartA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, ∀ z ∈ OS, isFrA (capA st s y) = true → RngKeyA (capA st s z) →
    ¬ (baseA (capA st s y) < baseA (capA st s z) ∧ baseA (capA st s z) ≤ topA (capA st s y))

/-- **[J]** (E0.5b; x86 `LargeFrOK` / `NoOverlap.hno`, l4v `caps_no_overlap` for a large frame) Every physical cap of an
`OS` slot is disjoint from a large RAM frame cap of an `OS` slot, or is a non-revocable frame cap, or contains it. -/
def FrLamA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, ∀ (p rt : U64) (mp e : Bool) (asid va : U64),
    capA st s y = .Frame p .Large rt false mp e asid va → ∀ z ∈ OS, physA (capA st s z) = true →
      DisjA (capA st s z) (capA st s y) ∨ (isFrA (capA st s z) = true ∧ Fl4ProofsA64.P1.W7.R.ST.revA st s z = false) ∨
        WithinA (capA st s y) (capA st s z)

/-- **Where the revocable bit of a frame slot comes from** (E0.5b): a frame cap of the new state is non-revocable, or a
frame cap of the same range with the same bit sat in some slot of the old state. -/
def RevFromA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s s' : S) : Prop :=
  ∀ u ∈ OS, isFrA (capA st s' u) = true → Fl4ProofsA64.P1.W7.R.ST.revA st s' u = false ∨
    ∃ v ∈ OS, isFrA (capA st s v) = true ∧ baseA (capA st s v) = baseA (capA st s' u) ∧
      topA (capA st s v) = topA (capA st s' u) ∧ Fl4ProofsA64.P1.W7.R.ST.revA st s v = Fl4ProofsA64.P1.W7.R.ST.revA st s' u

/-- **`FrLamA` along a step whose slots' caps are the old slots' (same range), non-revocable frames staying so.** -/
theorem FrLamA.tr {s s' : S} {OS : Set U64} (h : FrLamA st OS s)
    (hyF : ∀ y ∈ OS, ∀ (p rt : U64) (mp e : Bool) (asid va : U64),
      capA st s' y = .Frame p .Large rt false mp e asid va →
      ∃ y0 ∈ OS, ∃ (p0 rt0 : U64) (mp0 e0 : Bool) (asid0 va0 : U64),
        capA st s y0 = .Frame p0 .Large rt0 false mp0 e0 asid0 va0 ∧
        baseA (capA st s' y) = baseA (capA st s y0) ∧ topA (capA st s' y) = topA (capA st s y0))
    (hzF : ∀ z ∈ OS, physA (capA st s' z) = true →
      ∃ z0 ∈ OS, physA (capA st s z0) = true ∧ baseA (capA st s' z) = baseA (capA st s z0) ∧
        topA (capA st s' z) = topA (capA st s z0) ∧
        (isFrA (capA st s z0) = true → Fl4ProofsA64.P1.W7.R.ST.revA st s z0 = false → isFrA (capA st s' z) = true ∧ Fl4ProofsA64.P1.W7.R.ST.revA st s' z = false)) :
    FrLamA st OS s' := by
  intro y hy p rt mp e asid va hc z hz' pz
  obtain ⟨y0, hy0, p0, rt0, mp0, e0, a0, v0, hc0, b1, t1⟩ := hyF y hy p rt mp e asid va hc
  obtain ⟨z0, hz0, pz0, b2, t2, fr⟩ := hzF z hz' pz
  rcases h y0 hy0 p0 rt0 mp0 e0 a0 v0 hc0 z0 hz0 pz0 with d | ⟨f, r⟩ | w
  · left; unfold DisjA at d ⊢; rw [b1, b2, t1, t2]; exact d
  · right; left; exact fr f r
  · right; right; unfold WithinA at w ⊢; rw [b1, b2, t1, t2]; exact w

/-- **[J]** (module docstring; E0.5: strengthened to the containment form) No `OS` frame cap shares its base with, or
contains the base of, a range key cap of an `OS` slot. -/
def FrBaseApartA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Prop :=
  FrBaseOnlyA st OS s ∧ FrIntApartA st OS s ∧ FrLamA st OS s

/-- **[J]** (module docstring) The handler caps of one IRQ lie in one MDB chain, contiguously. -/
structure IrqRunA (st : machine.Store S) [L : LawfulStore st] (G : List (List U64)) (s : S) : Prop where
  one : ∀ y ∈ G.flatten, ∀ y' ∈ G.flatten, ∀ i, capA st s y = .IrqHandler i → capA st s y' = .IrqHandler i →
    ∃ ch ∈ G, y ∈ ch ∧ y' ∈ ch
  chunk : ∀ ch ∈ G, ∀ (a b c : Nat) (y z y' : U64) (i : U64), ch[a]? = some y → ch[b]? = some z → ch[c]? = some y' →
    a < b → b < c → capA st s y = .IrqHandler i → capA st s y' = .IrqHandler i → capA st s z = .IrqHandler i

/-- **[J]** The converse object coverage (module docstring: the fields of the entry line's `SlotHeapCovA`). -/
structure FinCovA (th : TypedHeapA) (σ : Fl4SpecA64.State Unit) : Prop where
  cnode : ∀ q r cs, σ.kheap q = some (.cnode r cs) → wellFormedCnodeN r cs → th (fl4Ptr q) = some (.cnode r)
  tcb : ∀ q x, σ.kheap q = some (.tcb x) → th (fl4Ptr q) = some .tcb

/-- **The state facts of finality** (module docstring). -/
structure FinStA (st : machine.Store S) [L : LawfulStore st] (th : TypedHeapA) (OS : Set U64) (G : List (List U64))
    (s : S) (σ : Fl4SpecA64.State Unit) : Prop where
  rel : StateRelA th (L.mem s) σ
  place : PlaceA th (L.ksb s)
  cov : FinCovA th σ
  lk : MdbLk st OS G s
  rng : RngOneA64 st G s
  kind : KindA st OS s
  cls : ClsA st OS s
  zf : ZombiesFinal st OS s
  nz : ∀ y ∈ OS, y ≠ 0#u64
  sub : ∀ y, IsSlotA th y → y ∈ OS
  nul : ∀ y ∈ OS, ¬ IsSlotA th y → capA st s y = .Null
  /-- [J] -/
  fr : FrBaseApartA st OS s
  /-- [J] -/
  irq : IrqRunA st G s

/-! ## The spec's slots are the typed slots -/

/-- A typed slot's address is the address of a spec slot. -/
theorem exists_absSlotA {th : TypedHeapA} {kb y : U64} (hp : PlaceA th kb) (hy : IsSlotA th y) :
    ∃ sl, AbsSlotA th sl ∧ cslotAddrA sl = y := by
  obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
  · refine ⟨(specPtr p, bitsOfA i r), ⟨p, rfl, Or.inl (by simpa using hr)⟩, ?_⟩
    change slotAddrA (specPtr p) (ofBl (bitsOfA i r)) = _
    rw [ofBl_bitsOfA i r (by have := cnode_r hp hr; omega), Nat.mod_eq_of_lt hi]
  · refine ⟨(specPtr p, tcbCnodeIndex i), ⟨p, rfl, Or.inr ⟨ht, i, hi, rfl⟩⟩, ?_⟩
    change slotAddrA (specPtr p) (ofBl (tcbCnodeIndex i)) = _
    rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]

/-- `get_cap` of a typed spec slot, its one outcome. -/
theorem StateRelA.getCap_oneA {th : TypedHeapA} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit}
    (H : StateRelA th mem σ) {sl : CslotPtr} (hs : AbsSlotA th sl) :
    ∃ c, (getCap (Z := Unit) sl σ).1 = {(c, σ)} ∧ CapRelA (capAtA mem (cslotAddrA sl)) c := by
  obtain ⟨o, idx⟩ := sl
  obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := hs
  · simp only at e1 hc
    subst e1
    obtain ⟨cs, hk, hwf, hr⟩ := H.cnode p _ hc
    obtain ⟨c, ha, hrel⟩ := hr idx rfl
    exact ⟨c, congrArg Prod.fst (getCap_cnodeA hk hwf ha), hrel⟩
  · simp only at e1 e2
    subst e1 e2
    obtain ⟨x, hk, hr⟩ := H.tcb p ht
    obtain ⟨c, ha, hrel⟩ := hr i hi
    refine ⟨c, congrArg Prod.fst (Endp.getCap_tcb_eqA hk ha), ?_⟩
    unfold cslotAddrA
    rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]
    exact hrel

private theorem tcbCnodeMap_slotA {x : Tcb} {idx : CnodeIndex} {c : Cap} (h : tcbCnodeMap x idx = some c) :
    ∃ i < tcbSlotsA, idx = tcbCnodeIndex i := by
  simp only [tcbCnodeMap, Function.update_apply] at h
  split_ifs at h <;> first
    | contradiction
    | exact ⟨tcbHighVSpaceSlot, by decide, by assumption⟩
    | exact ⟨tcbStage2Slot, by decide, by assumption⟩
    | exact ⟨4, by decide, by assumption⟩
    | exact ⟨3, by decide, by assumption⟩
    | exact ⟨2, by decide, by assumption⟩
    | exact ⟨1, by decide, by assumption⟩
    | exact ⟨0, by decide, by assumption⟩

/-- A successful spec read is at a typed slot (the converse coverage; entry line `SlotHeapCovA.getCap`). -/
theorem FinCovA.absSlot {th : TypedHeapA} {σ : Fl4SpecA64.State Unit} (cov : FinCovA th σ) {q : CslotPtr} {c : Cap}
    (hget : (c, σ) ∈ (Fl4SpecA64.getCap (Z := Unit) q σ).1) : AbsSlotA th q := by
  obtain ⟨-, o, ho, hc⟩ := getCap_memA hget
  obtain ⟨p, idx⟩ := q
  have hp : p = specPtr (fl4Ptr p) := (specPtr_fl4Ptr p).symm
  cases o with
  | cnode radix cs =>
    have hwf : wellFormedCnodeN radix cs := by
      by_contra hn
      simp only [Fl4SpecA64.getCap] at hget
      rw [Sched.nd_bind_oneSc (Sched.getObject_eqSc ho)] at hget
      simp [Sched.nd_bind_applySc, NonDet.assert, hn] at hget
    have hl : idx.length = radix := by
      have hm : idx ∈ dom cs := by
        change cs idx ≠ none
        rw [show cs idx = some c from hc]
        exact Option.some_ne_none _
      rwa [hwf] at hm
    exact ⟨fl4Ptr p, hp, Or.inl (hl.symm ▸ cov.cnode p radix cs ho hwf)⟩
  | tcb x =>
    obtain ⟨i, hi, hij⟩ := tcbCnodeMap_slotA (show tcbCnodeMap x idx = some c from hc)
    exact ⟨fl4Ptr p, hp, Or.inr ⟨cov.tcb p x ho, i, hi, hij⟩⟩
  | _ => cases hc

theorem FinStA.wf {th : TypedHeapA} {OS : Set U64} {G : List (List U64)} {s : S} {σ : Fl4SpecA64.State Unit}
    (F : FinStA st th OS G s σ) {y : U64} (hy : y ∈ OS) : CapWfA (capA st s y) := by
  by_cases h : IsSlotA th y
  · obtain ⟨sl, hs, rfl⟩ := exists_absSlotA F.place h
    obtain ⟨c, -, hr⟩ := F.rel.getCap_oneA hs
    exact hr.1
  · rw [F.nul y hy h]; trivial

/-- **`is_final_cap'` of a slot's cap**, read on FL4's slots: `Q` the FL4 caps whose abstraction overlaps it. -/
theorem isFinalCap_iffA {th : TypedHeapA} {OS : Set U64} {G : List (List U64)} {s : S} {σ : Fl4SpecA64.State Unit}
    (F : FinStA st th OS G s σ) {sl : CslotPtr} (hsl : AbsSlotA th sl) {c : capability.Cap}
    (hc : capA st s (cslotAddrA sl) = c) (Q : capability.Cap → Prop)
    (hov : ∀ y ∈ OS, (genObjRefs (absCapA c) ∩ genObjRefs (absCapA (capA st s y)) ≠ ∅ ↔ Q (capA st s y)))
    (hself : Q c) (hnull : ¬ Q .Null) :
    isFinalCap' (absCapA c) σ ↔ ∀ w ∈ OS, w ≠ cslotAddrA sl → ¬ Q (capA st s w) := by
  have hx : cslotAddrA sl ∈ OS := F.sub _ (hsl.isSlot F.place)
  let overlaps : Set CslotPtr := {q | ∃ c', (getCap (Z := Unit) q σ).1 = {(c', σ)} ∧
    genObjRefs (absCapA c) ∩ genObjRefs c' ≠ ∅}
  have mem : ∀ q, AbsSlotA th q → (q ∈ overlaps ↔ Q (capA st s (cslotAddrA q))) := by
    intro q hq
    obtain ⟨c', hg, hr⟩ := F.rel.getCap_oneA hq
    have hy : cslotAddrA q ∈ OS := F.sub _ (hq.isSlot F.place)
    have e : genObjRefs c' = genObjRefs (absCapA (capA st s (cslotAddrA q))) := CapEqA.genObjRefs_eq hr.2
    constructor
    · rintro ⟨c'', hg', h⟩
      have : c'' = c' := by
        have := hg'.symm.trans hg
        exact congrArg Prod.fst (Set.singleton_eq_singleton_iff.1 this)
      rw [this, e] at h
      exact (hov _ hy).1 h
    · intro h
      exact ⟨c', hg, by rw [e]; exact (hov _ hy).2 h⟩
  have hsm : sl ∈ overlaps := (mem sl hsl).2 (hc.symm ▸ hself)
  have abs : ∀ q ∈ overlaps, AbsSlotA th q := by
    rintro q ⟨c', hg, -⟩
    exact F.cov.absSlot (c := c') (hg ▸ Set.mem_singleton _)
  change (∃ cref, overlaps = {cref}) ↔ _
  constructor
  · rintro ⟨q0, hq0⟩ w hw hne hQ
    have hwslot : IsSlotA th w := by
      by_contra h
      rw [F.nul w hw h] at hQ
      exact hnull hQ
    obtain ⟨q, hq, ha⟩ := exists_absSlotA F.place hwslot
    have hqm : q ∈ overlaps := (mem q hq).2 (ha.symm ▸ hQ)
    rw [hq0] at hqm hsm
    have eq : q = sl := (Set.mem_singleton_iff.1 hqm).trans (Set.mem_singleton_iff.1 hsm).symm
    exact hne (ha.symm.trans (congrArg cslotAddrA eq))
  · intro alone
    refine ⟨sl, Set.ext fun q => ⟨fun hq => ?_, fun e => (Set.mem_singleton_iff.1 e).symm ▸ hsm⟩⟩
    have ha := abs q hq
    by_cases he : cslotAddrA q = cslotAddrA sl
    · exact Set.mem_singleton_iff.2 (cslotAddrA_inj F.place ha hsl he)
    · exact (alone _ (F.sub _ (ha.isSlot F.place)) he ((mem q ha).1 hq)).elim

/-! ## FL4's neighbour test -/

/-- **The neighbour test**, over the caps `Q` that share the object: no other cap passes `same_object_as` unless it is
in `Q`, and if some other slot is in `Q` then a neighbour passes it. -/
theorem is_final_iffA {OS : Set U64} {G : List (List U64)} {s : S} (hM : MdbLk st OS G s)
    (h0 : ∀ w ∈ OS, w ≠ 0#u64) {x : U64} {c : capability.Cap} (hx : x ∈ OS) (hcx : capA st s x = c)
    (hcn : c ≠ .Null) (Q : capability.Cap → Prop)
    (hfalse : ∀ d, ¬ Q d → objects.same_object_as d c = ok false ∧ objects.same_object_as c d = ok false)
    (hnb : ∀ y ∈ OS, y ≠ x → Q (capA st s y) → ∃ b ∈ OS,
      (NxA st s x = b ∧ objects.same_object_as c (capA st s b) = ok true) ∨
        (L.mem s (wa x 16#u64) = b ∧ objects.same_object_as (capA st s b) c = ok true))
    [Decidable (∀ w ∈ OS, w ≠ x → ¬ Q (capA st s w))] :
    cdt.is_final_capability_with_cap st s x c = ok (decide (∀ w ∈ OS, w ≠ x → ¬ Q (capA st s w))) := by
  by_cases hu : ∀ w ∈ OS, w ≠ x → ¬ Q (capA st s w)
  · rw [decide_eq_true hu]
    have hxm : x ∈ G.flatten := (hM.members x).2 ⟨hx, by rw [hcx]; exact hcn⟩
    have F := hM.lkF h0
    have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
    refine is_final.true_of ?_ ?_
    · by_cases hp : L.mem s (wa x 16#u64) = 0#u64
      · exact Or.inl hp
      · exact Or.inr (hcx ▸ (hfalse _ (hu _ (inOS _ (F.pvm x hxm hp)) (F.pvne x hxm))).1)
    · by_cases hn : NxA st s x = 0#u64
      · exact Or.inl hn
      · exact Or.inr (hcx ▸ (hfalse _ (hu _ (inOS _ (F.nxm x hxm hn)) (F.nxne x hxm))).2)
  · rw [decide_eq_false hu]
    push_neg at hu
    obtain ⟨y, hy, hne, hQ⟩ := hu
    have hwc : cdt.is_final_capability_with_cap st s x c = cdt.is_final_capability st s x := by
      rw [is_final_wc, hcx]
    rw [hwc]
    obtain ⟨b, hb, ⟨hn, hso⟩ | ⟨hp, hso⟩⟩ := hnb y hy hne hQ
    · exact is_final.false_next hcx hn (h0 b hb) rfl hso
    · exact is_final.false_prev hcx hp (h0 b hb) rfl hso

/-- **A chain neighbour of an IRQ's handler cap** (`MdbLk.cls_nb` along `IrqRunA`). -/
theorem MdbLk.irq_nbA {OS : Set U64} {G : List (List U64)} {s : S} (hM : MdbLk st OS G s) (hI : IrqRunA st G s)
    {x y i : U64} (hx : x ∈ OS) (hy : y ∈ OS) (hne : y ≠ x) (hcx : capA st s x = .IrqHandler i)
    (hcy : capA st s y = .IrqHandler i) :
    ∃ b ∈ OS, capA st s b = .IrqHandler i ∧ (NxA st s x = b ∨ L.mem s (wa x 16#u64) = b) := by
  have hxG : x ∈ G.flatten := (hM.members x).2 ⟨hx, by rw [hcx]; simp⟩
  have hyG : y ∈ G.flatten := (hM.members y).2 ⟨hy, by rw [hcy]; simp⟩
  have inOS : ∀ ch ∈ G, ∀ (n : Nat) (w : U64), ch[n]? = some w → w ∈ OS := fun ch hch n w e =>
    ((hM.members w).1 (List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? e⟩)).1
  obtain ⟨ch, hch, hxc, hyc⟩ := hI.one x hxG y hyG i hcx hcy
  obtain ⟨n, hn, hxn⟩ := List.getElem_of_mem hxc
  obtain ⟨k, hk, hyk⟩ := List.getElem_of_mem hyc
  have en : ch[n]? = some x := by rw [getElem?_of_lt hn, hxn]
  have ek : ch[k]? = some y := by rw [getElem?_of_lt hk, hyk]
  have hnk : n ≠ k := fun e => hne (by subst e; exact hyk.symm.trans hxn)
  rcases Nat.lt_or_gt_of_ne hnk with hlt | hlt
  · have h1 : n + 1 < ch.length := by omega
    have e1 := getElem?_of_lt h1
    have hb := inOS ch hch _ _ e1
    have hcb : capA st s ch[n + 1] = .IrqHandler i := by
      by_cases e : n + 1 = k
      · have : ch[n + 1] = y := by rw [← hyk]; congr
        rw [this, hcy]
      · exact hI.chunk ch hch n (n + 1) k x _ y i en e1 ek (by omega) (by omega) hcx hcy
    exact ⟨_, hb, hcb, Or.inl (hM.chain ch hch n x _ en e1).1⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have h1 : j < ch.length := by omega
    have e1 := getElem?_of_lt h1
    have hb := inOS ch hch _ _ e1
    have hcb : capA st s ch[j] = .IrqHandler i := by
      by_cases e : j = k
      · have : ch[j] = y := by rw [← hyk]; congr
        rw [this, hcy]
      · exact hI.chunk ch hch k j (j + 1) y _ x i ek e1 en (by omega) (by omega) hcy hcx
    exact ⟨_, hb, hcb, Or.inr (hM.chain ch hch j _ x e1 en).2⟩

/-! ## Finality -/

/-- **FL4's finality test decides the spec's** (module docstring; x86 `FinalHyp`). -/
def FinalHypA (st : machine.Store S) [L : LawfulStore st] (th : TypedHeapA) : Prop :=
  ∀ (OS : Set U64) (G : List (List U64)) (s : S) (σ : Fl4SpecA64.State Unit) (sl : CslotPtr) (c : capability.Cap),
    FinStA st th OS G s σ → AbsSlotA th sl → capA st s (cslotAddrA sl) = c → NeedsFinCA c →
    (∃ b, cdt.is_final_capability_with_cap st s (cslotAddrA sl) c = ok b ∧ (b = true ↔ isFinalCap' (absCapA c) σ)) ∧
      (IsZombieA c → isFinalCap' (absCapA c) σ)

theorem finalHypA (th : TypedHeapA) : FinalHypA st th := by
  classical
  intro OS G s σ sl c F hsl hc hN
  have hx : cslotAddrA sl ∈ OS := F.sub _ (hsl.isSlot F.place)
  have hwf : CapWfA c := hc ▸ F.wf hx
  have hcn : c ≠ .Null := fun e => by rw [e] at hN; exact hN
  by_cases hI : ∃ i, c = .IrqHandler i
  · obtain ⟨i, rfl⟩ := hI
    have habs : isFinalCap' (absCapA (.IrqHandler i)) σ ↔
        ∀ w ∈ OS, w ≠ cslotAddrA sl → capA st s w ≠ .IrqHandler i := by
      refine isFinalCap_iffA F hsl hc (fun d => d = .IrqHandler i) (fun y hy => ?_) rfl (by simp)
      rw [genRefs_irqA]
      exact overlap_irqA hwf (F.wf hy)
    have hcon := is_final_iffA F.lk F.nz hx hc hcn (fun d => d = .IrqHandler i)
      (fun d hd => so_irq_falseA hd) (fun y hy hne hQ => by
        obtain ⟨b, hb, hcb, hl | hl⟩ := MdbLk.irq_nbA F.lk F.irq hx hy hne hc hQ
        · exact ⟨b, hb, Or.inl ⟨hl, hcb ▸ so_irqA i⟩⟩
        · exact ⟨b, hb, Or.inr ⟨hl, hcb ▸ so_irqA i⟩⟩)
    refine ⟨⟨_, hcon, ?_⟩, fun ⟨_, _, _, e⟩ => by cases e⟩
    rw [decide_eq_true_iff, habs]
  have hk : RngKeyA c := by
    rw [rngKeyA_iffA]
    cases c <;> simp only [NeedsFinCA] at hN <;> first | rfl | exact absurd ⟨_, rfl⟩ hI
  let Q : capability.Cap → Prop := fun d => RngKeyA d ∧ ptrA d = ptrA c
  have habs : isFinalCap' (absCapA c) σ ↔ ∀ w ∈ OS, w ≠ cslotAddrA sl → ¬ Q (capA st s w) := by
    refine isFinalCap_iffA F hsl hc Q (fun y hy => ?_) ⟨hk, rfl⟩ (fun h => RngKeyA.not_null h.1)
    rw [genRefs_keyA hk hwf, overlap_objA (F.wf hy), specPtr_iff]
    refine ⟨fun ⟨h, e⟩ => ?_, fun ⟨h, e⟩ => ⟨Or.inl h, e⟩⟩
    rcases h with h | h
    · exact ⟨h, e⟩
    · exact absurd (hc.symm ▸ e.symm : ptrA (capA st s (cslotAddrA sl)) = ptrA (capA st s y))
        (F.fr.1 y hy _ hx h (hc.symm ▸ hk))
  by_cases hz : IsZombieA c
  · obtain ⟨p, t, n, rfl⟩ := hz
    have alone : ∀ w ∈ OS, w ≠ cslotAddrA sl → ¬ Q (capA st s w) := fun w hw hne h =>
      F.zf _ hx p t n hc w hw hne h.1 (h.2.trans (ptrA_zombie p t n))
    have hcon : cdt.is_final_capability_with_cap st s (cslotAddrA sl) (.Zombie p t n) = ok true := by
      have so : ∀ d, objects.same_object_as d (.Zombie p t n) = ok false ∧
          objects.same_object_as (.Zombie p t n) d = ok false := by
        intro d
        cases d <;> simp [objects.same_object_as, objects.same_region_as, objects.cap_is_physical]
      refine is_final.true_of (Or.inr ?_) (Or.inr ?_)
      · exact (so _).1
      · exact (so _).2
    exact ⟨⟨true, hcon, by simp [habs.2 alone]⟩, fun _ => habs.2 alone⟩
  have hcon := is_final_iffA F.lk F.nz hx hc hcn Q (fun d hd => so_key_falseA hk hd) (fun y hy hne hQ => by
    have hcl : clsA (capA st s y) = clsA (capA st s (cslotAddrA sl)) :=
      F.cls.cls y hy _ hx hQ.1 (hc.symm ▸ hk) (hc.symm ▸ hQ.2)
    obtain ⟨b, hb, kb, cb, hl⟩ := F.lk.cls_nb F.rng hx hy hne (hc.symm ▸ hk) hQ.1 hcl
    rw [hc] at cb
    have kd : kindA (capA st s b) = kindA c := by
      have := F.kind.kind b hb _ hx kb (hc.symm ▸ hk) (by rw [hc]; exact ptrA_of_cls cb)
      rwa [hc] at this
    obtain ⟨s1, s2⟩ := so_keyA hk hz hwf (F.wf hb) kd cb
    rcases hl with hl | hl
    · exact ⟨b, hb, Or.inl ⟨hl, s1⟩⟩
    · exact ⟨b, hb, Or.inr ⟨hl, s2⟩⟩)
  refine ⟨⟨_, hcon, ?_⟩, fun h => absurd h hz⟩
  rw [decide_eq_true_iff, habs]

/-- **FL4's test as the `decide` the loops pass to `finalise_cap`.** -/
theorem FinalHypA.eq_decide {th : TypedHeapA} (h : FinalHypA st th) {OS : Set U64} {G : List (List U64)} {s : S}
    {σ : Fl4SpecA64.State Unit} {sl : CslotPtr} {c : capability.Cap} (F : FinStA st th OS G s σ)
    (hsl : AbsSlotA th sl) (hc : capA st s (cslotAddrA sl) = c) (hN : NeedsFinCA c) [Decidable (isFinalCap' (absCapA c) σ)] :
    cdt.is_final_capability_with_cap st s (cslotAddrA sl) c = ok (decide (isFinalCap' (absCapA c) σ)) := by
  obtain ⟨⟨b, hb, e⟩, -⟩ := h OS G s σ sl c F hsl hc hN
  rw [hb]; congr 1
  cases b <;> simp_all

end

end

end Fl4ProofsA64.P3
