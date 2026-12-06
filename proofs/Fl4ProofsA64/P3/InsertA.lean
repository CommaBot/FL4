/-
P3 (aarch64, A64-P3 S3 gen 6, ruling 11:49Z step 2): **the joint `cap_insert` leaf: FL4's `cdt::insert` refines l4v
`cap_insert`** (CSpace_A, nondeterministic spec, `Z = Unit`) between two slots of the typed heap (gen 8: CNode or TCB slots), **both the
child and the sibling case** (ruling q3, as x86 `InsertRefine`): the ghost parent of `dest` is
`if b then some src else par src` with `b = decide (shouldBeParentOf …)` (`insBA`), with the whole `JAtZAX` carried.

* `revFA` / `is_cap_revocable_eqA` / `SameBadgeKindA` / **`revFA_spec`** (x86 `revF`, `revF_spec`): FL4's
  `is_cap_revocable` is l4v's `isCapRevocable` through `absCapA`, for a well-formed cap of the source's badge kind.
* `FullCondA` / **`utCondA_iff`** (x86 `fullF_spec`): FL4's `set_untyped_cap_as_full` test is l4v's;
  **`setUtFull_capA`** (the source's cap after it, exactly).
* **`insWC_walkA`**: `insert_with_cap`'s exact bit 48 (`dest`'s is `revFA`, every other `OS` slot's kept; through
  `set_nf_rvE` and the shared `linkBitA`) and the source's cap after it, exactly.
* `npA_desc_iff` (x86 `np_desc_iff`), **`UtInvA.insGenA`** (ruling q3: A64 P1's `UtInvA.ins` over `bp : Bool`, x86
  `InsCtx.utinv`; zero P1 edits), **`insWC_treeGA`** (A64 P1's `cdt.insert_with_cap.tree` over `bp`, `Mdb.InsCase`).
* Spec side: `insFinA` / **`capInsert_memA`** (x86 `capInsert_eq`, membership), `StateRelA.congrA`,
  `SpecSlotA.insFin`.
* **`CdtRelA.insertA`** (x86 `CdtRel.insert`), ghost **`insGA`**.
* **`cap_insert_refinesA`** (x86 `insert_refines`): case hypotheses `hk` (x86 `SameBadgeKind`), `hut` (`derive_cap`'s
  `ensure_no_children`), `hub` (an untyped source makes `dest` its child: l4v's `should_be_parent_of` for an original
  untyped; P1's `UtRev`), `hsib` (x86 `hsib`: in the sibling case `src` has no descendants), all discharged at call
  sites.
* **`cap_insert_jA`**: at `JEntA`, the whole `JAtZAX` at `insGA` (`JAtZAX.of_slotWrites`, `footN_offA`, the write set
  from A64 P1's `cdt.insert_with_cap.lrF` at `osokA`), `SInvXA` when the cap may go into `dest` (`CapOkA`).

Gen 8: CNode or TCB slots (`AbsSlotA`, `StateRelA.setAbsA` / `getAbsA`). Named premise: none (gen 7: `SlotApA` is `JEntA.ap`, no longer a premise; `CdtRelA.prev` kept, gen 7).
-/
import Fl4ProofsA64.P3.SwapA
import Fl4ProofsA64.P1.S1aSubTree
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## FL4's revocable bit and untyped test, against l4v's -/

/-- FL4's `is_cap_revocable` (A64 `objects.is_cap_revocable`; x86 `revF`). -/
def revFA : capability.Cap → capability.Cap → Bool
  | .Endpoint _ b _ _ _ _, .Endpoint _ b' _ _ _ _ => b != b'
  | .Endpoint .., _ => true
  | .Notification _ b _ _, .Notification _ b' _ _ => b != b'
  | .Notification .., _ => true
  | .IrqHandler _, .IrqControl => true
  | .Untyped .., _ => true
  | .IoPort .., .IoPortControl => true
  | _, _ => false

theorem is_cap_revocable_eqA (d s : capability.Cap) : objects.is_cap_revocable d s = ok (revFA d s) := by
  cases d <;> cases s <;> rfl

/-- A badged cap is derived from a cap of its own kind (x86 `SameBadgeKind`). -/
def SameBadgeKindA : capability.Cap → capability.Cap → Prop
  | .Endpoint .., .Endpoint .. => True
  | .Endpoint .., _ => False
  | .Notification .., .Notification .. => True
  | .Notification .., _ => False
  | _, _ => True

set_option maxHeartbeats 4000000 in
/-- **FL4's revocable bit is l4v's `is_cap_revocable`** (x86 `revF_spec`). -/
theorem revFA_spec (d s : capability.Cap) (hk : SameBadgeKindA d s) (hd : CapWfA d) :
    (revFA d s = true ↔ Fl4SpecA64.isCapRevocable (absCapA d) (absCapA s)) := by
  cases d <;> cases s <;> simp only [absCapA, absFrameE] <;> (try split_ifs) <;> simp_all [SameBadgeKindA, revFA, Fl4SpecA64.isCapRevocable, absCapA, CapWfA,
    Fl4SpecA64.archIsCapRevocable, Fl4SpecA64.capEpBadge, UScalar.eq_equiv_bv_eq, bne_iff_ne]

/-- FL4's `set_untyped_cap_as_full` test: both untyped, same region and size. -/
def FullCondA (sc nc : capability.Cap) : Prop :=
  ∃ p b i d i' d', sc = .Untyped p b i d ∧ nc = .Untyped p b i' d'

/-- **FL4's test is l4v's `set_untyped_cap_as_full` test** (x86 `fullF_spec`). -/
theorem utCondA_iff (sc nc : capability.Cap) :
    (Fl4SpecA64.isUntypedCap (absCapA sc) = true ∧ Fl4SpecA64.isUntypedCap (absCapA nc) = true ∧
      Fl4SpecA64.objRefOf (absCapA sc) = Fl4SpecA64.objRefOf (absCapA nc) ∧
      Fl4SpecA64.capBitsUntyped (absCapA sc) = Fl4SpecA64.capBitsUntyped (absCapA nc)) ↔ FullCondA sc nc := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    cases sc with
    | Untyped p b i d =>
      cases nc with
      | Untyped p' b' i' d' =>
        have e1 : p = p' := specPtr_inj h3
        have e2 : b = b' := UScalar.eq_of_val_eq h4
        subst e1 e2; exact ⟨p, b, i, d, i', d', rfl, rfl⟩
      | _ => simp [absCapA, Fl4SpecA64.isUntypedCap] at h2
    | _ => simp [absCapA, Fl4SpecA64.isUntypedCap] at h1
  · rintro ⟨p, b, i, d, i', d', rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩

/-- A `NEXT` word's bit 48 as `revA`, from a written value. -/
theorem revA_of_val {m : U64 → U64} {a : U64} {r : Bool} (h : m (wa a 24#u64) &&& RVB = if r then RVB else 0#u64) :
    revA m a = r := by
  have e : (281474976710656#u64 : U64) = RVB := rfl
  unfold revA; rw [e, h]; cases r <;> rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg OS : Set U64}

/-- **The source's cap after `set_untyped_cap_as_full`**, exactly (A64 P1's `.fullU` with the other case named). -/
theorem setUtFull_capA (hO : OSOK T Ω Sg OS) {s : S} {src : U64} (hsrc : src ∈ OS) {sc nc : capability.Cap}
    (hsc : capA st s src = sc) :
    cdt.set_untyped_cap_as_full st s sc nc src ⦃ s1 =>
      (FullCondA sc nc → ∃ p b i d i1, sc = .Untyped p b i d ∧ capA st s1 src = .Untyped p b i1 d ∧
        i1.val = 2 ^ b.val) ∧ (¬ FullCondA sc nc → capA st s1 src = sc) ⦄ := by
  have hd : capability.Cap.decode (L.mem s src) (L.mem s (wa src 8#u64)) = ok sc := by
    have e := capA_eq (st := st) s src; rw [DPF.slot_cap_dec, hsc] at e; exact e
  cases sc with
  | Untyped p b i d =>
    cases nc with
    | Untyped p' b' i' d' =>
      simp only [cdt.set_untyped_cap_as_full]
      by_cases e1 : p = p'
      · rw [if_pos e1]
        by_cases e2 : b = b'
        · rw [if_pos e2]
          subst e1 e2
          simp only [lift, bind_ok]
          have wf0 := CapRt.decode_encWf hd
          have hb : b.val < 64 := wf0.2
          refine WP.spec_bind (shl1_val hb) fun i1 hi1 => ?_
          have wf : CapRt.EncWf (.Untyped p b i1 d) := wf0
          obtain ⟨w0, w1, he, hr⟩ := CapRt.decode_encode _ wf
          rw [set_cap_eq he, WP.spec_ok]
          exact ⟨fun _ => ⟨p, b, i, d, i1, rfl, capA_wr2_self hO hsrc hr, hi1⟩,
            fun h => absurd ⟨p, b, i, d, i', d', rfl, rfl⟩ h⟩
        · rw [if_neg e2]
          refine (WP.spec_ok _).2 ⟨fun ⟨_, _, _, _, _, _, h1, h2⟩ => ?_, fun _ => hsc⟩
          injection h1 with a1 a2; injection h2 with b1 b2; exact absurd (a2.trans b2.symm) e2
      · rw [if_neg e1]
        refine (WP.spec_ok _).2 ⟨fun ⟨_, _, _, _, _, _, h1, h2⟩ => ?_, fun _ => hsc⟩
        injection h1 with a1 a2; injection h2 with b1 b2; exact absurd (a1.trans b1.symm) e1
    | _ => exact (WP.spec_ok _).2 ⟨fun ⟨_, _, _, _, _, _, _, h2⟩ => (by cases h2), fun _ => hsc⟩
  | _ => exact (WP.spec_ok _).2 ⟨fun ⟨_, _, _, _, _, _, h1, _⟩ => (by cases h1), fun _ => hsc⟩

set_option maxHeartbeats 2000000 in
/-- **`insert_with_cap`'s bit 48 and source cap, exactly** (module docstring). -/
theorem insWC_walkA (hO : OSOK T Ω Sg OS) {s : S} {src dest : U64} {nc sc : capability.Cap}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest) (hsc : capA st s src = sc) (hw : CapRt.EncWf nc)
    (hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' =>
      (∀ y ∈ OS, y ≠ dest → L.mem s' (wa y 24#u64) &&& RVB = L.mem s (wa y 24#u64) &&& RVB) ∧
      L.mem s' (wa dest 24#u64) &&& RVB = (if revFA nc sc then RVB else 0#u64) ∧
      (FullCondA sc nc → ∃ p b i d i1, sc = .Untyped p b i d ∧ capA st s' src = .Untyped p b i1 d ∧
        i1.val = 2 ^ b.val) ∧ (¬ FullCondA sc nc → capA st s' src = sc) ⦄ := by
  unfold cdt.insert_with_cap
  rw [is_cap_revocable_eqA, bind_ok, next_eq, bind_ok]
  refine WP.spec_bind (WP.spec_and (setUtFull_capA hO hsrc (nc := nc) hsc)
    (cdt.set_untyped_cap_as_full.w2 (nc := nc) hsc)) ?_
  rintro s1 ⟨hF, hw2⟩
  have K1 : ∀ y ∈ OS, L.mem s1 (wa y 24#u64) = L.mem s (wa y 24#u64) := by
    rcases hw2 with rfl | ⟨w0, w1, rfl⟩
    · exact fun _ _ => rfl
    · exact fun y hy => (set_cap_links hO hsrc y hy).2
  obtain ⟨w0, w1, he, -⟩ := CapRt.decode_encode nc hw
  rw [set_cap_eq he, bind_ok, set_prev_eq, bind_ok]
  have C2 : capA st (L.wr (L.wr s1 dest w0) (wa dest 8#u64) w1) src = capA st s1 src :=
    capA_wr2_other hO hd hsrc hsd
  have K2 : ∀ y ∈ OS, L.mem (L.wr (L.wr (L.wr s1 dest w0) (wa dest 8#u64) w1) (wa dest 16#u64) src)
      (wa y 24#u64) = L.mem s (wa y 24#u64) :=
    fun y hy => (w24_wr16 hO _ hd hy _).trans (((set_cap_links hO hd y hy).2).trans (K1 y hy))
  generalize L.wr (L.wr s1 dest w0) (wa dest 8#u64) w1 = s2 at C2 K2 ⊢
  refine WP.spec_bind (set_nf_rvE _ dest _ _ _) ?_
  rintro s4 ⟨w4, rfl, hw4⟩
  have C5 := (((CK.refl (st := st) (OS := OS) s2).p hO hd src).n hO hd w4).n hO hsrc
    ((L.mem (L.wr (L.wr s2 (wa dest 16#u64) src) (wa dest 24#u64) w4) (wa src 24#u64) &&& ~~~ obj.MDB_PTR_MASK) |||
      (dest &&& obj.MDB_PTR_MASK))
  have hck : ∀ s5 : S, (if decide (NxA st s src = 0#u64) = true then ok s5 else
      obj.Slot.set_prev st (NxA st s src) s5 dest) ⦃ s6 => CK st OS s5 s6 ⦄ := by
    intro s5
    split
    · exact (WP.spec_ok _).2 (CK.refl _)
    · rename_i h
      rw [set_prev_eq, WP.spec_ok]
      exact (CK.refl _).p hO (hnN (by simpa using h)) _
  rw [set_next_eq, bind_ok]
  simp only [obj.Slot.is_null, bind_ok]
  refine WP.spec_mono (WP.spec_and (linkBitA hO _ (p := NxA st s src) (x := dest) ?_ (Or.inr rfl)) (hck _)) ?_
  · exact fun h => hnN (by simpa using h)
  rintro s6 ⟨hb6, hc6⟩
  refine ⟨fun y hy hyd => ?_, ?_, fun hc => ?_, fun hc => ?_⟩
  · rw [hb6 y hy, bit_next hO _ hsrc hy dest, w24_wr24 hO _ hd hy hyd, K2 y hy]
  · rw [hb6 dest hd, bit_next hO _ hsrc hd dest, w24_self hO _ hd]; exact hw4
  · obtain ⟨p, b, i, d, i1, e1, e2, e3⟩ := hF.1 hc
    exact ⟨p, b, i, d, i1, e1, by rw [hc6 src hsrc, C5 src hsrc, C2]; exact e2, e3⟩
  · rw [hc6 src hsrc, C5 src hsrc, C2]; exact hF.2 hc

end

/-! ## The ghost tree with the sibling case -/

theorem npA_desc_iff {par : U64 → Option U64} {src x : U64} (b : Bool) :
    ((if b then some src else par src) = some x ∨
      ∃ p, (if b then some src else par src) = some p ∧ Fl4Proofs.P3.Mdb.Desc par p x) ↔
      (b = true ∧ x = src) ∨ Fl4Proofs.P3.Mdb.Desc par src x := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, false_or]
    constructor
    · rintro (h | ⟨p, hp, h⟩)
      · exact Relation.TransGen.single h
      · exact Relation.TransGen.head hp h
    · intro h
      obtain ⟨p, hp, h2⟩ := Relation.TransGen.head'_iff.1 h
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 h2 with rfl | h3
      · exact Or.inl hp
      · exact Or.inr ⟨p, hp, h3⟩
  · simp only [↓reduceIte, Option.some.injEq, true_and]
    constructor
    · rintro (rfl | ⟨p, rfl, h⟩)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr ⟨src, rfl, h⟩

section gen
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg OS : Set U64}
  {G : List (List U64)} {par : U64 → Option U64}

set_option maxHeartbeats 2000000 in
/-- (gen 6, ruling 11:49Z q3) **Insertion of `dest` after `src`, as its child (`bp`) or its sibling** (A64 P1's
`UtInvA.ins` over `bp : Bool`, x86 `InsCtx.utinv`): `dest` gets the parent `if bp then some src else par src`; an
untyped source forces the child case (`hb`). -/
theorem UtInvA.insGenA {s s' : S} (hU : UtInvA st OS par s) (hP : ParIn OS par) {src dest : U64}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    (hdp : ∀ z, par z ≠ some dest) (hdn : par dest = none)
    (hk : ∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s' y = capA st s y)
    (hs : UA (capA st s' src) (capA st s src)) (hdA : UA (capA st s' dest) (capA st s src))
    (hfull : ∀ p b i e, capA st s' dest = .Untyped p b i e →
      ∃ i1 e1, capA st s' src = .Untyped p b i1 e1 ∧ i1.val = 2 ^ b.val)
    (hut : isUtA (capA st s src) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y src) (bp : Bool)
    (hb : isUtA (capA st s src) = true → bp = true) :
    UtInvA st OS (Function.update par dest (if bp then some src else par src)) s' := by
  have hnp : (if bp then some src else par src) ≠ some dest := by cases bp <;> simp [hsd, hdp src]
  have hD : ∀ y x, Fl4Proofs.P3.Mdb.Desc (Function.update par dest (if bp then some src else par src)) y x ↔
      Fl4Proofs.P3.Mdb.Desc par y x ∨ (y = dest ∧ ((bp = true ∧ x = src) ∨ Fl4Proofs.P3.Mdb.Desc par src x)) := by
    intro y x
    rw [Fl4Proofs.P3.Mdb.desc_update_iff hdp hdn hnp, npA_desc_iff]
  have ndD : ∀ x, ¬ Fl4Proofs.P3.Mdb.Desc par dest x := fun x => Fl4Proofs.P3.Mdb.not_desc_of_none hdn
  have nDd : ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y dest := fun y => Fl4Proofs.P3.Mdb.not_desc_of_no_child hdp
  have V : ∀ z ∈ OS, z ≠ dest → UA (capA st s' z) (capA st s z) := fun z hz hzd => by
    by_cases e : z = src
    · rw [e]; exact hs
    · rw [hk z hz e hzd]; exact UA.refl _
  have W : ∀ z ∈ OS, ∃ z0 ∈ OS, UA (capA st s' z) (capA st s z0) ∧ (z ≠ dest → z0 = z) ∧
      (z = dest → z0 = src) := fun z hz => by
    by_cases hzd : z = dest
    · exact ⟨src, hsrc, by rw [hzd]; exact hdA, fun h => absurd hzd h, fun _ => rfl⟩
    · exact ⟨z, hz, V z hz hzd, fun _ => rfl, fun h => absurd h hzd⟩
  -- the source is full when the copy is an `Untyped`
  have sfull : ∀ p b i e, capA st s' src = .Untyped p b i e → isUtA (capA st s src) = true →
      i.val = 2 ^ b.val := fun p b i e hc hu => by
    have hu' : isUtA (capA st s' dest) = true := by rw [hdA.isut]; exact hu
    obtain ⟨p', b', i', e', hd'⟩ := isUtA_ex hu'
    obtain ⟨i1, e1, hs1, hi1⟩ := hfull _ _ _ _ hd'
    rw [hc] at hs1
    injection hs1 with a1 a2 a3 a4
    subst a1 a2 a3 a4
    exact hi1
  refine ⟨fun x hx hp => ?_, fun x hx p b i d hc y hy => ?_, fun x hx p b i d hc y hy hp => ?_,
    fun x hx y hy hxy p b i i' d d' hcx hcy => ?_, fun x hx p b i d hc => ?_,
    fun x hx p b i d hc y hy hyx hp hd => ?_, fun x y hd hu => ?_⟩
  -- reg
  · obtain ⟨x0, hx0, q, -, -⟩ := W x hx
    rw [q.phys] at hp; rw [q.base, q.top]; exact hU.reg x0 hx0 hp
  -- inc
  · rcases (hD y x).1 hy with h0 | ⟨hyd, ⟨-, hxs⟩ | h0⟩
    · have hyd : y ≠ dest := fun e => ndD x (by rw [← e]; exact h0)
      have hxd : x ≠ dest := fun e => nDd y (by rw [← e]; exact h0)
      obtain ⟨hyO, -⟩ := desc_in hP h0
      obtain ⟨i0, e0, hc0, hle, -⟩ := (V x hx hxd).ut p b i d hc
      obtain ⟨g1, g2, g3⟩ := hU.inc x hx p b i0 e0 hc0 y h0
      have q := V y hyO hyd
      rw [q.phys, q.base, q.top]; exact ⟨g1, g2, by omega⟩
    · subst y; subst x
      obtain ⟨i0, e0, hc0, -, -⟩ := hs.ut p b i d hc
      have hi := sfull p b i d hc (by rw [hc0]; rfl)
      have hr := hU.reg src hsrc (by rw [hc0]; exact physA_ut _ _ _ _)
      rw [hc0] at hr
      obtain ⟨r1, r2, -⟩ := ut_rangeA (capA_ut_b hc0) hr
      have h2 : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
      rw [hdA.phys, hdA.base, hdA.top, hc0, r1, r2, physA_ut]
      exact ⟨rfl, le_refl _, by omega⟩
    · subst y
      have hxd : x ≠ dest := fun e => nDd src (by rw [← e]; exact h0)
      obtain ⟨i0, e0, hc0, hle, -⟩ := (V x hx hxd).ut p b i d hc
      obtain ⟨g1, g2, g3⟩ := hU.inc x hx p b i0 e0 hc0 src h0
      rw [hdA.phys, hdA.base, hdA.top]; exact ⟨g1, g2, by omega⟩
  -- noov
  · obtain ⟨x0, hx0, qx, -, -⟩ := W x hx
    obtain ⟨y0, hy0, qy, -, -⟩ := W y hy
    obtain ⟨i0, e0, hc0, hle, -⟩ := qx.ut p b i d hc
    rw [qy.phys] at hp
    rcases hU.noov x0 hx0 p b i0 e0 hc0 y0 hy0 hp with g | ⟨g1, g2⟩
    · left; unfold DisjRA at g ⊢; rw [qy.base, qy.top]; omega
    · right; rw [qy.isut]; refine ⟨g1, ?_⟩
      unfold WithinA at g2 ⊢; rw [qx.base, qx.top, qy.base, qy.top]; exact g2
  -- excl
  · obtain ⟨x0, hx0, qx, hxn, hxd'⟩ := W x hx
    obtain ⟨y0, hy0, qy, hyn, hyd'⟩ := W y hy
    obtain ⟨g0, f0, hg0, hgl, -⟩ := qx.ut _ _ _ _ hcx
    obtain ⟨g0', f0', hg0', hgl', -⟩ := qy.ut _ _ _ _ hcy
    by_cases hxy0 : x0 = y0
    · by_cases hx' : x = dest
      · have hy' : y ≠ dest := fun e => hxy (hx'.trans e.symm)
        have e1 : y = src := by rw [← hyn hy', ← hxy0, hxd' hx']
        have ey : y0 = src := by rw [hyn hy', e1]
        rw [e1] at hcy
        exact Or.inr (le_of_eq (sfull _ _ _ _ hcy (by rw [← ey, hg0']; rfl)).symm)
      · have e1 : x = src := by
          rw [← hxn hx']
          by_cases hy' : y = dest
          · rw [hxy0, hyd' hy']
          · exact absurd ((hxn hx').symm.trans (hxy0.trans (hyn hy'))) hxy
        have ex : x0 = src := by rw [hxn hx', e1]
        rw [e1] at hcx
        exact Or.inl (le_of_eq (sfull _ _ _ _ hcx (by rw [← ex, hg0]; rfl)).symm)
    · rcases hU.excl x0 hx0 y0 hy0 hxy0 _ _ _ _ _ _ hg0 hg0' with g | g
      · left; omega
      · right; omega
  -- fib
  · obtain ⟨x0, hx0, q, -, -⟩ := W x hx
    obtain ⟨i0, e0, hc0, -, hor⟩ := q.ut p b i d hc
    rcases hor with h | h
    · rw [h]; exact hU.fib x0 hx0 _ _ _ _ hc0
    · exact h
  -- drange
  · have up : ∀ {a z}, Fl4Proofs.P3.Mdb.Desc par a z → Fl4Proofs.P3.Mdb.Desc (Function.update par dest (if bp then some src else par src)) a z :=
      fun e => (hD _ _).2 (Or.inl e)
    have dn : ∀ {z}, (bp = true ∧ z = src ∨ Fl4Proofs.P3.Mdb.Desc par src z) → Fl4Proofs.P3.Mdb.Desc (Function.update par dest (if bp then some src else par src)) dest z :=
      fun e => (hD _ _).2 (Or.inr ⟨rfl, e⟩)
    by_cases hxD : x = dest
    · subst x
      have qy := V y hy hyx
      obtain ⟨i0, e0, hc0, -, -⟩ := hdA.ut p b i d hc
      have hsu : isUtA (capA st s src) = true := by rw [hc0]; rfl
      rw [qy.phys] at hp
      have hd0 : ¬ DisjA (capA st s y) (capA st s src) := by
        unfold DisjA at hd ⊢; rw [qy.base, qy.top, hdA.base, hdA.top] at hd; exact hd
      by_cases hys : y = src
      · right; rw [hys]; exact dn (Or.inl ⟨hb hsu, rfl⟩)
      · rcases hU.drange src hsrc _ _ _ _ hc0 y hy hys hp hd0 with g | g
        · exact absurd g (hut hsu y)
        · exact Or.inr (dn (Or.inr g))
    · have qx := V x hx hxD
      obtain ⟨i0, e0, hc0, -, -⟩ := qx.ut p b i d hc
      by_cases hyD : y = dest
      · subst y
        rw [hdA.phys] at hp
        have hd0 : ¬ DisjA (capA st s src) (capA st s x) := by
          unfold DisjA at hd ⊢; rw [qx.base, qx.top, hdA.base, hdA.top] at hd; exact hd
        by_cases hxs : x = src
        · left; rw [hxs]; exact dn (Or.inl ⟨hb (by rw [← hxs, hc0]; rfl), rfl⟩)
        · rcases hU.drange x hx _ _ _ _ hc0 src hsrc (Ne.symm hxs) hp hd0 with g | g
          · exact Or.inl (dn (Or.inr g))
          · exact absurd g (hut (hU.anc src x g (by rw [hc0]; rfl)) x)
      · have qy := V y hy hyD
        rw [qy.phys] at hp
        have hd0 : ¬ DisjA (capA st s y) (capA st s x) := by
          unfold DisjA at hd ⊢; rw [qx.base, qx.top, qy.base, qy.top] at hd; exact hd
        rcases hU.drange x hx _ _ _ _ hc0 y hy hyx hp hd0 with g | g
        · exact Or.inl (up g)
        · exact Or.inr (up g)
  -- anc
  · rcases (hD y x).1 hd with h0 | ⟨hyd, ⟨-, hxs⟩ | h0⟩
    · have hyd : y ≠ dest := fun e => ndD x (by rw [← e]; exact h0)
      have hxd : x ≠ dest := fun e => nDd y (by rw [← e]; exact h0)
      obtain ⟨hyO, hxO⟩ := desc_in hP h0
      rw [(V y hyO hyd).isut] at hu; rw [(V x hxO hxd).isut]; exact hU.anc x y h0 hu
    · rw [hyd, hdA.isut] at hu; rw [hxs, hs.isut]; exact hu
    · rw [hyd, hdA.isut] at hu
      have hxO := (desc_in hP h0).2
      have hxd : x ≠ dest := fun e => nDd src (by rw [← e]; exact h0)
      rw [(V x hxO hxd).isut]; exact hU.anc x src h0 hu



set_option maxHeartbeats 2000000 in
/-- (gen 6) **`insert_with_cap` as `src`'s child (`bp`) or sibling** (A64 P1's `cdt.insert_with_cap.tree` over
`bp`, ruling 11:49Z q3; `Fl4Proofs.P3.Mdb.InsCase` for the tree, `UtInvA.insGenA` for the untyped invariant). -/
theorem insWC_treeGA (hO : OSOK T Ω Sg OS) {s : S} (hT : TreeA st OS G par s) {src dest : U64}
    {nc sc : capability.Cap} (hsrc : src ∈ G.flatten) (hd : dest ∈ OS) (hd0 : capA st s dest = .Null)
    (hdc : obj.sext48 dest = ok dest) (hsc : capA st s src = sc) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null)
    (hA : UA nc sc ∨ Fl4ProofsA64.P1.W7.R.ST.SubA nc sc) (hut : isUtA sc = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y src) (bp : Bool)
    (hb : isUtA sc = true → bp = true) (hsib : bp = false → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y src) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' => TreeA st OS (insG src dest G)
      (Function.update par dest (if bp then some src else par src)) s' ⦄ := by
  have hM := hT.lk
  have h0 : ∀ y ∈ OS, y ≠ 0#u64 := hO.nz
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  have F := hM.lkF h0
  have os := inOS src hsrc
  have hs0 : capA st s src ≠ .Null := ((hM.members src).1 hsrc).2
  have hsc0 : sc ≠ .Null := by rw [← hsc]; exact hs0
  have dG : dest ∉ G.flatten := fun hm => ((hM.members dest).1 hm).2 hd0
  have hsd : src ≠ dest := fun e => dG (e ▸ hsrc)
  have hNm : NxA st s src ≠ 0#u64 → NxA st s src ∈ G.flatten := F.nxm _ hsrc
  have hNd : NxA st s src ≠ dest := fun e => by
    have h1 : NxA st s src ≠ 0#u64 := fun e0 => h0 dest hd (e ▸ e0)
    exact dG (e ▸ hNm h1)
  refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.lr hO (LR.self s) os hd hsd hdc hsc hsc0 hw
    (fun h => inOS _ (hNm h))) (cdt.insert_with_cap.srcU hO os hd hsd hsc hw (fun h => inOS _ (hNm h)))) ?_
  rintro s' ⟨⟨hL, ed, -, ns, ek, -⟩, hsu⟩
  have hk : ∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s' y = capA st s y := ek
  have hLk : MdbLk st OS (insG src dest G) s' := by
    refine hM.ins h0 hsrc hd hd0 (by rw [ed]; exact hnc) (fun y hy hyd => ?_) ?_ ?_ ?_ (fun hN => ?_)
      (fun y hy h1 h2 => ?_) (fun y hy h1 h2 => ?_)
    · by_cases e : y = src
      · rw [e]
        exact ⟨fun h => absurd h ns, fun h => absurd h hs0⟩
      · rw [hk y hy e hyd]
    · rw [(hL src os).2]; simp
    · rw [(hL dest hd).1]; simp [hNd.symm]
    · rw [(hL dest hd).2]; simp [hsd.symm]
    · rw [(hL _ (inOS _ (hNm hN))).1]; simp [hN]
    · rw [(hL y hy).2]; simp [h1, h2]
    · rw [(hL y hy).1]; simp [h1, h2]
  have hdp : ∀ z, par z ≠ some dest := fun z e => dG (hT.tree.par_mem z dest e).2
  have hdn' : par dest = none := by
    cases e : par dest with
    | none => rfl
    | some q => exact absurd (hT.tree.par_mem dest q e).1 dG
  refine ⟨hLk, by rw [insG_eq]; exact hT.tree.insert hsrc dG (by cases bp; exacts [Or.inr ⟨rfl, hsib rfl⟩, Or.inl rfl]), ?_⟩
  rcases hA with hA | hA
  · have hfib : ∀ p b i e, capA st s src = .Untyped p b i e → i.val ≤ 2 ^ b.val :=
      fun p b i e h => hT.ut.fib src os p b i e h
    have hs : UA (capA st s' src) (capA st s src) := by
      rw [hsc]; exact hsu.1.ua fun p b i e h => hfib p b i e (hsc.trans h)
    have hdA : UA (capA st s' dest) (capA st s src) := by rw [ed, hsc]; exact hA
    refine UtInvA.insGenA hT.ut hT.parIn os hd hsd hdp hdn' hk hs hdA
      (fun p b i e h => ?_) (fun hu => hut (by rw [← hsc]; exact hu)) bp (fun hu => hb (by rw [← hsc]; exact hu))
    rw [ed] at h
    obtain ⟨i0, e0, hsc0', -, -⟩ := hA.ut p b i e h
    obtain ⟨i1, h1, h2⟩ := hsu.2 p b i0 e0 i e hsc0' h
    exact ⟨i1, e0, h1, h2⟩
  · have hxk : capA st s' src = capA st s src := by
      rcases hsu.1 with e | ⟨p, b, j, e0, j1, es, -, -⟩
      · rw [e, hsc]
      · have h := hA.cnu
        rw [es] at h
        simp [isUtA] at h
    refine hT.ut.insSubGen hT.parIn os hd hsd hdp hdn' (fun y hy hyd => ?_) (by rw [ed, hsc]; exact hA) bp
    by_cases e : y = src
    · rw [e]; exact hxk
    · exact hk y hy e hyd

end gen

/-! ## The spec's outcome -/

/-- The state after `cap_insert`'s `set_cap`: its CDT and original-cap updates (x86 `capInsert_eq`'s state). -/
def insFinA (σ : State Unit) (src dst : CslotPtr) (b v : Bool) : State Unit :=
  { σ with
    cdt := Function.update σ.cdt dst (if b then some src else σ.cdt src)
    isOriginalCap := Function.update σ.isOriginalCap dst v }

open Classical in
/-- l4v's parent test of `cap_insert` (`should_be_parent_of`, with `is_cap_revocable` for the new cap's flag). -/
def insBA (σ : State Unit) (src : CslotPtr) (a asc : Fl4SpecA64.Cap) : Bool :=
  decide (Fl4SpecA64.shouldBeParentOf asc (σ.isOriginalCap src) a (decide (Fl4SpecA64.isCapRevocable a asc)))

open Classical in
/-- **An outcome of `cap_insert`** (x86 `capInsert_eq`, as a membership). -/
theorem capInsert_memA {σ σ1 σ2 : State Unit} {a asc : Fl4SpecA64.Cap} {src dst : CslotPtr}
    (hgs : (asc, σ) ∈ (getCap (Z := Unit) src σ).1) (hgd : (Fl4SpecA64.Cap.nullCap, σ) ∈ (getCap (Z := Unit) dst σ).1)
    (h1 : ((), σ1) ∈ (Fl4SpecA64.setUntypedCapAsFull (Z := Unit) asc a src σ).1)
    (h2 : ((), σ2) ∈ (setCap (Z := Unit) a dst σ1).1) :
    ((), insFinA σ2 src dst (decide (Fl4SpecA64.shouldBeParentOf asc (σ2.isOriginalCap src) a
      (decide (Fl4SpecA64.isCapRevocable a asc)))) (decide (Fl4SpecA64.isCapRevocable a asc))) ∈
      (Fl4SpecA64.capInsert (Z := Unit) a src dst σ).1 := by
  unfold Fl4SpecA64.capInsert
  refine mem_bindA.2 ⟨(asc, σ), hgs, ?_⟩
  refine mem_bindA.2 ⟨(_, σ), rfl, ?_⟩
  refine mem_bindA.2 ⟨(.nullCap, σ), hgd, ?_⟩
  refine mem_bindA.2 ⟨((), σ), ⟨rfl, rfl⟩, ?_⟩
  refine mem_bindA.2 ⟨((), σ1), h1, ?_⟩
  refine mem_bindA.2 ⟨((), σ2), h2, ?_⟩
  refine mem_bindA.2 ⟨(σ2.isOriginalCap, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨(_, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨(σ2.cdt src, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨(σ2.cdt dst, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨((), _), mem_bindA.2 ⟨(σ2.cdt, σ2), rfl, mem_bindA.2 ⟨(σ2, σ2), rfl, rfl⟩⟩, ?_⟩
  refine mem_bindA.2 ⟨((), _), doExtendedOp_memA _ _, ?_⟩
  exact mem_bindA.2 ⟨(_, _), rfl, rfl⟩

theorem SpecSlotA.insFin (σ : State Unit) (src dst : CslotPtr) (b v : Bool) : SpecSlotA σ (insFinA σ src dst b v) :=
  ⟨SpecGlobA.ofKey rfl, fun _ => Or.inl rfl⟩

/-- `StateRelA` across a memory with the same caps at every slot word. -/
theorem StateRelA.congrA {th : TypedHeapA} {mem mem' : U64 → U64} {σ : State Unit} (h : StateRelA th mem σ)
    (hc : ∀ y, SlotWA th y → capAtA mem' y = capAtA mem y) : StateRelA th mem' σ where
  cnode p r hp := by
    obtain ⟨cs, h1, h2, h3⟩ := h.cnode p r hp
    refine ⟨cs, h1, h2, fun idx hl => ?_⟩
    obtain ⟨ac, e, hr⟩ := h3 idx hl
    exact ⟨ac, e, by rw [hc _ (Or.inr ⟨p, r, hp, idx, hl, rfl⟩)]; exact hr⟩
  tcb t ht := by
    obtain ⟨x, h1, h2⟩ := h.tcb t ht
    refine ⟨x, h1, fun i hi => ?_⟩
    obtain ⟨ac, e, hr⟩ := h2 i hi
    exact ⟨ac, e, by rw [hc _ (Or.inl ⟨t, Or.inr ⟨ht, i, hi, rfl⟩⟩)]; exact hr⟩

/-! ## The CDT after `cap_insert` -/

/-- The ghost after inserting `dest` after `src`, as its child iff `b` (x86 `insG`). -/
def insGA (G : MdbGhostA) (src dest : U64) (b : Bool) : MdbGhostA :=
  ⟨insG src dest G.chains, Function.update G.par dest (if b then some src else G.par src)⟩

section cdt
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The spec's CDT after `cap_insert`** against the ghost with `dest` inserted (x86 `CdtRel.insert`). -/
theorem CdtRelA.insertA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {s s' : S} {σ σ' : State Unit}
    {G : MdbGhostA} (hC : CdtRelA st th s σ G) {chains' : List (List U64)} {srcSl destSl : CslotPtr}
    (hs : AbsSlotA th srcSl) (hd : AbsSlotA th destSl) (b v : Bool)
    (htr : TreeA st {a | IsSlotA th a} chains' (Function.update G.par (cslotAddrA destSl)
      (if b then some (cslotAddrA srcSl) else G.par (cslotAddrA srcSl))) s')
    (hcdt : σ'.cdt = Function.update σ.cdt destSl (if b then some srcSl else σ.cdt srcSl))
    (hio : σ'.isOriginalCap = Function.update σ.isOriginalCap destSl v)
    (hrev : ∀ sl, AbsSlotA th sl →
      revA (L.mem s') (cslotAddrA sl) = if sl = destSl then v else revA (L.mem s) (cslotAddrA sl))
    (hne : srcSl ≠ destSl) (hb : b = true → σ.isOriginalCap srcSl = true) (hnd : ∀ sl, σ.cdt sl ≠ some destSl) :
    CdtRelA st th s' σ' ⟨chains', Function.update G.par (cslotAddrA destSl)
      (if b then some (cslotAddrA srcSl) else G.par (cslotAddrA srcSl))⟩ := by
  refine CdtRelA.mkA htr ?_ ?_ ?_ ?_ ?_
  · intro sl hsl
    show Option.map cslotAddrA (σ'.cdt sl) = Function.update G.par _ _ (cslotAddrA sl)
    rw [hcdt]
    by_cases he : sl = destSl
    · subst he
      simp only [Function.update_self]
      cases b
      · simpa using hC.cdt srcSl hs
      · simp
    · have hne : cslotAddrA sl ≠ cslotAddrA destSl := fun e => he (cslotAddrA_inj hP hsl hd e)
      simp only [Function.update_of_ne he, Function.update_of_ne hne]
      exact hC.cdt sl hsl
  · intro sl q hq
    rw [hcdt] at hq
    by_cases he : sl = destSl
    · subst he
      simp only [Function.update_self] at hq
      cases b
      · exact ⟨hd, (hC.cdt_slot _ _ (by simpa using hq)).2⟩
      · simp at hq; subst hq; exact ⟨hd, hs⟩
    · rw [Function.update_of_ne he] at hq; exact hC.cdt_slot sl q hq
  · intro sl hsl
    rw [hio, hrev _ hsl]
    by_cases he : sl = destSl
    · subst he; simp
    · simp only [Function.update_of_ne he, he, ↓reduceIte]
      exact hC.orig sl hsl
  · intro a x hax
    by_cases he : a = cslotAddrA destSl
    · exact ⟨destSl, hd, he.symm⟩
    · change Function.update G.par _ _ a = some x at hax
      rw [Function.update_of_ne he] at hax
      exact hC.par_slot a x hax
  · -- (gen 7) every parent is original: `dest`'s parent is `src` only when `b` (then original, `hb`)
    intro sl q hq
    rw [hcdt] at hq
    rw [hio]
    by_cases he : sl = destSl
    · subst he
      simp only [Function.update_self] at hq
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hq
        rw [Function.update_of_ne (fun e => hnd srcSl (by rw [← e]; exact hq))]; exact hC.po _ _ hq
      · simp only [↓reduceIte, Option.some.injEq] at hq
        subst hq
        rw [Function.update_of_ne hne]; exact hb rfl
    · rw [Function.update_of_ne he] at hq
      rw [Function.update_of_ne (fun e => hnd sl (by rw [← e]; exact hq))]; exact hC.po _ _ hq

end cdt

/-! ## The joint leaf -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem CapEqA.isCapRevocable_eq {nc sc : capability.Cap} {anc asc : Fl4SpecA64.Cap}
    (h1 : CapEqA nc anc) (h2 : CapEqA sc asc) :
    Fl4SpecA64.isCapRevocable anc asc ↔ Fl4SpecA64.isCapRevocable (absCapA nc) (absCapA sc) := by
  have h1' : Fl4SpecA64.isCapRevocable anc asc ↔ Fl4SpecA64.isCapRevocable (absCapA nc) asc := by
    cases nc with
    | PageTable p m asid va =>
      cases m
      · rw [← h1]
      · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp h1
        simp [absCapA, mapDataA, Fl4SpecA64.isCapRevocable, Fl4SpecA64.archIsCapRevocable]
    | _ => rw [← h1]
  rw [h1']
  cases sc with
  | PageTable p m asid va =>
    cases m
    · rw [← h2]
    · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp h2
      cases nc <;> simp only [absCapA, absFrameE] <;> (try split_ifs) <;>
        simp [mapDataA, Fl4SpecA64.isCapRevocable, Fl4SpecA64.archIsCapRevocable, Fl4SpecA64.capEpBadge]
  | _ => rw [← h2]

private theorem CapEqA.setUntypedCapAsFull_eq {sc nc : capability.Cap} {asc anc : Fl4SpecA64.Cap}
    (h1 : CapEqA sc asc) (h2 : CapEqA nc anc) (ss : CslotPtr) (σ : State Unit) :
    Fl4SpecA64.setUntypedCapAsFull (Z := Unit) asc anc ss σ =
      Fl4SpecA64.setUntypedCapAsFull (Z := Unit) (absCapA sc) (absCapA nc) ss σ := by
  have h1' : Fl4SpecA64.setUntypedCapAsFull (Z := Unit) asc anc ss σ =
      Fl4SpecA64.setUntypedCapAsFull (Z := Unit) (absCapA sc) anc ss σ := by
    cases sc with
    | PageTable p m asid va =>
      cases m
      · rw [← h1]
      · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp h1
        simp [Fl4SpecA64.setUntypedCapAsFull, Fl4SpecA64.isUntypedCap, absCapA]
    | _ => rw [← h1]
  rw [h1']
  cases nc with
  | PageTable p m asid va =>
    cases m
    · rw [← h2]
    · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp h2
      simp [Fl4SpecA64.setUntypedCapAsFull, Fl4SpecA64.isUntypedCap, absCapA]
  | _ => rw [← h2]

private theorem CapEqA.shouldBeParentOf_eq {sc nc : capability.Cap} {asc anc : Fl4SpecA64.Cap}
    (h1 : CapEqA sc asc) (h2 : CapEqA nc anc) (o r : Bool) :
    Fl4SpecA64.shouldBeParentOf asc o anc r ↔ Fl4SpecA64.shouldBeParentOf (absCapA sc) o (absCapA nc) r := by
  have hsr : Fl4SpecA64.sameRegionAs asc anc ↔ Fl4SpecA64.sameRegionAs (absCapA sc) (absCapA nc) := by
    have ha : Fl4SpecA64.sameRegionAs asc anc ↔ Fl4SpecA64.sameRegionAs (absCapA sc) anc := by
      cases sc with
      | PageTable p m asid va =>
        cases m
        · rw [← h1]
        · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp h1
          cases anc <;> simp [Fl4SpecA64.sameRegionAs, Fl4SpecA64.archSameRegionAs, absCapA, mapDataA]
      | _ => rw [← h1]
    rw [ha]
    cases nc with
    | PageTable p m asid va =>
      cases m
      · rw [← h2]
      · obtain ⟨w1, w2, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp h2
        have hp1 : Fl4SpecA64.isPhysical (.archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (w1, w2)))) =
            Fl4SpecA64.isPhysical (.archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (asidOfA asid, va.bv)))) := rfl
        have hp2 : Fl4SpecA64.objRefOf (.archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (w1, w2)))) =
            Fl4SpecA64.objRefOf (.archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (asidOfA asid, va.bv)))) := rfl
        have hp3 : Fl4SpecA64.objSize (.archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (w1, w2)))) =
            Fl4SpecA64.objSize (.archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (asidOfA asid, va.bv)))) := rfl
        have hp4 : Fl4SpecA64.isIrqControlDescendant (.pageTableCap (specPtr p) .normalPtT (some (w1, w2))) =
            Fl4SpecA64.isIrqControlDescendant (.pageTableCap (specPtr p) .normalPtT (some (asidOfA asid, va.bv))) := rfl
        generalize absCapA sc = asc0
        cases asc0 with
        | archObjectCap ac =>
          cases ac <;> simp [Fl4SpecA64.sameRegionAs, Fl4SpecA64.archSameRegionAs,
            Fl4SpecA64.ArchCap.isFrameCap, Fl4SpecA64.ArchCap.isSMCCap, Fl4SpecA64.ArchCap.acapObj,
            Fl4SpecA64.ArchCap.acapFsize, absCapA, mapDataA]
        | _ =>
          simp [Fl4SpecA64.sameRegionAs, Fl4SpecA64.isEpCap, Fl4SpecA64.isNtfnCap, Fl4SpecA64.isCnodeCap,
            Fl4SpecA64.isThreadCap, Fl4SpecA64.isSchedContextCap, Fl4SpecA64.isArchCap,
            Fl4SpecA64.Cap.theArchCap, absCapA, mapDataA, hp1, hp2, hp3, hp4]
    | _ => rw [← h2]
  have h1' : Fl4SpecA64.shouldBeParentOf asc o anc r ↔
      (o ∧ Fl4SpecA64.sameRegionAs (absCapA sc) (absCapA nc) ∧
        (match absCapA sc with
         | .endpointCap _ badge _ => badge ≠ 0 → Fl4SpecA64.capEpBadge (absCapA nc) = badge ∧ ¬r
         | .notificationCap _ badge _ => badge ≠ 0 → Fl4SpecA64.capEpBadge (absCapA nc) = badge ∧ ¬r
         | .archObjectCap ac => Fl4SpecA64.shouldBeArchParentOf ac (absCapA nc).theArchCap r
         | _ => True)) := by
    unfold Fl4SpecA64.shouldBeParentOf
    rw [hsr]
    have hbd : Fl4SpecA64.capEpBadge anc = Fl4SpecA64.capEpBadge (absCapA nc) := by
      cases nc with
      | PageTable p m asid va =>
        cases m
        · rw [← h2]
        · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp h2; rfl
      | _ => rw [← h2]
    have harch : ∀ ac, Fl4SpecA64.shouldBeArchParentOf ac anc.theArchCap r ↔
        Fl4SpecA64.shouldBeArchParentOf ac (absCapA nc).theArchCap r := by
      intro ac
      cases nc with
      | PageTable p m asid va =>
        cases m
        · rw [← h2]
        · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp h2
          simp [Fl4SpecA64.shouldBeArchParentOf, Fl4SpecA64.Cap.theArchCap, Fl4SpecA64.ArchCap.acapSmcBadge, absCapA, mapDataA]
      | _ => rw [← h2]
    cases sc with
    | PageTable p m asid va =>
      cases m
      · rw [← h1]; simp [absCapA, harch]
      · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp h1
        simp [absCapA, mapDataA, Fl4SpecA64.shouldBeArchParentOf, Fl4SpecA64.ArchCap.isSGISignalCap,
          Fl4SpecA64.ArchCap.isSMCCap]
    | _ =>
      rw [← h1]
      cases absCapA _ <;> simp [hbd, harch]
  exact h1'

open Classical in
set_option maxHeartbeats 4000000 in
/-- **FL4's `cdt::insert` refines l4v `cap_insert`** between two slots of the typed heap (gen 8: CNode or
TCB slots, `AbsSlotA`), child or sibling (module docstring;
x86 `insert_refines`). -/
theorem cap_insert_refinesA {T Ω Sg OS : Set U64} {th : TypedHeapA} {kb : U64} (s : S) (σ : State Unit)
    (G : MdbGhostA) (hR : StateRelA th (L.mem s) σ) (hC : CdtRelA st th s σ G) (hP : PlaceA th kb)
    (hO : OSOK T Ω Sg OS) (hT : TreeA st OS G.chains G.par s) (hsub : ∀ y, IsSlotA th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA th y → capA st s y = .Null)
    {ss sd : CslotPtr} (hAs : AbsSlotA th ss) (hAd : AbsSlotA th sd)
    (hsn : capAtA (L.mem s) (cslotAddrA ss) ≠ .Null)
    (hdn : capAtA (L.mem s) (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {anc : Fl4SpecA64.Cap} (hwf : CapWfA nc) (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hal : UA nc (capA st s (cslotAddrA ss)) ∨ Fl4ProofsA64.P1.W7.R.ST.SubA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hut : isUtA (capA st s (cslotAddrA ss)) = true →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc G.par y (cslotAddrA ss))
    (hub : isUtA (capA st s (cslotAddrA ss)) = true →
      insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = true)
    (hsib : insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = false →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc G.par y (cslotAddrA ss)) :
    cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 ∧
        StateRelA th (L.mem s') σ' ∧
        CdtRelA st th s' σ' (insGA G (cslotAddrA ss) (cslotAddrA sd)
          (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) ∧
        TreeA st OS (insG (cslotAddrA ss) (cslotAddrA sd) G.chains)
          (insGA G (cslotAddrA ss) (cslotAddrA sd)
            (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))).par s' ∧
        SpecSlotA σ σ' ∧
        ∀ y, IsSlotA th y → capAtA (L.mem s') y = capAtA (L.mem s) y ∨ capAtA (L.mem s') y = nc ∨
          ∃ p b i e, capAtA (L.mem s') y = .Untyped p b i e ⦄ := by
  have hsS := hAs.isSlot hP
  have hdS := hAd.isSlot hP
  have hsG : cslotAddrA ss ∈ G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hsS, hsn⟩
  have hdG : cslotAddrA sd ∉ G.chains.flatten := fun m => ((hT.lk.members _).1 m).2 hdn
  have hsd : cslotAddrA ss ≠ cslotAddrA sd := fun e => hdG (e ▸ hsG)
  have hne : ss ≠ sd := fun e => hsd (by rw [e])
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  obtain ⟨asc, hgs, hsrel⟩ := hR.getAbsA hAs
  obtain ⟨adc, hgd, hdrel⟩ := hR.getAbsA hAd
  have hadc : adc = .nullCap := by
    have h := hdrel.2
    rw [hdn] at h; exact h.symm
  subst hadc
  have hisRev : Fl4SpecA64.isCapRevocable anc asc ↔
      Fl4SpecA64.isCapRevocable (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) :=
    CapEqA.isCapRevocable_eq hanc hsrel.2
  have hsetUtEq : Fl4SpecA64.setUntypedCapAsFull (Z := Unit) asc anc ss σ =
      Fl4SpecA64.setUntypedCapAsFull (Z := Unit) (absCapA (capA st s (cslotAddrA ss))) (absCapA nc) ss σ :=
    CapEqA.setUntypedCapAsFull_eq hsrel.2 hanc ss σ
  have hv : revFA nc (capA st s (cslotAddrA ss)) =
      decide (Fl4SpecA64.isCapRevocable (absCapA nc) (absCapA (capA st s (cslotAddrA ss)))) := by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact revFA_spec _ _ hk hwf
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_mono (WP.spec_and (WP.spec_and (insWC_treeGA hO hT hsG (hsub _ hdS) hdn hdc rfl hw hn hal hut
    (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss)))) hub hsib)
    (cdt.insert_with_cap.lr hO (LR.self s) (hsub _ hsS) (hsub _ hdS) hsd hdc rfl hsn hw
      (fun h => inOS _ (F.nxm _ hsG h))))
    (insWC_walkA hO (hsub _ hsS) (hsub _ hdS) hsd rfl hw (fun h => inOS _ (F.nxm _ hsG h)))) ?_
  rintro s' ⟨⟨hT', -, ed, -, -, ek, -⟩, hb, hdb, hfu, hnf⟩
  -- the memory with `dest`'s cap words from before
  have hm1 : ∀ y, IsSlotA th y → y ≠ cslotAddrA ss →
      capAtA (mixA (L.mem s) (L.mem s') (cslotAddrA sd)) y = capAtA (L.mem s) y := by
    intro y hy hys
    by_cases e : y = cslotAddrA sd
    · rw [e]; exact capAt_mixA_self _ _ _
    · rw [capAt_mixA_other _ _ (slot_ne8 hP hdS hy e)]; exact ek y (hsub y hy) hys e
  have hms : capAtA (mixA (L.mem s) (L.mem s') (cslotAddrA sd)) (cslotAddrA ss) =
      capA st s' (cslotAddrA ss) := capAt_mixA_other _ _ (slot_ne8 hP hdS hsS hsd)
  -- `set_untyped_cap_as_full`
  obtain ⟨σ1, h1, hR1, hSS1, hk1⟩ : ∃ σ1, ((), σ1) ∈ (Fl4SpecA64.setUntypedCapAsFull (Z := Unit)
      (absCapA (capA st s (cslotAddrA ss))) (absCapA nc) ss σ).1 ∧
      StateRelA th (mixA (L.mem s) (L.mem s') (cslotAddrA sd)) σ1 ∧ SpecSlotA σ σ1 ∧
      σ1.cdt = σ.cdt ∧ σ1.isOriginalCap = σ.isOriginalCap := by
    by_cases hc : FullCondA (capA st s (cslotAddrA ss)) nc
    · obtain ⟨p, b, i, d, i1, e1, e2, e3⟩ := hfu hc
      have hcf : CapRelA (capAtA (mixA (L.mem s) (L.mem s') (cslotAddrA sd)) (cslotAddrA ss))
          (Fl4SpecA64.maxFreeIndexUpdate (absCapA (capA st s (cslotAddrA ss)))) := by
        rw [hms, e2, e1]
        have hwu : CapWfA (capA st s (cslotAddrA ss)) := hsrel.1
        rw [e1] at hwu
        exact CapRelA.of_abs hwu (by simp only [absCapA, Fl4SpecA64.maxFreeIndexUpdate, Fl4SpecA64.freeIndexUpdate,
          Fl4SpecA64.maxFreeIndex, Fl4SpecA64.untypedSzBits, e3])
      obtain ⟨o, hm, hRx, hSx⟩ := StateRelA.setAbsA hR hP hAs hcf hm1
      refine ⟨_, ?_, hRx, hSx, rfl, rfl⟩
      unfold Fl4SpecA64.setUntypedCapAsFull
      rw [if_pos ((utCondA_iff _ _).2 hc)]
      exact hm
    · refine ⟨σ, ?_, hR.congrA fun y hy => ?_, SpecSlotA.refl σ, rfl, rfl⟩
      · unfold Fl4SpecA64.setUntypedCapAsFull
        rw [if_neg fun h => hc ((utCondA_iff _ _).1 h)]
        exact rfl
      · have hy' := slotW_isSlot hP hy
        by_cases e : y = cslotAddrA ss
        · rw [e, hms]; exact hnf hc
        · exact hm1 y hy' e
  -- `set_cap` of the new cap at `dest`
  obtain ⟨o2, h2, hR2, hS2⟩ := StateRelA.setAbsA (mem' := L.mem s') hR1 hP hAd (a := anc)
    (by show CapRelA (capA st s' _) _; rw [ed]; exact ⟨hwf, hanc⟩)
    (fun y hy hyd => (capAt_mixA_other _ _ (slot_ne8 hP hdS hy hyd)).symm)
  have h1' : ((), σ1) ∈ (Fl4SpecA64.setUntypedCapAsFull (Z := Unit) asc anc ss σ).1 := by
    rw [hsetUtEq]; exact h1
  have hinsEq : decide (Fl4SpecA64.isCapRevocable anc asc) =
      decide (Fl4SpecA64.isCapRevocable (absCapA nc) (absCapA (capA st s (cslotAddrA ss)))) :=
    decide_eq_decide.mpr hisRev
  have hsbEq : ∀ o r, Fl4SpecA64.shouldBeParentOf asc o anc r ↔
      Fl4SpecA64.shouldBeParentOf (absCapA (capA st s (cslotAddrA ss))) o (absCapA nc) r :=
    fun o r => CapEqA.shouldBeParentOf_eq hsrel.2 hanc o r
  have hmem := capInsert_memA hgs hgd h1' h2
  simp only [hinsEq, decide_eq_decide.mpr (hsbEq _ _)] at hmem
  refine ⟨_, hmem, hR2.of_kheap rfl,
    CdtRelA.insertA hP hC hAs hAd _ (decide (Fl4SpecA64.isCapRevocable (absCapA nc)
      (absCapA (capA st s (cslotAddrA ss))))) ?_ ?_ ?_ ?_ hne
      (fun h => by unfold insBA at h; exact (of_decide_eq_true h).1)
      (fun sl h => hdG (hC.tree.tree.par_mem _ _
        (by have e := hC.cdt sl (hC.cdt_slot sl _ h).1; rw [h] at e; rw [← e]; rfl)).2), hT',
    (hSS1.trans hS2).trans (SpecSlotA.insFin _ _ _ _ _),
    fun y hy => ?_⟩
  · refine hT'.sub (fun y hy => hsub y hy) fun y hy hn' => ?_
    have f1 : y ≠ cslotAddrA ss := fun e => hn' (e ▸ hsS)
    have f2 : y ≠ cslotAddrA sd := fun e => hn' (e ▸ hdS)
    rw [ek y hy f1 f2]; exact hnul y hy hn'
  · (simp only [insFinA, setObjA, hk1.1, hk1.2]) <;> rfl
  · (simp only [insFinA, setObjA, hk1.2]) <;> rfl
  · intro sl hsl
    by_cases e : sl = sd
    · rw [if_pos e, e, ← hv]; exact revA_of_val hdb
    · rw [if_neg e]
      exact revA_of_keep (hb _ (hsub _ (hsl.isSlot hP)) (fun h => e (cslotAddrA_inj hP hsl hAd h)))
  · by_cases f2 : y = cslotAddrA sd
    · exact Or.inr (Or.inl (by rw [f2]; exact ed))
    · by_cases f1 : y = cslotAddrA ss
      · by_cases hc : FullCondA (capA st s (cslotAddrA ss)) nc
        · obtain ⟨p, b, i, d, i1, -, e2, -⟩ := hfu hc
          exact Or.inr (Or.inr ⟨p, b, i1, d, by rw [f1]; exact e2⟩)
        · exact Or.inl (by rw [f1]; exact hnf hc)
      · exact Or.inl (ek y (hsub y hy) f1 f2)

variable {A : Type}

/-- **FL4's `cdt::insert` refines l4v `cap_insert` with the whole relation** (module docstring; ruling 11:49Z
step 2). `hno`: the new cap names counted objects. -/
theorem cap_insert_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {ss sd : CslotPtr} (hAs : AbsSlotA Z.th ss) (hAd : AbsSlotA Z.th sd)
    (hsn : capAtA (L.mem s) (cslotAddrA ss) ≠ .Null)
    (hdn : capAtA (L.mem s) (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {anc : Fl4SpecA64.Cap} (hwf : CapWfA nc) (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hut : isUtA (capA st s (cslotAddrA ss)) = true →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hub : isUtA (capA st s (cslotAddrA ss)) = true →
      insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = true)
    (hsib : insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = false →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hno : CapObjOkA Z nc) (hptn : PtSrcA Z.th Z.S1 Z.T2 (L.mem s) nc)
    (hrc : RootCopyA Z.th (L.mem s) nc) :
    cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 ∧
        JAtZAX (L := L) AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
          (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } s' a σ' m ∧
        TreeA st OS (insG (cslotAddrA ss) (cslotAddrA sd) Z.G.chains)
          (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
            (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))).par s' ∧
        (CapOkA σ.interruptIrqNode sd anc → ∀ n, SInvXA σ m n → SInvXA σ' m n) ⦄ := by
  have hO := E.sys.ent.os
  have hP := E.j.1.place
  have hsS : IsSlotA Z.th (cslotAddrA ss) := AbsSlotA.isSlot hP hAs
  have hdS : IsSlotA Z.th (cslotAddrA sd) := AbsSlotA.isSlot hP hAd
  have hsG : cslotAddrA ss ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hsS, hsn⟩
  have hdG : cslotAddrA sd ∉ Z.G.chains.flatten := fun m => ((hT.lk.members _).1 m).2 hdn
  have hsd : cslotAddrA ss ≠ cslotAddrA sd := fun e => hdG (e ▸ hsG)
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have hwr : cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) ⦃ s' =>
      WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) ⦄ := by
    unfold cdt.insert
    rw [capA_eq, bind_ok]
    exact WP.spec_mono (cdt.insert_with_cap.lrF (osokA hO) (LR.self s) (hsub _ hsS) (hsub _ hdS) hsd hdc rfl hsn hw
      (fun h => inOS _ (F.nxm _ hsG h))) fun _ h => h.1
  refine WP.spec_mono (WP.spec_and (cap_insert_refinesA s σ Z.G E.j.1.st E.j.1.cdt hP hO hT hsub hnul
    hAs hAd hsn hdn hdc hwf hanc hw hn (Or.inl hal) hk hut hub hsib) hwr) ?_
  rintro s' ⟨⟨σ', hm, hst, hcdt, hT', hSS, hcs⟩, hw'⟩
  refine ⟨σ', hm, E.j.of_slotWrites hw' (fun b hb' hb => footN_offA E b hb hb')
    (FootNA.aligned E.j.1 (bxi_nodes E.sys.ent.bxi) E.scAl E.ap.vcAl) _ hSS hst hcdt (fun y hy => ?_)
    (PtClosedA.ofTab (PtCapClosedA.of_ins hptn hcs) (TabClosedA.of_copy hcs hrc)), hT',
    fun hc n hI => SInvXA.capInsert hI hc hm⟩
  rcases hcs y hy with e | e | ⟨p, b, i, d, e⟩ <;> rw [e]
  · exact E.j.capObj hy
  · exact hno
  · exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), trivial⟩

end

end

end Fl4ProofsA64.P3
