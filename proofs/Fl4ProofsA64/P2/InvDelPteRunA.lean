/-
# P2 (line P2-A64I, generation 9): the leaf `unmap_page` of the CNodeDelete PTE arm (AArch64)

AArch64 only (hand-written), the counterpart of x86_64's `P2/InvDelPteRun.lean` (invj gen 4) and of the run section
of `P2/InvDelPteG.lean` (invj gen 6). AArch64's `unmap_page` finds the root by `vspace.unmap_root` (the ASID pool
entry tagged `ROOT_S1`, or `ROOT_HIGH` for the high window), the leaf by the 4-level `lookup_pt_slot`, tests the
leaf's shift against the frame size, then reads the leaf, tests `is_page` and the frame address, writes `0` and
invalidates: `invalidate_high_page` for a `ROOT_HIGH` root, `invalidate_page` otherwise (both `Arch` ops). Its error
arms are no-ops (`ok (s, a)`: no root, a shift other than the frame's, not a page, another frame), so the
wrong-shift `FailedLookup` of AArch64's `decode_page_map` has no counterpart here.

* `unmapLeaf … hi`: the tail of `unmap_page` from a level-3 leaf on; `hi` is the root's `ROOT_HIGH` flag;
* `unmapHi st s asid`: the flag `unmap_root` answers at `s` (`unmapHi_eq`);
* `VsRdG st V s asid va`: the walk at `s` (`unmap_root`, then `lookup_pt_slot` from the root it names) runs alike on
  the store guarded to `V` (x86_64 `VsRdG`; `VsRd st K` is `VsRdG st (VsW K)`);
* **`unmap_pteG`** / `unmap_pte`: `unmap_page` on a store `m'` at `x'` reading the walk's words as `st` at `s`, for
  the leaf `small_page_entry st s asid va` found, is `unmapLeaf` at it with `unmapHi st s asid`;
* `unmapLeaf.guard`, `unmapLeaf_st` (the state is kept or gets `e := 0`; the `Arch` state is kept or one of the two
  invalidations');
* `IoRSX` / `IoRSX.of` (x86_64 `P2/InvDelPteG.lean`'s, the same statements).

No named premise. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.InvDelPteEnt
import Fl4ProofsA64.P2.InvVsW
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout)

section leaf
variable {S : Type} {A : Type}

/-- The leaf part of AArch64 `unmap_page` (module docstring): `e` is the level-3 entry, `hi` the root's flag. -/
def unmapLeaf (m : machine.Store S) (ar : machine.Arch A) (x : S) (a : A) (e asid va fp : U64) (hi : Bool) :
    Result (S × A) := do
  let v ← m.read x e
  let b ← vspace.is_page v vspace.PAGE_BITS
  if b then
    let i1 ← vspace.page_base v vspace.PAGE_BITS
    let i2 ← layout.paddr fp
    if i1 != i2 then ok (x, a)
    else
      let s1 ← m.write x e 0#u64
      if hi then
        let a1 ← ar.invalidate_high_page a va
        ok (s1, a1)
      else
        let a1 ← ar.invalidate_page a asid va
        ok (s1, a1)
  else ok (x, a)

end leaf

section hi
variable {S : Type} (st : machine.Store S)

/-- The `ROOT_HIGH` flag `unmap_root` answers at `s` (`false` when it names no root). -/
noncomputable def unmapHi (s : S) (asid : U64) : Bool :=
  @decide (∃ r, vspace.unmap_root st s asid = ok (some (r, true))) (Classical.propDecidable _)

variable {st}

theorem unmapHi_eq {s : S} {asid r : U64} {hi : Bool} (h : vspace.unmap_root st s asid = ok (some (r, hi))) :
    unmapHi st s asid = hi := by
  unfold unmapHi
  cases hi with
  | true => exact @decide_eq_true _ (Classical.propDecidable _) ⟨r, h⟩
  | false =>
    refine @decide_eq_false _ (Classical.propDecidable _) ?_
    rintro ⟨r', h'⟩
    rw [h] at h'
    have e := ok_inj_ff h'
    simp at e

variable (st) in
/-- **`VsRd` for any word set `V`** (x86_64 `VsRdG`, AArch64 walk): `unmap_root` at `s`, and `lookup_pt_slot` from the
root it names, run alike on the store guarded to `V`. -/
def VsRdG (V : U64 → Prop) (s : S) (asid va : U64) : Prop :=
  vspace.unmap_root (PathObl.guard st V (fun _ => False)) s asid = vspace.unmap_root st s asid ∧
    ∀ root hi, vspace.unmap_root st s asid = ok (some (root, hi)) →
      vspace.lookup_pt_slot (PathObl.guard st V (fun _ => False)) s root va = vspace.lookup_pt_slot st s root va

end hi

section run
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

/-- (P2-A64I gen 9) **`unmap_page` of a mapped frame whose leaf the plan found**, for any walk read set `V`
(module docstring). -/
theorem unmap_pteG {V : U64 → Prop} {m' : machine.Store S} {x' s : S} {asid va fp e : U64}
    (hr : ∀ a, V a → m'.read x' a = st.read s a) (hk : m'.ks_base x' = st.ks_base s)
    (hV : VsRdG st V s asid va) (he : localinv.small_page_entry st s asid va = ok (some e)) (a : A) :
    vspace.unmap_page m' ar x' a .Small asid va fp = unmapLeaf m' ar x' a e asid va fp (unmapHi st s asid) := by
  unfold localinv.small_page_entry at he
  obtain ⟨o, eo, he⟩ := bind_eq_ok he
  have eo' : vspace.unmap_root m' x' asid = ok o := vspace.unmap_root.trV hr hk (by rw [hV.1]; exact eo)
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at he
    exact absurd (ok_inj_ff he) (by simp)
  | some x =>
    obtain ⟨root, hi⟩ := x
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at he
    unfold vspace.small_page_entry at he
    obtain ⟨lu, elu, he⟩ := bind_eq_ok he
    have hs : lu.shift = vspace.PAGE_BITS := by
      by_contra hs
      rw [if_neg hs] at he
      exact absurd (ok_inj_ff he) (by simp)
    rw [if_pos hs] at he
    have hx : lu.slot = e := Option.some.inj (ok_inj_ff he)
    have elu' : vspace.lookup_pt_slot m' x' root va = ok lu :=
      vspace.lookup_pt_slot.trV hr (by rw [hV.2 root hi eo]; exact elu)
    rw [unmapHi_eq eo]
    have hs' : (lu.shift != 12#u64) = false := by
      simp only [vspace.PAGE_BITS] at hs
      simp [hs]
    obtain ⟨sl, sh⟩ := lu
    simp only at hs hx hs'
    subst hx hs
    unfold vspace.unmap_page
    rw [eo', bind_ok]
    simp only [vspace.page_shift, capability.FrameSize.bits, bind_ok]
    show (do
      let lu ← vspace.lookup_pt_slot m' x' root va
      if (lu.shift != 12#u64) = true then ok (x', a) else _) = _
    rw [elu']
    first
      | simp only [bind_ok, hs', Bool.false_eq_true, ↓reduceIte]
      | simp only [bind_tc_ok, hs', Bool.false_eq_true, ↓reduceIte]
      | simp only [Bind.bind, bind_ok, hs', Bool.false_eq_true, ↓reduceIte]
    try rfl

/-- `unmap_pteG` at the walk read set `VsW K` (`VsRd`, the AArch64 form of x86_64's `unmap_pte`). -/
theorem unmap_pte {K : KLayout} {m' : machine.Store S} {x' s : S} {asid va fp e : U64}
    (hr : ∀ a, VsW K a → m'.read x' a = st.read s a) (hk : m'.ks_base x' = st.ks_base s)
    (hV : VsRd st K s asid va) (he : localinv.small_page_entry st s asid va = ok (some e)) (a : A) :
    vspace.unmap_page m' ar x' a .Small asid va fp = unmapLeaf m' ar x' a e asid va fp (unmapHi st s asid) :=
  unmap_pteG ar hr hk hV he a

/-- **`unmapLeaf` on a store answering the leaf's read / write as `st`.** -/
theorem unmapLeaf.guard {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
    (x : S) (a : A) {e : U64} (asid va fp : U64) {hi : Bool} (hR : R e) (hW : W e) :
    unmapLeaf gS ar x a e asid va fp hi = unmapLeaf st ar x a e asid va fp hi := by
  unfold unmapLeaf
  rw [gst_read hR]
  simp only [gst_write hW]

/-- **What `unmapLeaf` does on `st`**: the state is kept or gets `e := 0`; the `Arch` state is kept or one of the
two invalidations'. -/
theorem unmapLeaf_st {x y : S} {a a' : A} {e asid va fp : U64} {hi : Bool}
    (h : unmapLeaf st ar x a e asid va fp hi = ok (y, a')) :
    (y = x ∧ a' = a) ∨ (y = L.wr x e 0#u64 ∧
      (ar.invalidate_page a asid va = ok a' ∨ ar.invalidate_high_page a va = ok a')) := by
  unfold unmapLeaf at h
  rw [L.read_eq] at h
  simp only [bind_ok] at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have e1 := ok_inj_ff h
    simp only [Prod.mk.injEq] at e1
    exact Or.inl ⟨e1.1.symm, e1.2.symm⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    by_cases h1 : (i1 != i2) = true
    · rw [if_pos h1] at h
      have e1 := ok_inj_ff h
      simp only [Prod.mk.injEq] at e1
      exact Or.inl ⟨e1.1.symm, e1.2.symm⟩
    · rw [if_neg h1, L.write_eq] at h
      simp only [bind_ok] at h
      cases hi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a1, ea1, h⟩ := bind_eq_ok h
        have e1 := ok_inj_ff h
        simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        exact Or.inr ⟨rfl, Or.inl ea1⟩
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨a1, ea1, h⟩ := bind_eq_ok h
        have e1 := ok_inj_ff h
        simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        exact Or.inr ⟨rfl, Or.inr ea1⟩

end run

section rsx
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- `IoRS` minus every word of `X` other than `e` (x86_64 `P2/InvDelPteG.lean`; `IoRS` itself unchanged). -/
def IoRSX (K : KLayout) (Locks : S → U64 → Prop) (X : U64 → Prop) (e : U64) (s : S) (b : U64) : Prop :=
  IoRS (st := st) K Locks s b ∧ (X b → b = e)

theorem IoRSX.of {K : KLayout} {Locks : S → U64 → Prop} {X : U64 → Prop} {e : U64} {s : S} {b : U64}
    (h : IoRS (st := st) K Locks s b) (hx : ¬ X b) : IoRSX st K Locks X e s b :=
  ⟨h, fun h' => absurd h' hx⟩

end rsx

end Fl4ProofsA64.P2.PathObl
