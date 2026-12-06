/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): **parts of the table / heap bundle `UtAsmHeapInA`** of a
RAM creation, from A64 P1's creation end (`S1aRtIn`) and the set split of `utRt_j7SplitA`. Discharged here: the
type bound, block base and core, the kept slots, the new IPC objects' heap kinds, the new pages and roots in heap
objects, the new frame caps (none is a device cap, all lie in the source's free part) and the kept heap below the
free part.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtAsmHeapA
import Fl4ProofsA64.P3.UtFullJ7A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

local notation "wa" => core.num.U64.wrapping_add

private theorem ut_iteDevA {α : Type} {c : Prop} [Decidable c] {x y z : α} (h : (if c then x else y) = z) :
    (c ∧ x = z) ∨ (¬ c ∧ y = z) := by
  by_cases g : c
  · exact Or.inl ⟨g, (ite_eq_left g).symm.trans h⟩
  · exact Or.inr ⟨g, (ite_eq_right g).symm.trans h⟩

/-- A new cap of a RAM creation is no device frame. -/
theorem utNewCap_notDevFrA (n : Nat) (b u p : U64) (sz : _) (rights : _) (mapped ept : _) (asid va : _) :
    newCapA n b u false ≠ .Frame p sz rights true mapped ept asid va := by
  intro h
  unfold newCapA at h
  repeat
    rcases ut_iteDevA h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h
  cases h

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z Z' : XSetsA} {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}

structure UtApHeapOutA (st : machine.Store S) [L : LawfulStore st] (Z Z' : XSetsA) (H H' : Heap) (OS OS' : Set U64)
    (s s' : S) (x p sb fi nt us aligned : U64) (win : Nat) : Prop where
  nt15 : nt.val < 15
  ksb : L.ksb s' = L.ksb s
  cpu : L.cpu s' = L.cpu s
  src' : x ∈ OS'
  kept : ∀ u ∈ OS, u ≠ x → capA st s u ≠ .Null → u ∈ OS' ∧ capA st s' u = capA st s u
  heapN : ∀ r, (nt.val = 3 ∧ ∃ j < win, r = bjA aligned (zA nt.val us) j) → H' r = some .ntfn
  heapE : ∀ r, (nt.val = 2 ∧ ∃ j < win, r = bjA aligned (zA nt.val us) j) → H' r = some .ep
  heapR : ∀ r, (nt.val = 6 ∧ ∃ j < win, r = bjA aligned (zA nt.val us) j) → H' r = some .reply
  ptNew : ∀ r ∈ Z'.Pp ∪ Z'.S1, r ∈ Z.Pp ∪ Z.S1 ∨
    ∃ o z, H' o = some (.other z) ∧ o.val ≤ r.val ∧ r.val + 4096 ≤ o.val + 2 ^ z
  pagesNew : ∀ r ∈ Z'.Pp ∪ Z'.S1 ∪ Z'.T2 ∪ Z'.V, r ∈ Z.Pp ∪ Z.S1 ∪ Z.T2 ∪ Z.V ∨
    ∃ o z, H' o = some (.other z) ∧ o.val ≤ r.val ∧ r.val + 4096 ≤ o.val + 2 ^ z
  rootsNew : ∀ r ∈ Z'.X ∪ Z'.Y, r ∈ Z.X ∪ Z.Y ∨
    ∃ o z, H' o = some (.other z) ∧ o.val ≤ r.val ∧ r.val + 8192 ≤ o.val + 2 ^ z
  frSplit : ∃ New : U64 → Prop,
    (∀ y ∈ OS', isFrA (capA st s' y) = true ∨ RngKeyA (capA st s' y) →
      (∃ y0 ∈ OS, capA st s y0 = capA st s' y) ∨
        (New y ∧ p.val + fi.val ≤ (ptrA (capA st s' y)).val ∧ (ptrA (capA st s' y)).val < p.val + 2 ^ sb.val ∧
          (isFrA (capA st s' y) = true → topA (capA st s' y) < p.val + 2 ^ sb.val))) ∧
    ∀ y z, New y → New z → isFrA (capA st s' y) = true → ¬ RngKeyA (capA st s' z)
  devSplit : ∀ y ∈ OS', ∀ o size rights mapped ept asid va,
    capA st s' y = .Frame o size rights true mapped ept asid va →
    (∃ y0 ∈ OS, capA st s y0 = capA st s' y) ∨
      ∀ k, H' o = some k → (∃ bits, k = .other bits) ∧ False
  heapKeep : ∀ r : U64, ¬ (p.val + fi.val ≤ r.val ∧ r.val < p.val + 2 ^ sb.val) → H' r = H r

theorem utRt_heapInA
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hH1 : H1 = H) (ram : dev = false) (ksw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (cap' : ∃ nfi, capA st q slot = .Untyped p sb nfi false)
    (hlo : p.val + fi.val ≤ aligned.val)
    (F : UtJ7SplitA st Z Z' (s1aRtSlots OS1 dev nt us aligned win) s q slot p sb nt us aligned win.val)
    (roots : ∀ r ∈ Z'.X ∪ Z'.Y, r ∈ Z.X ∪ Z.Y ∨
      ((nt.val = 13 ∨ nt.val = 14) ∧ ∃ j < win.val, r = bjA aligned (zA nt.val us) j)) :
    UtApHeapOutA st Z Z' H H' OS (s1aRtSlots OS1 dev nt us aligned win) s q slot p sb fi nt us aligned win.val := by
  have U := E.creation
  have kb : L.ksb q = L.ksb s := E.ksb
  have FN := U.freshN E.kept (by rw [kb]; exact ksw)
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
  have inWin : ∀ j < win.val, p.val + fi.val ≤ (bjA aligned (zA nt.val us) j).val ∧
      (bjA aligned (zA nt.val us) j).val < p.val + 2 ^ sb.val := by
    intro j hj
    obtain ⟨v, le⟩ := bj_facts hj hfit
    have := Nat.two_pow_pos (zA nt.val us).val
    have aw := U.A.aw
    exact ⟨by omega, by omega⟩
  have newK : ∀ j < win.val, ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k :=
    fun j hj => U.hn ram j hj
  -- the slots of the grown set
  have split : ∀ y ∈ s1aRtSlots OS1 dev nt us aligned win,
      (y ∈ OS ∧ capA st q y = capA st s y) ∨ (∃ nfi, capA st q y = .Untyped p sb nfi false) ∨
        (∃ j < win.val, capA st q y = newCapA nt.val (bjA aligned (zA nt.val us) j) us false) ∨
        capA st q y = .Null := by
    rintro y (hy | hy)
    · by_cases es : y = slot
      · rw [es]
        exact Or.inr (Or.inl cap')
      by_cases ed : ∃ j, j < win.val ∧ y = djA dest off j
      · obtain ⟨j, hj, e⟩ := ed
        refine Or.inr (Or.inr (Or.inl ⟨j, hj, ?_⟩))
        rw [e, U.E.new j hj, ram]
      · refine Or.inl ⟨U.os y hy, ?_⟩
        rw [U.E.keep y hy es (fun j hj e => ed ⟨j, hj, e⟩), U.k1 y hy es]
    · exact Or.inr (Or.inr (Or.inr (FN.null y hy)))
  -- a new table page lies in a new object
  have newPage : ∀ r ∈ UtSchedNewA nt us aligned win.val,
      ∃ o z, H' o = some (.other z) ∧ o.val ≤ r.val ∧ r.val + 4096 ≤ o.val + 2 ^ z := by
    intro r ⟨j, hj, h⟩
    have kind : nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 13 ∨ nt.val = 14 := by
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    obtain ⟨-, size, typed, -, fit, -⟩ := E.newObj hj kind
    refine ⟨_, _, typed, ?_⟩
    have p12 : 4096 ≤ 2 ^ (zA nt.val us).val := by
      rcases size with e | e <;> rw [e] <;> norm_num
    have two : nt.val = 13 ∨ nt.val = 14 → 2 ^ (zA nt.val us).val = 8192 := by
      intro g
      have e : (zA nt.val us).val = 13 := by rcases g with g | g <;> simp [g, zA]
      rw [e]
      norm_num
    have hiV : nt.val = 13 ∨ nt.val = 14 →
        (wa (bjA aligned (zA nt.val us) j) 4096#u64).val = (bjA aligned (zA nt.val us) j).val + 4096 := by
      intro g
      have := two g
      rw [wa_val]
      exact Nat.mod_eq_of_lt (by simp; omega)
    rcases h with ⟨-, e⟩ | ⟨g, e | e⟩ | ⟨g, e | e⟩
    · rw [e]; exact ⟨le_rfl, by omega⟩
    · rw [e]; exact ⟨le_rfl, by omega⟩
    · rw [e, hiV (Or.inl g), two (Or.inl g)]; exact ⟨by omega, by omega⟩
    · rw [e]; exact ⟨le_rfl, by omega⟩
    · rw [e, hiV (Or.inr g), two (Or.inr g)]; exact ⟨by omega, by omega⟩
  have newV : nt.val = 12 → ∀ j < win.val,
      ∃ o z, H' o = some (.other z) ∧ o.val ≤ (bjA aligned (zA nt.val us) j).val ∧
        (bjA aligned (zA nt.val us) j).val + 4096 ≤ o.val + 2 ^ z := by
    intro h12 j hj
    exact ⟨_, 12, newK j hj _ (by rw [h12]; rfl), le_rfl, by norm_num⟩
  refine
    { nt15 := U.A.hn
      ksb := kb
      cpu := U.E.fr.2.1.trans U.w1.2.1
      src' := Or.inl U.src
      kept := fun u hu ne nn => E.capKeep hu nn ne
      heapN := fun r ⟨h, j, hj, e⟩ => by rw [e]; exact newK j hj _ (by rw [h]; rfl)
      heapE := fun r ⟨h, j, hj, e⟩ => by rw [e]; exact newK j hj _ (by rw [h]; rfl)
      heapR := fun r ⟨h, j, hj, e⟩ => by rw [e]; exact newK j hj _ (by rw [h]; rfl)
      ptNew := fun r hr => ?_
      pagesNew := fun r hr => ?_
      rootsNew := fun r hr => ?_
      frSplit := ⟨fun y => ∃ j < win.val, capA st q y = newCapA nt.val (bjA aligned (zA nt.val us) j) us false,
        fun y hy hk => ?_, fun y z ⟨j, _, ey⟩ ⟨l, _, ez⟩ fy kz => ?_⟩
      devSplit := fun y hy o size rights mapped ept asid va hc => ?_
      heapKeep := fun r hr => ?_ }
  · rcases hr with h | h
    · exact Or.inl (Or.inl (F.pp r h).1)
    · rcases F.s1 r h with ⟨old, -⟩ | new
      · exact Or.inl (Or.inr old)
      · exact Or.inr (newPage r new)
  · rcases hr with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (F.pp r h).1)))
    · rcases F.s1 r h with ⟨old, -⟩ | new
      · exact Or.inl (Or.inl (Or.inl (Or.inr old)))
      · exact Or.inr (newPage r new)
    · rcases F.t2 r h with ⟨old, -⟩ | new
      · exact Or.inl (Or.inl (Or.inr old))
      · exact Or.inr (newPage r new)
    · rcases F.v r h with ⟨old, -⟩ | ⟨h12, j, hj, e⟩
      · exact Or.inl (Or.inr old)
      · rw [e]; exact Or.inr (newV h12 j hj)
  · rcases roots r hr with old | ⟨g, j, hj, e⟩
    · exact Or.inl old
    have kind : nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 13 ∨ nt.val = 14 := by omega
    obtain ⟨-, -, typed, -⟩ := E.newObj hj kind
    have e13 : (zA nt.val us).val = 13 := by rcases g with g | g <;> simp [g, zA]
    refine Or.inr ⟨_, _, typed, by rw [e], ?_⟩
    rw [e, e13]
    norm_num
  · rcases split y hy with ⟨old, k⟩ | ⟨nfi, k⟩ | ⟨j, hj, k⟩ | k
    · exact Or.inl ⟨y, old, k.symm⟩
    · rw [k] at hk
      rcases hk with hk | hk
      · cases hk
      · have := hk.2.1; simp [isUtA] at this
    · refine Or.inr ⟨⟨j, hj, k⟩, ?_⟩
      rw [k, newCapA_ptr]
      obtain ⟨nfi0, hq0⟩ := cap'
      exact ⟨(inWin j hj).1, (inWin j hj).2, fun _ => utRt_newTopA U.A.hn hj (capA_ut_b hq0) U.A.pa U.A.aw hfit false⟩
    · rw [k] at hk
      rcases hk with hk | hk
      · cases hk
      · have h1 := hk.1
        have e := physA_eq capability.Cap.Null
        simp only [objects.cap_is_physical] at e
        rw [← okinj e] at h1
        cases h1
  · rw [ez] at kz
    rw [ey] at fy
    have := kz.2.2
    rw [utNewCap_frA nt.val (bjA aligned (zA nt.val us) l) (bjA aligned (zA nt.val us) j), fy] at this
    cases this
  · rcases split y hy with ⟨old, k⟩ | ⟨nfi, k⟩ | ⟨j, hj, k⟩ | k
    · exact Or.inl ⟨y, old, k.symm⟩
    · rw [k] at hc; cases hc
    · rw [k] at hc; exact absurd hc (utNewCap_notDevFrA _ _ _ _ _ _ _ _ _ _)
    · rw [k] at hc; cases hc
  · cases h : H r with
    | some k => exact U.grow r k (by rw [hH1]; exact h)
    | none =>
      cases h' : H' r with
      | none => rfl
      | some k =>
        rcases U.ex r k h' with old | ⟨-, j, hj, e, -⟩
        · rw [hH1, h] at old; cases old
        · exact absurd (by rw [e]; exact inWin j hj) hr

end

end Fl4ProofsA64.P3
