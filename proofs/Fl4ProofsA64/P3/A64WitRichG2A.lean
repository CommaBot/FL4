/-
P3 (aarch64, A64 P7, line `rich`, E1 part G2): **the CSpace / CDT / cap fields of the whole-record witness at `w1r`**
(`RichG2`, `P3/A64WitRichRecA`).

Pattern: every cap of `richOS` is a `w1` cap (the slot reads what `w1S` reads: `capR_split` + `capV_split`), one of the
five `w1v` caps `newC k`, a VCPU cap `vcC k`, the device Untyped `devC`, or `Null` (`tv`'s slots). The `w1` caps' facts
are lifted from `w1_stage3` (`W1W`: `JStage3EntryA` at `w1` with trivial `AR`, `J5`, `J7`); the new caps are checked
directly. Hypotheses: `BootLay1`, `BootCanon`, the layout side conditions of `w1_stage3`. Named premises: none.
New module.
-/
import Fl4ProofsA64.P3.A64WitRichG1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-- **`w1_stage3`'s record at `w1`** with the trivial arch relation and `J5` / `J7`. -/
abbrev W1W (kb ib : U64) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) : Prop :=
  JStage3EntryA bst (A := Unit) (fun _ _ => True) (w1ZA kb ib nc) (w1H kb ib nc)
    (w1OS kb ib nc) w1U (w1H kb ib nc).scs
    (Fl4ProofsA64.P2.BootEpB.w1Pp kb ib nc r now mt sl uw) w1Tb w1Lv
    (ib : U64).val ((ib : U64).val + nc * 8192) ∅ ∅ ∅ w1BfA (fun _ => [])
    (w1SchedScCoreA ib) nc (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True) (w1S kb ib nc r now mt sl uw) ()
    (w1SUA kb ib nc now mt sl uw) (w1MA ib nc)

section g2
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- **The caps of `richOS`.** -/
theorem rcap_cases (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ richOS kb ib nc) :
    (x ∈ w1OS kb ib nc ∧ capA bst SR x = capA bst S1 x) ∨ (∃ k, k < 5 ∧ capA bst SR x = newC k) ∨
      (∃ k, k < 2 ∧ capA bst SR x = vcC k) ∨ capA bst SR x = devC ∨ capA bst SR x = .Null := by
  rcases capR_split P hx with ⟨hw, e⟩ | ⟨k, hk, -, e⟩ | ⟨-, e⟩ | ⟨i, -, -, e⟩
  · rcases capV_split P hw with e' | ⟨k, hk, -, e', -⟩
    · exact Or.inl ⟨hw, e.trans e'⟩
    · exact Or.inr (Or.inl ⟨k, hk, e.trans e'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, hk, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr e)))

/-- A typed-heap slot of `w1r` is a `richOS` slot. -/
theorem richIsSlot (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {y : U64}
    (hy : IsSlotA (richThA kb ib nc) y) : y ∈ richOS kb ib nc := by
  obtain ⟨p, ⟨r', hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
  · unfold richThA at hr
    split_ifs at hr with h1 h2
    · cases hr
    · cases hr
    · exact Or.inl (w1v_isSlot hL hK P ⟨p, Or.inl ⟨r', hr, i, hi, rfl⟩⟩)
  · by_cases h1 : p = bwv TVn
    · subst h1
      unfold tcbSlotsA at hi
      refine Or.inr ⟨bwv i, by rw [bwv_val (n := i) (by omega)]; exact hi, ?_⟩
      apply UScalar.eq_of_val_eq
      rw [slotAddrA_val (by rw [vTV]; omega), slotIdx_val (by rw [vTV]; norm_num)
        (by rw [bwv_val (n := i) (by omega)]; exact hi), bwv_val (n := i) (by omega), vTV]
    · unfold richThA at ht
      split_ifs at ht with h2
      · cases ht
      · exact Or.inl (w1v_isSlot hL hK P ⟨p, Or.inr ⟨ht, i, hi, rfl⟩⟩)

theorem newC_cap_cases {c : capability.Cap} {k : Nat} (hk : k < 5) (e : c = newC k) :
    c = .Ept (bwv S2n) 0#u64 true 2#u64 0#u64 ∨ c = .HighVSpace (bwv HWn) true 3#u64 ∨
      c = .PageTable (bwv T2n) true 2#u64 0#u64 ∨ c = .PageTable (bwv UPn) false 0#u64 0#u64 ∨
      c = .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64 := by
  subst e
  interval_cases k <;> simp [newC]

/-- A cap that is none of the five pointing kinds satisfies `CapKindA`. -/
theorem capKind_other {H : Heap} {c : capability.Cap} (h1 : ∀ p b x y z w, c ≠ .Endpoint p b x y z w)
    (h2 : ∀ p b x y, c ≠ .Notification p b x y) (h3 : ∀ p g, c ≠ .Reply p g)
    (h4 : ∀ p sz, c ≠ .SchedContext p sz) (h5 : ∀ cpu, c ≠ .SchedControl cpu) : CapKindA H c :=
  ⟨fun p b x y z w e => absurd e (h1 p b x y z w), fun p b x y e => absurd e (h2 p b x y),
    fun p g e => absurd e (h3 p g), fun p sz e => absurd e (h4 p sz), fun cpu e => absurd e (h5 cpu)⟩

theorem capKind_new {H : Heap} {c : capability.Cap}
    (h : (∃ k, k < 5 ∧ c = newC k) ∨ (∃ k, k < 2 ∧ c = vcC k) ∨ c = devC ∨ c = .Null) : CapKindA H c := by
  refine capKind_other ?_ ?_ ?_ ?_ ?_ <;> intro <;> intros <;>
  rcases h with ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e <;> subst e <;> first | (interval_cases k <;> simp_all [newC, vcC]) | simp_all [vcC, devC]

end g2

end

end Fl4ProofsA64.P3.Wit
