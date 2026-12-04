/-
P3 (aarch64, A64-P3 Untyped W5): **the VSpace and extension records after a retype's creation** (`UtVsGrowA`
instantiated at the new objects).

A retype of window `[aligned, aligned + win·2^z)` adds its bases to one VSpace ghost set by type: a VSpace root
(type 8, depth 0) or page table (11, depth 1) to `Z.S1`, a Stage-2 root (13) to `Z.X`, a `HighVSpace` (14) to `Z.Y`.

* `utRt_vsGrowA`: the growth facts (`UtVsGrowA`) from the old pages lying off the window.
* `utRt_vsRelA`, `utRt_extVsA`: `VsRelA` / `ExtVsRelA` at the grown sets.
* `utRt_pmlA`, `utRt_stage2CoreA`, `utRt_highCoreA`: `JAtZA.pml`, `Stage2CoreA`, `HighVSpaceCoreA`.

Hypotheses: `hoff` (the old VSpace pages are off the window), the memory and spec facts of the creation (old words and
old spec objects kept; each new object's spec default; a new `HighVSpace`'s level-0 words), and the split of the caps
and spec objects into old and new. No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtVsGrowA
import Fl4ProofsA64.P3.JointA
import Fl4ProofsA64.P1.MdbTreeL

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-- The bases of a creation's window. -/
def utBasesA (aligned z : U64) (win : Nat) : Set U64 := {p | ∃ j < win, p = bjA aligned z j}

/-- The new Stage-1 roots. A retyped page table (type 11) is *not* in `Z.S1` until it is mapped
(record edit #8b-C item 15), so `ARMPageTable_Map` applies to it. -/
def utS1NewA (nt aligned z : U64) (win : Nat) : Set U64 :=
  {p | nt.val = 8 ∧ p ∈ utBasesA aligned z win}

/-- The new Stage-2 roots. -/
def utXNewA (nt aligned z : U64) (win : Nat) : Set U64 := {p | nt.val = 13 ∧ p ∈ utBasesA aligned z win}

/-- The new `HighVSpace`s. -/
def utYNewA (nt aligned z : U64) (win : Nat) : Set U64 := {p | nt.val = 14 ∧ p ∈ utBasesA aligned z win}

/-- The depths after the creation: a new root is at depth 0, a new page table at depth 1. -/
def utLvNewA (Lv : U64 → Nat) (nt aligned z : U64) (win : Nat) : U64 → Nat := fun p =>
  if p ∈ utS1NewA nt aligned z win then (if nt.val = 8 then 0 else 1) else Lv p

/-- A VSpace page of the old sets. -/
def UtOldPgA (Pp S1 X Y T2 : Set U64) (q : U64) : Prop :=
  q ∈ Pp ∨ q ∈ S1 ∨ q ∈ T2 ∨ q ∈ Y ∨ (∃ y ∈ Y, q = wa y 4096#u64) ∨ q ∈ X ∨ ∃ r ∈ X, q = wa r 4096#u64

/-- The creation window's placement. -/
structure UtWinZA (nt aligned z : U64) (win : Nat) : Prop where
  z64 : z.val < 64
  fit : aligned.val + win * 2 ^ z.val ≤ 2 ^ 64
  al : aligned.val % 2 ^ z.val = 0
  pg : nt.val = 8 ∨ nt.val = 11 → 12 ≤ z.val
  pg2 : nt.val = 13 ∨ nt.val = 14 → 13 ≤ z.val

section
variable {nt aligned z : U64} {win : Nat}

theorem utBase_inA (W : UtWinZA nt aligned z win) {b : U64} (h : b ∈ utBasesA aligned z win) :
    aligned.val ≤ b.val ∧ b.val + 2 ^ z.val ≤ aligned.val + win * 2 ^ z.val ∧ b.val % 2 ^ z.val = 0 := by
  obtain ⟨j, hj, rfl⟩ := h
  have h1 : (j + 1) * 2 ^ z.val ≤ win * 2 ^ z.val := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 : 0 < 2 ^ z.val := Nat.two_pow_pos _
  have := W.fit
  have e : (bjA aligned z j).val = aligned.val + j * 2 ^ z.val := bjA_val (by omega)
  rw [e]
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.add_mul_mod_self_right]
  exact W.al

/-- A base of a 8 KiB-or-larger type: 8 KiB-aligned, with its second page in the window. -/
theorem utBase_bigA (W : UtWinZA nt aligned z win) (hnt : nt.val = 13 ∨ nt.val = 14) {b : U64}
    (h : b ∈ utBasesA aligned z win) :
    8192 ∣ b.val ∧ (wa b 4096#u64).val = b.val + 4096 ∧ aligned.val ≤ b.val + 4096 ∧
      b.val + 4096 < aligned.val + win * 2 ^ z.val := by
  obtain ⟨h1, h2, h3⟩ := utBase_inA W h
  have h13 := W.pg2 hnt
  have d : 8192 ∣ 2 ^ z.val := by
    rw [show (8192 : Nat) = 2 ^ 13 by norm_num]
    exact Nat.pow_dvd_pow 2 h13
  have hz : 8192 ≤ 2 ^ z.val := by
    rw [show (8192 : Nat) = 2 ^ 13 by norm_num]
    exact Nat.pow_le_pow_right (by decide) h13
  have := W.fit
  have e : (wa b 4096#u64).val = b.val + 4096 := by
    rw [wa_valP, show (4096#u64 : U64).val = 4096 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨d.trans (Nat.dvd_of_mod_eq_zero h3), e, by omega, by omega⟩

variable {Pp S1 X Y T2 : Set U64} {Lv : U64 → Nat} {Sh2 : U64 → Nat} {mem mem' : U64 → U64} {ksb : U64}
  {σ σ' : Fl4SpecA64.State Unit}

/-- **The growth facts of a creation** (module docstring). -/
theorem utRt_vsGrowA (W : UtWinZA nt aligned z win)
    (V : VsRelA Pp S1 Lv X Y mem ksb σ) (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ)
    (hoff : ∀ q, UtOldPgA Pp S1 X Y T2 q → q.val < aligned.val ∨ aligned.val + win * 2 ^ z.val ≤ q.val)
    (hm : ∀ w, VsFootA Pp S1 Y ksb w → mem' w = mem w) (he : ∀ w, ExtFootE X Y T2 w → mem' w = mem w)
    (htab : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hk : ∀ q, q ∈ Pp ∨ q ∈ S1 ∨ q ∈ Y ∨ q ∈ X ∨ q ∈ T2 → σ'.kheap (specPtr q) = σ.kheap (specPtr q))
    (hpt : ∀ p ∈ utS1NewA nt aligned z win, ∃ t, σ'.kheap (specPtr p) = some (.archObj (.pageTable t)) ∧
      Fl4SpecA64.ptType t = ptTyA (if nt.val = 8 then 0 else 1))
    (hs2 : ∀ r ∈ utXNewA nt aligned z win, ∃ es, σ'.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hhv : ∀ y ∈ utYNewA nt aligned z win, (∃ l1, σ'.kheap (specPtr y) = some (.archObj (.ext (.highVSpace l1)))) ∧
      (dBitA (mem' (peAF y 511#u64)) 0 = true ∧ dBitA (mem' (peAF y 511#u64)) 1 = true ∧
        dTabA (mem' (peAF y 511#u64)) = wa y 4096#u64) ∧
      ∀ i : U64, i.val < 256 → mem' (peAF y i) = 0#u64) :
    UtVsGrowA Pp S1 (S1 ∪ utS1NewA nt aligned z win) X (X ∪ utXNewA nt aligned z win) Y
      (Y ∪ utYNewA nt aligned z win) T2 Lv (utLvNewA Lv nt aligned z win) mem mem' ksb σ σ' := by
  -- an old page is no new base and no second page of one
  have notB : ∀ q, UtOldPgA Pp S1 X Y T2 q → q ∉ utBasesA aligned z win := by
    intro q hq hb
    obtain ⟨h1, h2, -⟩ := utBase_inA W hb
    have := Nat.two_pow_pos z.val
    rcases hoff q hq with g | g <;> omega
  have notB2 : ∀ q, UtOldPgA Pp S1 X Y T2 q → ∀ b ∈ utBasesA aligned z win, nt.val = 13 ∨ nt.val = 14 →
      q ≠ wa b 4096#u64 := by
    intro q hq b hb hnt e
    obtain ⟨-, e', h1, h2⟩ := utBase_bigA W hnt hb
    have := congrArg UScalar.val e
    rcases hoff q hq with g | g <;> omega
  have oPp : ∀ q ∈ Pp, UtOldPgA Pp S1 X Y T2 q := fun q h => Or.inl h
  have oS1 : ∀ q ∈ S1, UtOldPgA Pp S1 X Y T2 q := fun q h => Or.inr (Or.inl h)
  have oT2 : ∀ q ∈ T2, UtOldPgA Pp S1 X Y T2 q := fun q h => Or.inr (Or.inr (Or.inl h))
  have oY : ∀ q ∈ Y, UtOldPgA Pp S1 X Y T2 q := fun q h => Or.inr (Or.inr (Or.inr (Or.inl h)))
  have oY2 : ∀ y ∈ Y, UtOldPgA Pp S1 X Y T2 (wa y 4096#u64) := fun y h =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, h, rfl⟩))))
  have oS2 : ∀ q ∈ S2PgE X T2, UtOldPgA Pp S1 X Y T2 q := by
    rintro q (h | ⟨r, hr, rfl | rfl⟩)
    · exact oT2 q h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩)))))
  have sn : ∀ q, UtOldPgA Pp S1 X Y T2 q → q ∉ utS1NewA nt aligned z win := fun q h g => notB q h g.2
  have xn : ∀ q, UtOldPgA Pp S1 X Y T2 q → q ∉ utXNewA nt aligned z win := fun q h g => notB q h g.2
  have yn : ∀ q, UtOldPgA Pp S1 X Y T2 q → q ∉ utYNewA nt aligned z win := fun q h g => notB q h g.2
  -- a word in the window is no old page
  have win_notOld : ∀ q : U64, aligned.val ≤ q.val → q.val < aligned.val + win * 2 ^ z.val →
      ¬ UtOldPgA Pp S1 X Y T2 q := fun q h1 h2 h => by
    rcases hoff q h with g | g <;> omega
  have baseW : ∀ b ∈ utBasesA aligned z win, ¬ UtOldPgA Pp S1 X Y T2 b := fun b hb h => notB b h hb
  refine
    { tb := Set.subset_union_left
      xs := Set.subset_union_left
      ys := Set.subset_union_left
      lv := fun p hp => ite_eq_right (sn p (oS1 p hp))
      kmem := hm
      kext := he
      ktab := htab
      kheap := hk
      newT := fun p hp hnp => ?_
      newY := fun y hy hny => ?_
      newX := fun r hr hnr => ?_
      ytb := fun y hy => ?_
      pgd := fun q hq => ?_
      t2x := fun t ht r hr => ?_
      ypg := fun y hy => ?_
      ypp := fun y hy => ?_ }
  · have hn : p ∈ utS1NewA nt aligned z win := hp.resolve_left hnp
    obtain ⟨-, -, hal⟩ := utBase_inA W hn.2
    have d : 4096 ∣ 2 ^ z.val := by
      rw [show (4096 : Nat) = 2 ^ 12 by norm_num]
      exact Nat.pow_dvd_pow 2 (W.pg (Or.inl hn.1))
    have e : utLvNewA Lv nt aligned z win p = if nt.val = 8 then 0 else 1 := ite_eq_left hn
    refine ⟨fun y hy e' => baseW p hn.2 (by rw [e']; exact oY2 y hy), by rw [e]; split <;> omega,
      d.trans (Nat.dvd_of_mod_eq_zero hal), ?_⟩
    rw [e]
    exact hpt p hn
  · have hn : y ∈ utYNewA nt aligned z win := hy.resolve_left hny
    exact ⟨(utBase_bigA W (Or.inr hn.1) hn.2).1, hhv y hn⟩
  · have hn : r ∈ utXNewA nt aligned z win := hr.resolve_left hnr
    exact ⟨(utBase_bigA W (Or.inl hn.1) hn.2).1, hs2 r hn⟩
  · rcases hy with hy | hy
    · rintro (g | g)
      · exact V.ytb y hy g
      · exact sn _ (oY2 y hy) g
    · obtain ⟨-, e, h1, h2⟩ := utBase_bigA W (Or.inr hy.1) hy.2
      rintro (g | g)
      · exact win_notOld _ (by rw [e]; exact h1) (by rw [e]; exact h2) (oS1 _ g)
      · have g' := g.1; rw [hy.1] at g'; omega
  · have old : q ∈ S2PgE X T2 → q ∉ VsPtA Pp (S1 ∪ utS1NewA nt aligned z win) (Y ∪ utYNewA nt aligned z win) ∧
        q ∉ Y ∪ utYNewA nt aligned z win := by
      intro g
      have o := oS2 q g
      obtain ⟨g1, g2⟩ := E.pgd q g
      have nY : q ∉ Y ∪ utYNewA nt aligned z win := by
        rintro (h | h)
        · exact g2 h
        · exact yn q o h
      refine ⟨?_, nY⟩
      rintro (h | (h | h) | ⟨y, (hy | hy), e⟩)
      · exact g1 (Or.inl h)
      · exact g1 (Or.inr (Or.inl h))
      · exact sn q o h
      · exact g1 (Or.inr (Or.inr ⟨y, hy, e⟩))
      · exact notB2 q o y hy.2 (Or.inr hy.1) e
    have new : ∀ r ∈ utXNewA nt aligned z win, q = r ∨ q = wa r 4096#u64 →
        q ∉ VsPtA Pp (S1 ∪ utS1NewA nt aligned z win) (Y ∪ utYNewA nt aligned z win) ∧
          q ∉ Y ∪ utYNewA nt aligned z win := by
      intro r hr e
      have nw : ¬ UtOldPgA Pp S1 X Y T2 q := by
        rcases e with rfl | rfl
        · exact baseW _ hr.2
        · obtain ⟨-, e, h1, h2⟩ := utBase_bigA W (Or.inl hr.1) hr.2
          exact win_notOld _ (by rw [e]; exact h1) (by rw [e]; exact h2)
      have noS : q ∉ utS1NewA nt aligned z win := fun g => by
        have g' := g.1; rw [hr.1] at g'; omega
      have noY : q ∉ utYNewA nt aligned z win := fun g => by
        have := g.1; rw [hr.1] at this; omega
      refine ⟨?_, ?_⟩
      · rintro (h | (h | h) | ⟨y, (hy | hy), e'⟩)
        · exact nw (oPp q h)
        · exact nw (oS1 q h)
        · exact noS h
        · exact nw (by rw [e']; exact oY2 y hy)
        · have := hy.1; rw [hr.1] at this; omega
      · rintro (h | h)
        · exact nw (oY q h)
        · exact noY h
    rcases hq with h | ⟨r, hr | hr, e⟩
    · exact old (Or.inl h)
    · exact old (Or.inr ⟨r, hr, e⟩)
    · exact new r hr e
  · rcases hr with hr | hr
    · exact E.t2x t ht r hr
    · obtain ⟨-, e, h1, h2⟩ := utBase_bigA W (Or.inl hr.1) hr.2
      exact ⟨fun g => baseW r hr.2 (by rw [← g]; exact oT2 t ht), fun g => win_notOld _ (by rw [e]; exact h1) (by rw [e]; exact h2) (by rw [← g]; exact oT2 t ht)⟩
  · rcases hy with hy | hy
    · rintro (h | (h | h) | ⟨y', (hy' | hy'), e⟩)
      · exact E.ypg y hy (Or.inl h)
      · exact E.ypg y hy (Or.inr (Or.inl h))
      · exact sn y (oY y hy) h
      · exact E.ypg y hy (Or.inr (Or.inr ⟨y', hy', e⟩))
      · exact notB2 y (oY y hy) y' hy'.2 (Or.inr hy'.1) e
    · rintro (h | (h | h) | ⟨y', (hy' | hy'), e⟩)
      · exact baseW y hy.2 (oPp y h)
      · exact baseW y hy.2 (oS1 y h)
      · have g := h.1; rw [hy.1] at g; omega
      · exact baseW y hy.2 (by rw [e]; exact oY2 y' hy')
      · have a := (utBase_bigA W (Or.inr hy.1) hy.2).1
        obtain ⟨b, e', -, -⟩ := utBase_bigA W (Or.inr hy'.1) hy'.2
        have := congrArg UScalar.val e
        omega
  · rcases hy with hy | hy
    · exact E.ypp y hy
    · obtain ⟨-, e, h1, h2⟩ := utBase_bigA W (Or.inr hy.1) hy.2
      exact fun g => win_notOld _ (by rw [e]; exact h1) (by rw [e]; exact h2) (oPp _ g)

end

/-! ## The extension records -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {nt aligned z : U64} {win : Nat}

/-- **`JAtZA.pml` after the creation**: a root cap is old, or a new VSpace root's (type 8). `hcap`: the root caps of
the new slots. -/
theorem utRt_pmlA {Z Z' : XSetsA} {s s' : S}
    (old : ∀ y, IsSlotA Z.th y → ∀ p mp asid, capAtA (L.mem s) y = .Pml4 p mp asid → p ∈ Z.S1 ∧ Z.Lv p = 0)
    (e1 : Z'.S1 = Z.S1 ∪ utS1NewA nt aligned z win) (e2 : Z'.Lv = utLvNewA Z.Lv nt aligned z win)
    (hfresh : ∀ p ∈ Z.S1, p ∉ utS1NewA nt aligned z win)
    (hcap : ∀ y, IsSlotA Z'.th y → ∀ p mp asid, capAtA (L.mem s') y = .Pml4 p mp asid →
      (∃ y0, IsSlotA Z.th y0 ∧ capAtA (L.mem s) y0 = .Pml4 p mp asid) ∨
        (nt.val = 8 ∧ p ∈ utBasesA aligned z win)) :
    ∀ y, IsSlotA Z'.th y → ∀ p mp asid, capAtA (L.mem s') y = .Pml4 p mp asid → p ∈ Z'.S1 ∧ Z'.Lv p = 0 := by
  intro y hy p mp asid h
  rw [e1, e2]
  rcases hcap y hy p mp asid h with ⟨y0, hy0, h0⟩ | ⟨h8, hb⟩
  · obtain ⟨a, b⟩ := old y0 hy0 p mp asid h0
    exact ⟨Or.inl a, (ite_eq_right (hfresh p a)).trans b⟩
  · have hn : p ∈ utS1NewA nt aligned z win := ⟨h8, hb⟩
    exact ⟨Or.inr hn, (ite_eq_left hn).trans (ite_eq_left h8)⟩

/-- **`Stage2CoreA` after the creation.** -/
theorem utRt_stage2CoreA {Z Z' : XSetsA} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (old : Stage2CoreA (L := L) Z s σ) (e1 : Z'.X = Z.X ∪ utXNewA nt aligned z win)
    (hk : ∀ r ∈ Z.X, σ'.kheap (specPtr r) = σ.kheap (specPtr r))
    (hnew : ∀ r ∈ utXNewA nt aligned z win, ∃ es, σ'.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hback : ∀ p es, σ'.kheap p = some (.archObj (.ext (.stage2Root es))) →
      σ.kheap p = some (.archObj (.ext (.stage2Root es))) ∨ ∃ r ∈ utXNewA nt aligned z win, specPtr r = p)
    (hcap : ∀ y, IsSlotA Z'.th y → ∀ p l mp asid va, capAtA (L.mem s') y = .Ept p l mp asid va →
      (∃ y0, IsSlotA Z.th y0 ∧ capAtA (L.mem s) y0 = .Ept p l mp asid va) ∨
        (nt.val = 13 ∧ p ∈ utBasesA aligned z win)) :
    Stage2CoreA (L := L) Z' s' σ' := by
  refine ⟨fun r hr => ?_, fun p es h => ?_, fun y hy p l mp asid va h => ?_⟩
  · rw [e1] at hr
    rcases hr with hr | hr
    · obtain ⟨es, h⟩ := old.obj r hr
      exact ⟨es, (hk r hr).trans h⟩
    · exact hnew r hr
  · rw [e1]
    rcases hback p es h with g | ⟨r, hr, e⟩
    · obtain ⟨r, hr, e⟩ := old.back p es g
      exact ⟨r, Or.inl hr, e⟩
    · exact ⟨r, Or.inr hr, e⟩
  · rw [e1]
    rcases hcap y hy p l mp asid va h with ⟨y0, hy0, h0⟩ | g
    · exact Or.inl (old.cap y0 hy0 p l mp asid va h0)
    · exact Or.inr g

/-- **`HighVSpaceCoreA` after the creation.** -/
theorem utRt_highCoreA {Z Z' : XSetsA} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (old : HighVSpaceCoreA (L := L) Z s σ) (e1 : Z'.Y = Z.Y ∪ utYNewA nt aligned z win)
    (hk : ∀ r ∈ Z.Y, σ'.kheap (specPtr r) = σ.kheap (specPtr r))
    (hnew : ∀ r ∈ utYNewA nt aligned z win, ∃ l1, σ'.kheap (specPtr r) = some (.archObj (.ext (.highVSpace l1))))
    (hback : ∀ p l1, σ'.kheap p = some (.archObj (.ext (.highVSpace l1))) →
      σ.kheap p = some (.archObj (.ext (.highVSpace l1))) ∨ ∃ r ∈ utYNewA nt aligned z win, specPtr r = p)
    (hcap : ∀ y, IsSlotA Z'.th y → ∀ p mp asid, capAtA (L.mem s') y = .HighVSpace p mp asid →
      (∃ y0, IsSlotA Z.th y0 ∧ capAtA (L.mem s) y0 = .HighVSpace p mp asid) ∨
        (nt.val = 14 ∧ p ∈ utBasesA aligned z win)) :
    HighVSpaceCoreA (L := L) Z' s' σ' := by
  refine ⟨fun r hr => ?_, fun p l1 h => ?_, fun y hy p mp asid h => ?_⟩
  · rw [e1] at hr
    rcases hr with hr | hr
    · obtain ⟨l1, h⟩ := old.obj r hr
      exact ⟨l1, (hk r hr).trans h⟩
    · exact hnew r hr
  · rw [e1]
    rcases hback p l1 h with g | ⟨r, hr, e⟩
    · obtain ⟨r, hr, e⟩ := old.back p l1 g
      exact ⟨r, Or.inl hr, e⟩
    · exact ⟨r, Or.inr hr, e⟩
  · rw [e1]
    rcases hcap y hy p mp asid h with ⟨y0, hy0, h0⟩ | g
    · exact Or.inl (old.cap y0 hy0 p mp asid h0)
    · exact Or.inr g

end

end

end Fl4ProofsA64.P3
