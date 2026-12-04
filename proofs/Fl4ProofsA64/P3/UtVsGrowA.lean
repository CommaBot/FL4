/-
P3 (aarch64, A64-P3 Untyped W4/W5, the VSpace splits of Retype): **`VsRelA`, `ExtVsRelA` and `SetsInHA` when new,
unreferenced objects join the sets**.

A retyped table or root is named by no pool entry and no table entry, so every walk of the grown relation is a walk of
the old one (`utVsPath_oldA`, `utS2Reach_oldA`): the old objects keep their clauses, and a new object needs only its
spec object, its alignment and, for a high window, its fixed level-0 words.

* `UtVsGrowA`: what the step keeps (the relation's words, the old spec objects, `armAsidTable`) and what the new
  members bring.
* `utVsRel_growA`, `utExtVs_growA`, `utSetsInH_growA`.

No named premise: hypotheses only. New definitions and lemmas.
-/
import Fl4ProofsA64.P3.VsRelA
import Fl4ProofsA64.P3.ExtVsDefA
import Fl4ProofsA64.P3.Stage3A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

/-- **A growth of the VSpace sets by unreferenced objects** (module docstring). -/
structure UtVsGrowA (Pp Tb Tb' X X' Y Y' T2 : Set U64) (Lv Lv' : U64 → Nat) (mem mem' : U64 → U64) (ksb : U64)
    (σ σ' : Fl4SpecA64.State Unit) : Prop where
  tb : Tb ⊆ Tb'
  xs : X ⊆ X'
  ys : Y ⊆ Y'
  lv : ∀ p ∈ Tb, Lv' p = Lv p
  kmem : ∀ w, VsFootA Pp Tb Y ksb w → mem' w = mem w
  kext : ∀ w, ExtFootE X Y T2 w → mem' w = mem w
  ktab : σ'.archState.armAsidTable = σ.archState.armAsidTable
  kheap : ∀ q, q ∈ Pp ∨ q ∈ Tb ∨ q ∈ Y ∨ q ∈ X ∨ q ∈ T2 → σ'.kheap (specPtr q) = σ.kheap (specPtr q)
  newT : ∀ p ∈ Tb', p ∉ Tb → (∀ y ∈ Y, p ≠ wa y 4096#u64) ∧ Lv' p ≤ 3 ∧ 4096 ∣ p.val ∧
    ∃ t, σ'.kheap (specPtr p) = some (.archObj (.pageTable t)) ∧ Fl4SpecA64.ptType t = ptTyA (Lv' p)
  newY : ∀ y ∈ Y', y ∉ Y → 8192 ∣ y.val ∧ (∃ l1, σ'.kheap (specPtr y) = some (.archObj (.ext (.highVSpace l1)))) ∧
    (dBitA (mem' (peAF y 511#u64)) 0 = true ∧ dBitA (mem' (peAF y 511#u64)) 1 = true ∧
      dTabA (mem' (peAF y 511#u64)) = wa y 4096#u64) ∧
    ∀ i : U64, i.val < 256 → mem' (peAF y i) = 0#u64
  newX : ∀ r ∈ X', r ∉ X → 8192 ∣ r.val ∧ ∃ es, σ'.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es)))
  ytb : ∀ y ∈ Y', wa y 4096#u64 ∉ Tb'
  pgd : ∀ q ∈ S2PgE X' T2, q ∉ VsPtA Pp Tb' Y' ∧ q ∉ Y'
  t2x : ∀ t ∈ T2, ∀ r ∈ X', t ≠ r ∧ t ≠ wa r 4096#u64
  ypg : ∀ y ∈ Y', y ∉ VsPtA Pp Tb' Y'
  ypp : ∀ y ∈ Y', wa y 4096#u64 ∉ Pp

section
variable {Pp Tb Tb' X X' Y Y' T2 : Set U64} {Lv Lv' : U64 → Nat} {Sh2 : U64 → Nat} {mem mem' : U64 → U64}
  {ksb : U64} {σ σ' : Fl4SpecA64.State Unit}

private theorem nat_and_hiA_ut (n k : Nat) (hn : n < 2 ^ 64) (hk : k ≤ 64) :
    n &&& (2 ^ 64 - 1 - (2 ^ k - 1)) = 2 ^ k * (n / 2 ^ k) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by rw [← Nat.pow_add, Nat.add_sub_cancel' hk]
  have e : (2 ^ 64 - 1 - (2 ^ k - 1) : Nat) = 2 ^ k * (2 ^ (64 - k) - 1) := by
    rw [Nat.mul_sub_one, h2]; omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h : k ≤ i
  · have e2 : i - k + k = i := by omega
    rw [e2]
    by_cases hlt : i < 64
    · simp [h, show i - k < 64 - k by omega]
    · have e3 : n.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h, e3]
  · simp [h]

private theorem utUntag_idA {w : U64} (h : tagA w = 0) : untagA w = w := by
  apply UScalar.eq_of_val_eq
  unfold untagA
  rw [UScalar.val_and, show (18446744073709551612#u64 : U64).val = 2 ^ 64 - 1 - (2 ^ 2 - 1) from rfl,
    nat_and_hiA_ut w.val 2 w.bv.isLt (by decide)]
  unfold tagA at h
  have e : (2 : Nat) ^ 2 = 4 := rfl
  rw [e]; omega

theorem UtVsGrowA.asid (G : UtVsGrowA Pp Tb Tb' X X' Y Y' T2 Lv Lv' mem mem' ksb σ σ') {hi : U64}
    (h : hi.val < 128) : mem' (atAF ksb hi) = mem (atAF ksb hi) := G.kmem _ (.asid hi h)

theorem UtVsGrowA.active (G : UtVsGrowA Pp Tb Tb' X X' Y Y' T2 Lv Lv' mem mem' ksb σ σ') {p : U64}
    (h : ActivePoolA mem' ksb p) : ActivePoolA mem ksb p := by
  obtain ⟨h0, hi, h1, h2⟩ := h
  exact ⟨h0, hi, h1, (G.asid h1).symm.trans h2⟩

theorem UtVsGrowA.root (G : UtVsGrowA Pp Tb Tb' X X' Y Y' T2 Lv Lv' mem mem' ksb σ σ') {asid raw : U64}
    (h : ActiveAsidRootA mem' ksb Pp asid raw) : ActiveAsidRootA mem ksb Pp asid raw := by
  obtain ⟨hi, lo, h1, h2, h3, pool, hp, h0, h4, h5, h6⟩ := h
  exact ⟨hi, lo, h1, h2, h3, pool, hp, h0, (G.asid h1).symm.trans h4, (G.kmem _ (.pool pool lo hp h2)).symm.trans h5, h6⟩

theorem UtVsGrowA.high (G : UtVsGrowA Pp Tb Tb' X X' Y Y' T2 Lv Lv' mem mem' ksb σ σ') {y : U64}
    (h : ActiveHighRootA mem' ksb Pp y) : ActiveHighRootA mem ksb Pp y := by
  obtain ⟨asid, raw, ha, ht, hu⟩ := h
  exact ⟨asid, raw, G.root ha, ht, hu⟩

/-- **Every Stage-1 / high-window walk of the grown sets is an old one.** -/
theorem utVsPath_oldA (V : VsRelA Pp Tb Lv X Y mem ksb σ)
    (G : UtVsGrowA Pp Tb Tb' X X' Y Y' T2 Lv Lv' mem mem' ksb σ σ') {tag : U64} {sh : Nat} {q : U64}
    (h : VsPathA Pp Tb' Y' mem' ksb tag sh q) : VsPathA Pp Tb Y mem ksb tag sh q := by
  -- the kind of an active pool's word
  have kind : ∀ asid raw, ActiveAsidRootA mem ksb Pp asid raw → raw ≠ 0#u64 ∧ EntKindA Tb Lv X Y raw := by
    intro asid raw ha
    obtain ⟨pool, hp, hact, lo, hlo, hw, hne⟩ := ha.activePool
    have hk := V.kind pool hp hact lo hlo
    rw [hw] at hk
    exact ⟨hne, hk⟩
  induction h with
  | @native asid raw hact htag _ =>
    have ha := G.root hact
    obtain ⟨hne, hk⟩ := kind _ _ ha
    rcases hk with h | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h hne
    · rw [utUntag_idA htag] at h
      exact .native ha htag h
    · omega
    · omega
  | @high asid raw hact htag _ =>
    have ha := G.root hact
    obtain ⟨hne, hk⟩ := kind _ _ ha
    rcases hk with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hne
    · omega
    · omega
    · exact .high ha htag h
  | @child tag t i sh _ _ h12 hi h3 ih =>
    obtain ⟨-, hc⟩ := V.path_props ih
    rcases hc with ⟨ht, -, -⟩ | ⟨-, -, y, hy, -, e⟩
    · have em : mem' (peAF t i) = mem (peAF t i) := G.kmem _ (.pt t i ht hi)
      rw [em] at h3 ⊢
      exact .child ih (Or.inl ht) h12 hi h3
    · have em : mem' (peAF t i) = mem (peAF t i) := by rw [e]; exact G.kmem _ (.high y i hy hi)
      rw [em] at h3 ⊢
      exact .child ih (Or.inr ⟨y, hy, e⟩) h12 hi h3

theorem utPteRel_monoA (tb : Tb ⊆ Tb') (lv : ∀ p ∈ Tb, Lv' p = Lv p) {k : Nat} {w : U64} {pte : Fl4SpecA64.PTE}
    (h : PteRelA Tb Lv k w pte) : PteRelA Tb' Lv' k w pte := by
  cases pte with
  | invalidPTE => exact h
  | pageTablePTE ppn =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, h3, h4, h5, tb h6, (lv _ h6).trans h7⟩
  | pagePTE _ _ _ _ => exact h

/-- **`VsRelA` over the grown sets** (module docstring). -/
theorem utVsRel_growA (V : VsRelA Pp Tb Lv X Y mem ksb σ)
    (G : UtVsGrowA Pp Tb Tb' X X' Y Y' T2 Lv Lv' mem mem' ksb σ σ') : VsRelA Pp Tb' Lv' X' Y' mem' ksb σ' := by
  have reach : ∀ p, VsReachA Pp Tb' Y' mem' ksb p → VsReachA Pp Tb Y mem ksb p := fun p ⟨tag, sh, ht, hp⟩ =>
    ⟨tag, sh, ht, utVsPath_oldA V G hp⟩
  have highNew : ∀ y, y ∉ Y → ¬ ActiveHighRootA mem ksb Pp y := by
    rintro y hy ⟨asid, raw, ha, htag, hu⟩
    obtain ⟨pool, hp, hact, lo, hlo, hw, hne⟩ := ha.activePool
    have hk := V.kind pool hp hact lo hlo
    rw [hw] at hk
    rcases hk with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact hne h
    · omega
    · omega
    · exact hy (hu ▸ h)
  refine
    { table := fun hi h => by rw [G.ktab, G.asid h]; exact V.table hi h
      tmem := fun hi h hne => by rw [G.asid h] at hne ⊢; exact V.tmem hi h hne
      pool := fun p hp => ?_
      kind := fun p hp hact lo hlo => ?_
      asid0 := fun hne => ?_
      pt := fun p hp => ?_
      high := fun y hy => ?_
      lv := fun p hp => ?_
      al := fun p hp => ?_
      pal := V.pal
      yal := fun y hy => ?_
      ytb := G.ytb }
  · obtain ⟨f, hf, hr⟩ := V.pool p hp
    refine ⟨f, (G.kheap p (Or.inl hp)).trans hf, fun hact lo hlo => ?_⟩
    rw [G.kmem _ (.pool p lo hp hlo)]
    exact hr (G.active hact) lo hlo
  · rw [G.kmem _ (.pool p lo hp hlo)]
    rcases V.kind p hp (G.active hact) lo hlo with h | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, G.tb h2, (G.lv _ h2).trans h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, G.xs h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, G.ys h2⟩))
  · have h0 : (0#u64 : U64).val < 128 := by simp
    rw [G.asid h0] at hne ⊢
    have hp := V.tmem 0#u64 h0 hne
    rw [G.kmem _ (.pool _ _ hp (by simp))]
    exact V.asid0 hne
  · by_cases h : p ∈ Tb
    · obtain ⟨t, h1, h2, h3⟩ := V.pt p h
      refine ⟨t, (G.kheap p (Or.inr (Or.inl h))).trans h1, by rw [G.lv p h]; exact h2, fun hr i hi => ?_⟩
      rw [G.kmem _ (.pt p i h hi), G.lv p h]
      exact utPteRel_monoA G.tb G.lv (h3 (reach p hr) i hi)
    · obtain ⟨hw, -, -, t, h1, h2⟩ := G.newT p hp h
      refine ⟨t, h1, h2, fun hr => ?_⟩
      obtain ⟨tag, sh, -, hp'⟩ := reach p hr
      obtain ⟨-, hc⟩ := V.path_props hp'
      rcases hc with ⟨ht, -, -⟩ | ⟨-, -, y, hy, -, e⟩
      · exact absurd ht h
      · exact absurd e (hw y hy)
  · by_cases h : y ∈ Y
    · obtain ⟨l1, h1, h2⟩ := V.high y h
      refine ⟨l1, (G.kheap y (Or.inr (Or.inr (Or.inl h)))).trans h1, fun hact i hi => ?_⟩
      rw [G.kmem _ (.high y _ h hi)]
      exact utPteRel_monoA G.tb G.lv (h2 (G.high hact) i hi)
    · obtain ⟨-, ⟨l1, h1⟩, -, -⟩ := G.newY y hy h
      exact ⟨l1, h1, fun hact => absurd (G.high hact) (highNew y h)⟩
  · by_cases h : p ∈ Tb
    · rw [G.lv p h]; exact V.lv p h
    · exact (G.newT p hp h).2.1
  · by_cases h : p ∈ Tb
    · exact V.al p h
    · exact (G.newT p hp h).2.2.1
  · by_cases h : y ∈ Y
    · exact V.yal y h
    · exact (G.newY y hy h).1

theorem utS2_topMaskA : Fl4SpecA64.s2Geom.topMask + 1 ≤ 1024 := by
  unfold Fl4SpecA64.s2Geom Fl4SpecA64.s2GeomOf
  split_ifs <;> decide

/-- An installed Stage-2 root of the grown sets is an old one. -/
theorem utS2Root_oldA (V : VsRelA Pp Tb Lv X Y mem ksb σ)
    (G : UtVsGrowA Pp Tb Tb' X X' Y Y' T2 Lv Lv' mem mem' ksb σ σ') {r : U64}
    (h : ActiveS2RootA Pp X' σ' r) : ActiveS2RootA Pp X σ r := by
  obtain ⟨hr, asid, p, f, h0, hp, ht, hk, hf⟩ := h
  rw [G.ktab] at ht
  rw [G.kheap p (Or.inl hp)] at hk
  refine ⟨?_, asid, p, f, h0, hp, ht, hk, hf⟩
  -- the pool is installed in memory
  have hhi : (Fl4SpecA64.asidHighBitsOf asid).toNat < 128 := (Fl4SpecA64.asidHighBitsOf asid).isLt
  let hi : U64 := ⟨BitVec.ofNat 64 (Fl4SpecA64.asidHighBitsOf asid).toNat⟩
  have ehi : hi.val = (Fl4SpecA64.asidHighBitsOf asid).toNat := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hT := V.table hi (by omega)
  have e7 : BitVec.ofNat 7 hi.val = Fl4SpecA64.asidHighBitsOf asid := by
    rw [ehi]; exact (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hhi))
  rw [e7, ht] at hT
  unfold optPtrA at hT
  split at hT
  case isTrue => cases hT
  case isFalse hne =>
  have em : mem (atAF ksb hi) = p := (specPtr_inj (Option.some.inj hT)).symm
  have hact : ActivePoolA mem ksb p := ⟨em ▸ hne, hi, by omega, em⟩
  have hlo : (Fl4SpecA64.asidLowBitsOf asid).toNat < 512 := (Fl4SpecA64.asidLowBitsOf asid).isLt
  let lo : U64 := ⟨BitVec.ofNat 64 (Fl4SpecA64.asidLowBitsOf asid).toNat⟩
  have elo : lo.val = (Fl4SpecA64.asidLowBitsOf asid).toNat := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e9 : BitVec.ofNat 9 lo.val = Fl4SpecA64.asidLowBitsOf asid := by
    rw [elo]; exact (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlo))
  obtain ⟨f0, hf0, hrel⟩ := V.pool p hp
  have ef : f0 = f := by
    rw [hk] at hf0
    cases hf0
    rfl
  have hw := hrel hact lo (by omega)
  rw [e9, ef, hf] at hw
  unfold poolEntA at hw
  split at hw
  case isTrue => cases hw
  case isFalse hne' =>
  have eu : r = untagA (mem (peAF p lo)) := specPtr_inj (by
    have := Option.some.inj hw
    injection this)
  have hnT : r ∉ Tb' ∧ r ∉ Y' := by
    have := G.pgd r (Or.inr ⟨r, hr, Or.inl rfl⟩)
    exact ⟨fun g => this.1 (Or.inr (Or.inl g)), this.2⟩
  rcases V.kind p hp hact lo (by omega) with g | ⟨-, g, -⟩ | ⟨-, g⟩ | ⟨-, g⟩
  · exact absurd g hne'
  · exact absurd (G.tb (eu ▸ g)) hnT.1
  · exact eu ▸ g
  · exact absurd (G.ys (eu ▸ g)) hnT.2

theorem utS2Reach_oldA (V : VsRelA Pp Tb Lv X Y mem ksb σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (G : UtVsGrowA Pp Tb Tb' X X' Y Y' T2 Lv Lv' mem mem' ksb σ σ') {t : U64}
    (h : S2ReachA Pp X' T2 Sh2 mem' σ' t) : S2ReachA Pp X T2 Sh2 mem σ t := by
  induction h with
  | root h => exact .root (utS2Root_oldA V G h)
  | @stepRoot r i hr hi h3 hT =>
    have ha := utS2Root_oldA V G hr
    have em : mem' (peAF r i) = mem (peAF r i) :=
      G.kext _ (rootFootE ha.1 (E.xal r ha.1) (by have := utS2_topMaskA; omega))
    rw [em] at h3 hT ⊢
    exact .stepRoot ha hi h3 hT
  | @stepPt t i _ ht h12 hi h3 hT ih =>
    have em : mem' (peAF t i) = mem (peAF t i) := G.kext _ (.s2pt t i ht hi)
    rw [em] at h3 hT ⊢
    exact .stepPt ih ht h12 hi h3 hT

/-- **`ExtVsRelA` over the grown sets** (module docstring). -/
theorem utExtVs_growA (V : VsRelA Pp Tb Lv X Y mem ksb σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (G : UtVsGrowA Pp Tb Tb' X X' Y Y' T2 Lv Lv' mem mem' ksb σ σ') :
    ExtVsRelA Pp Tb' X' Y' T2 Sh2 mem' σ' := by
  refine
    { s2root := fun r hr => ?_
      s2pt := fun t ht => ?_
      tsh := E.tsh
      wl0 := fun y hy => ?_
      wlo := fun y hy i hi => ?_
      xal := fun r hr => ?_
      tal := E.tal
      pgd := G.pgd
      t2x := G.t2x
      ypg := G.ypg
      ypp := G.ypp }
  · by_cases h : r ∈ X
    · obtain ⟨es, h1, h2⟩ := E.s2root r h
      refine ⟨es, (G.kheap r (Or.inr (Or.inr (Or.inr (Or.inl h))))).trans h1, fun hact i hi htop => ?_⟩
      rw [G.kext _ (rootFootE h (E.xal r h) hi)]
      exact h2 (utS2Root_oldA V G hact) i hi htop
    · obtain ⟨-, es, h1⟩ := G.newX r hr h
      exact ⟨es, h1, fun hact => absurd (utS2Root_oldA V G hact).1 h⟩
  · obtain ⟨pt, h1, h2, h3⟩ := E.s2pt t ht
    refine ⟨pt, (G.kheap t (Or.inr (Or.inr (Or.inr (Or.inr ht))))).trans h1, h2, fun hr i hi => ?_⟩
    rw [G.kext _ (.s2pt t i ht hi)]
    exact h3 (utS2Reach_oldA V E G hr) i hi
  · by_cases h : y ∈ Y
    · rw [G.kext _ (.wl0 y h)]; exact E.wl0 y h
    · exact (G.newY y hy h).2.2.1
  · by_cases h : y ∈ Y
    · rw [G.kext _ (.wlo y i h hi)]; exact E.wlo y h i hi
    · exact (G.newY y hy h).2.2.2 i hi
  · by_cases h : r ∈ X
    · exact E.xal r h
    · exact (G.newX r hr h).1

end

/-- **`SetsInHA` over a grown heap and grown sets**: the old members keep their containing objects, the new members
bring theirs. -/
theorem utSetsInH_growA {Z Z' : XSetsA} {H H' : Heap} (h : SetsInHA Z H)
    (keep : ∀ q z, H q = some (.other z) → H' q = some (.other z))
    (pages : ∀ p ∈ Z'.Pp ∪ Z'.S1 ∪ Z'.T2 ∪ Z'.V, p ∈ Z.Pp ∪ Z.S1 ∪ Z.T2 ∪ Z.V ∨
      ∃ q z, H' q = some (.other z) ∧ q.val ≤ p.val ∧ p.val + 4096 ≤ q.val + 2 ^ z)
    (roots : ∀ p ∈ Z'.X ∪ Z'.Y, p ∈ Z.X ∪ Z.Y ∨
      ∃ q z, H' q = some (.other z) ∧ q.val ≤ p.val ∧ p.val + 8192 ≤ q.val + 2 ^ z) :
    SetsInHA Z' H' := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases pages p hp with g | g
    · obtain ⟨q, z, h1, h2⟩ := h.pages p g
      exact ⟨q, z, keep q z h1, h2⟩
    · exact g
  · rcases roots p hp with g | g
    · obtain ⟨q, z, h1, h2⟩ := h.roots p g
      exact ⟨q, z, keep q z h1, h2⟩
    · exact g

end Fl4ProofsA64.P3
