/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, RO3): **`VsUniqA` across an ASIDPoolAssign pool write** (`rootOnce`, A′).

The new pool entry names a root that is installed nowhere (`hinst`) and is the root of no unmapped root cap
(`hnoU`: the cap is now mapped); every descriptor of the new root is invalid (`hn1`/`hnH`/`hn2`), so it adds no
reachable table. The write is abstract (`σ'`: the pool object updated, the other pools and the ASID table kept); the
footprint off-facts (`hoff`, `VsRelA.pool_offA`) are premises of the caller. No named premise. New module.
-/
import Fl4ProofsA64.P3.VsUniqA
import Fl4ProofsA64.P3.VsFindA
import Fl4ProofsA64.P3.VsLeafA
import Fl4ProofsA64.P3.VsWalkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **Mapping an unmapped page-table cap in place** (`ARMPageTableMap`): the mapped cap is a `PageTable` cap of its own
table only, as the unmapped one it replaces, and is no unmapped one (`PtSetE`: the explicit proof the cap-write lemmas
ask for a `PageTable` `c`). -/
theorem PtSetE.map {th : TypedHeapA} {mem : U64 → U64} {x ptr a0 v0 asid va : U64}
    (hold : capAtA mem x = .PageTable ptr false a0 v0) : PtSetE th mem x (.PageTable ptr true asid va) :=
  Or.inr ⟨fun r ⟨mp, a, v, h⟩ => by cases h; rw [hold]; exact ⟨false, a0, v0, rfl⟩,
    fun r ⟨a, v, h⟩ => by cases h⟩

section UniqAssign
open Fl4Spec Fl4SpecA64
variable {th : TypedHeapA} {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {Lv : U64 → Nat}
  {mem mem' : U64 → U64} {ksb p i word : U64} {σ σ' : State Unit} {f : AsidPool}

/-- A 16-bit ASID is its high 7 and low 9 bits. -/
theorem asid16_ext {x y : Asid} (h1 : asidHighBitsOf x = asidHighBitsOf y) (h2 : asidLowBitsOf x = asidLowBitsOf y) :
    x = y := by
  apply BitVec.eq_of_toNat_eq
  have e1 := congrArg BitVec.toNat h1
  have e2 := congrArg BitVec.toNat h2
  simp [asidHighBitsOf, asidLowBits, asidLowLen, asidHighLen, asidRepLen, asidLen, ucast, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, asidLowBitsOf] at e1 e2
  have hx := x.isLt
  have hy := y.isLt
  omega

/-- **`VsUniqA` across an ASIDPoolAssign pool write** (`rootOnce`, A′): the new pool entry names a root that is
installed nowhere (`hinst`) and is the root of no unmapped root cap (`hnoU`: the cap is now mapped); every descriptor of
the new root is invalid (`hn1`/`hnH`/`hn2`), so it adds no reachable table. No named premise. -/
theorem VsUniqA.of_assign (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) (R : VsRelA Pp S1 Lv X Y mem ksb σ)
    (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ)
    (hp : p ∈ Pp) (hi : i.val < 512) (hk : σ.kheap (specPtr p) = some (.archObj (.asidPool f)))
    (hact : ActivePoolA mem ksb p) (hold : mem (peAF p i) = 0#u64)
    (hoff : ∀ b, VsFootA ∅ S1 Y ksb b → b ≠ peAF p i)
    (hσk : σ'.kheap (specPtr p) = some (.archObj (.asidPool (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word)))))
    (hσo : ∀ q, q ≠ p → σ'.kheap (specPtr q) = σ.kheap (specPtr q))
    (hσt : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hKind : EntKindA S1 Lv X Y word)
    (hm : ∀ b, VsFootA Pp S1 Y ksb b → b ≠ peAF p i → mem' b = mem b)
    (hmE : ∀ b, ExtFootE X Y T2 b → mem' b = mem b)
    (hwrite : mem' (peAF p i) = word)
    (htabInj : ∀ a b q, σ.archState.armAsidTable a = some q → σ.archState.armAsidTable b = some q → a = b)
    (hn1 : tagA word = 0 → word ≠ 0#u64 → ∀ j : U64, j.val < 512 → dBitA (mem (peAF (untagA word) j)) 0 = false)
    (hnH : tagA word = 2 → ∀ j : U64, j.val < 512 → dBitA (mem (peAF (wa (untagA word) 4096#u64) j)) 0 = false)
    (hn2 : tagA word = 1 → ∀ j : U64, j.val < 1024 → dBitA (mem (peAF (untagA word) j)) 0 = false)
    (hcap : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y)
    (hnoU : ∀ y, IsSlotA th y → ¬ RootUnmA (untagA word) (capAtA mem y))
    (hinst : ¬ RootInstA Pp X mem ksb σ (untagA word)) :
    VsUniqA th Pp S1 X Y T2 Sh2 mem' ksb σ' := by
  have hal := Nat.mod_eq_zero_of_dvd (R.pal p hp)
  have hword : ∀ q ∈ Pp, ∀ j : U64, j.val < 512 → peAF q j = peAF p i → q = p ∧ j = i :=
    fun q hq j hj => peAF_injA (Nat.mod_eq_zero_of_dvd (R.pal q hq)) hal hj hi
  have hmV : ∀ b, VsFootA ∅ S1 Y ksb b → mem' b = mem b := fun b hb =>
    hm b (by
      cases hb with
      | asid j hj => exact .asid j hj
      | pool q j hq hj => exact absurd hq (Set.notMem_empty q)
      | pt q j hq hj => exact .pt q j hq hj
      | high y j hy hj => exact .high y j hy hj) (hoff b hb)
  have htab : ∀ j : U64, j.val < 128 → mem' (atAF ksb j) = mem (atAF ksb j) :=
    fun j hj => hm _ (.asid j hj) (hoff _ (.asid j hj))
  have hT1 : ∀ t j : U64, S1TabA S1 Y t → j.val < 512 → mem' (peAF t j) = mem (peAF t j) := by
    intro t j htb hj
    rcases htb with ht | ⟨y0, hy0, rfl⟩
    · exact hmV _ (.pt t j ht hj)
    · exact hmV _ (.high y0 j hy0 hj)
  have hfold : f (BitVec.ofNat 9 i.val) = none := by
    obtain ⟨g, hkg, hg⟩ := R.pool p hp
    rw [hk] at hkg
    cases hkg
    rw [hg hact i hi, hold]
    unfold poolEntA
    rw [if_pos rfl]
  -- spec heaps
  have hHeap : ∀ p' g, σ'.kheap (specPtr p') =
      some (.archObj (.asidPool g)) →
      (p' ≠ p ∧ σ.kheap (specPtr p') = some (.archObj (.asidPool g))) ∨
      (p' = p ∧ g = Function.update f (BitVec.ofNat 9 i.val) (poolEntA word)) := by
    intro p' g h
    by_cases e : p' = p
    · right
      subst e
      rw [hσk] at h
      cases h
      exact ⟨rfl, rfl⟩
    · left
      rw [hσo p' e] at h
      exact ⟨e, h⟩
  have hHeap' : ∀ p' g, σ.kheap (specPtr p') = some (.archObj (.asidPool g)) →
      (p' ≠ p ∧ σ'.kheap (specPtr p') =
        some (.archObj (.asidPool g))) ∨ (p' = p ∧ g = f) := by
    intro p' g h
    by_cases e : p' = p
    · right
      subst e
      rw [hk] at h
      cases h
      exact ⟨rfl, rfl⟩
    · left
      rw [← hσo p' e] at h
      exact ⟨e, h⟩
  have hX1 : ∀ {r : U64}, r ∈ X → r = untagA word → word ≠ 0#u64 → tagA word = 1 := by
    intro r hr e hw
    have hg : r ∈ S2PgE X T2 := Or.inr ⟨r, hr, Or.inl rfl⟩
    rcases hKind with h0 | ⟨ht0, hS, -⟩ | ⟨ht1, -⟩ | ⟨ht2, hy⟩
    · exact absurd h0 hw
    · exact absurd (show r ∈ VsPtA Pp S1 Y from Or.inr (Or.inl (by rw [e]; exact hS))) (E.pgd r hg).1
    · exact ht1
    · exact absurd (by rw [e]; exact hy) (E.pgd r hg).2
  -- the active ASID entries
  have hActR : ∀ {asid raw : U64}, ActiveAsidRootA mem' ksb Pp asid raw → ActiveAsidRootA mem ksb Pp asid raw ∨
      (raw = word ∧ word ≠ 0#u64 ∧ ∃ h : U64, h.val < 128 ∧ asid.val = h.val * 512 + i.val ∧ mem (atAF ksb h) = p ∧
        p ≠ 0#u64) := by
    rintro asid raw ⟨hj, lo, hhj, hlo, ha', pool, hpool, hpne, htab', hpe, hrne⟩
    rw [htab hj hhj] at htab'
    by_cases he : peAF pool lo = peAF p i
    · obtain ⟨h1, h2⟩ := hword pool hpool lo hlo he
      rw [he, hwrite] at hpe
      rw [h1] at htab' hpne
      rw [h2] at ha'
      exact Or.inr ⟨hpe.symm, hpe ▸ hrne, hj, hhj, ha', htab', hpne⟩
    · rw [hm _ (.pool pool lo hpool hlo) he] at hpe
      exact Or.inl ⟨hj, lo, hhj, hlo, ha', pool, hpool, hpne, htab', hpe, hrne⟩
  have hActO : ∀ {asid raw : U64}, ActiveAsidRootA mem ksb Pp asid raw → ActiveAsidRootA mem' ksb Pp asid raw := by
    rintro asid raw ⟨hj, lo, hhj, hlo, ha', pool, hpool, hpne, htab', hpe, hrne⟩
    refine ⟨hj, lo, hhj, hlo, ha', pool, hpool, hpne, by rw [htab hj hhj]; exact htab', ?_, hrne⟩
    by_cases he : peAF pool lo = peAF p i
    · rw [he, hold] at hpe
      exact absurd hpe.symm hrne
    · rw [hm _ (.pool pool lo hpool hlo) he]
      exact hpe
  have hPath : ∀ {tag sh q}, VsPathA Pp S1 Y mem' ksb tag sh q →
      VsPathA Pp S1 Y mem ksb tag sh q ∨ (tagA word = 0 ∧ word ≠ 0#u64 ∧ q = word) ∨
        (tagA word = 2 ∧ q = wa (untagA word) 4096#u64) := by
    intro tag sh q hpth
    induction hpth with
    | native ha' htag htb =>
      rcases hActR ha' with ha0 | ⟨rfl, hwne, -⟩
      · exact Or.inl (.native ha0 htag htb)
      · exact Or.inr (Or.inl ⟨htag, hwne, rfl⟩)
    | high ha' htag hy' =>
      rcases hActR ha' with ha0 | ⟨rfl, -⟩
      · exact Or.inl (.high ha0 htag hy')
      · exact Or.inr (Or.inr ⟨htag, rfl⟩)
    | @child tag tb j sh _ htY h12 hj h3 ih =>
      rw [hT1 tb j htY hj] at h3 ⊢
      rcases ih with hpar | ⟨ht0, hwne, rfl⟩ | ⟨ht2, rfl⟩
      · exact Or.inl (.child hpar htY h12 hj h3)
      · have hb0 := ((and3_bitsA _).1 h3).1
        have hz := hn1 ht0 hwne j hj
        rw [untagA_of ht0] at hz
        rw [hz] at hb0
        exact absurd hb0 (by simp)
      · have hb0 := ((and3_bitsA _).1 h3).1
        rw [hnH ht2 j hj] at hb0
        exact absurd hb0 (by simp)
  have hPold : ∀ {tag t j : U64} {n : Nat}, VsPathA Pp S1 Y mem' ksb tag n t → j.val < 512 →
      (mem' (peAF t j) &&& 3#u64) = 3#u64 → S1TabA S1 Y t → VsPathA Pp S1 Y mem ksb tag n t := by
    intro tag t j n hp0 hj h3 htb
    rcases hPath hp0 with h0 | ⟨ht0, hwne, rfl⟩ | ⟨ht2, rfl⟩
    · exact h0
    · exfalso
      rw [hT1 _ j htb hj] at h3
      have hb0 := ((and3_bitsA _).1 h3).1
      have hz := hn1 ht0 hwne j hj
      rw [untagA_of ht0] at hz
      rw [hz] at hb0
      exact absurd hb0 (by simp)
    · exfalso
      rw [hT1 _ j htb hj] at h3
      have hb0 := ((and3_bitsA _).1 h3).1
      rw [hnH ht2 j hj] at hb0
      exact absurd hb0 (by simp)
  -- the Stage-2 side
  have hAct2 : ∀ {r : U64}, ActiveS2RootA Pp X σ' r →
      ActiveS2RootA Pp X σ r ∨ (tagA word = 1 ∧ r = untagA word) := by
    rintro r ⟨hr, asid, p', f', h0, hp', htab', hkh', hf'⟩
    rw [hσt] at htab'
    rcases hHeap p' f' hkh' with ⟨-, hk0⟩ | ⟨hpp, hg⟩
    · exact Or.inl ⟨hr, asid, p', f', h0, hp', htab', hk0, hf'⟩
    · rw [hg] at hf'
      by_cases hlo : asidLowBitsOf asid = BitVec.ofNat 9 i.val
      · right
        rw [hlo, Function.update_self] at hf'
        have hw0 : word ≠ 0#u64 := by
          intro h
          rw [h] at hf'
          unfold poolEntA at hf'
          simp at hf'
        unfold poolEntA at hf'
        rw [if_neg hw0] at hf'
        have h2 := specPtr_inj (by injection hf' with h1; injection h1)
        exact ⟨hX1 hr h2.symm hw0, h2.symm⟩
      · left
        rw [Function.update_of_ne hlo] at hf'
        exact ⟨hr, asid, p', f, h0, hp', htab', by rw [hpp]; exact hk, hf'⟩
  have hS2R : ∀ {a r : U64}, S2RootOfAsidA Pp X σ' a r →
      S2RootOfAsidA Pp X σ a r ∨ (r = untagA word ∧
        σ.archState.armAsidTable (asidHighBitsOf (BitVec.ofNat 16 a.val)) = some (specPtr p) ∧
        asidLowBitsOf (BitVec.ofNat 16 a.val) = BitVec.ofNat 9 i.val) := by
    rintro a r ⟨hr, p', f', h0, hp', htab', hkh', hf'⟩
    rw [hσt] at htab'
    rcases hHeap p' f' hkh' with ⟨-, hk0⟩ | ⟨hpp, hg⟩
    · exact Or.inl ⟨hr, p', f', h0, hp', htab', hk0, hf'⟩
    · rw [hg] at hf'
      by_cases hlo : asidLowBitsOf (BitVec.ofNat 16 a.val) = BitVec.ofNat 9 i.val
      · right
        rw [hlo, Function.update_self] at hf'
        have hw0 : word ≠ 0#u64 := by
          intro h
          rw [h] at hf'
          unfold poolEntA at hf'
          simp at hf'
        unfold poolEntA at hf'
        rw [if_neg hw0] at hf'
        have h2 := specPtr_inj (by injection hf' with h1; injection h1)
        refine ⟨h2.symm, ?_, hlo⟩
        rw [htab', hpp]
      · left
        rw [Function.update_of_ne hlo] at hf'
        exact ⟨hr, p', f, h0, hp', htab', by rw [hpp]; exact hk, hf'⟩
  have hS2R' : ∀ {a r : U64}, S2RootOfAsidA Pp X σ a r →
      S2RootOfAsidA Pp X σ' a r := by
    rintro a r ⟨hr, p', f', h0, hp', htab', hkh', hf'⟩
    rcases hHeap' p' f' hkh' with ⟨-, hk1⟩ | ⟨hpp, hg⟩
    · exact ⟨hr, p', f', h0, hp', by rw [hσt]; exact htab', hk1, hf'⟩
    · rw [hg] at hf'
      have hlo : asidLowBitsOf (BitVec.ofNat 16 a.val) ≠ BitVec.ofNat 9 i.val := fun h => by
        rw [h, hfold] at hf'
        cases hf'
      refine ⟨hr, p', Function.update f (BitVec.ofNat 9 i.val) (poolEntA word), h0, hp', by rw [hσt]; exact htab',
        by rw [hpp]; exact hσk, ?_⟩
      rw [Function.update_of_ne hlo]
      exact hf'
  have hS2Reach : ∀ {q : U64}, S2ReachA Pp X T2 Sh2 mem' σ' q →
      S2ReachA Pp X T2 Sh2 mem σ q ∨ (tagA word = 1 ∧ q = untagA word) := by
    intro q h
    induction h with
    | root ha =>
      rcases hAct2 ha with h0 | ⟨ht, rfl⟩
      · exact Or.inl (.root h0)
      · exact Or.inr ⟨ht, rfl⟩
    | @stepRoot r j ha hj h3 ht2 =>
      have h1k : j.val < 1024 := by have := s2Top1k; omega
      rw [hmE _ (rootFootE ha.1 (E.xal r ha.1) h1k)] at h3 ht2 ⊢
      rcases hAct2 ha with h0 | ⟨ht, rfl⟩
      · exact Or.inl (.stepRoot h0 hj h3 ht2)
      · have hb0 := ((and3_bitsA _).1 h3).1
        rw [hn2 ht j h1k] at hb0
        exact absurd hb0 (by simp)
    | @stepPt t j _ ht h12 hj h3 ht2 ih =>
      rw [hmE _ (.s2pt t j ht hj)] at h3 ht2 ⊢
      rcases ih with h0 | ⟨ht1, rfl⟩
      · exact Or.inl (.stepPt h0 ht h12 hj h3 ht2)
      · have hb0 := ((and3_bitsA _).1 h3).1
        rw [hn2 ht1 j (by omega)] at hb0
        exact absurd hb0 (by simp)
  have hS2E : ∀ {w : U64}, S2EntryA Pp X T2 Sh2 mem'
      σ' w →
      (mem' w &&& 3#u64) = 3#u64 → S2EntryA Pp X T2 Sh2 mem σ w := by
    rintro w (⟨r, j, ha, hj, rfl⟩ | ⟨t, j, hr, ht, h12, hj, rfl⟩) h3
    · have h1k : j.val < 1024 := by have := s2Top1k; omega
      rw [hmE _ (rootFootE ha.1 (E.xal r ha.1) h1k)] at h3
      rcases hAct2 ha with h0 | ⟨ht1, rfl⟩
      · exact Or.inl ⟨r, j, h0, hj, rfl⟩
      · have hb0 := ((and3_bitsA _).1 h3).1
        rw [hn2 ht1 j h1k] at hb0
        exact absurd hb0 (by simp)
    · rw [hmE _ (.s2pt t j ht hj)] at h3
      rcases hS2Reach hr with h0 | ⟨ht1, rfl⟩
      · exact Or.inr ⟨t, j, h0, ht, h12, hj, rfl⟩
      · have hb0 := ((and3_bitsA _).1 h3).1
        rw [hn2 ht1 j (by omega)] at hb0
        exact absurd hb0 (by simp)
  refine { t2 := ?_, s1 := ?_, out := ?_, inj2 := ?_, rootInj2 := ?_, inj1 := ?_, rootInj1 := ?_, rootOnce := ?_, ptOnce := ?_ }
  · intro y hy ptr asid va hcp hT w hw h3 hd
    rw [hcap y hy] at hcp
    have hw0 := hS2E hw h3
    have hf : mem' w = mem w := hmE w (hw0.foot E.xal)
    rw [hf] at h3 hd
    obtain ⟨r, hr, hws⟩ := U.t2 y hy ptr asid va hcp hT w hw0 h3 hd
    refine ⟨r, hS2R' hr, hws.of_mem' ?_⟩
    intro t' sh' n' hh
    apply hmE _
    rcases hh with ⟨rfl, rfl⟩ | ⟨ht', rfl⟩
    · exact rootFootE hr.1 (E.xal _ hr.1)
        (Nat.lt_of_lt_of_le (walkIdx_lt va sh' _ (Nat.succ_pos _) (Nat.le_trans s2Top1k (by norm_num))) s2Top1k)
    · exact .s2pt t' _ ht' (walkIdx_lt va sh' 512 (by norm_num) (by norm_num))
  · intro y hy ptr asid va hcp hS tag sh t j hpath htab' h12 hj h3 hd
    rw [hcap y hy] at hcp
    have p0 := hPold hpath hj h3 htab'
    have hf : mem' (peAF t j) = mem (peAF t j) := hT1 t j htab' hj
    rw [hf] at h3 hd
    obtain ⟨raw, hact', hw⟩ := U.s1 y hy ptr asid va hcp hS tag sh t j p0 htab' h12 hj h3 hd
    have hS1f : ∀ t' sh', S1TabA S1 Y t' →
        mem' (peAF t' (walkIdx va sh' 512)) = mem (peAF t' (walkIdx va sh' 512)) := fun t' sh' h =>
      hT1 t' _ h (walkIdx_lt va sh' 512 (by norm_num) (by norm_num))
    refine ⟨raw, hActO hact', ?_⟩
    rcases hw with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
    · refine Or.inl ⟨h0, hr, hws.of_mem' ?_⟩
      rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact hS1f _ _ (Or.inl hr)
      · exact hS1f _ _ h
    · refine Or.inr ⟨h2, hy2, hws.of_mem' ?_⟩
      rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact hS1f _ _ (Or.inr ⟨untagA raw, hy2, rfl⟩)
      · exact hS1f _ _ h
  · intro y hy ptr asid va hcp
    rw [hcap y hy] at hcp
    exact U.out y hy ptr asid va hcp
  · intro w1 w2 h1 h2 v1 v2 hd hT
    have h1' := hS2E h1 v1
    have h2' := hS2E h2 v2
    have f1 : mem' w1 = mem w1 := hmE w1 (h1'.foot E.xal)
    have f2 : mem' w2 = mem w2 := hmE w2 (h2'.foot E.xal)
    rw [f1] at v1 hd hT
    rw [f2] at v2 hd
    exact U.inj2 w1 w2 h1' h2' v1 v2 hd hT
  · intro a1 a2 r h1 h2
    rcases hS2R h1 with o1 | ⟨e1, t1, l1⟩ <;> rcases hS2R h2 with o2 | ⟨e2, t2, l2⟩
    · exact U.rootInj2 a1 a2 r o1 o2
    · exact absurd (Or.inr ⟨a1, by rw [← e2]; exact o1⟩) hinst
    · exact absurd (Or.inr ⟨a2, by rw [← e1]; exact o2⟩) hinst
    · exact asid16_ext (htabInj _ _ _ t1 t2) (l1.trans l2.symm)
  · intro tag tag' sh sh' t t' j j' p1 tb1 h12 hj v1 p2 tb2 h12' hj' v2 hd hS
    have p1' := hPold p1 hj v1 tb1
    have p2' := hPold p2 hj' v2 tb2
    rw [hT1 t j tb1 hj] at v1 hd hS
    rw [hT1 t' j' tb2 hj'] at v2 hd
    exact U.inj1 tag tag' sh sh' t t' j j' p1' tb1 h12 hj v1 p2' tb2 h12' hj' v2 hd hS
  · intro a1 a2 raw h1 h2
    rcases hActR h1 with o1 | ⟨e1, -, hh1, hlt1, ha1, ht1, hp1⟩ <;>
      rcases hActR h2 with o2 | ⟨e2, -, hh2, hlt2, ha2, ht2, hp2⟩
    · exact U.rootInj1 a1 a2 raw o1 o2
    · exact absurd (Or.inl ⟨a1, raw, o1, by rw [e2]⟩) hinst
    · exact absurd (Or.inl ⟨a2, raw, o2, by rw [e1]⟩) hinst
    · have s1 := R.table hh1 hlt1
      have s2 := R.table hh2 hlt2
      rw [ht1, optPtrA_ne hp1] at s1
      rw [ht2, optPtrA_ne hp2] at s2
      have hv := congrArg BitVec.toNat (htabInj _ _ _ s1 s2)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show hh1.val < 2 ^ 7 by omega),
        Nat.mod_eq_of_lt (show hh2.val < 2 ^ 7 by omega)] at hv
      exact UScalar.eq_of_val_eq (by omega)
  · intro y hy r hr
    rw [hcap y hy] at hr
    obtain ⟨hn, hu⟩ := U.rootOnce y hy r hr
    have hrne : r ≠ untagA word := fun e => hnoU y hy (e ▸ hr)
    refine ⟨fun hI => hn ?_, fun z hz hk' => ?_⟩
    · rcases hI with ⟨a, raw, h1, e⟩ | ⟨a, h1⟩
      · rcases hActR h1 with h0 | ⟨rfl, -⟩
        · exact Or.inl ⟨a, raw, h0, e⟩
        · exact absurd e.symm hrne
      · rcases hS2R h1 with h0 | ⟨e', -⟩
        · exact Or.inr ⟨a, h0⟩
        · exact absurd e' hrne
    · rw [hcap z hz] at hk'
      exact hu z hz hk'
  · exact U.ptOnce.step (UClosed.pos (fun y hy r h => by rw [hcap y hy] at h; exact h)
      (fun y hy r h => by rw [hcap y hy] at h; exact h)).toE

end UniqAssign

end

end Fl4ProofsA64.P3
