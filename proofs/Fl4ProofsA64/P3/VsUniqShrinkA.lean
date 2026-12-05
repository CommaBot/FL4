/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`): **`VsUniqA` across a step that only removes table descriptors** (a zero write,
a zeroed page, an unmap's clear), Stage-2 half.

* `S2EntryA.root_of` / `.tab_of`: the container of a reachable entry word is the root / table the word is addressed
  from (pages are disjoint: `ExtVsRelA.t2x`).
* `S2ReachA.shrink`, `S2EntryA.shrink`: reachability at a state whose changed footprint words are non-table
  descriptors is reachability before.
* `walk_shrink2`: **a walk that reaches a still-reachable entry survives** (the forest property `VsUniqA.inj2`
  identifies the path that is still reachable with the walk).

No named premise. New module.
-/
import Fl4ProofsA64.P3.VsUniqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A word that is not a valid table descriptor. -/
abbrev NotTabA (w : U64) : Prop := (w &&& 3#u64) ≠ 3#u64

theorem eqOfValidA {a b : U64} (h : a = b ∨ NotTabA a) (hv : (a &&& 3#u64) = 3#u64) : a = b :=
  h.resolve_right (not_not.2 hv)

theorem s2Top_gt : 12 < Fl4SpecA64.s2Geom.topShift := by
  unfold Fl4SpecA64.s2Geom Fl4SpecA64.s2GeomOf
  split_ifs <;> dsimp only <;> omega

theorem s2Top_le : Fl4SpecA64.s2Geom.topShift ≤ 39 := by
  unfold Fl4SpecA64.s2Geom Fl4SpecA64.s2GeomOf
  split_ifs <;> dsimp only <;> omega

/-- The words of the Stage-2 entries a walk follows (root words, words of tables above the leaf level). -/
def S2WordA (X T2 : Set U64) (Sh2 : U64 → Nat) (b : U64) : Prop :=
  (∃ r i : U64, r ∈ X ∧ i.val < Fl4SpecA64.s2Geom.topMask + 1 ∧ b = peAF r i) ∨
  (∃ t i : U64, t ∈ T2 ∧ 12 < Sh2 t ∧ i.val < 512 ∧ b = peAF t i)

theorem S2EntryA.word {Pp X T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit} {w : U64}
    (h : S2EntryA Pp X T2 Sh2 mem σ w) : S2WordA X T2 Sh2 w := by
  rcases h with ⟨r, i, ha, hi, e⟩ | ⟨t, i, -, ht, h12, hi, e⟩
  · exact Or.inl ⟨r, i, ha.1, hi, e⟩
  · exact Or.inr ⟨t, i, ht, h12, hi, e⟩

theorem peAF_injA_s {p q i j : U64} (hp : p.val % 4096 = 0) (hq : q.val % 4096 = 0) (hi : i.val < 512)
    (hj : j.val < 512) (h : peAF p i = peAF q j) : p = q ∧ i = j := by
  have bp : p.val < 2 ^ 64 := p.bv.isLt
  have bq : q.val < 2 ^ 64 := q.bv.isLt
  have e := congrArg UScalar.val h
  rw [peAF_valA (by omega) hi, peAF_valA (by omega) hj] at e
  exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

section s2
variable {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem mem' : U64 → U64} {σ σ' : Fl4SpecA64.State Unit}

theorem wa4096_val {r : U64} (hr : 8192 ∣ r.val) : (wa r 4096#u64).val = r.val + 4096 := by
  have br : r.val < 2 ^ 64 := r.bv.isLt
  rw [wa_valP]
  have h4 : (4096#u64 : U64).val = 4096 := rfl
  rw [h4]
  omega

/-- A root and a Stage-2 table do not share a slot. -/
theorem root_tab_ne (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) {r c i j : U64} (hr : r ∈ X) (hc : c ∈ T2)
    (hi : i.val < 1024) (hj : j.val < 512) : peAF r i ≠ peAF c j := by
  intro h
  have e := congrArg UScalar.val h
  have h8 := E.xal r hr
  have h4 := E.tal c hc
  have br : r.val < 2 ^ 64 := r.bv.isLt
  have bc : c.val < 2 ^ 64 := c.bv.isLt
  rw [peAF_val1kE (by omega) hi, peAF_valA (by omega) hj] at e
  obtain ⟨h1, h2⟩ := E.t2x c hc r hr
  have hc' : c.val = r.val ∨ c.val = r.val + 4096 := by omega
  rcases hc' with h' | h'
  · exact h1 (UScalar.eq_of_val_eq h')
  · exact h2 (UScalar.eq_of_val_eq (by rw [wa4096_val h8]; exact h'))

/-- Two root words are one word only at one root and index. -/
theorem root_root_eq (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) {r r' i i' : U64} (hr : r ∈ X) (hr' : r' ∈ X)
    (hi : i.val < 1024) (hi' : i'.val < 1024) (h : peAF r i = peAF r' i') : r = r' := by
  have e := congrArg UScalar.val h
  have h8 := E.xal r hr
  have h8' := E.xal r' hr'
  have br : r.val < 2 ^ 64 := r.bv.isLt
  have br' : r'.val < 2 ^ 64 := r'.bv.isLt
  rw [peAF_val1kE (by omega) hi, peAF_val1kE (by omega) hi'] at e
  exact UScalar.eq_of_val_eq (by omega)

/-- **The container of a reachable root word is that (active) root.** -/
theorem S2EntryA.root_of (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) {w r idx : U64}
    (h : S2EntryA Pp X T2 Sh2 mem' σ' w) (hr : r ∈ X) (hidx : idx.val < 1024) (hw : w = peAF r idx) :
    ActiveS2RootA Pp X σ' r := by
  rcases h with ⟨r', i, ha, hi, e⟩ | ⟨t, i, -, ht, -, hi, e⟩
  · have hi1k : i.val < 1024 := by
      have := s2Top1k; omega
    have := root_root_eq E ha.1 hr hi1k hidx (e.symm.trans hw)
    subst this; exact ha
  · exact absurd (e.symm.trans hw) (fun h => root_tab_ne E hr ht hidx hi h.symm)

/-- **The container of a reachable table word is that table, which is reachable.** -/
theorem S2EntryA.tab_of (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) {w c idx : U64}
    (h : S2EntryA Pp X T2 Sh2 mem' σ' w) (hc : c ∈ T2) (hidx : idx.val < 512) (hw : w = peAF c idx) :
    S2ReachA Pp X T2 Sh2 mem' σ' c ∧ 12 < Sh2 c := by
  rcases h with ⟨r', i, ha, hi, e⟩ | ⟨t, i, hr, ht, h12, hi, e⟩
  · have hi1k : i.val < 1024 := by
      have := s2Top1k; omega
    exact absurd (e.symm.trans hw) (fun h => root_tab_ne E ha.1 hc hi1k hidx h)
  · have := (peAF_injA_s (Nat.mod_eq_zero_of_dvd (E.tal t ht)) (Nat.mod_eq_zero_of_dvd (E.tal c hc)) hi hidx
      (e.symm.trans hw)).1
    subst this
    exact ⟨hr, h12⟩


theorem and3_bits_sh (e : U64) : (e &&& 3#u64) = 3#u64 ↔ dBitA e 0 = true ∧ dBitA e 1 = true := by
  have d0 : dBitA e 0 = decide (e.val % 2 = 1) := by
    unfold dBitA; rw [BitVec.getLsbD, Nat.testBit_zero]; rfl
  have d1 : dBitA e 1 = decide (e.val / 2 % 2 = 1) := by
    unfold dBitA; rw [BitVec.getLsbD, ← Nat.zero_add 1, ← Nat.testBit_div_two_pow, Nat.testBit_zero]; rfl
  rw [d0, d1]
  simp only [decide_eq_true_eq]
  have h3v : (e &&& 3#u64).val = e.val % 4 := by
    rw [UScalar.val_and, show (3#u64 : U64).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have c3 : (3#u64 : U64).val = 3 := rfl
  constructor
  · intro h; have := congrArg UScalar.val h; rw [h3v, c3] at this; omega
  · rintro ⟨h0, h1⟩; apply UScalar.eq_of_val_eq; rw [h3v, c3]; omega

/-- A valid table descriptor above the leaf level names a table at the next shift. -/
theorem descRelE_tab {sh : Nat} {w : U64} {pte : Fl4SpecA64.PTE} (hrel : DescRelE (G2E T2 Sh2) sh w pte)
    (h3 : (w &&& 3#u64) = 3#u64) (h12 : 12 < sh) : dTabA w ∈ T2 ∧ Sh2 (dTabA w) = sh - 9 := by
  obtain ⟨hb0, hb1⟩ := (and3_bits_sh w).1 h3
  cases pte with
  | invalidPTE =>
    have h0 : dBitA w 0 = false := hrel
    rw [hb0] at h0; cases h0
  | pageTablePTE ppn => exact hrel.2.2.2.2.2
  | pagePTE a sm at' r => exact absurd (hrel.2.1.1 hb1) (by omega)

/-- **A reachable Stage-2 table word whose spec entry is not a table descriptor is not a table descriptor.** -/
theorem S2EntryA.notTab_of_rel (E' : ExtVsRelA Pp S1 X Y T2 Sh2 mem' σ') {b t i : U64}
    (hE : S2EntryA Pp X T2 Sh2 mem' σ' b) (hb : b = peAF t i) (ht : t ∈ T2) (hi : i.val < 512)
    {pt : Fl4SpecA64.PT} (hk : σ'.kheap (specPtr t) = some (.archObj (.pageTable pt)))
    (hnt : ∀ ppn, Fl4SpecA64.ptApply pt i.bv ≠ .pageTablePTE ppn) : NotTabA (mem' b) := by
  obtain ⟨hreach, h12⟩ := hE.tab_of E' ht hi hb
  obtain ⟨pt', hk', -, hrel⟩ := E'.s2pt t ht
  have e : pt' = pt := by
    have h := Option.some.inj (hk'.symm.trans hk)
    injection h with h1
    injection h1 with h2
  subst e
  have hd := (hrel hreach i hi).1
  subst hb
  intro h3
  obtain ⟨hb0, hb1⟩ := (and3_bits_sh _).1 h3
  rcases hpte : Fl4SpecA64.ptApply pt' i.bv with _ | ⟨a, sm, at', r⟩ | ppn
  · rw [hpte] at hd
    have h0 : dBitA (mem' (peAF t i)) 0 = false := hd
    rw [hb0] at h0; cases h0
  · rw [hpte] at hd
    have := hd.2.1.1 hb1
    omega
  · exact hnt ppn hpte

/-- The root version of `notTab_of_rel`. -/
theorem S2EntryA.notTab_of_relRoot (E' : ExtVsRelA Pp S1 X Y T2 Sh2 mem' σ') {b r j : U64}
    (hE : S2EntryA Pp X T2 Sh2 mem' σ' b) (hb : b = peAF r j) (hr : r ∈ X) (hj : j.val < 1024)
    (hjm : j.val < Fl4SpecA64.s2Geom.topMask + 1) {es : Fin 1024 → Fl4SpecA64.PTE}
    (hk : σ'.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hnt : ∀ ppn, es ⟨j.val, hj⟩ ≠ .pageTablePTE ppn) : NotTabA (mem' b) := by
  have ha := hE.root_of E' hr hj hb
  obtain ⟨es', hk', hrel⟩ := E'.s2root r hr
  have e : es' = es := by
    have h := Option.some.inj (hk'.symm.trans hk)
    injection h with h1
    injection h1 with h2
    injection h2 with h3
  subst e
  have hd := (hrel ha j hj hjm).1
  subst hb
  intro h3
  obtain ⟨hb0, hb1⟩ := (and3_bits_sh _).1 h3
  rcases hpte : es' ⟨j.val, hj⟩ with _ | ⟨a, sm, at', r'⟩ | ppn
  · rw [hpte] at hd
    have h0 : dBitA (mem' (peAF r j)) 0 = false := hd
    rw [hb0] at h0; cases h0
  · rw [hpte] at hd
    have := hd.2.1.1 hb1
    have := s2Top_gt
    omega
  · exact hnt ppn hpte

theorem S2ReachA.shrink {q : U64} (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    (hm : ∀ b, S2EntryA Pp X T2 Sh2 mem' σ' b → mem' b = mem b ∨ NotTabA (mem' b)) (hP : PoolKeepA Pp σ σ')
    (hr : S2ReachA Pp X T2 Sh2 mem' σ' q) : S2ReachA Pp X T2 Sh2 mem σ q := by
  induction hr with
  | root ha => exact .root (ha.of_spec hP.1 hP.2)
  | @stepRoot r i ha hi h3 ht2 =>
    have e := eqOfValidA (hm _ (Or.inl ⟨r, i, ha, hi, rfl⟩)) h3
    rw [e] at h3 ht2 ⊢
    exact .stepRoot (ha.of_spec hP.1 hP.2) hi h3 ht2
  | @stepPt t i hr ht h12 hi h3 ht2 ih =>
    have e := eqOfValidA (hm _ (Or.inr ⟨t, i, hr, ht, h12, hi, rfl⟩)) h3
    rw [e] at h3 ht2 ⊢
    exact .stepPt ih ht h12 hi h3 ht2

theorem S2EntryA.shrink {w : U64} (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    (hm : ∀ b, S2EntryA Pp X T2 Sh2 mem' σ' b → mem' b = mem b ∨ NotTabA (mem' b)) (hP : PoolKeepA Pp σ σ')
    (h : S2EntryA Pp X T2 Sh2 mem' σ' w) : S2EntryA Pp X T2 Sh2 mem σ w := by
  rcases h with ⟨r, i, ha, hi, e⟩ | ⟨t, i, hr, ht, h12, hi, e⟩
  · exact Or.inl ⟨r, i, ha.of_spec hP.1 hP.2, hi, e⟩
  · exact Or.inr ⟨t, i, hr.shrink hxal hm hP, ht, h12, hi, e⟩

/-- Inversion of Stage-2 reachability. -/
theorem S2ReachA.inv {q : U64} (h : S2ReachA Pp X T2 Sh2 mem σ q) :
    (ActiveS2RootA Pp X σ q) ∨
    (∃ r i, ActiveS2RootA Pp X σ r ∧ i.val < Fl4SpecA64.s2Geom.topMask + 1 ∧ (mem (peAF r i) &&& 3#u64) = 3#u64 ∧
      dTabA (mem (peAF r i)) ∈ T2 ∧ q = dTabA (mem (peAF r i))) ∨
    (∃ t i, S2ReachA Pp X T2 Sh2 mem σ t ∧ t ∈ T2 ∧ 12 < Sh2 t ∧ i.val < 512 ∧ (mem (peAF t i) &&& 3#u64) = 3#u64 ∧
      dTabA (mem (peAF t i)) ∈ T2 ∧ q = dTabA (mem (peAF t i))) := by
  cases h with
  | root ha => exact Or.inl ha
  | stepRoot ha hi h3 ht2 => exact Or.inr (Or.inl ⟨_, _, ha, hi, h3, ht2, rfl⟩)
  | stepPt hr ht h12 hi h3 ht2 => exact Or.inr (Or.inr ⟨_, _, hr, ht, h12, hi, h3, ht2, rfl⟩)

/-- The walk's current table in the old state: an active root at the top, or a reachable table at its shift. -/
def S2WalkTabA (Pp X T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit)
    (t : U64) (sh n : Nat) : Prop :=
  (ActiveS2RootA Pp X σ t ∧ sh = Fl4SpecA64.s2Geom.topShift ∧ n = Fl4SpecA64.s2Geom.topMask + 1) ∨
  (t ∈ T2 ∧ S2ReachA Pp X T2 Sh2 mem σ t ∧ Sh2 t = sh ∧ n = 512)

theorem S2WalkTabA.step (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) {t : U64} {sh n : Nat} {i : U64}
    (ht : S2WalkTabA Pp X T2 Sh2 mem σ t sh n) (hi : i.val < n) (h3 : (mem (peAF t i) &&& 3#u64) = 3#u64)
    (h12 : 12 < sh) (hc : dTabA (mem (peAF t i)) ∈ T2) :
    S2WalkTabA Pp X T2 Sh2 mem σ (dTabA (mem (peAF t i))) (sh - 9) 512 ∧
      S2EntryA Pp X T2 Sh2 mem σ (peAF t i) := by
  rcases ht with ⟨ha, rfl, rfl⟩ | ⟨htT, hr, rfl, rfl⟩
  · have hi1k : i.val < 1024 := by have := s2Top1k; omega
    obtain ⟨es, -, hrel⟩ := E.s2root t ha.1
    have hd := (hrel ha i hi1k hi).1
    have := descRelE_tab hd h3 h12
    exact ⟨Or.inr ⟨hc, .stepRoot ha hi h3 hc, this.2, rfl⟩, Or.inl ⟨t, i, ha, hi, rfl⟩⟩
  · obtain ⟨pt, -, -, hrel⟩ := E.s2pt t htT
    have hd := (hrel hr i hi).1
    have := descRelE_tab hd h3 h12
    exact ⟨Or.inr ⟨hc, .stepPt hr htT h12 hi h3 hc, this.2, rfl⟩, Or.inr ⟨t, i, hr, htT, h12, hi, rfl⟩⟩

/-- A reachable slot of the walk's table makes that table reachable at the new state. -/
theorem S2WalkTabA.reach' (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) {t : U64} {sh n : Nat} {i : U64}
    (ht : S2WalkTabA Pp X T2 Sh2 mem σ t sh n) (hi : i.val < n)
    (hw : S2EntryA Pp X T2 Sh2 mem' σ' (peAF t i)) : S2ReachA Pp X T2 Sh2 mem' σ' t := by
  rcases ht with ⟨ha, rfl, rfl⟩ | ⟨htT, hr, rfl, rfl⟩
  · have hi1k : i.val < 1024 := by have := s2Top1k; omega
    exact .root (hw.root_of E ha.1 hi1k rfl)
  · exact (hw.tab_of E htT hi rfl).1

theorem S2WalkTabA.n_pos {t : U64} {sh n : Nat} (ht : S2WalkTabA Pp X T2 Sh2 mem σ t sh n) :
    0 < n ∧ n ≤ 2 ^ 64 := by
  rcases ht with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩
  · have := s2Top1k; omega
  · omega

/-- **A Stage-2 walk survives the removal of descriptors that are off the path of a still-reachable entry.** -/
theorem walk_shrink2 (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) (F : VsForestA Pp S1 X Y T2 Sh2 mem ksb σ)
    (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    (hm : ∀ b, S2EntryA Pp X T2 Sh2 mem' σ' b → mem' b = mem b ∨ NotTabA (mem' b)) (hP : PoolKeepA Pp σ σ')
    {va t w : U64} {sh n : Nat} (W : WalkSlotA (· ∈ T2) mem va t sh n w)
    (ht : S2WalkTabA Pp X T2 Sh2 mem σ t sh n) (hw : S2EntryA Pp X T2 Sh2 mem' σ' w) :
    S2ReachA Pp X T2 Sh2 mem' σ' t ∧ WalkSlotA (· ∈ T2) mem' va t sh n w := by
  revert ht hw
  induction W with
  | here t sh n =>
    intro ht hw
    have hn := ht.n_pos
    exact ⟨ht.reach' E (walkIdx_lt va sh n hn.1 hn.2) hw, .here t sh n⟩
  | @down t sh n w h3 h12 hc W' ih =>
    intro ht hw
    have hn := ht.n_pos
    have hi := walkIdx_lt va sh n hn.1 hn.2
    obtain ⟨ht', hent⟩ := S2WalkTabA.step E ht hi h3 h12 hc
    obtain ⟨hR', hW'⟩ := ih ht' hw
    -- the descriptor of the walk at this level is still valid: it is the only one naming the child
    have hs : mem' (peAF t (walkIdx va sh n)) = mem (peAF t (walkIdx va sh n)) ∧
        S2EntryA Pp X T2 Sh2 mem' σ' (peAF t (walkIdx va sh n)) := by
      have key : ∀ q, S2EntryA Pp X T2 Sh2 mem' σ' q → (mem' q &&& 3#u64) = 3#u64 →
          dTabA (mem' q) = dTabA (mem (peAF t (walkIdx va sh n))) →
          mem' (peAF t (walkIdx va sh n)) = mem (peAF t (walkIdx va sh n)) ∧
            S2EntryA Pp X T2 Sh2 mem' σ' (peAF t (walkIdx va sh n)) := by
        intro q hq hqv hdq
        have eq : mem' q = mem q := eqOfValidA (hm q hq) hqv
        have hqE : S2EntryA Pp X T2 Sh2 mem σ q := hq.shrink hxal hm hP
        rw [eq] at hqv hdq
        have := F.inj2 q _ hqE hent hqv h3 hdq (by rw [hdq]; exact hc)
        subst this
        exact ⟨eq, hq⟩
      rcases hR'.inv with hr | ⟨r, i, ha, hi', h3', hc', hq⟩ | ⟨t1, i, hr1, ht1, h121, hi1, h3', hc', hq⟩
      · exact absurd rfl (E.t2x _ hc _ hr.1).1
      · exact key (peAF r i) (Or.inl ⟨r, i, ha, hi', rfl⟩) h3' hq.symm
      · exact key (peAF t1 i) (Or.inr ⟨t1, i, hr1, ht1, h121, hi1, rfl⟩) h3' hq.symm
    refine ⟨ht.reach' E hi hs.2, ?_⟩
    have h3' : (mem' (peAF t (walkIdx va sh n)) &&& 3#u64) = 3#u64 := by rw [hs.1]; exact h3
    refine .down t sh n w h3' h12 (by rw [hs.1]; exact hc) ?_
    rw [hs.1]; exact hW'

end s2

/-! ## Stage 1 -/

section s1
variable {Pp S1 X Y : Set U64} {Lv : U64 → Nat} {mem mem' : U64 → U64} {ksb : U64} {σ : Fl4SpecA64.State Unit}

/-- The words of the ASID table and of the pools are kept. -/
abbrev AsidWordsA (Pp : Set U64) (ksb : U64) (b : U64) : Prop :=
  (∃ hi : U64, hi.val < 128 ∧ b = atAF ksb hi) ∨ (∃ p lo : U64, p ∈ Pp ∧ lo.val < 512 ∧ b = peAF p lo)

theorem ActiveAsidRootA.shrink {asid raw : U64} (hA : ∀ b, AsidWordsA Pp ksb b → mem' b = mem b)
    (h : ActiveAsidRootA mem' ksb Pp asid raw) : ActiveAsidRootA mem ksb Pp asid raw := by
  obtain ⟨hi, lo, hhi, hlo, ha', pool, hp, hpne, htab, hw, hrne⟩ := h
  refine ⟨hi, lo, hhi, hlo, ha', pool, hp, hpne, ?_, ?_, hrne⟩
  · rw [← hA _ (Or.inl ⟨hi, hhi, rfl⟩)]; exact htab
  · rw [← hA _ (Or.inr ⟨pool, lo, hp, hlo, rfl⟩)]; exact hw

/-- A Stage-1 entry word reachable at a state. -/
def S1EntryA (Pp S1 Y : Set U64) (mem : U64 → U64) (ksb : U64) (w : U64) : Prop :=
  ∃ (tag : U64) (sh : Nat) (t i : U64), VsPathA Pp S1 Y mem ksb tag sh t ∧ S1TabA S1 Y t ∧ 12 < sh ∧
    i.val < 512 ∧ w = peAF t i

theorem VsPathA.shrink {tag : U64} {sh : Nat} {q : U64}
    (hA : ∀ b, AsidWordsA Pp ksb b → mem' b = mem b)
    (hm : ∀ b, S1EntryA Pp S1 Y mem' ksb b → mem' b = mem b ∨ NotTabA (mem' b))
    (h : VsPathA Pp S1 Y mem' ksb tag sh q) : VsPathA Pp S1 Y mem ksb tag sh q := by
  induction h with
  | native hact htag htb => exact .native (hact.shrink hA) htag htb
  | high hact htag hy => exact .high (hact.shrink hA) htag hy
  | @child tag t i sh hpar htY h12 hi h3 ih =>
    have hpe : mem' (peAF t i) = mem (peAF t i) := eqOfValidA (hm _ ⟨tag, sh, t, i, hpar, htY, h12, hi, rfl⟩) h3
    rw [hpe] at h3 ⊢
    exact .child ih htY h12 hi h3

/-- Inversion of a Stage-1 path. -/
theorem VsPathA.inv {tag : U64} {sh : Nat} {q : U64} (h : VsPathA Pp S1 Y mem ksb tag sh q) :
    (∃ asid, tag = 0#u64 ∧ sh = 39 ∧ ActiveAsidRootA mem ksb Pp asid q ∧ tagA q = 0 ∧ q ∈ S1) ∨
    (∃ asid raw, tag = 2#u64 ∧ sh = 30 ∧ ActiveAsidRootA mem ksb Pp asid raw ∧ tagA raw = 2 ∧ untagA raw ∈ Y ∧
      q = wa (untagA raw) 4096#u64) ∨
    (∃ (tag0 : U64) (sh0 : Nat) (t i : U64), tag = tag0 ∧ VsPathA Pp S1 Y mem ksb tag0 sh0 t ∧ S1TabA S1 Y t ∧
      12 < sh0 ∧ i.val < 512 ∧ (mem (peAF t i) &&& 3#u64) = 3#u64 ∧ sh = sh0 - 9 ∧
      q = dTabA (mem (peAF t i))) := by
  cases h with
  | native hact htag htb => exact Or.inl ⟨_, rfl, rfl, hact, htag, htb⟩
  | high hact htag hy => exact Or.inr (Or.inl ⟨_, _, rfl, rfl, hact, htag, hy, rfl⟩)
  | child hp htY h12 hi h3 => exact Or.inr (Or.inr ⟨_, _, _, _, rfl, hp, htY, h12, hi, h3, rfl, rfl⟩)

theorem VsRelA.child_tb (R : VsRelA Pp S1 Lv X Y mem ksb σ) {tag : U64} {sh : Nat} {t i : U64}
    (hp : VsPathA Pp S1 Y mem ksb tag sh t) (htb : S1TabA S1 Y t) (h12 : 12 < sh) (hi : i.val < 512)
    (h3 : (mem (peAF t i) &&& 3#u64) = 3#u64) : dTabA (mem (peAF t i)) ∈ S1 := by
  obtain ⟨htag, hcase⟩ := R.path_props hp
  obtain ⟨hb0, hb1⟩ := (and3_bits_sh _).1 h3
  rcases hcase with ⟨ht, hlv, hsh⟩ | ⟨rfl, rfl, y, hy, hactY, rfl⟩
  · obtain ⟨pt, -, -, hpt⟩ := R.pt t ht
    have hrel := hpt ⟨tag, sh, htag, hp⟩ i hi
    generalize Fl4SpecA64.ptApply pt i.bv = pte at hrel
    cases pte with
    | invalidPTE => rw [hrel] at hb0; cases hb0
    | pageTablePTE _ =>
      obtain ⟨-, -, -, -, -, hdTb, hdLv⟩ := hrel
      exact hdTb
    | pagePTE _ _ _ _ =>
      obtain ⟨-, -, -, hiff, -⟩ := hrel
      have := hiff.1 hb1; omega
  · obtain ⟨l1, -, hl1⟩ := R.high y hy
    have hrel := hl1 hactY i hi
    generalize l1 ⟨i.val, hi⟩ = pte at hrel
    cases pte with
    | invalidPTE => rw [hrel] at hb0; cases hb0
    | pageTablePTE _ =>
      obtain ⟨-, -, -, -, -, hdTb, hdLv⟩ := hrel
      exact hdTb
    | pagePTE _ _ _ _ =>
      obtain ⟨-, -, -, hiff, -⟩ := hrel
      have := hiff.1 hb1; omega

theorem S1TabA.mod4k (R : VsRelA Pp S1 Lv X Y mem ksb σ) {t : U64} (h : S1TabA S1 Y t) : t.val % 4096 = 0 := by
  rcases h with ht | ⟨y, hy, rfl⟩
  · exact R.al_mod ht
  · have h8 := R.yal y hy
    have by' : y.val < 2 ^ 64 := y.bv.isLt
    rw [wa_valP]
    have h4 : (4096#u64 : U64).val = 4096 := rfl
    rw [h4]
    omega

/-- **A reachable Stage-1 table word whose spec entry is not a table descriptor is not a table descriptor.** -/
theorem S1EntryA.notTab_of_rel (R' : VsRelA Pp S1 Lv X Y mem' ksb σ') {b p i : U64}
    (hE : S1EntryA Pp S1 Y mem' ksb b) (hb : b = peAF p i) (hp : p ∈ S1) (hi : i.val < 512)
    {pt : Fl4SpecA64.PT} (hk : σ'.kheap (specPtr p) = some (.archObj (.pageTable pt)))
    (hnt : ∀ ppn, Fl4SpecA64.ptApply pt i.bv ≠ .pageTablePTE ppn) : NotTabA (mem' b) := by
  obtain ⟨tag, sh, τ, i', hpath, hτ, h12, hi', hb'⟩ := hE
  have hτp := (peAF_injA_s (S1TabA.mod4k R' hτ) (R'.al_mod hp) hi' hi (hb'.symm.trans hb)).1
  subst hτp
  obtain ⟨htag, hcase⟩ := R'.path_props hpath
  obtain ⟨t, hk', -, hpt⟩ := R'.pt τ hp
  have e : t = pt := by
    have h := Option.some.inj (hk'.symm.trans hk)
    injection h with h1
    injection h1 with h2
  subst e
  have hlv : Lv τ < 3 := by
    rcases hcase with ⟨-, -, hsh⟩ | ⟨-, -, y, hy, -, hyc⟩
    · omega
    · exact absurd hp (by rw [hyc]; exact R'.ytb y hy)
  have hrel := hpt ⟨tag, sh, htag, hpath⟩ i hi
  subst hb
  intro h3
  obtain ⟨hb0, hb1⟩ := (and3_bits_sh _).1 h3
  rcases hpte : Fl4SpecA64.ptApply t i.bv with _ | ⟨a, sm, at', r⟩ | ppn
  · rw [hpte] at hrel
    have h0 : dBitA (mem' (peAF τ i)) 0 = false := hrel
    rw [hb0] at h0; cases h0
  · rw [hpte] at hrel
    have := hrel.2.2.2.1.1 hb1
    omega
  · exact hnt ppn hpte

/-- **A Stage-1 walk survives the removal of descriptors off the path of a still-reachable entry.** -/
theorem walk_shrink1 (R : VsRelA Pp S1 Lv X Y mem ksb σ) (F : VsForestA Pp S1 X Y T2 Sh2 mem ksb σ)
    (hA : ∀ b, AsidWordsA Pp ksb b → mem' b = mem b)
    (hm : ∀ b, S1EntryA Pp S1 Y mem' ksb b → mem' b = mem b ∨ NotTabA (mem' b))
    {va t w : U64} {sh n : Nat} (W : WalkSlotA (S1TabA S1 Y) mem va t sh n w) (hn : n = 512)
    (ht : ∃ tag, VsPathA Pp S1 Y mem ksb tag sh t) (htb : S1TabA S1 Y t)
    (hw : S1EntryA Pp S1 Y mem' ksb w) :
    (∃ tag sh', VsPathA Pp S1 Y mem' ksb tag sh' t) ∧ WalkSlotA (S1TabA S1 Y) mem' va t sh n w := by
  revert ht htb hw hn
  induction W with
  | here t sh n =>
    intro hn ht htb hw
    refine ⟨?_, .here t sh n⟩
    obtain ⟨tag', sh', τ, i', hp', hτ, h12', hi', hwe⟩ := hw
    subst hn
    have := (peAF_injA_s (S1TabA.mod4k R hτ) (S1TabA.mod4k R htb) hi' (walkIdx_lt va sh 512 (by norm_num) (by norm_num)) hwe.symm).1
    subst this
    exact ⟨tag', sh', hp'⟩
  | @down t sh n w h3 h12 hc W' ih =>
    intro hn ht htb hw
    subst hn
    have hi := walkIdx_lt va sh 512 (by norm_num) (by norm_num)
    obtain ⟨tag, hpt⟩ := ht
    have hcTb := R.child_tb hpt htb h12 hi h3
    obtain ⟨⟨tag1, sh1, hp1⟩, hW'⟩ := ih rfl ⟨tag, .child hpt htb h12 hi h3⟩ hc hw
    -- the old and the new path to the child
    have hold := R.path_props (.child hpt htb h12 hi h3)
    have hsh := (R.path_props hpt).2
    have key : ∀ q t1 i1 : U64, ∀ (tag0 : U64) (sh0 : Nat), VsPathA Pp S1 Y mem' ksb tag0 sh0 t1 → S1TabA S1 Y t1 →
        12 < sh0 → i1.val < 512 → (mem' (peAF t1 i1) &&& 3#u64) = 3#u64 → q = peAF t1 i1 →
        dTabA (mem' q) = dTabA (mem (peAF t (walkIdx va sh 512))) →
        mem' (peAF t (walkIdx va sh 512)) = mem (peAF t (walkIdx va sh 512)) ∧
          (∃ tag' sh', VsPathA Pp S1 Y mem' ksb tag' sh' t) := by
      intro q t1 i1 tag0 sh0 hp0 htb1 h121 hi1 hv1 hq hdq
      subst hq
      have hp0' := hp0.shrink hA hm
      have eq : mem' (peAF t1 i1) = mem (peAF t1 i1) := eqOfValidA (hm _ ⟨tag0, sh0, t1, i1, hp0, htb1, h121, hi1, rfl⟩) hv1
      rw [eq] at hv1 hdq
      have := F.inj1 tag0 tag sh0 sh t1 t i1 (walkIdx va sh 512) hp0' htb1 h121 hi1 hv1 hpt htb h12 hi h3
        hdq (by rw [hdq]; exact hcTb)
      have e1 := (peAF_injA_s (S1TabA.mod4k R htb1) (S1TabA.mod4k R htb) hi1 hi this).1
      subst e1
      refine ⟨by rw [← this]; exact eq, tag0, sh0, hp0⟩
    rcases hp1.inv with ⟨asid, h0, h39, hact, htg, hc1⟩ | ⟨asid, raw, h0, h30, hact, htg, hy, hq⟩ |
        ⟨tag0, sh0, t1, i1, h0, hp0, htb1, h121, hi1, hv1, hsh1, hq⟩
    · -- a native root cannot be the child of the walk
      have hnew := R.path_props (hp1.shrink hA hm)
      rcases hold with ⟨-, ⟨-, -, hs'⟩ | ⟨-, hs30', y, hy, -, hyc⟩⟩
      · rcases hnew with ⟨-, ⟨-, -, hs⟩ | ⟨-, hs30, -⟩⟩ <;> rcases hsh with ⟨-, -, hs''⟩ | ⟨-, hs30'', -⟩ <;> omega
      · exact absurd hcTb (by rw [hyc]; exact R.ytb y hy)
    · -- a window's level-1 table is not in `S1`
      obtain ⟨y, hy, hyc⟩ : ∃ y ∈ Y, dTabA (mem (peAF t (walkIdx va sh 512))) = wa y 4096#u64 :=
        ⟨untagA raw, hy, hq⟩
      exact absurd hcTb (by rw [hyc]; exact R.ytb y hy)
    · obtain ⟨e, hr⟩ := key _ t1 i1 tag0 sh0 hp0 htb1 h121 hi1 hv1 rfl hq.symm
      refine ⟨hr, ?_⟩
      have h3' : (mem' (peAF t (walkIdx va sh 512)) &&& 3#u64) = 3#u64 := by rw [e]; exact h3
      refine .down t sh 512 w h3' h12 (by rw [e]; exact hc) ?_
      rw [e]; exact hW'


end s1

section shrink
variable {th : TypedHeapA} {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {Lv : U64 → Nat} {mem mem' : U64 → U64}
  {ksb : U64} {σ σ' : Fl4SpecA64.State Unit}

theorem S2RootOfAsidA.active {asid r : U64} (h : S2RootOfAsidA Pp X σ asid r) : ActiveS2RootA Pp X σ r := by
  obtain ⟨hr, p, f, h0, hp, htab, hk, hf⟩ := h
  exact ⟨hr, _, p, f, h0, hp, htab, hk, hf⟩

/-- **`VsUniqA` across a step that only removes table descriptors** (module docstring): the changed words of the
Stage-2 and Stage-1 footprints are non-table descriptors afterwards, the ASID words and the pools are kept, the
caps are closed (`PtClosedA`). -/
theorem VsUniqA.of_shrink (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ)
    (R : VsRelA Pp S1 Lv X Y mem ksb σ)
    (hmE : ∀ b, S2EntryA Pp X T2 Sh2 mem' σ' b → mem' b = mem b ∨ NotTabA (mem' b))
    (hmV : ∀ b, S1EntryA Pp S1 Y mem' ksb b → mem' b = mem b ∨ NotTabA (mem' b))
    (hA : ∀ b, AsidWordsA Pp ksb b → mem' b = mem b) (hP : PoolKeepA Pp σ σ')
    (hc : PtClosedA th S1 T2 mem mem') : VsUniqA th Pp S1 X Y T2 Sh2 mem' ksb σ' where
  t2 y hy ptr asid va hcap hT w hw h3 hd := by
    obtain ⟨yc, hyc, hcap0⟩ := (hc.pt y hy ptr asid va true hcap).resolve_right (fun h => h.elim (fun h => h.2 hT) (fun h => h.2 hT))
    have hw0 := hw.shrink E.xal hmE hP
    have hf : mem' w = mem w := eqOfValidA (hmE w hw) h3
    rw [hf] at h3 hd
    obtain ⟨r, hr, hws⟩ := U.t2 yc hyc ptr asid va hcap0 hT w hw0 h3 hd
    refine ⟨r, hr.of_spec hP.1 hP.2, ?_⟩
    exact (walk_shrink2 E U.forest E.xal hmE hP hws (Or.inl ⟨hr.active, rfl, rfl⟩) hw).2
  s1 y hy ptr asid va hcap hS tag sh t i hpath htab h12 hi h3 hd := by
    obtain ⟨yc, hyc, hcap0⟩ := (hc.pt y hy ptr asid va true hcap).resolve_right (fun h => h.elim (fun h => h.1 hS) (fun h => by cases h.1))
    have hf : mem' (peAF t i) = mem (peAF t i) := eqOfValidA (hmV _ ⟨tag, sh, t, i, hpath, htab, h12, hi, rfl⟩) h3
    rw [hf] at h3 hd
    obtain ⟨raw, hact, hw⟩ := U.s1 yc hyc ptr asid va hcap0 hS tag sh t i (hpath.shrink hA hmV) htab h12 hi h3 hd
    have hact' : ActiveAsidRootA mem' ksb Pp asid raw :=
      ActiveAsidRootA.shrink (mem := mem') (mem' := mem) (fun b hb => (hA b hb).symm) hact
    have hent : S1EntryA Pp S1 Y mem' ksb (peAF t i) := ⟨tag, sh, t, i, hpath, htab, h12, hi, rfl⟩
    refine ⟨raw, hact', ?_⟩
    rcases hw with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
    · exact Or.inl ⟨h0, hr, (walk_shrink1 R U.forest hA hmV hws rfl ⟨0#u64, .native hact h0 hr⟩ (Or.inl hr) hent).2⟩
    · exact Or.inr ⟨h2, hy2, (walk_shrink1 R U.forest hA hmV hws rfl ⟨2#u64, .high hact h2 hy2⟩
        (Or.inr ⟨untagA raw, hy2, rfl⟩) hent).2⟩
  out y hy ptr asid va hcap := by
    rcases hc.pt y hy ptr asid va false hcap with ⟨yc, hyc, hcap0⟩ | hu
    · exact U.out yc hyc ptr asid va hcap0
    · exact hu.elim (fun h => h.2) (fun h => h.2)
  inj2 w1 w2 h1 h2 v1 v2 hd hT := by
    have h1' := h1.shrink E.xal hmE hP
    have h2' := h2.shrink E.xal hmE hP
    have f1 : mem' w1 = mem w1 := eqOfValidA (hmE w1 h1) v1
    have f2 : mem' w2 = mem w2 := eqOfValidA (hmE w2 h2) v2
    rw [f1] at v1 hd hT
    rw [f2] at v2 hd
    exact U.inj2 w1 w2 h1' h2' v1 v2 hd hT
  rootInj2 a1 a2 r h1 h2 :=
    U.rootInj2 a1 a2 r (S2RootOfAsidA.of_spec hP.1.symm (fun p hp => (hP.2 p hp).symm) h1)
      (S2RootOfAsidA.of_spec hP.1.symm (fun p hp => (hP.2 p hp).symm) h2)
  inj1 tag tag' sh sh' t t' i i' p1 tb1 h12 hi v1 p2 tb2 h12' hi' v2 hd hS := by
    have e1 : mem' (peAF t i) = mem (peAF t i) := eqOfValidA (hmV _ ⟨tag, sh, t, i, p1, tb1, h12, hi, rfl⟩) v1
    have e2 : mem' (peAF t' i') = mem (peAF t' i') := eqOfValidA (hmV _ ⟨tag', sh', t', i', p2, tb2, h12', hi', rfl⟩) v2
    rw [e1] at v1 hd hS
    rw [e2] at v2 hd
    exact U.inj1 tag tag' sh sh' t t' i i' (p1.shrink hA hmV) tb1 h12 hi v1 (p2.shrink hA hmV) tb2 h12' hi' v2 hd hS
  rootInj1 a1 a2 raw h1 h2 :=
    U.rootInj1 a1 a2 raw (h1.shrink hA) (h2.shrink hA)
  rootOnce := U.rootOnce.step hc.root (fun r hI =>
    hI.imp (fun ⟨a, raw, h, e⟩ => ⟨a, raw, h.shrink hA, e⟩)
      (fun ⟨a, h⟩ => ⟨a, S2RootOfAsidA.of_spec hP.1.symm (fun p hp => (hP.2 p hp).symm) h⟩))
  ptOnce := U.ptOnce.step hc.ptu

end shrink

end

end Fl4ProofsA64.P3
