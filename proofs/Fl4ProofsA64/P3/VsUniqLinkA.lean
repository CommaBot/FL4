/-
P3 (aarch64, Stage 5 vsinv): **`VsUniqA` across linking a fresh Stage-1 table** (`VsUniqA.of_link`): one invalid
descriptor of a related table `p` is replaced by a table descriptor naming a zero table `ptr ∉ S1`, and `ptr` joins
`S1`. No page-table cap other than ones mapped at `(asid, va)` names `ptr`, and the written slot is on the walk of
`(asid, va)`. No premise. New module.
-/
import Fl4ProofsA64.P3.VsUniqShrinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {th : TypedHeapA} {Pp S1 X Y T2 : Set U64} {Sh2 Lv : U64 → Nat} {mem mem' : U64 → U64} {ksb : U64}
  {σ σ' : Fl4SpecA64.State Unit}

/-- A walk of the old tables survives writing an invalid slot (and growing the tracked set). -/
theorem WalkSlotA.of_linkA {ptr b va w : U64} {sh n : Nat} {t : U64}
    (hword : ∀ t i : U64, S1TabA S1 Y t → i.val < 512 → peAF t i ≠ b → mem' (peAF t i) = mem (peAF t i))
    (hold : (mem b &&& 3#u64) ≠ 3#u64) (hn : n = 512) (ht : S1TabA S1 Y t)
    (h : WalkSlotA (S1TabA S1 Y) mem va t sh n w) :
    WalkSlotA (S1TabA (insert ptr S1) Y) mem' va t sh n w := by
  induction h with
  | here t sh n => exact .here t sh n
  | @down t sh n w h3 h12 hP hw ih =>
    subst hn
    have hi := walkIdx_lt va sh 512 (by norm_num) (by norm_num)
    have e : mem' (peAF t (walkIdx va sh 512)) = mem (peAF t (walkIdx va sh 512)) :=
      hword _ _ ht hi (fun c => hold (c ▸ h3))
    refine .down t sh 512 w ?_ h12 ?_ ?_
    · rw [e]; exact h3
    · rw [e]; exact hP.imp (Set.mem_insert_of_mem _) id
    · rw [e]; exact ih rfl hP

theorem VsUniqA.of_link (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) (R : VsRelA Pp S1 Lv X Y mem ksb σ)
    (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    {p i0 ptr asid va : U64} (hp : S1TabA S1 Y p) (hi0 : i0.val < 512)
    (hptr : ptr ∉ S1) (hpal : ptr.val % 4096 = 0) (hpy : ∀ y ∈ Y, wa y 4096#u64 ≠ ptr)
    (hm : ∀ w, Aligned w → w ≠ peAF p i0 → mem' w = mem w)
    (hold : (mem (peAF p i0) &&& 3#u64) ≠ 3#u64)
    (hdn : dTabA (mem' (peAF p i0)) = ptr)
    (hz : ∀ j : U64, j.val < 512 → (mem' (peAF ptr j) &&& 3#u64) ≠ 3#u64)
    (hE : ∀ b, ExtFootE X Y T2 b → mem' b = mem b)
    (hA : ∀ b, AsidWordsA Pp ksb b → mem' b = mem b)
    (hP : PoolKeepA Pp σ σ')
    (hcap : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y)
    (hnm : ∀ y, IsSlotA th y → ∀ a v : U64, capAtA mem y = .PageTable ptr true a v → a = asid ∧ v = va)
    (hw : ∃ raw, ActiveAsidRootA mem ksb Pp asid raw ∧
      ((tagA raw = 0 ∧ raw ∈ S1 ∧ WalkSlotA (S1TabA S1 Y) mem va raw 39 512 (peAF p i0)) ∨
       (tagA raw = 2 ∧ untagA raw ∈ Y ∧
         WalkSlotA (S1TabA S1 Y) mem va (wa (untagA raw) 4096#u64) 30 512 (peAF p i0))))
    (hpm : ∃ y0, IsSlotA th y0 ∧ capAtA mem y0 = .PageTable ptr true asid va) :
    VsUniqA th Pp (insert ptr S1) X Y T2 Sh2 mem' ksb σ' := by
  have hmod : ∀ t, S1TabA S1 Y t → t.val % 4096 = 0 := fun t h => S1TabA.mod4k R h
  have hword : ∀ t i : U64, S1TabA S1 Y t → i.val < 512 → peAF t i ≠ peAF p i0 → mem' (peAF t i) = mem (peAF t i) :=
    fun t i ht hi hne => hm _ (peAF_alignedA (hmod t ht) hi) hne
  have htabO : ∀ t, S1TabA (insert ptr S1) Y t → t ≠ ptr → S1TabA S1 Y t := fun t h hne =>
    h.imp (fun h' => (Set.mem_insert_iff.1 h').resolve_left hne) id
  have hA' : ∀ b, AsidWordsA Pp ksb b → mem b = mem' b := fun b hb => (hA b hb).symm
  have hact0 : ∀ a raw, ActiveAsidRootA mem' ksb Pp a raw → ActiveAsidRootA mem ksb Pp a raw :=
    fun a raw h => h.shrink hA
  have hact1 : ∀ a raw, ActiveAsidRootA mem ksb Pp a raw → ActiveAsidRootA mem' ksb Pp a raw :=
    fun a raw h => ActiveAsidRootA.shrink (mem := mem') (mem' := mem) hA' h
  have path : ∀ {tag : U64} {sh : Nat} {t : U64}, VsPathA Pp (insert ptr S1) Y mem' ksb tag sh t →
      t = ptr ∨ VsPathA Pp S1 Y mem ksb tag sh t := by
    intro tag sh t h
    induction h with
    | @native a raw hact htag htb =>
      have h0 := hact0 _ _ hact
      obtain ⟨pool, hpool, hactP, lo, hlo, hwd, hrne⟩ := h0.activePool
      have hk := R.kind pool hpool hactP lo hlo
      rw [hwd] at hk
      rcases hk with rfl | ⟨-, hu, -⟩ | ⟨h1, -⟩ | ⟨h2, -⟩
      · exact absurd rfl hrne
      · have hr : untagA raw = raw := by
          apply UScalar.eq_of_val_eq
          have h4 : raw.val % 4 = 0 := htag
          unfold untagA
          rw [UScalar.val_and]
          have e : (18446744073709551612#u64 : U64).val = (2 ^ 62 - 1) * 2 ^ 2 := by rfl
          rw [e]
          have hlt : raw.val < 2 ^ 64 := raw.bv.isLt
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
          by_cases h2 : 2 ≤ i
          · by_cases h64 : i < 64
            · simp [h2, show i - 2 < 62 by omega]
            · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))]
              simp
          · have : raw.val.testBit i = false := by
              have hm : raw.val = 4 * (raw.val / 4) := by omega
              rw [hm, show (4 : Nat) = 2 ^ 2 by rfl, Nat.testBit_two_pow_mul]
              simp [h2]
            simp [this]
        rw [hr] at hu
        exact Or.inr (.native h0 htag hu)
      · omega
      · omega
    | @high a raw hact htag hy => exact Or.inr (.high (hact0 _ _ hact) htag hy)
    | @child tag t i sh hpar htY h12 hi h3 ih =>
      have htne : t ≠ ptr := fun e => hz i hi (e ▸ h3)
      have hpar0 := ih.resolve_left htne
      have htb := htabO t htY htne
      by_cases hb : peAF t i = peAF p i0
      · rw [hb, hdn]; exact Or.inl rfl
      · rw [hword t i htb hi hb] at h3 ⊢
        exact Or.inr (.child hpar0 htb h12 hi h3)
  have hwalk : ∀ (t va : U64) (sh : Nat) (w : U64), S1TabA S1 Y t → WalkSlotA (S1TabA S1 Y) mem va t sh 512 w →
      WalkSlotA (S1TabA (insert ptr S1) Y) mem' va t sh 512 w := fun t va sh w ht h =>
    h.of_linkA hword hold rfl ht
  have hraw : ∀ (a v w : U64), (∃ raw, ActiveAsidRootA mem ksb Pp a raw ∧
        ((tagA raw = 0 ∧ raw ∈ S1 ∧ WalkSlotA (S1TabA S1 Y) mem v raw 39 512 w) ∨
         (tagA raw = 2 ∧ untagA raw ∈ Y ∧ WalkSlotA (S1TabA S1 Y) mem v (wa (untagA raw) 4096#u64) 30 512 w))) →
      ∃ raw, ActiveAsidRootA mem' ksb Pp a raw ∧
        ((tagA raw = 0 ∧ raw ∈ insert ptr S1 ∧ WalkSlotA (S1TabA (insert ptr S1) Y) mem' v raw 39 512 w) ∨
         (tagA raw = 2 ∧ untagA raw ∈ Y ∧
           WalkSlotA (S1TabA (insert ptr S1) Y) mem' v (wa (untagA raw) 4096#u64) 30 512 w)) := by
    rintro a v w ⟨raw, hact, h⟩
    refine ⟨raw, hact1 _ _ hact, ?_⟩
    rcases h with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
    · exact Or.inl ⟨h0, Set.mem_insert_of_mem _ hr, hwalk _ _ _ _ (Or.inl hr) hws⟩
    · exact Or.inr ⟨h2, hy2, hwalk _ _ _ _ (Or.inr ⟨_, hy2, rfl⟩) hws⟩
  have s2f : ∀ w, S2EntryA Pp X T2 Sh2 mem' σ' w → S2EntryA Pp X T2 Sh2 mem σ w ∧ mem' w = mem w := by
    intro w h
    have h' := S2EntryA.of_frame hxal hE hP.1 hP.2 h
    exact ⟨h', hE w (h'.foot hxal)⟩
  constructor
  · intro y hy ptr' a v hc hT w hw' h3 hd
    rw [hcap y hy] at hc
    obtain ⟨hw0, hf⟩ := s2f w hw'
    rw [hf] at h3 hd
    obtain ⟨r, hr, hws⟩ := U.t2 y hy ptr' a v hc hT w hw0 h3 hd
    refine ⟨r, hr.of_spec hP.1 hP.2, hws.of_mem' ?_⟩
    intro t' sh' n' hh
    apply hE
    rcases hh with ⟨rfl, rfl⟩ | ⟨ht', rfl⟩
    · exact rootFootE hr.1 (hxal _ hr.1)
        (Nat.lt_of_lt_of_le (walkIdx_lt v sh' _ (Nat.succ_pos _) (Nat.le_trans s2Top1k (by norm_num))) s2Top1k)
    · exact .s2pt t' _ ht' (walkIdx_lt v sh' 512 (by norm_num) (by norm_num))
  · intro y hy ptr' a v hc _ tag sh t i hpath htab h12 hi h3 hd
    rw [hcap y hy] at hc
    have htne : t ≠ ptr := fun e => hz i hi (e ▸ h3)
    have path0 := (path hpath).resolve_left htne
    have htab0 := htabO t htab htne
    by_cases hb : peAF t i = peAF p i0
    · rw [hb, hdn] at hd
      subst hd
      obtain ⟨rfl, rfl⟩ := hnm y hy a v hc
      rw [hb]; exact hraw _ _ _ hw
    · rw [hword t i htab0 hi hb] at h3 hd
      have hS : ptr' ∈ S1 := hd ▸ R.child_tb path0 htab0 h12 hi h3
      exact hraw _ _ _ (U.s1 y hy ptr' a v hc hS tag sh t i path0 htab0 h12 hi h3 hd)
  · intro y hy ptr' a v hc
    rw [hcap y hy] at hc
    have ho := U.out y hy ptr' a v hc
    refine ⟨fun h => ?_, ho.2⟩
    rcases Set.mem_insert_iff.1 h with e | e
    · subst e
      obtain ⟨y0, hy0, h0⟩ := hpm
      have := U.ptOnce y hy ptr' ⟨a, v, hc⟩ y0 hy0 ⟨true, asid, va, h0⟩
      subst this
      rw [h0] at hc; cases hc
    · exact ho.1 e
  · intro w1 w2 h1 h2 v1 v2 hd hT
    obtain ⟨h1', f1⟩ := s2f w1 h1
    obtain ⟨h2', f2⟩ := s2f w2 h2
    rw [f1] at v1 hd hT
    rw [f2] at v2 hd
    exact U.inj2 w1 w2 h1' h2' v1 v2 hd hT
  · intro a1 a2 r h1 h2
    exact U.rootInj2 a1 a2 r (S2RootOfAsidA.of_spec hP.1.symm (fun p hp => (hP.2 p hp).symm) h1)
      (S2RootOfAsidA.of_spec hP.1.symm (fun p hp => (hP.2 p hp).symm) h2)
  · intro tag tag' sh sh' t t' i i' p1 tb1 h12 hi v1 p2 tb2 h12' hi' v2 hd _
    have hne1 : t ≠ ptr := fun e => hz i hi (e ▸ v1)
    have hne2 : t' ≠ ptr := fun e => hz i' hi' (e ▸ v2)
    have q1 := (path p1).resolve_left hne1
    have q2 := (path p2).resolve_left hne2
    have b1 := htabO t tb1 hne1
    have b2 := htabO t' tb2 hne2
    by_cases c1 : peAF t i = peAF p i0
    · by_cases c2 : peAF t' i' = peAF p i0
      · rw [c1, c2]
      · rw [c1, hdn, hword t' i' b2 hi' c2] at hd
        rw [hword t' i' b2 hi' c2] at v2
        exact absurd (hd ▸ R.child_tb q2 b2 h12' hi' v2) hptr
    · rw [hword t i b1 hi c1] at v1 hd
      by_cases c2 : peAF t' i' = peAF p i0
      · rw [c2, hdn] at hd
        exact absurd (hd ▸ R.child_tb q1 b1 h12 hi v1) hptr
      · rw [hword t' i' b2 hi' c2] at v2 hd
        exact U.inj1 tag tag' sh sh' t t' i i' q1 b1 h12 hi v1 q2 b2 h12' hi' v2 hd (R.child_tb q1 b1 h12 hi v1)
  · intro a1 a2 raw h1 h2
    exact U.rootInj1 a1 a2 raw (hact0 _ _ h1) (hact0 _ _ h2)
  · intro y hy r h
    rw [hcap y hy] at h
    obtain ⟨hn, hu⟩ := U.rootOnce y hy r h
    refine ⟨fun hi => hn (hi.imp (fun ⟨a, raw, h, e⟩ => ⟨a, raw, hact0 _ _ h, e⟩)
      (fun ⟨a, h⟩ => ⟨a, S2RootOfAsidA.of_spec hP.1.symm (fun p hp => (hP.2 p hp).symm) h⟩)), fun z hz hk => ?_⟩
    rw [hcap z hz] at hk
    exact hu z hz hk
  · intro y hy r h z hz hk
    rw [hcap y hy] at h
    rw [hcap z hz] at hk
    exact U.ptOnce y hy r h z hz hk

end

end Fl4ProofsA64.P3
