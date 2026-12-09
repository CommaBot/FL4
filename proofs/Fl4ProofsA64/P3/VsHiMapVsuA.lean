/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, G): **`VsUniqA` after a Stage-1 table link at any slot of the tracked
tables or of a window** (`linkVsuA`, the generalisation of `ptMap_vsuA`: the written table `p` is an `S1TabA` table and
the walk of the cap's `(asid, va)` to the written slot is an input, either from a tag-0 root or from a tag-2 window),
and the ASID-level root of a high window found by `vspace_for_asid` (`activeHiAsidRootA`). No premise. New module.
-/
import Fl4ProofsA64.P3.VsPtMapVsuA
import Fl4ProofsA64.P3.ExtVsRelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A mapped high window found by `vspace_for_asid` is the tag-2 active root word of that ASID. -/
theorem activeHiAsidRootA {Pp Tb X Y : Set U64} {Lv : U64 → Nat} {mem : U64 → U64} {ksb : U64}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid1 y : U64} (hy : y ∈ Y)
    (hv : Fl4SpecA64.vspaceForAsid (asidOfA asid1) σ = some (specPtr y)) (h16 : asid1.val < 65536) :
    ∃ raw, ActiveAsidRootA mem ksb Pp asid1 raw ∧ tagA raw = 2 ∧ untagA raw = y := by
  obtain ⟨-, raw, hact, hun⟩ := activeAsidRootA_of_vspaceForAsid (mem := mem) (ksb := ksb) R hv
  have e : (⟨BitVec.ofNat 64 (asidOfA asid1).toNat⟩ : U64) = asid1 := by
    apply UScalar.eq_of_val_eq
    show (BitVec.ofNat 64 (BitVec.ofNat 16 asid1.val).toNat).toNat = asid1.val
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e] at hact
  obtain ⟨pool, hP, hactP, lo, hlo, hw, hrne⟩ := hact.activePool
  have hk := R.kind pool hP hactP lo hlo
  rw [hw] at hk
  rcases hk with rfl | ⟨-, htb, -⟩ | ⟨-, hx⟩ | ⟨htag2, -⟩
  · exact absurd rfl hrne
  · rw [hun] at htb
    obtain ⟨t, hpt, -⟩ := R.pt y htb
    obtain ⟨l1, hl1, -⟩ := R.high y hy
    rw [hl1] at hpt; cases hpt
  · rw [hun] at hx
    obtain ⟨es, hes⟩ := hX y hx
    obtain ⟨l1, hl1, -⟩ := R.high y hy
    rw [hl1] at hes; cases hes
  · exact ⟨raw, hact, htag2, hun⟩

/-- A Stage-2 / window-root footprint word is not a word of a Stage-1 table or window page. -/
theorem extFoot_ne_vsA {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit}
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) (hY : ∀ y ∈ Y, 8192 ∣ y.val) {P j b : U64}
    (hP : P ∈ VsPtA Pp Tb Y) (hPa : 4096 ∣ P.val) (hj : j.val < 512) (hb : ExtFootE X Y T2 b) :
    b ≠ peAF P j := by
  obtain ⟨q', j', hj', rfl, hq', hc⟩ := ExtFootE.pgE E hY hb
  refine pgNeE hq' hPa hj' hj fun e => ?_
  subst e
  rcases hc with h | h
  · exact (E.pgd _ h).1 hP
  · exact E.ypg _ h hP

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {s s2 s3 : S} {a : A}
  {σ σ2 σ3 : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

theorem linkVsuA {tcbs : Set U64}
    (R : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s) (L.ksb s) σ)
    (hap : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → ¬ InOS OS b ∧ ∀ t ∈ tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val)
    (hfr : ∀ b, Aligned b → ¬ InOS OS b → (∀ t ∈ tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val) → L.mem s2 b = L.mem s b)
    (J2 : JAtZAX (L := L) AR Z s2 a σ2 m) (hks2 : L.ksb s2 = L.ksb s)
    (hfa : ∀ w, FootA (L := L) Z s2 w → Aligned w)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {Ω T Sg : Set U64} (hO : OSOK T Ω Sg OS)
    {sl : U64} {ptr asid1 base : U64}
    (F2 : SlotFrA (L := L) OS sl (.PageTable ptr true asid1 base) s s2) (hsl : IsSlotA Z.th sl)
    (hPC : PtCapInA Z (L.mem s)) (hnt : ptr ∉ Z.S1) (hnt2 : ptr ∉ Z.T2) (hpal : ptr.val % 4096 = 0)
    (hpy : ∀ y ∈ Z.Y, wa y 4096#u64 ≠ ptr)
    (hinv : ∀ i : U64, i.val < 512 → dBitA (L.mem s (peAF ptr i)) 0 = false)
    (hzfr : ∀ i : U64, i.val < 512 → L.mem s2 (peAF ptr i) = L.mem s (peAF ptr i))
    {p i : U64} (hp : S1TabA Z.S1 Z.Y p) (hi : i.val < 512)
    (hbOS : ¬ InOS OS (peAF p i))
    (hwne : ∀ b, (ExtFootE Z.X Z.Y Z.T2 b ∨ AsidWordsA Z.Pp (L.ksb s) b) → b ≠ peAF p i)
    (hold : dBitA (L.mem s (peAF p i)) 0 = false)
    (hw0 : ∃ raw, ActiveAsidRootA (L.mem s) (L.ksb s) Z.Pp asid1 raw ∧
      ((tagA raw = 0 ∧ raw ∈ Z.S1 ∧ WalkSlotA (S1TabA Z.S1 Z.Y) (L.mem s) base raw 39 512 (peAF p i)) ∨
       (tagA raw = 2 ∧ untagA raw ∈ Z.Y ∧
         WalkSlotA (S1TabA Z.S1 Z.Y) (L.mem s) base (wa (untagA raw) 4096#u64) 30 512 (peAF p i))))
    {v : U64} (hks3 : L.ksb s3 = L.ksb s2)
    (hm3 : ∀ w, Aligned w → w ≠ peAF p i → L.mem s3 w = L.mem s2 w)
    (hv : L.mem s3 (peAF p i) = v) (hdv : dTabA v = ptr)
    (hP : PoolKeepA Z.Pp σ2 σ3) :
    VsUniqA Z.th Z.Pp (insert ptr Z.S1) Z.X Z.Y Z.T2 Z.Sh2 (L.mem s3) (L.ksb s3) σ3 := by
  have hbal : Aligned (peAF p i) := peAF_alignedA (S1TabA.mod4k R hp) hi
  have hkeepE : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → L.mem s3 b = L.mem s2 b := fun b hb =>
    hm3 b (hfa b (.nslot b (.ext b hb))) (hwne b (Or.inl hb))
  have hkeepA : ∀ b, AsidWordsA Z.Pp (L.ksb s2) b → L.mem s3 b = L.mem s2 b := fun b hb => by
    have hb' : AsidWordsA Z.Pp (L.ksb s) b := by rw [← hks2]; exact hb
    exact hm3 b (hfa b (FootA.s1_monoA (AsidWordsA.foot (L := L) hb))) (hwne b (Or.inr hb'))
  have hmemT : ∀ t j : U64, S1TabA Z.S1 Z.Y t → j.val < 512 → L.mem s2 (peAF t j) = L.mem s (peAF t j) := by
    intro t j ht hj
    have hf : VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (peAF t j) := by
      rcases ht with h | ⟨y, hy, rfl⟩
      · exact .pt t j h hj
      · exact .high y j hy hj
    exact hfr _ (peAF_alignedA (S1TabA.mod4k R ht) hj) (hap _ hf).1 (hap _ hf).2
  have hasid : ∀ b, AsidWordsA Z.Pp (L.ksb s) b → L.mem s2 b = L.mem s b := by
    intro b hb
    have hf : VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b := by
      rcases hb with ⟨hi', hh, rfl⟩ | ⟨q, lo, hq, hl, rfl⟩
      · exact .asid hi' hh
      · exact .pool q lo hq hl
    have hb' : AsidWordsA Z.Pp (L.ksb s2) b := by rw [hks2]; exact hb
    exact hfr b (hfa b (FootA.s1_monoA (AsidWordsA.foot (L := L) hb'))) (hap _ hf).1 (hap _ hf).2
  have hold2 : (L.mem s2 (peAF p i) &&& 3#u64) ≠ 3#u64 := by
    rw [hmemT p i hp hi]
    intro h
    have := ((and3_bits_sh _).1 h).1
    rw [hold] at this; cases this
  have hw2 : ∃ raw, ActiveAsidRootA (L.mem s2) (L.ksb s2) Z.Pp asid1 raw ∧
      ((tagA raw = 0 ∧ raw ∈ Z.S1 ∧ WalkSlotA (S1TabA Z.S1 Z.Y) (L.mem s2) base raw 39 512 (peAF p i)) ∨
       (tagA raw = 2 ∧ untagA raw ∈ Z.Y ∧
         WalkSlotA (S1TabA Z.S1 Z.Y) (L.mem s2) base (wa (untagA raw) 4096#u64) 30 512 (peAF p i))) := by
    obtain ⟨raw, hact, hw⟩ := hw0
    refine ⟨raw, ?_, ?_⟩
    · rw [hks2]
      exact ActiveAsidRootA.shrink (mem := L.mem s2) (mem' := L.mem s) (fun b hb => (hasid b hb).symm) hact
    · rcases hw with ⟨h0, hr, hwk⟩ | ⟨h2, hy2, hwk⟩
      · refine Or.inl ⟨h0, hr, hwk.of_mem' ?_⟩
        rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨ht', rfl⟩)
        · exact hmemT _ _ (Or.inl hr) (walkIdx_lt _ _ 512 (by norm_num) (by norm_num))
        · exact hmemT _ _ ht' (walkIdx_lt _ _ 512 (by norm_num) (by norm_num))
      · refine Or.inr ⟨h2, hy2, hwk.of_mem' ?_⟩
        rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨ht', rfl⟩)
        · exact hmemT _ _ (Or.inr ⟨_, hy2, rfl⟩) (walkIdx_lt _ _ 512 (by norm_num) (by norm_num))
        · exact hmemT _ _ ht' (walkIdx_lt _ _ 512 (by norm_num) (by norm_num))
  have hOSK : OSKeep st OS s2 s3 := osKeep_tabWriteA hO hbOS hm3
  rw [hks3]
  refine J2.1.vsu.of_link J2.1.vs J2.1.ext.xal hp hi hnt hpal hpy hm3 hold2 (by rw [hv]; exact hdv) ?_
    hkeepE hkeepA hP ?_ ?_ hw2 (hpm := ⟨sl, hsl, by rw [capAtA_eq]; exact F2.1⟩)
  · intro j hj h
    have hne : peAF ptr j ≠ peAF p i := fun e => by
      rcases hp with hp | ⟨y, hy, rfl⟩
      · exact hnt ((peAF_injA_s hpal (R.al_mod hp) hj hi e).1 ▸ hp)
      · have h1 := (peAF_injA_s hpal (waWin_modA (R.yal y hy)) hj hi e).1
        subst h1
        exact hpy y hy rfl
    rw [hm3 _ (peAF_alignedA hpal hj) hne, hzfr j hj] at h
    have := ((and3_bits_sh _).1 h).1
    rw [hinv j hj] at this; cases this
  · intro y hy
    rw [capAtA_eq, capAtA_eq]
    exact hOSK.capA (hsub y hy)
  · intro y hy a' v' hc
    by_cases e : y = sl
    · subst e
      rw [F2.1] at hc
      cases hc; exact ⟨rfl, rfl⟩
    · rw [(F2.2 y (hsub y hy)).1 e] at hc
      rcases hPC y hy ptr a' v' hc with h | h
      · exact absurd h.1 hnt
      · exact absurd h hnt2

end

end Fl4ProofsA64.P3
