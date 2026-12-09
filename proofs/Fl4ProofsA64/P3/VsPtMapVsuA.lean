/-
P3 (aarch64, Stage 5 vsinv): **`VsUniqA` after a Stage-1 `ARMPageTableMap`** (`ptMap_vsuA`): `VsUniqA.of_link` at the
descriptor write after the cap write, with the arm's facts (`lookup_walkA`, `PtCapInA` at the entry: no mapped
page-table cap names the unlinked table). No new premise. New module.
-/
import Fl4ProofsA64.P3.VsUniqLinkA
import Fl4ProofsA64.P3.VsWalkSlotA
import Fl4ProofsA64.P3.VsTabJA
import Fl4ProofsA64.P3.FinKeepA
import Fl4ProofsA64.P3.VsFindA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- Aligning an address down below a shift keeps the walk's indices from that shift up. -/
theorem walkIdx_baseA (a : U64) (sh k : Nat) (hsk : sh ≤ k) :
    walkIdx (a &&& ~~~(⟨BitVec.ofNat 64 (2 ^ sh - 1)⟩ : U64)) k 512 = walkIdx a k 512 := by
  have h : (a &&& ~~~(⟨BitVec.ofNat 64 (2 ^ sh - 1)⟩ : U64)).val / 2 ^ k = a.val / 2 ^ k := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
    show (a.bv &&& ~~~(BitVec.ofNat 64 (2 ^ sh - 1))).toNat >>> k = a.bv.toNat >>> k
    rw [← BitVec.toNat_ushiftRight, ← BitVec.toNat_ushiftRight]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one]
    by_cases h64 : k + i < 64
    · simp [h64, show ¬ k + i < sh by omega]
    · rw [BitVec.getLsbD_of_ge a.bv (k + i) (by show 64 ≤ k + i; omega)]
      simp
  unfold walkIdx
  rw [h]

/-- A mapped VSpace root found by `vspace_for_asid` is the active Stage-1 root word of that ASID. -/
theorem activeS1RootA {Pp Tb X Y : Set U64} {Lv : U64 → Nat} {mem : U64 → U64} {ksb : U64}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid1 r0 : U64} (h16 : asid1.val < 65536) (hr : r0 ∈ Tb)
    (hv : Fl4SpecA64.vspaceForAsid (asidOfA asid1) σ = some (specPtr r0)) :
    tagA r0 = 0 ∧ ActiveAsidRootA mem ksb Pp asid1 r0 := by
  obtain ⟨-, raw, hact, hun⟩ := activeAsidRootA_of_vspaceForAsid (mem := mem) (ksb := ksb) R hv
  have e : (⟨BitVec.ofNat 64 (asidOfA asid1).toNat⟩ : U64) = asid1 := by
    apply UScalar.eq_of_val_eq
    show (BitVec.ofNat 64 (BitVec.ofNat 16 asid1.val).toNat).toNat = asid1.val
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e] at hact
  obtain ⟨pool, hP, hactP, lo, hlo, hw, hrne⟩ := hact.activePool
  have hk := R.kind pool hP hactP lo hlo
  rw [hw] at hk
  rcases hk with rfl | ⟨htag0, -, -⟩ | ⟨-, hx⟩ | ⟨-, hy⟩
  · exact absurd rfl hrne
  · have hraw : raw = r0 := by rw [← hun, untagA_of htag0]
    subst hraw
    exact ⟨htag0, hact⟩
  · rw [hun] at hx
    obtain ⟨es, hes⟩ := hX r0 hx
    obtain ⟨t, hpt, -⟩ := R.pt r0 hr
    rw [hes] at hpt; cases hpt
  · rw [hun] at hy
    obtain ⟨l1, hl1, -⟩ := R.high r0 hy
    obtain ⟨t, hpt, -⟩ := R.pt r0 hr
    rw [hl1] at hpt; cases hpt

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {s s2 s3 : S} {a : A}
  {σ σ2 σ3 : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

theorem ptMap_vsuA {tcbs : Set U64}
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
    {p i : U64} (hp : p ∈ Z.S1) (hi : i.val < 512) (T0 : TabOffA (L := L) Z m s2 p)
    (hold : dBitA (L.mem s (peAF p i)) 0 = false)
    {r0 : U64} (hr0 : r0 ∈ Z.S1) (htag : tagA r0 = 0)
    (hact : ActiveAsidRootA (L.mem s) (L.ksb s) Z.Pp asid1 r0)
    (hwalk : WalkSlotA (S1TabA Z.S1 Z.Y) (L.mem s) base r0 39 512 (peAF p i))
    {v : U64} (hks3 : L.ksb s3 = L.ksb s2)
    (hm3 : ∀ w, Aligned w → w ≠ peAF p i → L.mem s3 w = L.mem s2 w)
    (hv : L.mem s3 (peAF p i) = v) (hdv : dTabA v = ptr)
    (hP : PoolKeepA Z.Pp σ2 σ3) :
    VsUniqA Z.th Z.Pp (insert ptr Z.S1) Z.X Z.Y Z.T2 Z.Sh2 (L.mem s3) (L.ksb s3) σ3 := by
  have hbnot : ∀ w, FootA (L := L) { Z with S1 := ∅ } s2 w → w ≠ peAF p i := fun w hw e => T0.mem i hi (e ▸ hw)
  have hkeep : ∀ w, FootA (L := L) { Z with S1 := ∅ } s2 w → L.mem s3 w = L.mem s2 w := fun w hw =>
    hm3 w (hfa w (FootA.s1_monoA hw)) (hbnot w hw)
  have hbOS : ¬ InOS OS (peAF p i) := (hap _ (.pt p i hp hi)).1
  have hOSK : OSKeep st OS s2 s3 := osKeep_tabWriteA hO hbOS hm3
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
  have hbal : Aligned (peAF p i) := peAF_alignedA (R.al_mod hp) hi
  have hold2 : (L.mem s2 (peAF p i) &&& 3#u64) ≠ 3#u64 := by
    rw [hmemT p i (Or.inl hp) hi]
    intro h
    have := ((and3_bits_sh _).1 h).1
    rw [hold] at this; cases this
  have hact2 : ActiveAsidRootA (L.mem s2) (L.ksb s2) Z.Pp asid1 r0 := by
    rw [hks2]
    exact ActiveAsidRootA.shrink (mem := L.mem s2) (mem' := L.mem s) (fun b hb => (hasid b hb).symm) hact
  have hwalk2 : WalkSlotA (S1TabA Z.S1 Z.Y) (L.mem s2) base r0 39 512 (peAF p i) := by
    refine hwalk.of_mem' ?_
    rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨ht', rfl⟩)
    · exact hmemT _ _ (Or.inl hr0) (walkIdx_lt _ _ 512 (by norm_num) (by norm_num))
    · exact hmemT _ _ ht' (walkIdx_lt _ _ 512 (by norm_num) (by norm_num))
  rw [hks3]
  refine J2.1.vsu.of_link J2.1.vs J2.1.ext.xal (Or.inl hp) hi hnt hpal hpy hm3 hold2 (by rw [hv]; exact hdv) ?_
    (fun b hb => hkeep b (.nslot b (.ext b hb))) (fun b hb => hkeep b (AsidWordsA.foot (L := L) hb)) hP ?_ ?_
    ⟨r0, hact2, Or.inl ⟨htag, hr0, hwalk2⟩⟩
    (hpm := ⟨sl, hsl, by rw [capAtA_eq]; exact F2.1⟩)
  · intro j hj h
    have hne : peAF ptr j ≠ peAF p i := fun e =>
      hnt ((peAF_injA_s hpal (R.al_mod hp) hj hi e).1 ▸ hp)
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
