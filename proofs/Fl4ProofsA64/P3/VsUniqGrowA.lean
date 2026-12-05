/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, G): **`VsUniqA` across growing the pool set** (`VsUniqA.of_poolGrow`): the
pool set changes from `Pp` to `Pp'` (a new, empty pool is installed in `armAsidTable`) while the Stage-1/Stage-2
tables keep their words. The transfer is phrased by the ASID-root activity of both states (`hA1`/`hA2` for Stage-1
roots, `hR1`..`hR3` for Stage-2 roots), so no pool-specific fact is needed here. No premise. New module.
-/
import Fl4ProofsA64.P3.VsUniqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section grow
variable {th : TypedHeapA} {Pp Pp' S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem mem' : U64 → U64} {ksb : U64}
  {σ σ' : Fl4SpecA64.State Unit}

theorem S2ReachA.of_grow (hxal : ∀ r ∈ X, 8192 ∣ r.val) (hmE : ∀ b, ExtFootE X Y T2 b → mem' b = mem b)
    (hR1 : ∀ r, ActiveS2RootA Pp' X σ' r → ActiveS2RootA Pp X σ r) {q : U64}
    (h : S2ReachA Pp' X T2 Sh2 mem' σ' q) : S2ReachA Pp X T2 Sh2 mem σ q := by
  induction h with
  | root ha => exact .root (hR1 _ ha)
  | @stepRoot r i ha hi h3 hT =>
    have e : mem' (peAF r i) = mem (peAF r i) :=
      hmE _ (rootFootE ha.1 (hxal r ha.1) (Nat.lt_of_lt_of_le hi s2Top1k))
    rw [e] at h3 hT ⊢
    exact .stepRoot (hR1 _ ha) hi h3 hT
  | @stepPt t i hr ht h12 hi h3 hT ih =>
    have e : mem' (peAF t i) = mem (peAF t i) := hmE _ (.s2pt t i ht hi)
    rw [e] at h3 hT ⊢
    exact .stepPt ih ht h12 hi h3 hT

theorem S2EntryA.of_grow (hxal : ∀ r ∈ X, 8192 ∣ r.val) (hmE : ∀ b, ExtFootE X Y T2 b → mem' b = mem b)
    (hR1 : ∀ r, ActiveS2RootA Pp' X σ' r → ActiveS2RootA Pp X σ r) {w : U64}
    (h : S2EntryA Pp' X T2 Sh2 mem' σ' w) : S2EntryA Pp X T2 Sh2 mem σ w := by
  rcases h with ⟨r, i, hr, hi, e⟩ | ⟨t, i, hr, ht2, h12, hi, e⟩
  · exact Or.inl ⟨r, i, hR1 _ hr, hi, e⟩
  · exact Or.inr ⟨t, i, S2ReachA.of_grow hxal hmE hR1 hr, ht2, h12, hi, e⟩

theorem VsPathA.of_grow (hmT : ∀ t i : U64, S1TabA S1 Y t → i.val < 512 → mem' (peAF t i) = mem (peAF t i))
    (hA1 : ∀ a raw, ActiveAsidRootA mem' ksb Pp' a raw → ActiveAsidRootA mem ksb Pp a raw)
    {tag : U64} {sh : Nat} {p : U64} (h : VsPathA Pp' S1 Y mem' ksb tag sh p) :
    VsPathA Pp S1 Y mem ksb tag sh p := by
  induction h with
  | native hact htag htb => exact .native (hA1 _ _ hact) htag htb
  | high hact htag hy => exact .high (hA1 _ _ hact) htag hy
  | @child tag t i sh _ htY h12 hi h3 ih =>
    have hpe : mem' (peAF t i) = mem (peAF t i) := hmT t i htY hi
    rw [hpe] at h3 ⊢
    exact .child ih htY h12 hi h3

theorem VsUniqA.of_poolGrow (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    (hmE : ∀ b, ExtFootE X Y T2 b → mem' b = mem b)
    (hmT : ∀ t i : U64, S1TabA S1 Y t → i.val < 512 → mem' (peAF t i) = mem (peAF t i))
    (hA1 : ∀ a raw, ActiveAsidRootA mem' ksb Pp' a raw → ActiveAsidRootA mem ksb Pp a raw)
    (hA2 : ∀ a raw, ActiveAsidRootA mem ksb Pp a raw → ActiveAsidRootA mem' ksb Pp' a raw)
    (hR1 : ∀ r, ActiveS2RootA Pp' X σ' r → ActiveS2RootA Pp X σ r)
    (hR2 : ∀ a r, S2RootOfAsidA Pp' X σ' a r → S2RootOfAsidA Pp X σ a r)
    (hR3 : ∀ a r, S2RootOfAsidA Pp X σ a r → S2RootOfAsidA Pp' X σ' a r)
    (hc : PtClosedA th S1 T2 mem mem') :
    VsUniqA th Pp' S1 X Y T2 Sh2 mem' ksb σ' where
  t2 y hy ptr asid va hcap hT w hw' h3 hd := by
    obtain ⟨yc, hyc, hcap0⟩ := (hc.pt y hy ptr asid va true hcap).resolve_right
      (fun h => h.elim (fun h => h.2 hT) (fun h => h.2 hT))
    have hw0 := S2EntryA.of_grow hxal hmE hR1 hw'
    have hf : mem' w = mem w := hmE w (hw0.foot hxal)
    rw [hf] at h3 hd
    obtain ⟨r, hr, hws⟩ := U.t2 yc hyc ptr asid va hcap0 hT w hw0 h3 hd
    refine ⟨r, hR3 _ _ hr, hws.of_mem' ?_⟩
    intro t' sh' n' hh
    apply hmE
    rcases hh with ⟨rfl, rfl⟩ | ⟨ht', rfl⟩
    · exact rootFootE hr.1 (hxal _ hr.1)
        (Nat.lt_of_lt_of_le (walkIdx_lt va sh' _ (Nat.succ_pos _) (Nat.le_trans s2Top1k (by norm_num))) s2Top1k)
    · exact .s2pt t' _ ht' (walkIdx_lt va sh' 512 (by norm_num) (by norm_num))
  s1 y hy ptr asid va hcap hS tag sh t i hpath htab h12 hi h3 hd := by
    obtain ⟨yc, hyc, hcap0⟩ := (hc.pt y hy ptr asid va true hcap).resolve_right
      (fun h => h.elim (fun h => h.1 hS) (fun h => by cases h.1))
    have path0 := VsPathA.of_grow hmT hA1 hpath
    have hf : mem' (peAF t i) = mem (peAF t i) := hmT t i htab hi
    rw [hf] at h3 hd
    obtain ⟨raw, hact, hw⟩ := U.s1 yc hyc ptr asid va hcap0 hS tag sh t i path0 htab h12 hi h3 hd
    have hS1f : ∀ t' sh', S1TabA S1 Y t' →
        mem' (peAF t' (walkIdx va sh' 512)) = mem (peAF t' (walkIdx va sh' 512)) := fun t' sh' h =>
      hmT t' _ h (walkIdx_lt va sh' 512 (by norm_num) (by norm_num))
    refine ⟨raw, hA2 _ _ hact, ?_⟩
    rcases hw with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
    · refine Or.inl ⟨h0, hr, hws.of_mem' ?_⟩
      rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact hS1f _ _ (Or.inl hr)
      · exact hS1f _ _ h
    · refine Or.inr ⟨h2, hy2, hws.of_mem' ?_⟩
      rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact hS1f _ _ (Or.inr ⟨untagA raw, hy2, rfl⟩)
      · exact hS1f _ _ h
  out y hy ptr asid va hcap := by
    rcases hc.pt y hy ptr asid va false hcap with ⟨yc, hyc, hcap0⟩ | hu
    · exact U.out yc hyc ptr asid va hcap0
    · exact hu.elim (fun h => h.2) (fun h => h.2)
  inj2 w1 w2 h1 h2 v1 v2 hd hT := by
    have h1' := S2EntryA.of_grow hxal hmE hR1 h1
    have h2' := S2EntryA.of_grow hxal hmE hR1 h2
    have f1 : mem' w1 = mem w1 := hmE w1 (h1'.foot hxal)
    have f2 : mem' w2 = mem w2 := hmE w2 (h2'.foot hxal)
    rw [f1] at v1 hd hT
    rw [f2] at v2 hd
    exact U.inj2 w1 w2 h1' h2' v1 v2 hd hT
  rootInj2 a1 a2 r h1 h2 := U.rootInj2 a1 a2 r (hR2 _ _ h1) (hR2 _ _ h2)
  inj1 tag tag' sh sh' t t' i i' p1 tb1 h12 hi v1 p2 tb2 h12' hi' v2 hd hS := by
    rw [hmT t i tb1 hi] at v1 hd hS
    rw [hmT t' i' tb2 hi'] at v2 hd
    exact U.inj1 tag tag' sh sh' t t' i i' (VsPathA.of_grow hmT hA1 p1) tb1 h12 hi v1
      (VsPathA.of_grow hmT hA1 p2) tb2 h12' hi' v2 hd hS
  rootInj1 a1 a2 raw h1 h2 := U.rootInj1 a1 a2 raw (hA1 _ _ h1) (hA1 _ _ h2)
  rootOnce := U.rootOnce.step hc.root (fun r hI => by
    rcases hI with ⟨a, raw, h1, e⟩ | ⟨a, h1⟩
    · exact Or.inl ⟨a, raw, hA1 _ _ h1, e⟩
    · exact Or.inr ⟨a, hR2 _ _ h1⟩)
  ptOnce := U.ptOnce.step hc.ptu

end grow

end

end Fl4ProofsA64.P3
