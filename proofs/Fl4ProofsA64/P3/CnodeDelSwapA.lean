/-
P3 (AArch64, A64-P3 CNode wave 2): **the deletion's swap of a zombie into its first slot, the first slot possibly
empty** (x86 `P3/DelAbs.swap_null_full`, `DelOps.swap_home`).

`reduce_zombie slot false` swaps the zombie's first slot `p` with the slot holding the zombie; slot `p` need not hold
a cap (the spec's `cap_swap_for_delete` swaps an empty slot too). S3's `cap_swap_refinesA` asks both slots non-null,
so:

* **`cap_swap_null_refinesA`**: the refinement of `cap_swap` when the first slot is empty (links clear, `NullLk`):
  S3's proof of `cap_swap_refinesA` with P1's `cdt.swap.treeN` / `lrN` in place of the non-null tree.
* **`cap_swap_for_delete_hsA`**: `cdt::cap_swap_for_delete` of any `OS` slot (null or not) with a non-null slot keeps
  `DStateA` at the ghost renamed by the transposition; the non-null case is `cap_swap_for_delete_sA`.

No named premise.
-/
import Fl4ProofsA64.P3.CnodeDelStepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem encNull : CapRt.EncWf (capability.Cap.Null) := by simp [CapRt.EncWf]

set_option maxHeartbeats 2000000 in
/-- **`cdt::swap` of an empty slot with a linked slot refines `cap_swap nullCap sa a2 sb`** (module docstring). -/
theorem cap_swap_null_refinesA {T Ω Sg OS : Set U64} {th : TypedHeapA} {kb : U64} (s : S) (σ : State Unit)
    (G : MdbGhostA) (hR : StateRelA th (L.mem s) σ) (hC : CdtRelA st th s σ G) (hP : PlaceA th kb)
    (hO : OSOK T Ω Sg OS) (hT : TreeA st OS G.chains G.par s) (hN : NullLk st OS s)
    (hsub : ∀ y, IsSlotA th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA th y → capA st s y = .Null)
    {sa sb : CslotPtr} (hA1 : AbsSlotA th sa) (hA2 : AbsSlotA th sb) (hne : sa ≠ sb)
    (hn1 : capA st s (cslotAddrA sa) = .Null)
    (hn2 : capAtA (L.mem s) (cslotAddrA sb) ≠ .Null)
    (hs1 : obj.sext48 (cslotAddrA sa) = ok (cslotAddrA sa))
    (hs2 : obj.sext48 (cslotAddrA sb) = ok (cslotAddrA sb))
    {c2 : capability.Cap} {a2 : Cap} (hca2 : CapRelA c2 a2) (hw2 : CapRt.EncWf c2)
    (hc2 : capA st s (cslotAddrA sb) = c2) :
    cdt.swap st s .Null (cslotAddrA sa) c2 (cslotAddrA sb) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capSwap (Z := Unit) .nullCap sa a2 sb σ).1 ∧
        StateRelA th (L.mem s') σ' ∧
        CdtRelA st th s' σ' (swGA G (cslotAddrA sa) (cslotAddrA sb)) ∧
        TreeA st OS (swGA G (cslotAddrA sa) (cslotAddrA sb)).chains
          (swGA G (cslotAddrA sa) (cslotAddrA sb)).par s' ∧ SpecSlotA σ σ' ∧
        ∀ y, IsSlotA th y → capAtA (L.mem s') y = capAtA (L.mem s) y ∨ capAtA (L.mem s') y = .Null ∨
          capAtA (L.mem s') y = c2 ⦄ := by
  have hS1 := hA1.isSlot hP
  have hS2 := hA2.isSlot hP
  have hAne : cslotAddrA sa ≠ cslotAddrA sb := fun h => hne (cslotAddrA_inj hP hA1 hA2 h)
  have hx1 : cslotAddrA sa ∈ OS := hsub _ hS1
  have hG2 : cslotAddrA sb ∈ G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hS2, hn2⟩
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have N1 := hN _ hx1 hn1
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (cdt.swap.treeN hO hT hN hx1 hG2 hAne hs1 hs2 hn1 hc2)
    (cdt.swap.lrW hO (LR.self s) hx1 (inOS _ hG2) hAne hs1 hs2 encNull hw2
      (fun h => absurd N1.1 h) (fun h => absurd N1.2 h)
      (fun h => inOS _ (F.pvm _ hG2 h)) (fun h => inOS _ (F.nxm _ hG2 h))))
    (swap_bitA hO (LR.self s) hx1 (inOS _ hG2) hAne hs1 hs2 encNull hw2
      (fun h => absurd N1.1 h) (fun h => absurd N1.2 h)
      (fun h => inOS _ (F.pvm _ hG2 h)) (fun h => inOS _ (F.nxm _ hG2 h)))) ?_
  rintro s' ⟨⟨hT', -, e1, e2, ek⟩, hb, hb1, hb2⟩
  have hk' : ∀ y, IsSlotA th y → y ≠ cslotAddrA sa → y ≠ cslotAddrA sb →
      capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy f1 f2 => ek y (hsub y hy) f1 f2
  have hca1 : CapRelA (.Null : capability.Cap) .nullCap := ⟨trivial, rfl⟩
  obtain ⟨o1, h1, hR1, hQ1⟩ := StateRelA.setAbsA (mem' := mixA (L.mem s) (L.mem s') (cslotAddrA sb)) hR hP hA1
    (a := a2) (by
      rw [capAt_mixA_other _ _ (slot_ne8 hP hS2 hS1 hAne)]
      show CapRelA (capA st s' _) a2
      rw [e1]; exact hca2)
    (fun y hy hy1 => by
      by_cases e : y = cslotAddrA sb
      · rw [e]; exact capAt_mixA_self _ _ _
      · rw [capAt_mixA_other _ _ (slot_ne8 hP hS2 hy e)]; exact hk' y hy hy1 e)
  obtain ⟨o2, h2, hR2, hQ2⟩ := StateRelA.setAbsA (mem' := L.mem s') hR1 hP hA2 (a := .nullCap)
    (by show CapRelA (capA st s' _) .nullCap; rw [e2]; exact hca1)
    (fun y hy hy2 => (capAt_mixA_other _ _ (slot_ne8 hP hS2 hy hy2)).symm)
  refine ⟨_, capSwap_memA h1 h2, hR2.of_kheap rfl, CdtRelA.swapA hP hC hA1 hA2 ?_ (swap_cdt_eqA _ _ _ hne)
    (swap_io_eqA _ _ _ hne) ?_, hT',
    (hQ1.trans hQ2).trans (SpecSlotA.swFin _ _ _),
    fun y hy => ?_⟩
  · refine hT'.sub (fun y hy => hsub y hy) fun y hy hn' => ?_
    have f1 : y ≠ cslotAddrA sa := fun e => hn' (e ▸ hS1)
    have f2 : y ≠ cslotAddrA sb := fun e => hn' (e ▸ hS2)
    rw [ek y hy f1 f2]; exact hnul y hy hn'
  · intro sl hsl
    by_cases f1 : sl = sa
    · rw [f1, Equiv.swap_apply_left]; exact revA_of_bit hb1
    · by_cases f2 : sl = sb
      · rw [f2, Equiv.swap_apply_right]; exact revA_of_bit hb2
      · rw [Equiv.swap_apply_of_ne_of_ne f1 f2]
        exact revA_of_keep (hb _ (hsub _ (hsl.isSlot hP)) (fun h => f1 (cslotAddrA_inj hP hsl hA1 h))
          (fun h => f2 (cslotAddrA_inj hP hsl hA2 h)))
  · by_cases f1 : y = cslotAddrA sa
    · exact Or.inr (Or.inr (by rw [f1]; exact e1))
    · by_cases f2 : y = cslotAddrA sb
      · exact Or.inr (Or.inl (by rw [f2]; exact e2))
      · exact Or.inl (hk' y hy f1 f2)

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {T Ω Sg OS : Set U64} {th : TypedHeapA} {s : S} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA}

/-- **`cdt::cap_swap_for_delete` of any `OS` slot with a non-null one keeps the deletion's states** (module
docstring; for two non-null slots `cap_swap_for_delete_sA`). -/
theorem cap_swap_for_delete_hsA (hO : OSOK T Ω Sg OS) (D : DStateA st th OS s σ G)
    {sa sb : CslotPtr} (hA1 : AbsSlotA th sa) (hA2 : AbsSlotA th sb) (hne : sa ≠ sb)
    (hn2 : capA st s (cslotAddrA sb) ≠ .Null)
    (hs1 : obj.sext48 (cslotAddrA sa) = ok (cslotAddrA sa))
    (hs2 : obj.sext48 (cslotAddrA sb) = ok (cslotAddrA sb)) :
    cdt.cap_swap_for_delete st s (cslotAddrA sa) (cslotAddrA sb) ⦃ s' => SlotFrameA (st := st) T OS s s' ∧
      (∀ y ∈ OS, capA st s' y = capA st s (swp (cslotAddrA sa) (cslotAddrA sb) y)) ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capSwapForDelete (Z := Unit) sa sb σ).1 ∧ SpecSlotA σ σ' ∧
        DStateA st th OS s' σ' (swGA G (cslotAddrA sa) (cslotAddrA sb)) ∧
        SwapMdbA st G.chains (cslotAddrA sa) (cslotAddrA sb) s s' ⦄ := by
  by_cases hn1 : capA st s (cslotAddrA sa) = .Null
  swap
  · exact cap_swap_for_delete_sA hO D hA1 hA2 hne hn1 hn2 hs1 hs2
  have hP := D.place
  have hx1 : cslotAddrA sa ∈ OS := D.mem_slot hA1
  have hx2 : cslotAddrA sb ∈ OS := D.mem_slot hA2
  have hS1 : IsSlotA th (cslotAddrA sa) := AbsSlotA.isSlot hP hA1
  have hS2 : IsSlotA th (cslotAddrA sb) := AbsSlotA.isSlot hP hA2
  have hAne : cslotAddrA sa ≠ cslotAddrA sb := fun h => hne (cslotAddrA_inj hP hA1 hA2 h)
  have hG2 : cslotAddrA sb ∈ G.chains.flatten := (D.lk.members _).2 ⟨hx2, hn2⟩
  have Fl := D.lk.lkF hO.nz
  have inOS : ∀ y ∈ G.chains.flatten, y ∈ OS := fun y hy => ((D.lk.members y).1 hy).1
  have hmain : cdt.cap_swap_for_delete st s (cslotAddrA sa) (cslotAddrA sb) ⦃ s' =>
      (SlotFrameA (st := st) T OS s s' ∧
        ∀ y ∈ OS, capA st s' y = capA st s (swp (cslotAddrA sa) (cslotAddrA sb) y)) ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capSwapForDelete (Z := Unit) sa sb σ).1 ∧ SpecSlotA σ σ' ∧
        StateRelA th (L.mem s') σ' ∧ CdtRelA st th s' σ' (swGA G (cslotAddrA sa) (cslotAddrA sb)) ∧
        TreeA st OS (swGA G (cslotAddrA sa) (cslotAddrA sb)).chains
          (swGA G (cslotAddrA sa) (cslotAddrA sb)).par s' ⦄ := by
    unfold cdt.cap_swap_for_delete
    simp only [obj.Slot.Insts.CoreCmpPartialEqSlot.eq, bind_ok]
    split
    · rename_i heq
      exact absurd (by simpa using heq) hAne
    rw [capA_eq, bind_ok, capA_eq, bind_ok, hn1]
    obtain ⟨b1, hg1, hcb1⟩ := D.rel.getAbsA hA1
    obtain ⟨b2, hg2, hcb2⟩ := D.rel.getAbsA hA2
    have hw2 : CapRt.EncWf (capA st s (cslotAddrA sb)) := CapRt.decodeF_encWf _ _
    have hb1' : b1 = .nullCap := by
      have := hcb1.2
      change CapEqA (capA st s (cslotAddrA sa)) b1 at this
      rw [hn1] at this
      change absCapA .Null = b1 at this
      exact this.symm
    subst hb1'
    refine WP.spec_mono (WP.spec_and (WP.spec_and
      (cap_swap_null_refinesA s σ G D.rel D.cdt hP hO D.tree D.nl D.sub D.nul hA1 hA2 hne hn1
        hn2 hs1 hs2 hcb2 hw2 rfl)
      (cdt.swap.lrWF (osokA hO) (LR.self s) hx1 (inOS _ hG2) hAne hs1 hs2 encNull hw2
        (fun h => absurd (D.nl _ hx1 hn1).1 h) (fun h => absurd (D.nl _ hx1 hn1).2 h)
        (fun h => inOS _ (Fl.pvm _ hG2 h)) (fun h => inOS _ (Fl.nxm _ hG2 h))))
      (cdt.swap.lrN hO D.nz D.lk D.nl hx1 hG2 hAne hs1 hs2 hn1 rfl)) ?_
    rintro s' ⟨⟨⟨σ', hm, hst, hcdt, hT, hSS, -⟩, hw, -⟩, -, e1, e2, ek⟩
    refine ⟨⟨hw, fun y hy => ?_⟩, σ', ?_, hSS, hst, hcdt, hT⟩
    · unfold swp
      split_ifs with h1 h2
      · subst h1; exact e1
      · subst h2; exact (e2.trans hn1.symm)
      · exact ek y hy h1 h2
    · unfold Fl4SpecA64.capSwapForDelete NonDet.when
      rw [if_pos hne]
      exact mem_bindA.2 ⟨(.nullCap, σ), hg1, mem_bindA.2 ⟨(b2, σ), hg2, hm⟩⟩
  have hMW := cdt_cap_swap_for_delete_mdbWA hO hO.nz D.lk D.nl hx1 hG2 hAne hs1 hs2
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and hmain (cdt.cap_swap_for_delete.zf hO D.zf D.mdbS hx1 hx2 hs1 hs2))
    (cdt.cap_swap_for_delete.mdbN hO D.nz D.lk D.rng D.kind D.nl D.cls hx1 hG2 hs1 hs2)) hMW) ?_
  rintro s' ⟨⟨⟨⟨⟨hw, hc⟩, σ', hm, hSS, hst, hcdt, hT⟩, hzf⟩, -, -, -, -, hnl, -⟩, hmw⟩
  have H : SchedFrA σ σ' := capSwapForDelete_ndr sa sb σ _ hm
  have W : WfKeepA σ σ' := capSwapForDelete_wfA sa sb σ _ hm
  have hP' : PlaceA th (L.ksb s') := by rw [hw.1]; exact D.place
  exact ⟨hw, hc, σ', hm, hSS, D.swapped hx1 hx2 hS1 hS2 hst hP' hcdt hT (D.cov.step H W) hzf hnl hc hmw, hmw⟩

end

end

end Fl4ProofsA64.P3
