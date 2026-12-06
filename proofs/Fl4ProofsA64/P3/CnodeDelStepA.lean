/-
P3 (AArch64, A64-P3 CNode wave 2): **the deletion's related states across its slot steps**.

`DStateA` (`P3/CnodeDelInvA`) holds A64 P1's MDB facts and the three [J] facts of finality (`P3/CnodeFinalA`). Here
each of them is carried across a swap of two caps (**`DStateA.swapped`**) and across the removal of one slot
(**`DStateA.removed`**); the spec side of the converse object coverage `FinCovA` is **`WfKeepA`** (a spec slot step
keeps which objects are well-formed CNodes of each radix). FL4's two slot steps then give `DStateA` again, from `DStateA` alone:
**`empty_slot_sA`**, **`cap_swap_for_delete_sA`**.

No new named premise: `FrBaseApartA` and `IrqRunA` (module docstring of `P3/CnodeFinalA`) are preserved here by the
loop's steps.
-/
import Fl4ProofsA64.P3.CnodeDelHookA
import Fl4ProofsA64.P3.SlotJA
import Fl4ProofsA64.P1.MdbLoop
import Fl4ProofsA64.P1.MdbSwap
import Fl4ProofsA64.P3.DelSwapMdbA
import Fl4ProofsA64.P3.DelMdbLeafA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec side of the converse coverage -/

/-- **A spec step that keeps which objects are well-formed CNodes of each radix.** -/
def WfKeepA (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  ∀ q n, (∃ cs, σ'.kheap q = some (.cnode n cs) ∧ wellFormedCnodeN n cs) ↔
    (∃ cs, σ.kheap q = some (.cnode n cs) ∧ wellFormedCnodeN n cs)

theorem WfKeepA.refl (σ : Fl4SpecA64.State Unit) : WfKeepA σ σ := fun _ _ => Iff.rfl

theorem WfKeepA.trans {σ1 σ2 σ3 : Fl4SpecA64.State Unit} (h : WfKeepA σ1 σ2) (h' : WfKeepA σ2 σ3) :
    WfKeepA σ1 σ3 := fun q n => (h' q n).trans (h q n)

theorem WfKeepA.of_kheap {σ σ' : Fl4SpecA64.State Unit} (h : σ'.kheap = σ.kheap) : WfKeepA σ σ' :=
  fun q n => by rw [h]

/-- Every outcome of `f` keeps the well-formed CNodes. -/
def NdWfA {α : Type} (f : NonDet (Fl4SpecA64.State Unit) α) : Prop := ∀ σ r, r ∈ (f σ).1 → WfKeepA σ r.2

theorem NdWfA.keep {α : Type} {f : NonDet (Fl4SpecA64.State Unit) α} (h : NdK f) : NdWfA f :=
  fun σ r hr => WfKeepA.of_kheap (h σ r hr).1

theorem NdWfA.bind {α β : Type} {m : NonDet (Fl4SpecA64.State Unit) α} {f : α → NonDet (Fl4SpecA64.State Unit) β}
    (hm : NdWfA m) (hf : ∀ a, NdWfA (f a)) : NdWfA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact (hm σ x hx).trans (hf x.1 x.2 r hr)

theorem setCap_wfA (cap : Cap) (sl : CslotPtr) : NdWfA (Fl4SpecA64.setCap (Z := Unit) cap sl) := by
  obtain ⟨p, cref⟩ := sl
  intro σ r hr q n
  obtain ⟨o, o', ho, hr2, -, hsh⟩ := setCap_memA hr
  rw [hr2]
  by_cases e : q = p
  · subst e; simp only [Function.update_self, Option.some.injEq, ho]; exact hsh n
  · simp [Function.update_of_ne e]

syntax "wf_step" : tactic
macro_rules
  | `(tactic| wf_step) => `(tactic| first
      | exact NdWfA.keep (ndk_pure _) | exact NdWfA.keep (ndk_pure' _) | exact NdWfA.keep (ndk_gets _)
      | exact NdWfA.keep ndk_get | exact NdWfA.keep (ndk_assert _) | exact NdWfA.keep (ndk_getCap _)
      | exact NdWfA.keep (ndk_setCdt _) | exact NdWfA.keep (ndk_updateCdt _) | exact NdWfA.keep (ndk_setOriginal _ _)
      | exact NdWfA.keep (ndk_doExtendedOp _) | exact NdWfA.keep (ndk_postCapDeletion _)
      | exact setCap_wfA _ _
      | (refine NdWfA.bind ?_ (fun _ => ?_)))

theorem capSwap_wfA (c1 c2 : Cap) (s1 s2 : CslotPtr) : NdWfA (capSwap (Z := Unit) c1 s1 c2 s2) := by
  unfold capSwap; repeat wf_step

theorem capSwapForDelete_wfA (s1 s2 : CslotPtr) : NdWfA (capSwapForDelete (Z := Unit) s1 s2) := by
  unfold capSwapForDelete NonDet.when
  split_ifs
  · exact NdWfA.bind (NdWfA.keep (ndk_getCap _)) fun _ =>
      NdWfA.bind (NdWfA.keep (ndk_getCap _)) fun _ => capSwap_wfA _ _ _ _
  · exact NdWfA.keep (ndk_pure _)

theorem emptySlot_wfA (sl : CslotPtr) (info : Cap) : NdWfA (emptySlot (Z := Unit) sl info) := by
  unfold emptySlot
  refine NdWfA.bind (NdWfA.keep (ndk_getCap _)) fun cap => ?_
  split
  · exact NdWfA.keep (ndk_pure _)
  · repeat wf_step

/-- The converse coverage across a spec slot step. -/
theorem FinCovA.step {th : TypedHeapA} {σ σ' : Fl4SpecA64.State Unit} (h : FinCovA th σ) (H : SchedFrA σ σ')
    (W : WfKeepA σ σ') : FinCovA th σ' := by
  refine ⟨fun q r cs hk hw => ?_, fun q x hk => ?_⟩
  · obtain ⟨cs0, hk0, hw0⟩ := (W q r).1 ⟨cs, hk, hw⟩
    exact h.cnode q r cs0 hk0 hw0
  · obtain ⟨x0, hk0, -⟩ := H.tcb' q x hk
    exact h.tcb q x0 hk0

/-! ## The state facts across a swap and a removal -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {OS : Set U64} {s s' : S}

/-- [J] `FrBaseApartA` holds again when every frame and every range key cap of the new state was one of the old
state (somewhere in `OS`), at the same base. -/
theorem FrBaseApartA.of (h : FrBaseApartA st OS s)
    (hf : ∀ y ∈ OS, isFrA (capA st s' y) = true →
      ∃ y' ∈ OS, isFrA (capA st s y') = true ∧ ptrA (capA st s y') = ptrA (capA st s' y) ∧
        sizeA (capA st s y') = sizeA (capA st s' y))
    (hk : ∀ z ∈ OS, RngKeyA (capA st s' z) →
      ∃ z' ∈ OS, RngKeyA (capA st s z') ∧ ptrA (capA st s z') = ptrA (capA st s' z))
    (hl : FrLamA st OS s') :
    FrBaseApartA st OS s' := by
  refine ⟨fun y hy z hz fy kz e => ?_, fun y hy z hz fy kz => ?_, hl⟩
  · obtain ⟨y', hy', fy', ey, -⟩ := hf y hy fy
    obtain ⟨z', hz', kz', ez⟩ := hk z hz kz
    exact h.1 y' hy' z' hz' fy' kz' (by rw [ez, ey, e])
  · obtain ⟨y', hy', fy', ey, sy⟩ := hf y hy fy
    obtain ⟨z', hz', kz', ez⟩ := hk z hz kz
    have by' : baseA (capA st s y') = baseA (capA st s' y) := by unfold baseA; rw [ey]
    have bz : baseA (capA st s z') = baseA (capA st s' z) := by unfold baseA; rw [ez]
    have ty : topA (capA st s y') = topA (capA st s' y) := by unfold topA; rw [ey, sy]
    rw [← by', ← bz, ← ty]
    exact h.2.1 y' hy' z' hz' fy' kz'

/-- [J] `IrqRunA` along the renaming of two slots. -/
theorem IrqRunA.ren {G : List (List U64)} (h : IrqRunA st G s) {x1 x2 : U64}
    (hc : ∀ y ∈ G.flatten, capA st s' (swp x1 x2 y) = capA st s y) : IrqRunA st (renG x1 x2 G) s' := by
  refine ⟨fun y hy y' hy' i k k' => ?_, fun ch hch a b c y z y' i ha hb hc' hab hbc ky ky' => ?_⟩
  · have a := mem_renG_flat.1 hy
    have a' := mem_renG_flat.1 hy'
    have e : capA st s' y = capA st s (swp x1 x2 y) := by rw [← hc _ a, swp_swp]
    have e' : capA st s' y' = capA st s (swp x1 x2 y') := by rw [← hc _ a', swp_swp]
    rw [e] at k; rw [e'] at k'
    obtain ⟨c, hc0, h1, h2⟩ := h.one _ a _ a' i k k'
    exact ⟨_, List.mem_map.2 ⟨c, hc0, rfl⟩, List.mem_map.2 ⟨_, h1, swp_swp x1 x2 y⟩,
      List.mem_map.2 ⟨_, h2, swp_swp x1 x2 y'⟩⟩
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hch
    rw [List.getElem?_map] at ha hb hc'
    obtain ⟨y0, hy0, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨z0, hz0, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨y1, hy1, rfl⟩ := Option.map_eq_some_iff.1 hc'
    have mem : ∀ {n : Nat} {w : U64}, c0[n]? = some w → w ∈ G.flatten := fun e =>
      List.mem_flatten.2 ⟨c0, hc0, List.mem_of_getElem? e⟩
    rw [hc _ (mem hy0)] at ky; rw [hc _ (mem hy1)] at ky'; rw [hc _ (mem hz0)]
    exact h.chunk c0 hc0 a b c y0 z0 y1 i hy0 hz0 hy1 hab hbc ky ky'

/-- [J] `IrqRunA` along the removal of a slot from the chains. -/
theorem IrqRunA.rem {G : List (List U64)} (h : IrqRunA st G s) (hnd : G.flatten.Nodup) {x : U64}
    (hk : ∀ y ∈ G.flatten, y ≠ x → capA st s' y = capA st s y) : IrqRunA st (remG x G) s' := by
  have hk' : ∀ y ∈ (remG x G).flatten, capA st s' y = capA st s y := fun y hy =>
    hk y ((remG_flat hnd).1 hy).1 ((remG_flat hnd).1 hy).2
  refine ⟨fun y hy y' hy' i k k' => ?_, fun ch' hch' a b c y z y' i ha hb hc' hab hbc ky ky' => ?_⟩
  · rw [hk' y hy] at k; rw [hk' y' hy'] at k'
    have a := (remG_flat hnd).1 hy
    have a' := (remG_flat hnd).1 hy'
    obtain ⟨c, hc0, hyc, hyc'⟩ := h.one y a.1 y' a'.1 i k k'
    have h1 : y ∈ c.erase x := (List.mem_erase_of_ne a.2).2 hyc
    exact ⟨_, remG_of hc0 (List.ne_nil_of_mem h1), h1, (List.mem_erase_of_ne a'.2).2 hyc'⟩
  · have mem : ∀ {n w}, ch'[n]? = some w → w ∈ (remG x G).flatten := fun e =>
      List.mem_flatten.2 ⟨ch', hch', List.mem_of_getElem? e⟩
    rw [hk' y (mem ha)] at ky; rw [hk' y' (mem hc')] at ky'
    rw [hk' z (mem hb)]
    obtain ⟨c0, hc0, rfl, -⟩ := remG_mem hch'
    have hcn := ch_nodup hnd hc0
    by_cases hx : x ∈ c0
    · obtain ⟨i0, hi0, hxi⟩ := List.getElem_of_mem hx
      have ex : c0[i0]? = some x := by simp [hi0, hxi]
      rw [erase_idx hcn ex] at ha hb hc'
      refine h.chunk c0 hc0 _ _ _ y z y' i ha hb hc' ?_ ?_ ky ky' <;> split <;> split <;> omega
    · rw [List.erase_of_not_mem hx] at ha hb hc'
      exact h.chunk c0 hc0 a b c y z y' i ha hb hc' hab hbc ky ky'

/-- `ZombiesFinal` when each `OS` cap is kept or nulled. -/
theorem zombiesFinal_keptA (h : ZombiesFinal st OS s)
    (hc : ∀ y ∈ OS, capA st s' y = capA st s y ∨ capA st s' y = .Null) : ZombiesFinal st OS s' := by
  intro z hz p t n hz' y hy hne ky
  have e1 : capA st s z = .Zombie p t n := by
    rcases hc z hz with e | e
    · rw [← e]; exact hz'
    · rw [e] at hz'; cases hz'
  rcases hc y hy with e | e
  · rw [e] at ky ⊢; exact h z hz p t n e1 y hy hne ky
  · rw [e] at ky; exact absurd ky RngKeyA.not_null

end

/-! ## `DStateA` across the steps -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {th : TypedHeapA} {OS : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit} {G : MdbGhostA}

/-- A zombie's well-formedness is a property of the cap, so any state whose zombies were all zombies before keeps
`DelInvA`. -/
theorem DelInvA.of (D : DStateA st th OS s σ G)
    (hc : ∀ y, IsSlotA th y → ∀ p zt n, capA st s' y = .Zombie p zt n →
      ∃ y' ∈ OS, capA st s y' = .Zombie p zt n) : DelInvA st th s' := by
  intro y hy p zt n h
  obtain ⟨y', hy', h'⟩ := hc y hy p zt n h
  exact D.zw y' (D.isSlot_of hy' (by rw [h']; exact fun e => by cases e)) p zt n h'

/-- **`FrLamA` after two caps changed places** (their revocable bits with them). -/
theorem FrLamA.swapped (h : FrLamA st OS s) {x1 x2 : U64} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS)
    (hc : ∀ y ∈ OS, capA st s' y = capA st s (swp x1 x2 y))
    (hr : ∀ z ∈ OS, physA (capA st s' z) = true → Fl4ProofsA64.P1.W7.R.ST.revA st s' z = Fl4ProofsA64.P1.W7.R.ST.revA st s (swp x1 x2 z)) :
    FrLamA st OS s' :=
  h.tr (fun y hy p rt mp e asid va hcy => ⟨swp x1 x2 y, swp_os hx1 hx2 hy, p, rt, mp, e, asid, va,
      by rw [← hc y hy]; exact hcy, by rw [hc y hy], by rw [hc y hy]⟩)
    (fun z hz pz => by
      have ez := hc z hz
      rw [ez] at pz
      exact ⟨swp x1 x2 z, swp_os hx1 hx2 hz, pz, by rw [ez], by rw [ez],
        fun f r => ⟨by rw [ez]; exact f, by rw [hr z hz (by rw [ez]; exact pz)]; exact r⟩⟩)

/-- **`FrLamA` after one slot was emptied.** -/
theorem FrLamA.removed (h : FrLamA st OS s) {x : U64} (hx0 : capA st s' x = .Null)
    (hk : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y)
    (hr : ∀ z ∈ OS, physA (capA st s' z) = true → Fl4ProofsA64.P1.W7.R.ST.revA st s' z = Fl4ProofsA64.P1.W7.R.ST.revA st s z) : FrLamA st OS s' := by
  have back : ∀ y ∈ OS, capA st s' y ≠ .Null → capA st s y = capA st s' y := fun y hy hn =>
    (hk y hy (fun e => hn (e ▸ hx0))).symm
  exact h.tr (fun y hy p rt mp e asid va hcy => by
      have n0 : capA st s' y ≠ .Null := fun e0 => by rw [hcy] at e0; cases e0
      exact ⟨y, hy, p, rt, mp, e, asid, va, by rw [back y hy n0]; exact hcy, by rw [back y hy n0], by rw [back y hy n0]⟩)
    (fun z hz pz => by
      have n0 : capA st s' z ≠ .Null := fun e0 => by rw [e0, physA_null] at pz; cases pz
      exact ⟨z, hz, by rw [back z hz n0]; exact pz, by rw [back z hz n0], by rw [back z hz n0],
        fun f r => ⟨by rw [← back z hz n0]; exact f, by rw [hr z hz pz]; exact r⟩⟩)

/-- **`DStateA` after two caps changed places** (the ghost renamed by the transposition). -/
theorem DStateA.swapped (D : DStateA st th OS s σ G) {x1 x2 : U64} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS)
    (hs1 : IsSlotA th x1) (hs2 : IsSlotA th x2)
    (hrel : StateRelA th (L.mem s') σ') (hplace : PlaceA th (L.ksb s'))
    (hcdt : CdtRelA st th s' σ' (swGA G x1 x2)) (htree : TreeA st OS (swGA G x1 x2).chains (swGA G x1 x2).par s')
    (hcov : FinCovA th σ') (hzf : ZombiesFinal st OS s') (hnl : NullLk st OS s')
    (hc : ∀ y ∈ OS, capA st s' y = capA st s (swp x1 x2 y)) (hmw : SwapMdbA st G.chains x1 x2 s s') :
    DStateA st th OS s' σ' (swGA G x1 x2) := by
  have hc' : ∀ y ∈ OS, capA st s' (swp x1 x2 y) = capA st s y := fun y hy => by
    rw [hc _ (swp_os hx1 hx2 hy), swp_swp]
  have inOS : ∀ y ∈ G.chains.flatten, y ∈ OS := fun y hy => ((D.lk.members y).1 hy).1
  have hc'' : ∀ y ∈ G.chains.flatten, capA st s' (swp x1 x2 y) = capA st s y := fun y hy => hc' y (inOS y hy)
  refine
    { rel := hrel, place := hplace, cov := hcov, lk := htree.lk, rng := D.rng.ren hc'',
      kind := D.kind.ren hx1 hx2 hc', cls := D.cls.ren hx1 hx2 hc', zf := hzf, nz := D.nz, sub := D.sub,
      nul := fun y hy hn => ?_, fr := ?_, irq := D.irq.ren hc'', cdt := hcdt, tree := htree, nl := hnl,
      zw := ?_, cv := fun y hy => by rw [hc y hy]; exact D.cv _ (swp_os hx1 hx2 hy) }
  · have e : swp x1 x2 y = y := by
      unfold swp
      rw [if_neg (fun e => hn (by rw [e]; exact hs1)), if_neg (fun e => hn (by rw [e]; exact hs2))]
    rw [hc y hy, e]; exact D.nul y hy hn
  · refine D.fr.of (fun y hy f => ?_) (fun z hz k => ?_) (D.fr.2.2.swapped hx1 hx2 hc (fun z hz pz => ?_))
    · rw [hc y hy] at f ⊢; exact ⟨_, swp_os hx1 hx2 hy, f, rfl, rfl⟩
    · rw [hc z hz] at k ⊢; exact ⟨_, swp_os hx1 hx2 hz, k, rfl⟩
    · have n0 : capA st s (swp x1 x2 z) ≠ .Null := fun e0 => by rw [hc z hz, e0, physA_null] at pz; cases pz
      have hzG : swp x1 x2 z ∈ G.chains.flatten := (D.lk.members _).2 ⟨swp_os hx1 hx2 hz, n0⟩
      have := (hmw _ hzG).2.1
      have e : ∀ a, Equiv.swap x1 x2 a = swp x1 x2 a := fun a => by rw [Equiv.swap_apply_def]; rfl
      rwa [e, swp_swp] at this
  · refine DelInvA.of D (fun y hy p zt n h => ?_)
    have hyO := D.sub y hy
    rw [hc y hyO] at h
    exact ⟨_, swp_os hx1 hx2 hyO, h⟩

/-- **`DStateA` after one slot was emptied** (the ghost without it). -/
theorem DStateA.removed (D : DStateA st th OS s σ G) {x : U64} (hx : x ∈ OS)
    (hrel : StateRelA th (L.mem s') σ') (hplace : PlaceA th (L.ksb s'))
    (hcdt : CdtRelA st th s' σ' (remGA G x)) (htree : TreeA st OS (remGA G x).chains (remGA G x).par s')
    (hcov : FinCovA th σ') (hrng : RngOneA64 st (remGA G x).chains s') (hkind : KindA st OS s')
    (hnl : NullLk st OS s') (hx0 : capA st s' x = .Null) (hk : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y)
    (hmw : EmpMdbA st G.chains x s s') : DStateA st th OS s' σ' (remGA G x) := by
  have kn : ∀ y ∈ OS, capA st s' y = capA st s y ∨ capA st s' y = .Null := fun y hy => by
    by_cases e : y = x
    · exact Or.inr (e ▸ hx0)
    · exact Or.inl (hk y hy e)
  have inOS : ∀ y ∈ G.chains.flatten, y ∈ OS := fun y hy => ((D.lk.members y).1 hy).1
  have back : ∀ y ∈ OS, capA st s' y ≠ .Null → capA st s y = capA st s' y := fun y hy hn => by
    rcases kn y hy with e | e
    · exact e.symm
    · exact absurd e hn
  refine
    { rel := hrel, place := hplace, cov := hcov, lk := htree.lk, rng := hrng, kind := hkind,
      cls := D.cls.rem hx0 (fun y hy ne => hk y hy ne), zf := zombiesFinal_keptA D.zf kn, nz := D.nz, sub := D.sub,
      nul := fun y hy hn => ?_, fr := ?_,
      irq := D.irq.rem D.lk.nodup (fun y hy ne => hk y (inOS y hy) ne), cdt := hcdt, tree := htree, nl := hnl,
      zw := ?_, cv := fun y hy => by
        rcases kn y hy with e | e <;> rw [e]
        · exact D.cv y hy
        · trivial }
  · rcases kn y hy with e | e
    · rw [e]; exact D.nul y hy hn
    · exact e
  · refine D.fr.of (fun y hy f => ?_) (fun z hz k => ?_) (D.fr.2.2.removed hx0 hk (fun z hz pz => ?_))
    · have n0 : capA st s' y ≠ .Null := fun e => by rw [e] at f; exact Bool.false_ne_true f
      exact ⟨y, hy, by rw [back y hy n0]; exact f, by rw [back y hy n0], by rw [back y hy n0]⟩
    · have n0 : capA st s' z ≠ .Null := fun e => RngKeyA.not_null (e ▸ k)
      exact ⟨z, hz, by rw [back z hz n0]; exact k, by rw [back z hz n0]⟩
    · have n0 : capA st s' z ≠ .Null := fun e0 => by rw [e0, physA_null] at pz; cases pz
      have hzx : z ≠ x := fun e0 => n0 (e0 ▸ hx0)
      exact hmw.rev z ((D.lk.members z).2 ⟨hz, by rw [back z hz n0]; exact n0⟩) hzx
  · refine DelInvA.of D (fun y hy p zt n h => ?_)
    have hyO := D.sub y hy
    have n0 : capA st s' y ≠ .Null := fun e => by rw [e] at h; cases h
    exact ⟨y, hyO, by rw [back y hyO n0]; exact h⟩

theorem DStateA.mdbS (D : DStateA st th OS s σ G) : MdbS st OS s :=
  ⟨G.chains, D.lk, D.rng, D.kind, D.nl, D.cls⟩

end

/-! ## The leaves at `DStateA` -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {T Ω Sg OS : Set U64} {th : TypedHeapA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {G : MdbGhostA}

/-- **`cdt::empty_slot` with a `Null` cleanup keeps the deletion's states.** -/
theorem empty_slot_sA {ar : machine.Arch A} (hO : OSOK T Ω Sg OS) (D : DStateA st th OS s σ G)
    {xs : CslotPtr} (hxs : AbsSlotA th xs) (hcn : capA st s (cslotAddrA xs) ≠ .Null) :
    cdt.empty_slot st ar s a (cslotAddrA xs) .Null ⦃ q => q.2 = a ∧ SlotFrameA (st := st) T OS s q.1 ∧
      capA st q.1 (cslotAddrA xs) = .Null ∧
      (∀ y ∈ OS, y ≠ cslotAddrA xs → capA st q.1 y = capA st s y) ∧
      ∃ σ', ((), σ') ∈ (emptySlot (Z := Unit) xs .nullCap σ).1 ∧ SpecSlotA σ σ' ∧
        DStateA st th OS q.1 σ' (remGA G (cslotAddrA xs)) ∧ EmpMdbA st G.chains (cslotAddrA xs) s q.1 ⦄ := by
  have hxO : cslotAddrA xs ∈ OS := D.mem_slot hxs
  have hxG : cslotAddrA xs ∈ G.chains.flatten := (D.lk.members _).2 ⟨hxO, hcn⟩
  have Fl := D.lk.lkF hO.nz
  have inOS : ∀ y ∈ G.chains.flatten, y ∈ OS := fun y hy => ((D.lk.members y).1 hy).1
  have hMW := empty_slot_mdbWA (ar := ar) hO hO.nz D.lk D.rng D.kind (a := a) hxO (cl := .Null)
    (Pw := fun _ => False) (fun _ h => h.elim)
    (fun s1 a1 _ => by rw [pcd_null]; exact (WP.spec_ok _).2 (WritesIn.refl _ _)) hcn
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (WP.spec_and
    (empty_slot_refinesA s a σ G D.rel D.cdt D.place hO D.tree D.rng D.kind D.sub D.nul hxs hcn)
    (emptySlot_osA hO a hxO (fun h => inOS _ (Fl.pvm _ hxG h)) (fun h => inOS _ (Fl.nxm _ hxG h))))
    (emptySlot_treeGA hO D.tree D.rng D.kind a hxO hcn))
    (cdt.empty_slot.mdbN hO D.nz D.lk D.rng D.kind D.nl D.cls (ar := ar) (a := a) hxO (cl := .Null)
      (Pw := fun _ => False) (fun _ h => h.elim)
      (fun s1 a1 _ => by rw [pcd_null]; exact (WP.spec_ok _).2 (WritesIn.refl _ _)))) hMW) ?_
  rintro q ⟨⟨⟨⟨⟨har, σ', hm, hst, hcdt, hT, hRO, hK, hSS, -⟩, hw⟩, -, -, -, hcr, hx0, -⟩,
    -, -, -, -, hnl, -⟩, hmw⟩
  have H : SchedFrA σ σ' := emptySlot_ndr xs .nullCap σ _ hm
  have W : WfKeepA σ σ' := emptySlot_wfA xs .nullCap σ _ hm
  have hP : PlaceA th (L.ksb q.1) := by rw [hw.1]; exact D.place
  exact ⟨har, hw, hx0, hcr, σ', hm, hSS,
    D.removed hxO hst hP hcdt hT (D.cov.step H W) hRO hK hnl hx0 hcr hmw, hmw⟩

/-- **`cdt::cap_swap_for_delete` of two non-null slots keeps the deletion's states.** -/
theorem cap_swap_for_delete_sA (hO : OSOK T Ω Sg OS) (D : DStateA st th OS s σ G)
    {sa sb : CslotPtr} (hA1 : AbsSlotA th sa) (hA2 : AbsSlotA th sb) (hne : sa ≠ sb)
    (hn1 : capA st s (cslotAddrA sa) ≠ .Null) (hn2 : capA st s (cslotAddrA sb) ≠ .Null)
    (hs1 : obj.sext48 (cslotAddrA sa) = ok (cslotAddrA sa))
    (hs2 : obj.sext48 (cslotAddrA sb) = ok (cslotAddrA sb)) :
    cdt.cap_swap_for_delete st s (cslotAddrA sa) (cslotAddrA sb) ⦃ s' => SlotFrameA (st := st) T OS s s' ∧
      (∀ y ∈ OS, capA st s' y = capA st s (swp (cslotAddrA sa) (cslotAddrA sb) y)) ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capSwapForDelete (Z := Unit) sa sb σ).1 ∧ SpecSlotA σ σ' ∧
        DStateA st th OS s' σ' (swGA G (cslotAddrA sa) (cslotAddrA sb)) ∧
        SwapMdbA st G.chains (cslotAddrA sa) (cslotAddrA sb) s s' ⦄ := by
  have hP := D.place
  have hx1 : cslotAddrA sa ∈ OS := D.mem_slot hA1
  have hx2 : cslotAddrA sb ∈ OS := D.mem_slot hA2
  have hS1 : IsSlotA th (cslotAddrA sa) := AbsSlotA.isSlot hP hA1
  have hS2 : IsSlotA th (cslotAddrA sb) := AbsSlotA.isSlot hP hA2
  have hAne : cslotAddrA sa ≠ cslotAddrA sb := fun h => hne (cslotAddrA_inj hP hA1 hA2 h)
  have hG1 : cslotAddrA sa ∈ G.chains.flatten := (D.lk.members _).2 ⟨hx1, hn1⟩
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
    rw [capA_eq, bind_ok, capA_eq, bind_ok]
    obtain ⟨b1, hg1, hcb1⟩ := D.rel.getAbsA hA1
    obtain ⟨b2, hg2, hcb2⟩ := D.rel.getAbsA hA2
    have hw1 : CapRt.EncWf (capA st s (cslotAddrA sa)) := CapRt.decodeF_encWf _ _
    have hw2 : CapRt.EncWf (capA st s (cslotAddrA sb)) := CapRt.decodeF_encWf _ _
    refine WP.spec_mono (WP.spec_and (WP.spec_and
      (cap_swap_refinesA s σ G D.rel D.cdt hP hO D.tree D.sub D.nul hA1 hA2 hne hn1 hn2 hs1 hs2 hcb1 hcb2
        hw1 hw2 hn1 hn2 (UA.refl _) (UA.refl _))
      (cdt.swap.lrWF (osokA hO) (LR.self s) (inOS _ hG1) (inOS _ hG2) hAne hs1 hs2 hw1 hw2
        (fun h => inOS _ (Fl.pvm _ hG1 h)) (fun h => inOS _ (Fl.nxm _ hG1 h))
        (fun h => inOS _ (Fl.pvm _ hG2 h)) (fun h => inOS _ (Fl.nxm _ hG2 h))))
      (cdt.swap.lrN hO D.nz D.lk D.nl hx1 hG2 hAne hs1 hs2 rfl rfl)) ?_
    rintro s' ⟨⟨⟨σ', hm, hst, hcdt, hT, hSS, -⟩, hw, -⟩, -, e1, e2, ek⟩
    refine ⟨⟨hw, fun y hy => ?_⟩, σ', ?_, hSS, hst, hcdt, hT⟩
    · unfold swp
      split_ifs with h1 h2
      · subst h1; exact e1
      · subst h2; exact e2
      · exact ek y hy h1 h2
    · unfold Fl4SpecA64.capSwapForDelete NonDet.when
      rw [if_pos hne]
      exact mem_bindA.2 ⟨(b1, σ), hg1, mem_bindA.2 ⟨(b2, σ), hg2, hm⟩⟩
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
