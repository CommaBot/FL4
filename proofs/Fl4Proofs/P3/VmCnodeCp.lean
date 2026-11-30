/-
P3 (line mmuAD, gen 42b63, the Architect's ruling 08:57Z items 1 and 3): **CNode Copy / Mint / Move / Mutate / Rotate at
`VmEptState`**, against `invokeCnodeVF` (which is `invokeCnode` at these invocations).

* The link of P3/VmCnodeVtx's `vkeyF` with P3/VmCnodeVtxSpec's `vkey`: **`vkey_abs`** (`absCap` keeps the view),
  `vkeyF_eq`, `copyF_of`, `absCap_nullE`, **`capOpt_rel`** (the spec's cap of a slot under `StateRel`).
* **`cnVtx_inv`**: P3/VmCnodeVtx's `CnVtx` of the CNode-only step, read off the spec — the decode's sources
  (`rk_decodeCnode`) and `invoke_cnode`'s writes (`capInsert_capOptV`, `capMove_capOpt`, P3/SpecGlob's
  `capSwap_capOpt`) through `StateRel` before and after; the relabelling: none for an insert, the swap of the two
  slots for a move or a rotate onto its source, the 3-cycle for a rotate. With it the spec step keeps `msFT`.
* **`VmEptState.cnStep`**: the record across the CNode-only step from FL4's trace — the base by P3/XTopJointStep's
  `JAtZB.cslotB` with P3/XTopJointRest's `JAtZB.cnCs` (P3/XTopCnode's `cnTrace_facts`), the VCPU / EPT records by
  `VmEptState.ofCn`.
* **`VEAll`**, **`VEPre`**, **`CnAllPostVE`** [definitions] (ruling item 3): the post of every CNode label at the
  record, without `PPR0` (FL4's CancelBadgedSends may leave a switch pending, `possibleSwitchTo`): `VmEptState ∧ MRV`
  on normal completion, `VmEptPre` when preempted (what P3/VmDelCap's `WpVE` carries). **`CnInvPostVE.toAll`**: Revoke
  / Delete's post gives it.
* **`cnCpPost`** / **`VmEptState.cnodeDecodeCp`**: labels 28–32 through FL4's dispatcher on an invoked `CNode` cap,
  against `fl4DecodeInvocationV` (P3/CnodeCopy's `cnode_copy_refines`, P3/CnodeRotate's `cnode_rotate_refines`),
  never preempted.

Premises: `MachPlatC` [P] (the spec steps keep `msFT`), with the record's start facts `Entered`, `SpecGlob`, `MRV` [J]
and the extra caps' relation (`ExtraRel2`) as the native `decode_invocation_cnode_copyX`. No named premise added. No
route through `JAtZV3`. New file.
-/
import Fl4Proofs.P3.VmCnodeVtx
import Fl4Proofs.P3.VmCnodeVtxSpec
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-! ## `vkeyF` and `vkey` -/

/-- `vkeyF`'s fields in the spec's types. -/
def vkm (k : Nat × U64 × U64 × Option (U64 × U64)) :
    Nat × Fl4Spec.ObjRef × Nat × Option (Fl4Spec.Asid × Fl4Spec.VSpaceRef) :=
  (k.1, k.2.1.bv, k.2.2.1.val, k.2.2.2.map fun q => (q.1.bv, q.2.bv))

theorem vkm_inj : Function.Injective vkm := by
  have kb : ∀ x y : U64, x.bv = y.bv ↔ x = y := fun x y => ⟨P1.eq_of_bv, fun h => h ▸ rfl⟩
  have kv : ∀ x y : U64, x.val = y.val ↔ x = y := fun x y => ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩
  rintro ⟨n, p, l, md⟩ ⟨n', p', l', md'⟩ h
  simp only [vkm, Prod.mk.injEq] at h
  obtain ⟨rfl, hp, hl, hmd⟩ := h
  rw [(kb p p').1 hp, (kv l l').1 hl]
  suffices md = md' by rw [this]
  cases md with
  | none => cases md' with
    | none => rfl
    | some _ => simp at hmd
  | some q => cases md' with
    | none => simp at hmd
    | some q' =>
      obtain ⟨a, v⟩ := q
      obtain ⟨a', v'⟩ := q'
      simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hmd
      rw [(kb a a').1 hmd.1, (kb v v').1 hmd.2]

theorem vkey_abs (c : capability.Cap) : vkey (absCap c) = (vkeyF c).map vkm := by
  cases c with
  | Ept p l m a v => cases m <;> rfl
  | Frame p sz r d m e a v => cases m <;> cases e <;> rfl
  | _ => rfl

theorem vkeyF_eq {c c' : capability.Cap} (h : vkey (absCap c') = vkey (absCap c)) :
    vkeyF c' = vkeyF c := by
  rw [vkey_abs, vkey_abs] at h
  exact Option.map_injective vkm_inj h

theorem absCap_nullE {c : capability.Cap} (h : absCap c = .nullCap) : c = .Null := by
  cases c <;> first | rfl | (simp only [absCap, reduceCtorEq] at h)

theorem copyF_of {c c' : capability.Cap} (h : CopyOK (absCap c') (absCap c)) :
    vkeyF c' = none ∨ (vkeyF c' = vkeyF c ∧ NewOK c') := by
  rcases h with h | ⟨h, hn⟩
  · left
    rw [vkey_abs] at h
    cases e : vkeyF c' with
    | none => rfl
    | some k => rw [e] at h; simp at h
  · exact Or.inr ⟨vkeyF_eq h, fun p l a v e => hn.1 p.bv l.val (by rw [e]; rfl),
      fun p sz r d a v e => hn.2 (some (a.bv, v.bv)) (by rw [e]; rfl)⟩

theorem swap_slot {th : TypedHeap} {x y : U64} (hx : IsSlot th x) (hy : IsSlot th y) :
    ∀ z, IsSlot th z → IsSlot th (Equiv.swap x y z) := by
  intro z hz
  by_cases h1 : z = x
  · rw [h1, Equiv.swap_apply_left]; exact hy
  · by_cases h2 : z = y
    · rw [h2, Equiv.swap_apply_right]; exact hx
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hz

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st]

theorem capOpt_rel {th : TypedHeap} {s : S} {σ : Fl4Spec.State Unit} (hR : StateRel th (L.mem s) σ)
    {sl : Fl4Spec.CslotPtr} (hA : AbsSlot th sl) :
    capOpt (σ.kheap sl.1) sl.2 = some (absCap (capV (L.mem s) (cslotAddr sl))) := by
  obtain ⟨c, a, hc, hca, hg⟩ := hR.abs_cap hA
  rw [capV_of_capAt hc, hca.2]
  exact (getCap_set_iff σ sl.1 sl.2 a).1 (congrArg Prod.fst hg)

set_option maxHeartbeats 4000000 in
/-- **`CnVtx` of a CNode insert / move / rotate, read off the spec** (module docstring). -/
theorem cnVtx_inv {th : TypedHeap} (hP : Placed th) {s s2 s' : S} {σ σ1 σ' : Fl4Spec.State Unit}
    (hR0 : StateRel th (L.mem s) σ) (hSS : SlotsSame th (L.mem s) (L.mem s2)) (hR1 : StateRel th (L.mem s2) σ1)
    (hR' : StateRel th (L.mem s') σ') {inv : Fl4Spec.CnodeInvocation} (hne0 : invSlots inv ≠ []) (hdec : CnDecOK σ inv)
    (hrun : (Fl4Spec.invokeCnode (Z := Unit) inv).run σ1 = ({(.ok (), σ')}, False))
    (hsl : ∀ sl ∈ invSlots inv, ∃ p r, sl.1 = p.bv ∧ th p = some (.cnode r) ∧ sl.2.length = r)
    (hcap : ∀ y, IsSlot th y → (∀ sl ∈ invSlots inv, y ≠ cslotAddr sl) → capV (L.mem s') y = capV (L.mem s2) y) :
    CnVtx th (L.mem s2) (L.mem s') ∧ MachT.msFT σ' = MachT.msFT σ1 := by
  have hA : ∀ sl ∈ invSlots inv, AbsSlot th sl := fun sl hs => by
    obtain ⟨p, r, h1, h2, h3⟩ := hsl sl hs
    exact ⟨p, h1, Or.inl (by rw [h3]; exact h2)⟩
  have hmem : ((.ok (), σ') : Except Unit Unit × Fl4Spec.State Unit) ∈
      ((Fl4Spec.invokeCnode (Z := Unit) inv).run σ1).1 := by rw [hrun]; rfl
  -- the caps before at the decode's state, through the restart's kept slots
  have h0 : ∀ sl, AbsSlot th sl → ∀ c, capOpt (σ.kheap sl.1) sl.2 = some c → c = absCap (capV (L.mem s2) (cslotAddr sl)) :=
    fun sl hs c h => by rw [hSS.capV hs.isSlot]; exact Option.some.inj (h.symm.trans (capOpt_rel hR0 hs))
  have h1 : ∀ sl, AbsSlot th sl → ∀ c, capOpt (σ1.kheap sl.1) sl.2 = some c → c = absCap (capV (L.mem s2) (cslotAddr sl)) :=
    fun sl hs c h => Option.some.inj (h.symm.trans (capOpt_rel hR1 hs))
  have hnull : ∀ sl, AbsSlot th sl → capOpt (σ.kheap sl.1) sl.2 = some .nullCap → capV (L.mem s2) (cslotAddr sl) = .Null :=
    fun sl hs h => absCap_nullE (h0 sl hs _ h).symm
  have hne : ∀ {sl sl'}, AbsSlot th sl → AbsSlot th sl' → sl ≠ sl' → cslotAddr sl ≠ cslotAddr sl' :=
    fun hs hs' hn e => hn (cslotAddr_inj hP hs hs' e)
  have hrel : ∀ {c c' : capability.Cap}, vkey (absCap c') = vkey (absCap c) → vkeyF c' = vkeyF c :=
    fun h => vkeyF_eq h
  cases inv with
  | insertCall nc a b =>
    obtain ⟨sc, hsa, hsn, hsb, hcp⟩ := hdec
    have hAa := hA a (by simp [invSlots])
    have hAb := hA b (by simp [invSlots])
    have hab : a ≠ b := fun e => by subst e; rw [hsa] at hsb; exact hsn (Option.some.inj hsb)
    obtain ⟨x, hx, e⟩ := Sched.liftE_mem_inv hmem
    simp only at e; subst e
    refine ⟨⟨id, fun y h => h, fun _ _ _ _ h => h, fun y hy => ⟨y, hy, rfl⟩, fun y hy => ?_⟩,
      MachT.mtk_capInsert nc a b σ1 x hx⟩
    by_cases hyW : ∀ sl ∈ invSlots (.insertCall nc a b), y ≠ cslotAddr sl
    · exact Or.inl (by rw [hcap y hy hyW]; rfl)
    push_neg at hyW
    obtain ⟨sl, hsl', rfl⟩ := hyW
    simp only [invSlots, List.mem_cons, List.not_mem_nil, or_false] at hsl'
    rcases hsl' with rfl | rfl
    · rcases capInsert_capOptV hx _ _ _ (capOpt_rel hR' hAa) with ⟨e, -⟩ | ⟨-, a0, ha0, hv⟩
      · exact absurd e hab
      · exact Or.inl (hrel (by simp only [id]; rw [hv, h1 _ hAa _ ha0]))
    · rcases capInsert_capOptV hx _ _ _ (capOpt_rel hR' hAb) with ⟨-, e⟩ | ⟨e, -⟩
      · exact Or.inr ⟨hnull _ hAb hsb, cslotAddr a, hAa.isSlot, copyF_of (by rw [e, ← h0 _ hAa _ hsa]; exact hcp)⟩
      · exact absurd rfl e
  | moveCall nc a b =>
    obtain ⟨sc, hsa, hsn, hsb, hv⟩ := hdec
    have hAa := hA a (by simp [invSlots])
    have hAb := hA b (by simp [invSlots])
    have hab : a ≠ b := fun e => by subst e; rw [hsa] at hsb; exact hsn (Option.some.inj hsb)
    have hAB := hne hAa hAb hab
    obtain ⟨x, hx, e⟩ := Sched.liftE_mem_inv hmem
    simp only at e; subst e
    refine ⟨⟨Equiv.swap (cslotAddr a) (cslotAddr b), swap_slot hAa.isSlot hAb.isSlot,
      fun _ _ _ _ h => (Equiv.swap _ _).injective h,
      fun y hy => ⟨_, swap_slot hAa.isSlot hAb.isSlot y hy, Equiv.swap_apply_self _ _ _⟩, fun y hy => ?_⟩,
      MachT.mtk_capMove' nc a b σ1 x hx⟩
    by_cases hyW : ∀ sl ∈ invSlots (.moveCall nc a b), y ≠ cslotAddr sl
    · rw [Equiv.swap_apply_of_ne_of_ne (hyW a (by simp [invSlots])) (hyW b (by simp [invSlots]))]
      exact Or.inl (by rw [hcap y hy hyW])
    push_neg at hyW
    obtain ⟨sl, hsl', rfl⟩ := hyW
    simp only [invSlots, List.mem_cons, List.not_mem_nil, or_false] at hsl'
    rcases hsl' with rfl | rfl
    · rw [Equiv.swap_apply_left, hnull _ hAb hsb]
      rcases capMove_capOpt hx _ _ _ (capOpt_rel hR' hAa) with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact Or.inl (by rw [absCap_nullE e])
      · exact absurd e hab
      · exact absurd rfl e
    · rw [Equiv.swap_apply_right]
      rcases capMove_capOpt hx _ _ _ (capOpt_rel hR' hAb) with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e, -⟩
      · exact absurd e.symm hab
      · exact Or.inl (hrel (by rw [e, hv, h0 _ hAa _ hsa]))
      · exact absurd rfl e
  | rotateCall n1 n2 a b d =>
    obtain ⟨s1, s2c, hs1, hs2, hn1, hn2, hbd, had, hv1, hv2⟩ := hdec
    have hAa := hA a (by simp [invSlots])
    have hAb := hA b (by simp [invSlots])
    have hAd := hA d (by simp [invSlots])
    have hba : b ≠ a := fun e => hbd (Or.inl e)
    have hbd' : b ≠ d := fun e => hbd (Or.inr e)
    obtain ⟨x, hx, e⟩ := Sched.liftE_mem_inv hmem
    simp only at e; subst e
    have hBA := hne hAb hAa hba
    split_ifs at hx with hs
    · -- onto its source: the swap
      subst hs
      refine ⟨⟨Equiv.swap (cslotAddr a) (cslotAddr b), swap_slot hAa.isSlot hAb.isSlot,
        fun _ _ _ _ h => (Equiv.swap _ _).injective h,
        fun y hy => ⟨_, swap_slot hAa.isSlot hAb.isSlot y hy, Equiv.swap_apply_self _ _ _⟩, fun y hy => ?_⟩,
        MachT.mtk_capSwap' n1 a n2 b σ1 x hx⟩
      by_cases hyW : ∀ sl ∈ invSlots (.rotateCall n1 n2 a b a), y ≠ cslotAddr sl
      · rw [Equiv.swap_apply_of_ne_of_ne (hyW a (by simp [invSlots])) (hyW b (by simp [invSlots]))]
        exact Or.inl (by rw [hcap y hy hyW])
      push_neg at hyW
      obtain ⟨sl, hsl', rfl⟩ := hyW
      simp only [invSlots, List.mem_cons, List.not_mem_nil, or_false] at hsl'
      have hsl2 : sl = a ∨ sl = b := by rcases hsl' with h | h | h <;> simp [h]
      rcases hsl2 with rfl | rfl
      · rw [Equiv.swap_apply_left]
        rcases capSwap_capOpt hx _ _ _ (capOpt_rel hR' hAa) with ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩
        · exact absurd e.symm hba
        · exact Or.inl (hrel (by rw [e, hv2, h0 _ hAb _ hs2]))
        · exact absurd rfl e
      · rw [Equiv.swap_apply_right]
        rcases capSwap_capOpt hx _ _ _ (capOpt_rel hR' hAb) with ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
        · exact Or.inl (hrel (by rw [e, hv1, h0 _ hAa _ hs1]))
        · exact absurd e hba
        · exact absurd rfl e
    · -- two moves: the pivot to the destination, the source to the pivot
      have hd0 := hnull _ hAd (had.resolve_left hs)
      have hDA := hne hAd hAa (Ne.symm hs)
      have hDB := hne hAd hAb (Ne.symm hbd')
      obtain ⟨y1, hy1, hx2⟩ := hx
      let g := (Equiv.swap (cslotAddr a) (cslotAddr b)).trans (Equiv.swap (cslotAddr b) (cslotAddr d))
      have hgS : ∀ y, IsSlot th y → IsSlot th (g y) := fun y hy =>
        swap_slot hAb.isSlot hAd.isSlot _ (swap_slot hAa.isSlot hAb.isSlot y hy)
      refine ⟨⟨g, hgS, fun _ _ _ _ h => g.injective h,
        fun y hy => ⟨g.symm y, ?_, g.apply_symm_apply y⟩, fun y hy => ?_⟩,
        (MachT.mtk_capMove' n1 a b y1.2 x hx2).trans (MachT.mtk_capMove' n2 b d σ1 y1 hy1)⟩
      · show IsSlot th (Equiv.swap (cslotAddr a) (cslotAddr b) (Equiv.swap (cslotAddr b) (cslotAddr d) y))
        exact swap_slot hAa.isSlot hAb.isSlot _ (swap_slot hAb.isSlot hAd.isSlot y hy)
      by_cases hyW : ∀ sl ∈ invSlots (.rotateCall n1 n2 a b d), y ≠ cslotAddr sl
      · have ha' := hyW a (by simp [invSlots])
        have hb' := hyW b (by simp [invSlots])
        have hd' := hyW d (by simp [invSlots])
        show vkeyF (capV (L.mem s') y) = vkeyF (capV (L.mem s2) (Equiv.swap (cslotAddr b) (cslotAddr d)
          (Equiv.swap (cslotAddr a) (cslotAddr b) y))) ∨ _
        rw [Equiv.swap_apply_of_ne_of_ne ha' hb', Equiv.swap_apply_of_ne_of_ne hb' hd']
        exact Or.inl (by rw [hcap y hy hyW])
      push_neg at hyW
      obtain ⟨sl, hsl', rfl⟩ := hyW
      simp only [invSlots, List.mem_cons, List.not_mem_nil, or_false] at hsl'
      show vkeyF (capV (L.mem s') (cslotAddr sl)) = vkeyF (capV (L.mem s2) (Equiv.swap (cslotAddr b) (cslotAddr d)
        (Equiv.swap (cslotAddr a) (cslotAddr b) (cslotAddr sl)))) ∨ _
      rcases hsl' with rfl | rfl | rfl
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_left, hd0]
        rcases capMove_capOpt hx2 _ _ _ (capOpt_rel hR' hAa) with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact Or.inl (by rw [absCap_nullE e])
        · exact absurd e hba.symm
        · exact absurd rfl e
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm hBA) (Ne.symm hDA)]
        rcases capMove_capOpt hx2 _ _ _ (capOpt_rel hR' hAb) with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e, -⟩
        · exact absurd e hba
        · exact Or.inl (hrel (by rw [e, hv1, h0 _ hAa _ hs1]))
        · exact absurd rfl e
      · rw [Equiv.swap_apply_of_ne_of_ne hDA hDB, Equiv.swap_apply_right]
        rcases capMove_capOpt hx2 _ _ _ (capOpt_rel hR' hAd) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, h2⟩
        · exact absurd e (Ne.symm hs)
        · exact absurd e (Ne.symm hbd')
        rcases capMove_capOpt hy1 _ _ _ h2 with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e, -⟩
        · exact absurd e (Ne.symm hbd')
        · exact Or.inl (hrel (by rw [e, hv2, h0 _ hAb _ hs2]))
        · exact absurd rfl e
  | revokeCall _ => exact absurd rfl hne0
  | deleteCall _ => exact absurd rfl hne0
  | cancelBadgedSendsCall _ => exact absurd rfl hne0

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1

set_option maxHeartbeats 4000000 in
/-- **The record across a CNode-only step** (module docstring). -/
theorem VmEptState.cnStep {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s2 s' : S} {a : A} {σ1 σ' : Fl4Spec.State Unit} {G' : MdbGhost}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s2 a σ1) (hsg : SpecGlob σ1)
    {inv : Fl4Spec.CnodeInvocation} (hne : invSlots inv ≠ [])
    (hrun : (Fl4Spec.invokeCnode (Z := Unit) inv).run σ1 = ({(.ok (), σ')}, False))
    (hF : Vs.SlotFrame2 (L := L) Z.th s2 s')
    (hsl : ∀ sl ∈ invSlots inv, ∃ p r, sl.1 = p.bv ∧ Z.th p = some (.cnode r) ∧ sl.2.length = r)
    (hcap : ∀ y, IsSlot Z.th y → (∀ sl ∈ invSlots inv, y ≠ cslotAddr sl) → capV (L.mem s') y = capV (L.mem s2) y)
    (hCK : CoverKept Z.th (L.mem s2) (L.mem s')) (hUK : UtKept Z.th (L.mem s2) (L.mem s'))
    (hCR : CRel Z.th (L.mem s') σ' G') (hFI : FinInv Z.th (L.mem s') σ' G') (hMO : MdbOKV (L.ksb s2) (L.mem s') G')
    (hTK : TypedKept Z.th (L.mem s2) (L.mem s')) (hDl : DelInv Z.th (L.mem s2) → DelInv Z.th (L.mem s'))
    (hDLs : ∀ sl ∈ invSlots inv, ∃ p, sl.1 = p.bv ∧ DestLive Z.th (L.mem s2) (L.ksb s2) p)
    (hUS : UtSrc Z.th (L.mem s2) (L.mem s') σ1 σ') (hVT : Vs.VsSlotsT Z.th (L.mem s2) (L.mem s'))
    (hLW : CnLive (L.mem s2) (L.mem s') (invSlots inv))
    (hNS : ∀ sl ∈ invSlots inv, capV (L.mem s') (cslotAddr sl) = .Null → NullSrc inv sl)
    (hVK : Vs.VsKeep Z.th Z.th (L.mem s2) (L.mem s'))
    (hV : CnVtx Z.th (L.mem s2) (L.mem s')) (hmS : MdbStep (L.mem s2) Z.G (L.mem s') G') :
    ∃ (Ac' : Set U64) (Lst' : U64 → List U64),
      VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D s' a σ' := by
  have B := J.1.1
  have hP := B.xtop.rel.1
  obtain ⟨hcn, hkc, horig, hw, hT, hkz, hW, hoW, hNO⟩ :=
    cnTrace_facts hP B.xtop.rel.2.1.1 hne hrun hF hsl hcap hDLs hNS
  obtain ⟨Ac', Lst', B', -⟩ := B.cslotB (B.zNoBlk hsg) hcn hkc hUK hw hCR hFI hMO (fun t ht => hT t ht 1 (by decide))
    hkz _ hW hcap hoW hVT hLW hNO hVK (fun hX' => B.cnCs arI hcn hkc hCK hUK horig hw hFI hMO hkz hTK
      (fun t ht => hT t ht 3 (by decide)) hDl _ hW hcap hoW hUS hX')
  have hw' : P1.WritesIn st s2 s' (Sched.SlotWd Z.th) :=
    ⟨hw.1, hw.2.1, fun b hb hn => hw.2.2 b hb fun h => hn (Sched.slotSpan_wd hP hb h)⟩
  refine ⟨Ac', Lst', J.ofCn B' hw' hV hmS (fun t ht => Or.inr (Or.inr ⟨ht, ?_⟩)) hcn⟩
  have hc5 : cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 5) = slotOf t 5 := by
    show slotAddr t.bv (Fl4Spec.ofBl _) = _
    rw [slotAddr_ofBl, tcbCnodeIndex_blVal 5 (by decide)]
  have h5 := hT t ht 5 (by decide)
  rw [capAt_capV, capAt_capV] at h5
  rw [hc5]; exact eq_of_ok_eq h5

/-! ## The post of every CNode label at the record (ruling item 3) -/

/-- **Normal completion at the record** (module docstring): `VmEptState` and `MRV`. -/
abbrev VEAll (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop) (Z : XSets) (H : P1.Heap)
    (Cs : Set U64) (s : S) (a : A) (σ : Fl4Spec.State Unit) (G : MdbGhost) : Prop :=
  (∃ (V X : Set U64) (XL : U64 → Nat) (Vv : XVs) (Ac : Set U64) (Lst : U64 → List U64) (D : Set U64),
    VmEptState (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) ∧ MRV MR a σ

/-- **After a preemption** (module docstring): `VmEptPre`. -/
abbrev VEPre (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop) (s : S) (a : A)
    (σ : Fl4Spec.State Unit) (_G : MdbGhost) : Prop :=
  ∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR s a σ

/-- **The post of a CNode label at FL4's dispatcher at the record, without `PPR0`** (module docstring). -/
def CnAllPostVE (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop) (Z : XSets) (H : P1.Heap)
    (Cs : Set U64) (σ : Fl4Spec.State Unit) (m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV) (s : S)
    (a : A) (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e e', res = (.Err e, s, a) ∧ ErrRel e e' ∧ m.run σ = ({(.error e', σ)}, False)) ∨
  (∃ (inv : Fl4Spec.CnodeInvocation) (σ1 : Fl4Spec.State Unit), DecOut m σ (.base (.invokeCNode inv)) ∧
    Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ ∃ σ' G',
      ((res.1 = .Ok () ∧ (.ok (), σ') ∈ ((Fl4Spec.invokeCnodeVF (Z := Unit) inv).run σ1).1) ∨
        (res.1 = .Err .Preempted ∧ (.error (), σ') ∈ ((Fl4Spec.invokeCnodeVF (Z := Unit) inv).run σ1).1)) ∧
      CRel Z.th (L.mem res.2.1) σ' G' ∧
      WPost (VEAll (L := L) arI AR MR Z H Cs) (VEPre (L := L) arI AR MR) res.1 res.2.1 res.2.2 σ' G')

/-- **Revoke / Delete's post gives `CnAllPostVE`** (module docstring: `PPR0` and the loop's facts dropped). -/
theorem CnInvPostVE.toAll {Z : XSets} {H : P1.Heap} {Cs : Set U64} {kb : U64} {σ : Fl4Spec.State Unit}
    {m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV} {s : S} {a : A} {res : core.result.Result Unit error.Exc × S × A}
    (h : CnInvPostVE (L := L) arI AR MR Z H Cs kb σ m s a res) : CnAllPostVE (L := L) arI AR MR Z H Cs σ m s a res :=
  h.imp id fun ⟨inv, σ1, h1, h2, σ', G', h3, h4, h5⟩ => ⟨inv, σ1, h1, h2, σ', G', h3, h4,
    h5.mono (fun ⟨⟨V, X, XL, Vv, Ac, Lst, D, J, _⟩, hm⟩ => ⟨⟨V, X, XL, Vv, Ac, Lst, D, J.st⟩, hm⟩) (fun h => h.2)⟩

set_option maxHeartbeats 4000000 in
/-- **A copy, mint, move, mutate or rotate's outcome at the record** (module docstring). -/
theorem cnCpPost (hM : MachPlatC arI MR) {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) (hsg : SpecGlob σ)
    (hmv : MRV MR a σ) {ct : U64} (hct : sched.cur_thread st s = ok ct)
    {m : Fl4Spec.SEMonad Unit Fl4Spec.CnodeInvocation}
    (hdm : ∀ inv, ((.ok inv, σ) : Except Fl4Spec.SyscallError Fl4Spec.CnodeInvocation × Fl4Spec.State Unit) ∈
      (m.run σ).1 → CnDecOK σ inv)
    {root : capability.Cap} (hroot : ∃ y, IsSlot Z.th y ∧ capV (L.mem s) y = root)
    {res : core.result.Result Unit error.Exc × S × A}
    (hq : InvPost (L := L) Z.th σ Z.G m s (res.1, res.2.1) (CnTrace (L := L) Z.th ct σ root s) ∧ res.2.2 = a) :
    CnAllPostVE (L := L) arI AR MR Z H Cs σ
      (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeCNode m))
      s a res := by
  obtain ⟨r, s', a'⟩ := res
  obtain ⟨hq, rfl⟩ := hq
  cases r with
  | Err e =>
    obtain ⟨rfl, e', h1, h2⟩ := hq
    exact Or.inl ⟨e, e', rfl, Or.inl h2, run_liftME_err (run_liftME_err h1)⟩
  | Ok u =>
    obtain ⟨inv, hrun, σ1, hst, σ', G', hrunI, hR', hV', hM', hC', hI', hFI', hSt, s2, hne, hs2, hF, hsl, hcap, hDI,
      hTK, hDLs, hUS, hVT, hVK, ⟨hCK, hUK⟩, hLW, hNSr⟩ := hq
    have B := J.1.1
    obtain rfl : ct = L.curW s := (eq_of_ok_eq ((cur_thread_eq (L := L) s).symm.trans hct)).symm
    obtain ⟨s2', σ2, Lst1, x, -, -, hs2', hst2, J1, -, hSS, hks, -⟩ := J.restartK hni
    obtain rfl : s2 = s2' := eq_of_ok_eq (hs2.symm.trans hs2')
    obtain rfl : σ1 = σ2 := by
      have h := hst2.symm.trans hst
      simp only [Prod.mk.injEq, Set.singleton_eq_singleton_iff, true_and, and_true] at h
      exact h.symm
    obtain ⟨hV, hms⟩ := cnVtx_inv B.xtop.rel.1 B.xtop.rel.2.1.1 hSS J1.1.1.xtop.rel.2.1.1 hR' hne
      (hdm inv (by rw [hrun]; rfl)) hrunI hsl hcap
    have hmS2 : MdbStep (L.mem s2) Z.G (L.mem s') G' :=
      MdbStep.same_left J1.1.1.mdbL (fun y hy => let ⟨a1, a2, a3, a4⟩ := hSS y hy; ⟨a1.symm, a2.symm, a3.symm, a4.symm⟩)
        hSt
    obtain ⟨Ac', Lst', J'⟩ := J1.cnStep arI (SpecGlob.sts (mem_of_single hst) hsg) hne hrunI hF hsl hcap hCK hUK
      ⟨hR', hV', hM', hC', hI'⟩ hFI' (by rw [hks]; exact hSt.okv B.xtop.rel.2.2.2.2.1) hTK hDI
      (by rw [hks]; exact hDLs hroot) (hUS σ1 σ' hst hrunI) hVT hLW hNSr hVK hV hmS2
    refine Or.inr ⟨inv, σ1, DecOut.of_eq (run_liftME_ok (run_liftME_ok hrun)), hst, σ', G', Or.inl ⟨rfl, ?_⟩,
      ⟨hR', hV', hM', hC', hI'⟩, ?_⟩
    · have hx : ((.ok (), σ') : Except Unit Unit × Fl4Spec.State Unit) ∈
          ((Fl4Spec.invokeCnode (Z := Unit) inv).run σ1).1 := by rw [hrunI]; rfl
      cases inv with
      | insertCall _ _ _ => exact hx
      | moveCall _ _ _ => exact hx
      | rotateCall _ _ _ _ _ => exact hx
      | revokeCall _ => exact absurd rfl hne
      | deleteCall _ => exact absurd rfl hne
      | cancelBadgedSendsCall _ => exact absurd rfl hne
    · rw [WPost_ok]
      exact ⟨⟨V, X, XL, Z.vs, Ac', Lst', D, J'⟩,
        mrv_keepC hM (mrv_keepC hM hmv (MachT.mtk_setThreadState' _ _ σ ((), σ1) (mem_of_single hst))) hms⟩

set_option maxHeartbeats 4000000 in
/-- **Copy / Mint / Move / Mutate / Rotate through FL4's dispatcher at `VmEptState`** (module docstring): labels
28–32 on an invoked `CNode` cap of a slot of the typed heap. -/
theorem VmEptState.cnodeDecodeCp (hM : MachPlatC arI MR) {V X : Set U64} {XL : U64 → Nat} {Z : XSets}
    {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) (hsg : SpecGlob σ)
    (hmv : MRV MR a σ)
    (lbl : U64) (hl : 28 ≤ lbl.val ∧ lbl.val ≤ 32) (slbl : Fl4Spec.Data)
    (hlbl : Fl4Spec.genInvocationType slbl = cnodeLabelOf lbl)
    (length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (sl : Fl4Spec.CslotPtr) (hAs : AbsSlot Z.th sl) (p r gs g : U64)
    (hsc : capV (L.mem s) (cslotAddr sl) = .CNode p r gs g)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (x0 x1 : U64)
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (hex : ExtraRel2 Z.th (L.mem s) x0 x1 (excaps.map Prod.fst))
    (blk call don fp : Bool) (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef) :
    syscall.decode_invocation st arI s a lbl length (cslotAddr sl) (.CNode p r gs g) blk call don fp buf extra
      ⦃ res => CnAllPostVE (L := L) arI AR MR Z H Cs σ
        (Fl4Spec.fl4DecodeInvocationV fp slbl (args.map UScalar.bv) ci sl (absCap (.CNode p r gs g)) excaps buffer)
        s a res ⦄ := by
  have hX := J.1.1.xtop
  obtain ⟨hwf, hcv⟩ := slot_cap_wf hX hAs hsc
  obtain ⟨⟨hR, hV, hMl, hCd, hI⟩, hFI⟩ := And.intro hX.rel.2.1 hX.rel.2.2.1
  obtain ⟨hcur, -⟩ := J.1.1.curEq hct
  have htcb := (hX.curTcb hcur).1
  have hdm : ∀ inv, ((.ok inv, σ) : Except Fl4Spec.SyscallError Fl4Spec.CnodeInvocation × Fl4Spec.State Unit) ∈
      ((Fl4Spec.decodeCnodeInvocation (Z := Unit) slbl (args.map UScalar.bv) (absCap (.CNode p r gs g))
        (excaps.map Prod.fst)).run σ).1 → CnDecOK σ inv :=
    fun inv h => (rk_decodeCnode σ _ _ _ _ _ h).2 inv rfl
  have hroot : ∃ y, IsSlot Z.th y ∧ capV (L.mem s) y = .CNode p r gs g := ⟨_, hAs.isSlot, hsc⟩
  unfold syscall.decode_invocation
  rw [hct]; simp only [bind_ok]
  cases fp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hcp : 28 ≤ lbl.val ∧ lbl.val ≤ 31
    · exact WP.spec_mono (cnode_copy_refines arI Z.th s a σ Z.G hR hV hX.rel.1 hMl hCd lbl slbl hlbl hcp length buf
        ct hct args hlen hargs _ _ ⟨hwf, rfl⟩ hcv extra x0 hx0 _ hex.one hI hFI J.1.1.kern.act hcur htcb)
        fun res h => cnCpPost arI hM J hni hsg hmv hct hdm hroot h
    · have e : lbl = fl4_abi.label.CNodeRotate := UScalar.eq_of_val_eq (by rw [lbl_rotate_val]; omega)
      subst e
      exact WP.spec_mono (cnode_rotate_refines arI Z.th s a σ Z.G hR hV hX.rel.1 hMl hCd slbl
        (by rw [hlbl]; simp [cnodeLabelOf]) length buf ct hct args hlen hargs _ _ ⟨hwf, rfl⟩ hcv extra x0 x1 hx0 hx1 _
        hex hI hFI J.1.1.kern.act hcur htcb) fun res h => cnCpPost arI hM J hni hsg hmv hct hdm hroot h
  · simp only [↓reduceIte]
    rw [WP.spec_ok]
    exact Or.inl ⟨_, _, rfl, Or.inr ⟨0#u64, rfl, rfl⟩, run_liftME_err rfl⟩

end

end

end Fl4Proofs.P3
