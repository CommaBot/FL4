/-
P3 (AArch64, delete hooks W1): **the mapped frame's unmap with what the deletion loop reads**, the Frame sibling of
`P3/DelUnmapLeafA`.

* **`VcA`** (`VsSpecA ∧ ClrA`) along every outcome of the spec's finalisation of a mapped frame cap
  (**`fl4FinaliseCap_frame_vcA`**), and its independence of `final` (**`fl4FinaliseCap_frame_indepA`**).
* **`unmap_frame_leafA`**: FL4's `ept::unmap` / `vspace::unmap_page`, every root kind, with `UnmapLeafPostA`.

Named premises: `ArchKeepsA` [P], `S2IpaE` [P]. Decode-site hypotheses: `TabOffA`, `ExtTabOffA`, `OffAsE`. New module.
-/
import Fl4ProofsA64.P3.DelUnmapLeafA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64

noncomputable section

/-- A VSpace spec step that only invalidates entries. -/
def VcA (σ σ' : State Unit) : Prop := VsSpecA σ σ' ∧ ClrA σ σ'

theorem VcA.refl (σ : State Unit) : VcA σ σ := ⟨VsSpecA.refl σ, ClrA.refl σ⟩

theorem VcA.trans {σ1 σ2 σ3 : State Unit} (h1 : VcA σ1 σ2) (h2 : VcA σ2 σ3) : VcA σ1 σ3 :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

local notation "VT" => fun {a b c} (h1 : VcA a b) (h2 : VcA b c) => VcA.trans h1 h2

theorem ro_vcA {α : Type} {m : NonDet (State Unit) α} (h : ∀ σ, ∃ v, m σ = ({(v, σ)}, False)) : OutRA VcA m :=
  OutRA.one VcA.refl h

theorem gets_vcA {α : Type} (g : State Unit → α) : OutRA VcA (NonDet.gets g) := ro_vcA fun _ => ⟨_, rfl⟩

theorem getsThe_vcA {α : Type} (g : State Unit → Option α) : OutRA VcA (NonDet.getsThe g) := fun σ r hr =>
  OutRA.assertOpt VcA.refl (g σ) σ r hr

theorem getsMap_vcA {α γ : Type} (g : State Unit → γ → Option α) (p : γ) : OutRA VcA (NonDet.getsMap g p) :=
  OutRA.bind VT (gets_vcA g) fun x => OutRA.assertOpt VcA.refl (x p)

theorem throwE_vcA {α ε : Type} (e : ε) : OutRA VcA (NonDetE.throwError e : NonDetE (State Unit) ε α).run :=
  ro_vcA fun _ => ⟨_, rfl⟩

theorem unlessE_vcA {ε : Type} {P : Prop} [Decidable P] {m : NonDetE (State Unit) ε Unit} (hm : OutRA VcA m.run) :
    OutRA VcA (NonDetE.unlessE P m).run := by
  unfold NonDetE.unlessE
  split
  · exact ro_vcA fun _ => ⟨_, rfl⟩
  · exact hm

theorem storePte_vcA (ptT : PtType) (p : ObjRef) : OutRA VcA (storePte (Z := Unit) ptT p .invalidPTE) :=
  fun σ r hr => ⟨storePte_vsA _ _ _ σ r hr, storePte_clrA _ _ σ r hr⟩

theorem liftOp_vcA (g : MachineRestMonad Unit) : OutRA VcA (doMachineOp (Z := Unit) (machineOpLift g)) :=
  fun σ r hr => ⟨liftOp_vsA g σ r hr, liftOp_clrA g σ r hr⟩

theorem invTlbVa_vcA (asid : Asid) (v : VSpaceRef) : OutRA VcA (invalidateTlbByAsidVa (Z := Unit) asid v) := by
  unfold invalidateTlbByAsidVa loadVmid
  refine OutRA.bind VT (OutRA.bind VT (gets_vcA _) fun _ => ro_vcA fun _ => ⟨_, rfl⟩) fun o => ?_
  cases o with
  | none => exact ro_vcA fun _ => ⟨_, rfl⟩
  | some _ => exact liftOp_vcA _

theorem findVs_vcA (asid : Asid) : OutRA VcA (findVspaceForAsid (Z := Unit) asid).run :=
  fun σ r hr => ⟨findVs_vsA asid σ r hr, findVs_clrA asid σ r hr⟩

/-- **l4v's `unmap_page` only invalidates an entry.** -/
theorem unmapPage_vcA (sz : VMPageSize) (asid : Asid) (v : VSpaceRef) (p : ObjRef) :
    OutRA VcA (unmapPage (Z := Unit) sz asid v p) := by
  unfold unmapPage
  refine OutRA.catch VT ?_ fun _ => ro_vcA fun _ => ⟨_, rfl⟩
  refine OutRA.ebind VT (findVs_vcA _) fun _ => ?_
  refine OutRA.ebind VT (OutRA.liftE (getsThe_vcA _)) fun x => ?_
  obtain ⟨lev, slot⟩ := x
  refine OutRA.ebind VT (unlessE_vcA (throwE_vcA _)) fun _ => ?_
  refine OutRA.ebind VT (OutRA.liftE (getsMap_vcA _ _)) fun _ => ?_
  refine OutRA.ebind VT (unlessE_vcA (throwE_vcA _)) fun _ => ?_
  refine OutRA.ebind VT (OutRA.liftE (storePte_vcA _ _)) fun _ => ?_
  refine OutRA.ebind VT (OutRA.liftE (liftOp_vcA _)) fun _ => ?_
  exact OutRA.liftE (invTlbVa_vcA _ _)

theorem extUnmapPage_vcA (k : ExtRootKind) (sz : VMPageSize) (asid : Asid) (va : VSpaceRef) (p : ObjRef) :
    OutRA VcA (extUnmapPage (Z := Unit) k sz asid va p) := by
  intro σ r hr
  rw [extUnmapPage_runX] at hr
  obtain rfl : r = ((), extUnmapPageStX σ k sz asid va p) := hr
  show VcA σ (extUnmapPageStX σ k sz asid va p)
  unfold extUnmapPageStX
  split
  · exact extSlot_clrA σ _
  · exact VcA.refl σ

/-- **Every outcome of the finalisation of a mapped frame cap is a `VcA` step.** -/
theorem fl4FinaliseCap_frame_vcA (isEpt : Bool) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool)
    (asid : Asid) (va : VSpaceRef) (final : Bool) :
    OutRA VcA (fl4FinaliseCap (Z := Unit)
      (.archObjectCap (absFrameE isEpt p R sz dev (some (asid, va)))) final) := by
  have ret : ∀ x : Cap × Cap, OutRA VcA (pure x : SMonad Unit (Cap × Cap)) := fun _ => ro_vcA fun _ => ⟨_, rfl⟩
  have base : OutRA VcA (finaliseCap (Z := Unit) (.archObjectCap (.frameCap p R sz dev (some (asid, va)))) final) := by
    have h : OutRA VcA (archFinaliseCap (Z := Unit) (.frameCap p R sz dev (some (asid, va))) final) := by
      unfold archFinaliseCap
      cases final <;> exact OutRA.bind VT (unmapPage_vcA _ _ _ _) fun _ => ret _
    simp only [finaliseCap]
    first
      | exact h
      | exact OutRA.bind VT h fun _ => ret _
  cases isEpt with
  | true =>
    simp only [absFrameE, ↓reduceIte, fl4FinaliseCap]
    exact OutRA.bind VT (extUnmapPage_vcA _ _ _ _ _) fun _ => ret _
  | false =>
    simp only [absFrameE, Bool.false_eq_true, ↓reduceIte, fl4FinaliseCap]
    unfold extKindOfAsid
    refine OutRA.bind VT (OutRA.bind VT (gets_vcA _) fun _ => ?_) fun k => ?_
    · split <;> exact ro_vcA fun _ => ⟨_, rfl⟩
    · cases k with
      | none => exact base
      | some k =>
        cases k with
        | high => exact OutRA.bind VT (extUnmapPage_vcA _ _ _ _ _) fun _ => ret _
        | stage1 => exact ret _
        | stage2 => exact ret _

theorem fl4FinaliseCap_frame_indepA (isEpt : Bool) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool)
    (md : Option (Asid × VSpaceRef)) (d f : Bool) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (absFrameE isEpt p R sz dev md)) d =
      fl4FinaliseCap (Z := Unit) (.archObjectCap (absFrameE isEpt p R sz dev md)) f := by
  rcases md with _ | ⟨asid, va⟩ <;> cases isEpt <;> cases d <;> cases f <;> rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **A mapped frame cap's unmap, every root kind** (module docstring). -/
theorem unmap_frame_leafA {ar : machine.Arch A} (K : ArchKeepsA ar AR) (J : JAtZAX (L := L) AR Z s a σ m)
    (hfa : ∀ w, FootA (L := L) Z s w → Aligned w) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s) (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (sz : capability.FrameSize) (va pptr : U64)
    (isEpt : Bool) (hVa : isEpt = false → VaOkE va) (Rt : CapRights) (dev final : Bool) :
    (if isEpt then (do let i ← capability.FrameSize.bits sz; ept.unmap st ar s a asid va pptr i false)
      else vspace.unmap_page st ar s a sz asid va pptr)
    ⦃ r => UnmapLeafPostA (L := L) AR Z m s a σ
      (fl4FinaliseCap (Z := Unit) (.archObjectCap (absFrameE isEpt (specPtr pptr) Rt (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ).1 r ⦄ := by
  have har : AR a Z.hw := J.1.ar
  have same : ∀ W : Set ((Cap × Cap) × State Unit), ((Cap.nullCap, Cap.nullCap), σ) ∈ W →
      UnmapLeafPostA (L := L) AR Z m s a σ W (s, a) :=
    fun W h => ⟨σ, h, J, VsSpecA.refl σ, ClrA.refl σ, Or.inl ⟨rfl, rfl⟩⟩
  have vc := fl4FinaliseCap_frame_vcA isEpt (specPtr pptr) Rt (frameSizeOfA sz) dev
    (BitVec.ofNat 16 asid.val) va.bv final
  rcases unmap_frameXGE J.1.vs J.1.ext hK hT J.2.2.1.obj hIpa h16 sz va pptr isEpt hVa Rt dev final with
    ⟨rfl, -, hF, hU⟩ | ⟨σ1, fk, hk, hF, hU⟩
  · rw [if_neg Bool.false_ne_true]
    rw [hF]
    obtain ⟨-, hm⟩ := finRetA (unmapPage (Z := Unit) (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr))
      (Cap.nullCap, Cap.nullCap) σ
    rcases UnmapRelA.extE J.1.vs J.1.ext hU with
      ⟨hu, hW⟩ | ⟨slot, ⟨p, hp, i, hi, rfl⟩, hu, ⟨-, ⟨x0, hx0⟩, h3⟩, h4⟩
    · rw [hu, WP.spec_ok]
      exact same _ ((hm _).2 ⟨((), σ), by rw [hW]; rfl, rfl⟩)
    · rw [hu]
      refine WP.spec_bind (K.invPage a Z.hw asid va har) fun a1 h1 => (WP.spec_ok _).2 ?_
      have J' := (J.of_s1ClearA hfa hTO hp hi (unmapPage_kmA _ _ _ _ σ x0 hx0) (h3 x0 hx0).2 (h3 x0 hx0).1
        (h4 x0 hx0)).of_arA h1
      have step := unmapPage_vcA _ _ _ _ σ x0 hx0
      exact ⟨x0.2, (hm _).2 ⟨x0, hx0, rfl⟩, J', step.1, step.2, Or.inr ⟨p, i, hi, Or.inl hp, rfl⟩⟩
  · rw [hF]
    have cs : VcA σ σ1 := vc σ ((Cap.nullCap, Cap.nullCap), σ1) (by rw [hF]; rfl)
    rcases hU with ⟨hu, hW⟩ | ⟨slot, σ', hu, hW, hR, hE, hw⟩
    · have e := congrArg Prod.fst hW
      simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at e
      rw [hu, WP.spec_ok]
      exact same _ (by rw [e]; rfl)
    · have e := congrArg Prod.fst hW
      simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at e
      subst e
      obtain ⟨fa, hfl, hfk⟩ := hk (L.wr s slot 0#u64)
      rw [hu, hfk]
      refine WP.spec_bind (flushE_arKeepA K hfl har) fun a1 h1 => (WP.spec_ok _).2 ?_
      refine ⟨_, rfl, (J.of_extClearA hfa hTO hEO hw hR hE).of_arA h1, cs.1, cs.2, Or.inr ?_⟩
      obtain ⟨⟨q, j, hj, rfl, -, hq⟩, -⟩ := hw
      refine ⟨q, j, hj, ?_, rfl⟩
      rcases hq with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h

end

end

end Fl4ProofsA64.P3
