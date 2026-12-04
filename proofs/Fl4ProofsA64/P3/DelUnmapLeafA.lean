/-
P3 (AArch64, delete hooks W1): **the final page-table unmap with what the deletion loop reads**.
`P3/FinVsXA`'s `fin_ptJXA` leaves FL4's flush and the written word unnamed. **`unmap_pt_leafA`** (every root kind)
gives, at FL4's returned state and arch state, a spec outcome `σ'` of the finaliser with `JAtZAX`, `VsSpecA`, `ClrA`
(only entries invalidated), and the written word as entry `i` of a table page of the relation (or nothing written).

* **`OutRA R`**: every outcome of a spec operation is `R`-related to its start (`R` a preorder), closed under the
  monad operations; **`unmapPageTable_clrA`** / **`extSlot_clrA`**.

Named premises: `ArchKeepsA` [P], `S2IpaE` [P] (as the unmap tops). Decode-site hypotheses: `TabOffA`,
`ExtTabOffA`, `OffAsE`. New module.
-/
import Fl4ProofsA64.P3.DelZeroKeepA
import Fl4ProofsA64.P3.FinVsXA
import Fl4ProofsA64.P3.VsMapJA
import Fl4ProofsA64.P3.VsTabJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64

noncomputable section

theorem ClrA.trans {σ1 σ2 σ3 : State Unit} (h1 : ClrA σ1 σ2) (h2 : ClrA σ2 σ3) : ClrA σ1 σ3 := by
  intro p
  rcases h1 p with k1 | ⟨t, t', e0, e1, ty, en⟩ | ⟨es, es', e0, e1, en⟩ | ⟨l, l', e0, e1, en⟩
  · have := h2 p
    rw [k1] at this
    exact this
  · obtain ⟨t'', e2, ty2, en2⟩ := h2.pt e1
    refine Or.inr (Or.inl ⟨t, t'', e0, e2, ty2.trans ty, fun i => ?_⟩)
    rcases en2 i with q | q
    · rw [q]; exact en i
    · exact Or.inr q
  · obtain ⟨es'', e2, en2⟩ := h2.s2 e1
    refine Or.inr (Or.inr (Or.inl ⟨es, es'', e0, e2, fun i => ?_⟩))
    rcases en2 i with q | q
    · rw [q]; exact en i
    · exact Or.inr q
  · obtain ⟨l'', e2, en2⟩ := h2.hv e1
    refine Or.inr (Or.inr (Or.inr ⟨l, l'', e0, e2, fun i => ?_⟩))
    rcases en2 i with q | q
    · rw [q]; exact en i
    · exact Or.inr q

/-! ## Outcomes related to the start -/

def OutRA (R : State Unit → State Unit → Prop) {α : Type} (m : NonDet (State Unit) α) : Prop :=
  ∀ σ r, r ∈ (m σ).1 → R σ r.2

section out
variable {R : State Unit → State Unit → Prop} {α β ε : Type}

theorem OutRA.bind (T : ∀ {a b c}, R a b → R b c → R a c) {m : NonDet (State Unit) α}
    {f : α → NonDet (State Unit) β} (hm : OutRA R m) (hf : ∀ a, OutRA R (f a)) : OutRA R (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := hr
  exact T (hm σ x hx) (hf x.1 x.2 r hr)

theorem OutRA.one (F : ∀ a, R a a) {m : NonDet (State Unit) α} (h : ∀ σ, ∃ v, m σ = ({(v, σ)}, False)) :
    OutRA R m := fun σ r hr => by
  obtain ⟨v, e⟩ := h σ
  rw [e] at hr
  obtain rfl : r = (v, σ) := hr
  exact F σ

theorem OutRA.assertOpt (F : ∀ a, R a a) (o : Option α) : OutRA R (NonDet.assertOpt o : NonDet (State Unit) α) := by
  cases o with
  | none => exact fun _ _ h => absurd h (Set.notMem_empty _)
  | some a => exact OutRA.one F fun _ => ⟨a, rfl⟩

theorem OutRA.ebind (T : ∀ {a b c}, R a b → R b c → R a c) {m : NonDetE (State Unit) ε α}
    {f : α → NonDetE (State Unit) ε β} (hm : OutRA R m.run) (hf : ∀ a, OutRA R (f a).run) :
    OutRA R (m >>= f).run := fun σ r hr => by
  obtain ⟨⟨e | a, σ1⟩, hx, hr⟩ := hr
  · obtain rfl : r = (.error e, σ1) := hr
    exact hm σ _ hx
  · exact T (hm σ _ hx) (hf a σ1 r hr)

theorem OutRA.liftE {m : NonDet (State Unit) α} (hm : OutRA R m) : OutRA R (NonDetE.liftE (ε := ε) m).run :=
  fun σ r hr => by
    obtain ⟨x, hx, hr⟩ := hr
    obtain rfl : r = (.ok x.1, x.2) := hr
    exact hm σ x hx

theorem OutRA.catch (T : ∀ {a b c}, R a b → R b c → R a c) {m : NonDetE (State Unit) ε α}
    {h : ε → NonDet (State Unit) α} (hm : OutRA R m.run) (hh : ∀ e, OutRA R (h e)) :
    OutRA R (NonDetE.catch m h) := fun σ r hr => by
  obtain ⟨⟨e | a, σ1⟩, hx, hr⟩ := hr
  · exact T (hm σ _ hx) (hh e σ1 r hr)
  · obtain rfl : r = (a, σ1) := hr
    exact hm σ _ hx

end out

/-! ## `ClrA` of the unmaps -/

local notation "CT" => fun {a b c} (h1 : ClrA a b) (h2 : ClrA b c) => ClrA.trans h1 h2

theorem gets_clrA {α : Type} (g : State Unit → α) : OutRA ClrA (NonDet.gets g) :=
  OutRA.one ClrA.refl fun _ => ⟨_, rfl⟩

theorem getsThe_clrA {α : Type} (g : State Unit → Option α) : OutRA ClrA (NonDet.getsThe g) := fun σ r hr =>
  OutRA.assertOpt ClrA.refl (g σ) σ r hr

theorem throwE_clrA {α ε : Type} (e : ε) : OutRA ClrA (NonDetE.throwError e : NonDetE (State Unit) ε α).run :=
  OutRA.one ClrA.refl fun _ => ⟨_, rfl⟩

theorem retOk_clrA {α ε : Type} (a : α) : OutRA ClrA (NonDetE.returnOk a : NonDetE (State Unit) ε α).run :=
  OutRA.one ClrA.refl fun _ => ⟨_, rfl⟩

theorem unlessE_clrA {ε : Type} {P : Prop} [Decidable P] {m : NonDetE (State Unit) ε Unit} (hm : OutRA ClrA m.run) :
    OutRA ClrA (NonDetE.unlessE P m).run := by
  unfold NonDetE.unlessE
  split
  · exact OutRA.one ClrA.refl fun _ => ⟨_, rfl⟩
  · exact hm

theorem throwOpt_clrA {α ε : Type} (e : ε) (o : Option α) :
    OutRA ClrA (NonDetE.throwOpt e o : NonDetE (State Unit) ε α).run := by
  cases o with
  | none => exact OutRA.one ClrA.refl fun _ => ⟨_, rfl⟩
  | some a => exact OutRA.one ClrA.refl fun _ => ⟨_, rfl⟩

/-- Replacing one VSpace object by a `ClrObjA` successor. -/
theorem clr_updA (σ : State Unit) (p0 : ObjRef) (o : KernelObject)
    (h : ClrObjA (σ.kheap p0) (some o)) : ClrA σ { σ with kheap := Function.update σ.kheap p0 (some o) } := by
  intro p
  show ClrObjA (σ.kheap p) (Function.update σ.kheap p0 (some o) p)
  by_cases e : p = p0
  · subst e; rw [Function.update_self]; exact h
  · rw [Function.update_of_ne e]; exact Or.inl rfl

theorem clr_ptUpdA (t : PT) (idx : Word) :
    ptType (ptUpd t idx .invalidPTE) = ptType t ∧
      ∀ i, ptApply (ptUpd t idx .invalidPTE) i = ptApply t i ∨ ptApply (ptUpd t idx .invalidPTE) i = .invalidPTE := by
  cases t with
  | normalPT f =>
    refine ⟨rfl, fun i => ?_⟩
    simp only [ptUpd, ptApply, Function.update_apply]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  | vsRootPT f =>
    refine ⟨rfl, fun i => ?_⟩
    simp only [ptUpd, ptApply, Function.update_apply]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem storePte_clrA (ptT : PtType) (p : ObjRef) : OutRA ClrA (storePte (Z := Unit) ptT p .invalidPTE) := by
  have look : ∀ (b : ObjRef) (σ : State Unit) (x : PT × State Unit), x ∈ (NonDet.getsMap ptsOf b σ).1 →
      x.2 = σ ∧ ptsOf σ b = some x.1 := by
    intro b σ x hx
    obtain ⟨y, hy, hx⟩ := hx
    obtain rfl : y = (ptsOf σ, σ) := hy
    change x ∈ (NonDet.assertOpt (ptsOf σ b) σ).1 at hx
    cases e : ptsOf σ b with
    | none => rw [e] at hx; exact absurd hx (Set.notMem_empty _)
    | some t =>
      rw [e] at hx
      obtain rfl : x = (t, σ) := hx
      exact ⟨rfl, rfl⟩
  intro σ r hr
  unfold storePte setPt setObject getObject at hr
  obtain ⟨x1, ⟨-, rfl⟩, hr⟩ := hr
  obtain ⟨x2, hx2, hr⟩ := hr
  obtain rfl : x2 = (tableBase ptT p, σ) := hx2
  obtain ⟨x3, hx3, hr⟩ := hr
  obtain ⟨e3, h3⟩ := look _ _ _ hx3
  rw [e3] at hr
  have hk := ptsOf_someX h3
  obtain ⟨x4, ⟨-, rfl⟩, hr⟩ := hr
  obtain ⟨x5, hx5, hr⟩ := hr
  obtain ⟨e5, h5⟩ := look _ _ _ hx5
  rw [e5] at hr
  obtain ⟨x6, hx6, hr⟩ := hr
  have e6 : x6.2 = σ := by
    change x6 ∈ (NonDet.assertOpt (readObject (tableBase ptT p) σ) σ).1 at hx6
    cases e : readObject (tableBase ptT p) σ with
    | none => rw [e] at hx6; exact absurd hx6 (Set.notMem_empty _)
    | some o =>
      rw [e] at hx6
      obtain rfl : x6 = (o, σ) := hx6
      rfl
  rw [e6] at hr
  obtain ⟨x7, ⟨-, rfl⟩, hr⟩ := hr
  obtain ⟨x8, hx8, hr⟩ := hr
  obtain rfl : x8 = (σ, σ) := hx8
  obtain rfl : r = ((), _) := hr
  refine clr_updA σ _ _ (Or.inr (Or.inl ⟨_, _, hk, rfl, ?_⟩))
  exact clr_ptUpdA _ _

theorem doMachineOp_clrA {mop : NonDet MachineState Unit} (h : RestOnlyA mop) :
    OutRA ClrA (doMachineOp (Z := Unit) mop) := by
  intro σ r hr
  have := doMachineOp_vsA h σ r hr
  have e : r.2.kheap = σ.kheap := by
    unfold doMachineOp at hr
    obtain ⟨y, hy, hr⟩ := hr
    obtain rfl : y = (σ.machineState, σ) := hy
    obtain ⟨z, hz, hr⟩ := hr
    obtain ⟨-, ez⟩ := hz
    obtain ⟨w, hw, hr⟩ := hr
    obtain rfl : w = ((), { z.2 with machineState := z.1.2 }) := hw
    obtain rfl : r = (z.1.1, { z.2 with machineState := z.1.2 }) := hr
    show z.2.kheap = σ.kheap
    rw [ez]
  intro p
  rw [e]; exact Or.inl rfl

theorem liftOp_clrA (g : MachineRestMonad Unit) : OutRA ClrA (doMachineOp (Z := Unit) (machineOpLift g)) :=
  doMachineOp_clrA fun ms x hx => (machineOpLift_restA g ms).2.2 x hx

theorem invTlb_clrA (asid : Asid) : OutRA ClrA (invalidateTlbByAsid (Z := Unit) asid) := by
  unfold invalidateTlbByAsid loadVmid
  refine OutRA.bind CT (OutRA.bind CT (gets_clrA _) fun _ => OutRA.one ClrA.refl fun _ => ⟨_, rfl⟩) fun o => ?_
  cases o with
  | none => exact OutRA.one ClrA.refl fun _ => ⟨_, rfl⟩
  | some _ => exact liftOp_clrA _

theorem findVs_clrA (asid : Asid) : OutRA ClrA (findVspaceForAsid (Z := Unit) asid).run := by
  unfold findVspaceForAsid
  exact OutRA.ebind CT (OutRA.liftE (gets_clrA _)) fun _ => OutRA.ebind CT (OutRA.liftE (gets_clrA _)) fun o =>
    throwOpt_clrA _ o

theorem ptLookupN_clrA : ∀ (n : Nat) (level : VmLevel) (pt : ObjRef) (v : VSpaceRef) (t : ObjRef),
    OutRA ClrA (ptLookupFromLevelN (Z := Unit) n level pt v t).run
  | 0, level, pt, v, t => by
    rw [ptLookupFromLevelN]
    exact OutRA.ebind CT (unlessE_clrA (throwE_clrA _)) fun _ => throwE_clrA _
  | n + 1, level, pt, v, t => by
    rw [ptLookupFromLevelN]
    refine OutRA.ebind CT (unlessE_clrA (throwE_clrA _)) fun _ => ?_
    refine OutRA.ebind CT (retOk_clrA _) fun _ => ?_
    refine OutRA.ebind CT (OutRA.liftE (getsThe_clrA _)) fun _ => ?_
    refine OutRA.ebind CT (unlessE_clrA (throwE_clrA _)) fun _ => ?_
    refine OutRA.ebind CT (retOk_clrA _) fun ptr => ?_
    by_cases hp : ptr = t
    · rw [if_pos hp]; exact retOk_clrA _
    · rw [if_neg hp]; exact ptLookupN_clrA n _ _ _ _

/-- **l4v's `unmap_page_table` only invalidates an entry.** -/
theorem unmapPageTable_clrA (asid : Asid) (v : VSpaceRef) (pt : ObjRef) :
    OutRA ClrA (unmapPageTable (Z := Unit) asid v pt) := by
  unfold unmapPageTable ptLookupFromLevel
  refine OutRA.catch CT ?_ fun _ => OutRA.one ClrA.refl fun _ => ⟨_, rfl⟩
  refine OutRA.ebind CT (findVs_clrA _) fun _ => ?_
  refine OutRA.ebind CT (ptLookupN_clrA _ _ _ _ _) fun x => ?_
  obtain ⟨slot, level⟩ := x
  refine OutRA.ebind CT (OutRA.liftE (storePte_clrA _ _)) fun _ => ?_
  refine OutRA.ebind CT (OutRA.liftE (liftOp_clrA _)) fun _ => ?_
  exact OutRA.liftE (invTlb_clrA _)

/-- **A VSpace slot's invalidation is a `VsSpecA` and `ClrA` step.** -/
theorem extSlot_clrA (σ : State Unit) (sl : ExtSlot) :
    VsSpecA σ (extSlotWriteX σ sl .invalidPTE) ∧ ClrA σ (extSlotWriteX σ sl .invalidPTE) := by
  have upd : ∀ (p0 : ObjRef) (a a' : ArchKernelObj), σ.kheap p0 = some (.archObj a) →
      (∀ v, a ≠ .vcpu v) → (∀ v, a' ≠ .vcpu v) → ClrObjA (σ.kheap p0) (some (.archObj a')) →
      VsSpecA σ { σ with kheap := Function.update σ.kheap p0 (some (.archObj a')) } ∧
        ClrA σ { σ with kheap := Function.update σ.kheap p0 (some (.archObj a')) } := by
    intro p0 a a' e n n' c
    refine ⟨⟨rfl, fun p => ?_, fun _ _ h => h⟩, clr_updA σ p0 _ c⟩
    show Function.update σ.kheap p0 (some (.archObj a')) p = σ.kheap p ∨ _
    by_cases h : p = p0
    · subst h
      exact Or.inr ⟨a, a', e, Function.update_self .., n, n'⟩
    · exact Or.inl (Function.update_of_ne h ..)
  have keep : VsSpecA σ { σ with kheap := σ.kheap } ∧ ClrA σ { σ with kheap := σ.kheap } :=
    ⟨VsSpecA.refl σ, ClrA.refl σ⟩
  unfold extSlotWriteX
  cases sl with
  | root r i =>
    simp only [extSlotKhX]
    cases ho : extObjAt σ r with
    | none => exact keep
    | some o =>
      have e : σ.kheap r = some (.archObj (.ext o)) := by
        unfold extObjAt at ho
        split at ho
        · rename_i o' h
          cases ho; exact h
        · cases ho
      refine upd r (.ext o) (.ext (o.setEntry i .invalidPTE)) e (fun _ h => by cases h) (fun _ h => by cases h) ?_
      rw [e]
      cases o with
      | stage2Root es =>
        refine Or.inr (Or.inr (Or.inl ⟨es, _, rfl, rfl, fun j => ?_⟩))
        try dsimp only
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
      | highVSpace l =>
        refine Or.inr (Or.inr (Or.inr ⟨l, _, rfl, rfl, fun j => ?_⟩))
        try dsimp only
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
  | pt p =>
    simp only [extSlotKhX]
    split
    · rename_i t e
      refine upd _ (.pageTable t) (.pageTable (ptUpd t (tableIndex .normalPtT p) .invalidPTE)) e
        (fun _ h => by cases h) (fun _ h => by cases h) ?_
      rw [e]
      exact Or.inr (Or.inl ⟨_, _, rfl, rfl, clr_ptUpdA _ _⟩)
    · exact keep

/-! ## The leaf -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- A flush keeps the arch relation. -/
theorem flushE_arKeepA {ar : machine.Arch A} (K : ArchKeepsA ar AR) {a : A} {fa : Result A} (h : FlushE ar a fa)
    {hw : HwRootA} (ha : AR a hw) : fa ⦃ a' => AR a' hw ⦄ := by
  rcases h with rfl | ⟨x, y, rfl⟩ | ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact (WP.spec_ok _).2 ha
  · exact K.invS2Page a hw x y ha
  · exact K.invS2Vmid a hw x ha
  · exact K.invHiPage a hw y ha
  · exact K.invHiVs a hw y ha

/-- The table page a written word lies in. -/
def VsPageA (Z : XSetsA) (p : U64) : Prop :=
  p ∈ Z.S1 ∨ p ∈ S2PgE Z.X Z.T2 ∨ ∃ y ∈ Z.Y, p = core.num.U64.wrapping_add y 4096#u64

/-- **The leaf's post** (module docstring). -/
def UnmapLeafPostA (AR : A → HwRootA → Prop) (Z : XSetsA) (m : McState) (s : S) (a : A) (σ : State Unit)
    (W : Set ((Cap × Cap) × State Unit)) (r : S × A) : Prop :=
  ∃ σ', ((Cap.nullCap, Cap.nullCap), σ') ∈ W ∧ JAtZAX (L := L) AR Z r.1 r.2 σ' m ∧ VsSpecA σ σ' ∧ ClrA σ σ' ∧
    (r = (s, a) ∧ σ' = σ ∨ ∃ p i : U64, i.val < 512 ∧ VsPageA Z p ∧ r.1 = L.wr s (peAF p i) 0#u64)

/-- **The final mapped page table cap's unmap** (module docstring). -/
theorem unmap_pt_leafA {ar : machine.Arch A} (K : ArchKeepsA ar AR) (J : JAtZAX (L := L) AR Z s a σ m)
    (hfa : ∀ w, FootA (L := L) Z s w → Aligned w) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s) (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (va pt : U64) :
    vspace.unmap_page_table st ar s a asid va pt ⦃ r => UnmapLeafPostA (L := L) AR Z m s a σ
      (fl4FinaliseCap (Z := Unit)
        (.archObjectCap (.pageTableCap (specPtr pt) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv)))) true σ).1 r ⦄ := by
  have har : AR a Z.hw := J.1.ar
  have same : ∀ W : Set ((Cap × Cap) × State Unit), ((Cap.nullCap, Cap.nullCap), σ) ∈ W →
      UnmapLeafPostA (L := L) AR Z m s a σ W (s, a) :=
    fun W h => ⟨σ, h, J, VsSpecA.refl σ, ClrA.refl σ, Or.inl ⟨rfl, rfl⟩⟩
  rcases unmap_page_tableXGE J.1.vs J.1.ext hK hT J.2.2.1.obj hIpa h16 va pt with
    ⟨-, hF, hU⟩ | ⟨k, fk, -, hk, hF, hU⟩
  · rw [hF]
    obtain ⟨-, hm⟩ := finRetA (unmapPageTable (Z := Unit) (BitVec.ofNat 16 asid.val) va.bv (specPtr pt))
      (Cap.nullCap, Cap.nullCap) σ
    rcases UnmapRelA.extE J.1.vs J.1.ext hU with
      ⟨hu, hW⟩ | ⟨slot, ⟨p, hp, i, hi, rfl⟩, hu, ⟨-, ⟨x0, hx0⟩, h3⟩, h4⟩
    · rw [hu, WP.spec_ok]
      exact same _ ((hm _).2 ⟨((), σ), by rw [hW]; rfl, rfl⟩)
    · rw [hu]
      refine WP.spec_bind (K.invAsid a Z.hw asid har) fun a1 h1 => (WP.spec_ok _).2 ?_
      have J' := (J.of_s1ClearA hfa hTO hp hi (unmapPageTable_kmA _ _ _ σ x0 hx0) (h3 x0 hx0).2 (h3 x0 hx0).1
        (h4 x0 hx0)).of_arA h1
      exact ⟨x0.2, (hm _).2 ⟨x0, hx0, rfl⟩, J', unmapPageTable_vsA _ _ _ σ x0 hx0,
        unmapPageTable_clrA _ _ _ σ x0 hx0, Or.inr ⟨p, i, hi, Or.inl hp, rfl⟩⟩
  · rw [hF]
    rw [extUnmapTable_runX] at hU
    have cs : VsSpecA σ (extUnmapTableStX σ k (BitVec.ofNat 16 asid.val) va.bv (specPtr pt)) ∧
        ClrA σ (extUnmapTableStX σ k (BitVec.ofNat 16 asid.val) va.bv (specPtr pt)) := by
      unfold extUnmapTableStX
      split
      · exact extSlot_clrA σ _
      · exact ⟨VsSpecA.refl σ, ClrA.refl σ⟩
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
