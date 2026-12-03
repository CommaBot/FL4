/-
P3 (AArch64, merge line, D8 step 5 (ii)): **l4v's `unmap_page` is a `VsSpecA` step** (given the Stage-1 relation).

`OutKmA` (`P3/FinVsJA`) shows an unmap changes only the heap and the machine state; the record's VSpace-write step
`VsSpecA` (`P3/Stage3VsWriteA`) also needs the machine state to change only in its opaque part, and the heap only by
replacing arch objects by arch objects. Here:

* **`OutQ Q m`** and its combinators: every outcome of `m` is `Q`-related to its start (a relation-generic copy of
  `OutKmA`'s, for a reflexive transitive `Q`).
* **`QvA`**: heap free, the machine state's opaque part and the three VMID fields of the arch state free
  (`VmA` after the heap); **`unmapPage_qvA`** (and `unmapPageTable_qvA`).
* **`VsSpecA.of_qvA`**: `QvA` plus `∀ q, kheap q kept or an arch object replaced by an arch object (not a VCPU)` is
  `VsSpecA`, given that the ASID table is kept.

No named premise. New module.
-/
import Fl4ProofsA64.P3.FinVsJA
import Fl4ProofsA64.P3.Stage3VsWriteA
import Fl4ProofsA64.P3.ExtVsSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec

noncomputable section

/-- Every outcome of `m` is `Q`-related to its start. -/
def OutQ (Q : Fl4SpecA64.State Unit → Fl4SpecA64.State Unit → Prop) {α : Type}
    (m : NonDet (Fl4SpecA64.State Unit) α) : Prop :=
  ∀ σ r, r ∈ (m σ).1 → Q σ r.2

section gen
variable {Q : Fl4SpecA64.State Unit → Fl4SpecA64.State Unit → Prop} {α β ε : Type}

theorem OutQ.bind (ht : ∀ a b c, Q a b → Q b c → Q a c) {m : NonDet (Fl4SpecA64.State Unit) α}
    {f : α → NonDet (Fl4SpecA64.State Unit) β} (hm : OutQ Q m) (hf : ∀ a, OutQ Q (f a)) : OutQ Q (m >>= f) :=
  fun σ r hr => by
    obtain ⟨x, hx, hr⟩ := hr
    exact ht _ _ _ (hm σ x hx) (hf x.1 x.2 r hr)

theorem OutQ.one (hr : ∀ σ, Q σ σ) {m : NonDet (Fl4SpecA64.State Unit) α}
    (h : ∀ σ, ∃ v, m σ = ({(v, σ)}, False)) : OutQ Q m := fun σ r hr' => by
  obtain ⟨v, e⟩ := h σ
  rw [e] at hr'
  obtain rfl : r = (v, σ) := hr'
  exact hr σ

theorem OutQ.pure (hr : ∀ σ, Q σ σ) (a : α) : OutQ Q (Pure.pure a : NonDet (Fl4SpecA64.State Unit) α) :=
  OutQ.one hr fun _ => ⟨a, rfl⟩

theorem OutQ.gets (hr : ∀ σ, Q σ σ) (g : Fl4SpecA64.State Unit → α) : OutQ Q (NonDet.gets g) :=
  OutQ.one hr fun _ => ⟨_, rfl⟩

theorem OutQ.assertOpt (hr : ∀ σ, Q σ σ) (o : Option α) :
    OutQ Q (NonDet.assertOpt o : NonDet (Fl4SpecA64.State Unit) α) := by
  cases o with
  | none => exact fun _ _ h => absurd h (Set.notMem_empty _)
  | some a => exact OutQ.one hr fun _ => ⟨a, rfl⟩

theorem OutQ.getsThe (hr : ∀ σ, Q σ σ) (g : Fl4SpecA64.State Unit → Option α) : OutQ Q (NonDet.getsThe g) :=
  fun σ r hr' => OutQ.assertOpt hr (g σ) σ r hr'

theorem OutQ.getsMap (hr : ∀ σ, Q σ σ) (ht : ∀ a b c, Q a b → Q b c → Q a c) {γ : Type}
    (g : Fl4SpecA64.State Unit → γ → Option α) (p : γ) : OutQ Q (NonDet.getsMap g p) :=
  OutQ.bind ht (OutQ.gets hr g) fun x => OutQ.assertOpt hr (x p)

theorem OutQ.assert (hr : ∀ σ, Q σ σ) (P : Prop) :
    OutQ Q (NonDet.assert P : NonDet (Fl4SpecA64.State Unit) Unit) := fun σ r hr' => by
  obtain ⟨-, rfl⟩ := hr'
  exact hr σ

theorem OutQ.selectF (hr : ∀ σ, Q σ σ) (S : Set α × Prop) :
    OutQ Q (NonDet.selectF S : NonDet (Fl4SpecA64.State Unit) α) :=
  fun σ r hr' => by rw [hr'.2]; exact hr σ

theorem OutQ.getPut {g : Fl4SpecA64.State Unit → Fl4SpecA64.State Unit} (hg : ∀ σ, Q σ (g σ)) :
    OutQ Q (NonDet.get >>= fun s => NonDet.put (g s)) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := hr
  obtain rfl : x = (σ, σ) := hx
  obtain rfl : r = ((), g σ) := hr
  exact hg σ

theorem OutQ.ebind (ht : ∀ a b c, Q a b → Q b c → Q a c) {m : NonDetE (Fl4SpecA64.State Unit) ε α}
    {f : α → NonDetE (Fl4SpecA64.State Unit) ε β} (hm : OutQ Q m.run) (hf : ∀ a, OutQ Q (f a).run) :
    OutQ Q (m >>= f).run := fun σ r hr => by
  obtain ⟨⟨e | a, σ1⟩, hx, hr⟩ := hr
  · obtain rfl : r = (.error e, σ1) := hr
    exact hm σ _ hx
  · exact ht _ _ _ (hm σ _ hx) (hf a σ1 r hr)

theorem OutQ.liftE {m : NonDet (Fl4SpecA64.State Unit) α} (hm : OutQ Q m) :
    OutQ Q (NonDetE.liftE (ε := ε) m).run := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := hr
  obtain rfl : r = (.ok x.1, x.2) := hr
  exact hm σ x hx

theorem OutQ.ret (hr : ∀ σ, Q σ σ) (a : α) :
    OutQ Q (Pure.pure a : NonDetE (Fl4SpecA64.State Unit) ε α).run :=
  OutQ.one hr fun _ => ⟨_, rfl⟩

theorem OutQ.retOk (hr : ∀ σ, Q σ σ) (a : α) :
    OutQ Q (NonDetE.returnOk a : NonDetE (Fl4SpecA64.State Unit) ε α).run :=
  OutQ.one hr fun _ => ⟨_, rfl⟩

theorem OutQ.throw (hr : ∀ σ, Q σ σ) (e : ε) :
    OutQ Q (NonDetE.throwError e : NonDetE (Fl4SpecA64.State Unit) ε α).run :=
  OutQ.one hr fun _ => ⟨_, rfl⟩

theorem OutQ.unlessE (hr : ∀ σ, Q σ σ) {P : Prop} [Decidable P] {m : NonDetE (Fl4SpecA64.State Unit) ε Unit}
    (hm : OutQ Q m.run) : OutQ Q (NonDetE.unlessE P m).run := by
  unfold NonDetE.unlessE
  split
  · exact OutQ.ret hr ()
  · exact hm

theorem OutQ.catch (ht : ∀ a b c, Q a b → Q b c → Q a c) {m : NonDetE (Fl4SpecA64.State Unit) ε α}
    {h : ε → NonDet (Fl4SpecA64.State Unit) α} (hm : OutQ Q m.run) (hh : ∀ e, OutQ Q (h e)) :
    OutQ Q (NonDetE.catch m h) := fun σ r hr => by
  obtain ⟨⟨e | a, σ1⟩, hx, hr⟩ := hr
  · exact ht _ _ _ (hm σ _ hx) (hh e σ1 r hr)
  · obtain rfl : r = (a, σ1) := hr
    exact hm σ _ hx

end gen

/-! ## The relation -/

/-- **Heap free; the machine's opaque part and the VMID fields free** (module docstring). -/
def QvA (σ σ' : Fl4SpecA64.State Unit) : Prop := VmA { σ with kheap := σ'.kheap } σ'

theorem QvA.refl (σ : Fl4SpecA64.State Unit) : QvA σ σ := vmA_refl σ

theorem QvA.trans {a b c : Fl4SpecA64.State Unit} (h1 : QvA a b) (h2 : QvA b c) : QvA a c := by
  obtain ⟨m1, a1, v1, n1, e1⟩ := h1
  have h3 : VmA { a with kheap := c.kheap } { b with kheap := c.kheap } :=
    ⟨m1, a1, v1, n1, by rw [e1] <;> rfl⟩
  exact vmA_trans _ _ _ h3 h2

/-- **Page-table objects only get entries invalidated** (every other object kept). -/
def InvA (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  ∀ q, σ'.kheap q = σ.kheap q ∨ ∃ t t', σ.kheap q = some (.archObj (.pageTable t)) ∧
    σ'.kheap q = some (.archObj (.pageTable t')) ∧ Fl4SpecA64.ptType t' = Fl4SpecA64.ptType t ∧
    ∀ i, Fl4SpecA64.ptApply t' i = Fl4SpecA64.ptApply t i ∨ Fl4SpecA64.ptApply t' i = .invalidPTE

theorem InvA.refl (σ : Fl4SpecA64.State Unit) : InvA σ σ := fun _ => Or.inl rfl

theorem InvA.trans {a b c : Fl4SpecA64.State Unit} (h1 : InvA a b) (h2 : InvA b c) : InvA a c := fun q => by
  rcases h1 q with e1 | ⟨t, t', a1, b1, ty1, ap1⟩
  · rcases h2 q with e2 | ⟨u, u', a2, b2, ty2, ap2⟩
    · exact Or.inl (e2.trans e1)
    · exact Or.inr ⟨u, u', e1.symm.trans a2, b2, ty2, ap2⟩
  · rcases h2 q with e2 | ⟨u, u', a2, b2, ty2, ap2⟩
    · exact Or.inr ⟨t, t', a1, e2.trans b1, ty1, ap1⟩
    · rw [b1] at a2
      obtain rfl : t' = u := by injection a2 with h; injection h with h; injection h
      refine Or.inr ⟨t, u', a1, b2, ty2.trans ty1, fun i => ?_⟩
      rcases ap2 i with h | h
      · rcases ap1 i with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (h.trans h')
      · exact Or.inr h

/-- Heap: only invalidations; the machine: opaque part and VMID fields. -/
def UnQ (σ σ' : Fl4SpecA64.State Unit) : Prop := QvA σ σ' ∧ InvA σ σ'

theorem UnQ.refl (σ : Fl4SpecA64.State Unit) : UnQ σ σ := ⟨QvA.refl σ, InvA.refl σ⟩

theorem UnQ.trans {a b c : Fl4SpecA64.State Unit} (h1 : UnQ a b) (h2 : UnQ b c) : UnQ a c :=
  ⟨QvA.trans h1.1 h2.1, InvA.trans h1.2 h2.2⟩

abbrev trQ : ∀ a b c : Fl4SpecA64.State Unit, UnQ a b → UnQ b c → UnQ a c := fun _ _ _ => UnQ.trans

/-! ## The spec operations -/

theorem ptUpd_inv (pt : Fl4SpecA64.PT) (idx : Fl4SpecA64.Word) :
    Fl4SpecA64.ptType (Fl4SpecA64.ptUpd pt idx .invalidPTE) = Fl4SpecA64.ptType pt ∧
    ∀ i, Fl4SpecA64.ptApply (Fl4SpecA64.ptUpd pt idx .invalidPTE) i = Fl4SpecA64.ptApply pt i ∨
      Fl4SpecA64.ptApply (Fl4SpecA64.ptUpd pt idx .invalidPTE) i = .invalidPTE := by
  cases pt with
  | normalPT f =>
    refine ⟨rfl, fun i => ?_⟩
    simp only [Fl4SpecA64.ptUpd, Fl4SpecA64.ptApply, Function.update_apply]
    split_ifs <;> simp
  | vsRootPT f =>
    refine ⟨rfl, fun i => ?_⟩
    simp only [Fl4SpecA64.ptUpd, Fl4SpecA64.ptApply, Function.update_apply]
    split_ifs <;> simp

theorem getPt_memA {σ : Fl4SpecA64.State Unit} {q : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.PT × Fl4SpecA64.State Unit}
    (h : x ∈ (Fl4SpecA64.getPt (Z := Unit) q σ).1) :
    x.2 = σ ∧ σ.kheap q = some (.archObj (.pageTable x.1)) := by
  obtain ⟨y, hy, h⟩ := h
  have hy' : y = (Fl4SpecA64.ptsOf σ, σ) := hy
  subst hy'
  cases hp : Fl4SpecA64.ptsOf σ q with
  | none => simp only [hp] at h; exact absurd h (Set.notMem_empty _)
  | some a =>
    simp only [hp] at h
    obtain rfl : x = (a, σ) := h
    exact ⟨rfl, ptsOf_someX hp⟩

/-- **`store_pte` of an invalid entry** invalidates entries of one table. -/
theorem storePte_unQ (ptT : Fl4SpecA64.PtType) (p : Fl4SpecA64.ObjRef) :
    OutQ UnQ (Fl4SpecA64.storePte (Z := Unit) ptT p .invalidPTE) := fun σ r hr => by
  unfold Fl4SpecA64.storePte at hr
  obtain ⟨x1, hx1, hr⟩ := mem_bindA.1 hr
  obtain ⟨-, rfl⟩ := hx1
  obtain ⟨x2, hx2, hr⟩ := mem_bindA.1 hr
  obtain rfl : x2 = (Fl4SpecA64.tableBase ptT p, σ) := hx2
  obtain ⟨x3, hx3, hr⟩ := mem_bindA.1 hr
  obtain ⟨e3, k3⟩ := getPt_memA hx3
  obtain ⟨x4, hx4, hr⟩ := mem_bindA.1 hr
  obtain ⟨-, rfl⟩ := hx4
  unfold Fl4SpecA64.setPt at hr
  obtain ⟨x5, hx5, hr⟩ := mem_bindA.1 hr
  obtain ⟨e5, k5⟩ := getPt_memA hx5
  obtain ⟨o0, k0, e⟩ := setObject_mem hr
  have hx : x5.2 = σ := e5.trans e3
  rw [hx] at e
  obtain ⟨hty, hap⟩ := ptUpd_inv x3.1 (Fl4SpecA64.tableIndex ptT p)
  have kb : σ.kheap (Fl4SpecA64.tableBase ptT p) = some (.archObj (.pageTable x3.1)) := k3
  have e' : r.2 = { σ with kheap := (Function.update σ.kheap (Fl4SpecA64.tableBase ptT p) (some (Fl4SpecA64.KernelObject.archObj (Fl4SpecA64.ArchKernelObj.pageTable (Fl4SpecA64.ptUpd x3.1 (Fl4SpecA64.tableIndex ptT p) Fl4SpecA64.PTE.invalidPTE))))) } := e
  refine ⟨?_, fun q => ?_⟩
  · show VmA { σ with kheap := r.2.kheap } r.2
    rw [e']
    exact vmA_refl _
  · rw [e']
    by_cases hq : q = Fl4SpecA64.tableBase ptT p
    · subst hq
      exact Or.inr ⟨x3.1, _, kb, by simp only [Function.update_self], hty, hap⟩
    · exact Or.inl (by simp only [Function.update_of_ne hq])

theorem doMachineOp_unQ (g : Fl4SpecA64.MachineRestMonad Unit) :
    OutQ UnQ (Fl4SpecA64.doMachineOp (Z := Unit) (Fl4SpecA64.machineOpLift g)) := fun σ r hr => by
  have h := (doMachineOp_vmA g σ).2.2 r hr
  have e := h.kheap
  refine ⟨?_, fun q => Or.inl (by rw [e])⟩
  show VmA { σ with kheap := r.2.kheap } r.2
  rw [e]
  exact h

theorem invTlbVa_unQ (asid : Fl4SpecA64.Asid) (v : Fl4SpecA64.VSpaceRef) :
    OutQ UnQ (Fl4SpecA64.invalidateTlbByAsidVa (Z := Unit) asid v) := by
  unfold Fl4SpecA64.invalidateTlbByAsidVa Fl4SpecA64.loadVmid
  refine OutQ.bind trQ (OutQ.bind trQ (OutQ.gets UnQ.refl _) fun _ => OutQ.pure UnQ.refl _) fun o => ?_
  cases o with
  | none => exact OutQ.pure UnQ.refl _
  | some _ => exact doMachineOp_unQ _

theorem findVs_unQ (asid : Fl4SpecA64.Asid) : OutQ UnQ (Fl4SpecA64.findVspaceForAsid (Z := Unit) asid).run := by
  unfold Fl4SpecA64.findVspaceForAsid
  refine OutQ.ebind trQ (OutQ.liftE (OutQ.gets UnQ.refl _)) fun _ =>
    OutQ.ebind trQ (OutQ.liftE (OutQ.gets UnQ.refl _)) fun o => ?_
  cases o with
  | none => exact OutQ.one UnQ.refl fun _ => ⟨_, rfl⟩
  | some a => exact OutQ.ret UnQ.refl a

/-- **l4v's `unmap_page` is a `UnQ` step**: the machine's opaque part changes, page-table entries are invalidated. -/
theorem unmapPage_unQ (sz : Fl4SpecA64.VMPageSize) (asid : Fl4SpecA64.Asid) (v : Fl4SpecA64.VSpaceRef)
    (p : Fl4SpecA64.ObjRef) : OutQ UnQ (Fl4SpecA64.unmapPage (Z := Unit) sz asid v p) := by
  unfold Fl4SpecA64.unmapPage
  refine OutQ.catch trQ ?_ fun _ => OutQ.pure UnQ.refl _
  refine OutQ.ebind trQ (findVs_unQ _) fun _ => ?_
  refine OutQ.ebind trQ (OutQ.liftE (OutQ.getsThe UnQ.refl _)) fun x => ?_
  obtain ⟨lev, slot⟩ := x
  refine OutQ.ebind trQ (OutQ.unlessE UnQ.refl (OutQ.throw UnQ.refl _)) fun _ => ?_
  refine OutQ.ebind trQ (OutQ.liftE (OutQ.getsMap UnQ.refl trQ _ _)) fun _ => ?_
  refine OutQ.ebind trQ (OutQ.unlessE UnQ.refl (OutQ.throw UnQ.refl _)) fun _ => ?_
  refine OutQ.ebind trQ (OutQ.liftE (storePte_unQ _ _)) fun _ => ?_
  refine OutQ.ebind trQ (OutQ.liftE (doMachineOp_unQ _)) fun _ => ?_
  exact OutQ.liftE (invTlbVa_unQ _ _)

/-- **A `QvA` step that replaces arch objects by arch objects and keeps the ASID table is a `VsSpecA` step.** -/
theorem VsSpecA.of_qvA {σ σ' : Fl4SpecA64.State Unit} (h : QvA σ σ')
    (hkh : ∀ p, σ'.kheap p = σ.kheap p ∨ ∃ a a', σ.kheap p = some (.archObj a) ∧
      σ'.kheap p = some (.archObj a') ∧ (∀ v, a ≠ .vcpu v) ∧ (∀ v, a' ≠ .vcpu v))
    (hasid : σ'.archState.armAsidTable = σ.archState.armAsidTable) : VsSpecA σ σ' := by
  obtain ⟨mr, am, vt, nv, e⟩ := h
  have em : σ'.machineState = { σ.machineState with machineStateRest := mr } :=
    congrArg (fun x : Fl4SpecA64.State Unit => x.machineState) e
  have ea : σ'.archState = { σ.archState with armAsidMap := am, armVmidTable := vt, armNextVmid := nv } :=
    congrArg (fun x : Fl4SpecA64.State Unit => x.archState) e
  have e1 : σ'.machineState.machineStateRest = mr := by rw [em]
  have e2 : σ'.archState.armAsidMap = am := by rw [ea]
  have e3 : σ'.archState.armVmidTable = vt := by rw [ea]
  have e4 : σ'.archState.armNextVmid = nv := by rw [ea]
  refine ⟨?_, hkh, fun i p h => by rw [← hasid]; exact h⟩
  conv_lhs => rw [e]
  rw [e1, e2, e3, e4, hasid]

/-- **A `UnQ` step is a `VsSpecA` step.** -/
theorem VsSpecA.of_unQ {σ σ' : Fl4SpecA64.State Unit} (h : UnQ σ σ') : VsSpecA σ σ' :=
  VsSpecA.of_qvA h.1 (fun p => by
    rcases h.2 p with e | ⟨t, t', a, b, -, -⟩
    · exact Or.inl e
    · exact Or.inr ⟨_, _, a, b, (fun _ e => by cases e), (fun _ e => by cases e)⟩) h.1.asidTable


end

end Fl4ProofsA64.P3
