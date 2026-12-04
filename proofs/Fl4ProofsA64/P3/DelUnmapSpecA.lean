/-
P3 (AArch64, delete hooks W1): **l4v's `unmap_page_table` and `unmap_page` are `VsSpecA` steps**: every outcome
changes only non-VCPU arch objects (the written table) and the machine's opaque part; the user memory, the ASID table
and every other field are kept. This is the spec premise of `JStage3TA.of_vsWrite` for the Frame and PageTable hooks
(`FinVsJA`'s `KmA` also lets the user memory and any object change, which is too weak for that lift).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3VsWriteA
import Fl4ProofsA64.P3.FinVsJA
import Fl4ProofsA64.P3.ExtVsSpecA

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64

noncomputable section

theorem VsSpecA.refl (σ : State Unit) : VsSpecA σ σ := ⟨rfl, fun _ => Or.inl rfl, fun _ _ h => h⟩

theorem VsSpecA.trans {σ1 σ2 σ3 : State Unit} (h1 : VsSpecA σ1 σ2) (h2 : VsSpecA σ2 σ3) : VsSpecA σ1 σ3 := by
  refine ⟨?_, fun p => ?_, fun i p h => h1.asid i p (h2.asid i p h)⟩
  · conv => lhs; rw [h2.eq]
    generalize σ3.kheap = k3
    generalize σ3.machineState.machineStateRest = r3
    generalize σ3.archState.armAsidTable = t3
    generalize σ3.archState.armAsidMap = a3
    generalize σ3.archState.armVmidTable = v3
    generalize σ3.archState.armNextVmid = n3
    rw [h1.eq]
  · rcases h2.kh p with e2 | ⟨a, a', e1, e2, n1, n2⟩
    · rcases h1.kh p with e1 | ⟨b, b', f1, f2, m1, m2⟩
      · exact Or.inl (e2.trans e1)
      · exact Or.inr ⟨b, b', f1, e2.trans f2, m1, m2⟩
    · rcases h1.kh p with f | ⟨b, b', f1, f2, m1, m2⟩
      · exact Or.inr ⟨a, a', f.symm.trans e1, e2, n1, n2⟩
      · exact Or.inr ⟨b, a', f1, e2, m1, n2⟩

/-- Every outcome is a `VsSpecA` step from its start. -/
def OutVsA {α : Type} (m : NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (m σ).1 → VsSpecA σ r.2

section out
variable {α β ε : Type}

theorem OutVsA.bind {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : OutVsA m)
    (hf : ∀ a, OutVsA (f a)) : OutVsA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := hr
  exact (hm σ x hx).trans (hf x.1 x.2 r hr)

theorem OutVsA.one {m : NonDet (State Unit) α} (h : ∀ σ, ∃ v, m σ = ({(v, σ)}, False)) : OutVsA m := fun σ r hr => by
  obtain ⟨v, e⟩ := h σ
  rw [e] at hr
  obtain rfl : r = (v, σ) := hr
  exact VsSpecA.refl σ

theorem OutVsA.pure (a : α) : OutVsA (Pure.pure a : NonDet (State Unit) α) := OutVsA.one fun _ => ⟨a, rfl⟩

theorem OutVsA.gets (g : State Unit → α) : OutVsA (NonDet.gets g) := OutVsA.one fun _ => ⟨_, rfl⟩

theorem OutVsA.assertOpt (o : Option α) : OutVsA (NonDet.assertOpt o : NonDet (State Unit) α) := by
  cases o with
  | none => exact fun _ _ h => absurd h (Set.notMem_empty _)
  | some a => exact OutVsA.one fun _ => ⟨a, rfl⟩

theorem OutVsA.getsThe (g : State Unit → Option α) : OutVsA (NonDet.getsThe g) := fun σ r hr =>
  OutVsA.assertOpt (g σ) σ r hr

theorem OutVsA.getsMap {γ : Type} (g : State Unit → γ → Option α) (p : γ) : OutVsA (NonDet.getsMap g p) :=
  OutVsA.bind (OutVsA.gets g) fun x => OutVsA.assertOpt (x p)

theorem OutVsA.ebind {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β} (hm : OutVsA m.run)
    (hf : ∀ a, OutVsA (f a).run) : OutVsA (m >>= f).run := fun σ r hr => by
  obtain ⟨⟨e | a, σ1⟩, hx, hr⟩ := hr
  · obtain rfl : r = (.error e, σ1) := hr
    exact hm σ _ hx
  · exact (hm σ _ hx).trans (hf a σ1 r hr)

theorem OutVsA.liftE {m : NonDet (State Unit) α} (hm : OutVsA m) : OutVsA (NonDetE.liftE (ε := ε) m).run :=
  fun σ r hr => by
    obtain ⟨x, hx, hr⟩ := hr
    obtain rfl : r = (.ok x.1, x.2) := hr
    exact hm σ x hx

theorem OutVsA.retOk (a : α) : OutVsA (NonDetE.returnOk a : NonDetE (State Unit) ε α).run :=
  OutVsA.one fun _ => ⟨_, rfl⟩

theorem OutVsA.throw (e : ε) : OutVsA (NonDetE.throwError e : NonDetE (State Unit) ε α).run :=
  OutVsA.one fun _ => ⟨_, rfl⟩

theorem OutVsA.unlessE {P : Prop} [Decidable P] {m : NonDetE (State Unit) ε Unit} (hm : OutVsA m.run) :
    OutVsA (NonDetE.unlessE P m).run := by
  unfold NonDetE.unlessE
  split
  · exact OutVsA.one fun _ => ⟨_, rfl⟩
  · exact hm

theorem OutVsA.throwOpt (e : ε) (o : Option α) : OutVsA (NonDetE.throwOpt e o : NonDetE (State Unit) ε α).run := by
  cases o with
  | none => exact OutVsA.one fun _ => ⟨_, rfl⟩
  | some a => exact OutVsA.one fun _ => ⟨_, rfl⟩

theorem OutVsA.catch {m : NonDetE (State Unit) ε α} {h : ε → NonDet (State Unit) α} (hm : OutVsA m.run)
    (hh : ∀ e, OutVsA (h e)) : OutVsA (NonDetE.catch m h) := fun σ r hr => by
  obtain ⟨⟨e | a, σ1⟩, hx, hr⟩ := hr
  · exact (hm σ _ hx).trans (hh e σ1 r hr)
  · obtain rfl : r = (a, σ1) := hr
    exact hm σ _ hx

end out

/-! The spec operations. -/

theorem storePte_vsA (ptT : PtType) (p : ObjRef) (pte : PTE) : OutVsA (storePte (Z := Unit) ptT p pte) := by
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
  obtain ⟨e5, -⟩ := look _ _ _ hx5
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
  refine ⟨rfl, fun q => ?_, fun _ _ h => h⟩
  by_cases hq : q = tableBase ptT p
  · subst hq
    refine Or.inr ⟨_, _, hk, Function.update_self .., ?_, ?_⟩
    all_goals
      intro v e
      cases e
  · exact Or.inl (Function.update_of_ne hq ..)

/-- A machine operation that changes only the opaque part. -/
def RestOnlyA (mop : NonDet MachineState Unit) : Prop :=
  ∀ ms, ∀ x ∈ (mop ms).1, ∃ rest, x.2 = { ms with machineStateRest := rest }

theorem doMachineOp_vsA {mop : NonDet MachineState Unit} (h : RestOnlyA mop) :
    OutVsA (doMachineOp (Z := Unit) mop) := by
  intro σ r hr
  unfold doMachineOp at hr
  obtain ⟨y, hy, hr⟩ := hr
  obtain rfl : y = (σ.machineState, σ) := hy
  obtain ⟨z, hz, hr⟩ := hr
  obtain ⟨hz1, ez⟩ := hz
  obtain ⟨w, hw, hr⟩ := hr
  obtain rfl : w = ((), { z.2 with machineState := z.1.2 }) := hw
  obtain rfl : r = (z.1.1, { z.2 with machineState := z.1.2 }) := hr
  obtain ⟨rest, e⟩ := h _ _ hz1
  show VsSpecA σ { z.2 with machineState := z.1.2 }
  rw [ez, e]
  exact ⟨rfl, fun _ => Or.inl rfl, fun _ _ h => h⟩

theorem liftOp_vsA (g : MachineRestMonad Unit) : OutVsA (doMachineOp (Z := Unit) (machineOpLift g)) :=
  doMachineOp_vsA fun ms x hx => (machineOpLift_restA g ms).2.2 x hx

theorem loadVmid_vsA (asid : Asid) : OutVsA (loadVmid (Z := Unit) asid) := by
  unfold loadVmid
  exact OutVsA.bind (OutVsA.gets _) fun _ => OutVsA.pure _

theorem invTlbVa_vsA (asid : Asid) (v : VSpaceRef) : OutVsA (invalidateTlbByAsidVa (Z := Unit) asid v) := by
  unfold invalidateTlbByAsidVa
  refine OutVsA.bind (loadVmid_vsA _) fun o => ?_
  cases o with
  | none => exact OutVsA.pure _
  | some _ => exact liftOp_vsA _

theorem invTlb_vsA (asid : Asid) : OutVsA (invalidateTlbByAsid (Z := Unit) asid) := by
  unfold invalidateTlbByAsid
  refine OutVsA.bind (loadVmid_vsA _) fun o => ?_
  cases o with
  | none => exact OutVsA.pure _
  | some _ => exact liftOp_vsA _

theorem findVs_vsA (asid : Asid) : OutVsA (findVspaceForAsid (Z := Unit) asid).run := by
  unfold findVspaceForAsid
  exact OutVsA.ebind (OutVsA.liftE (OutVsA.gets _)) fun _ => OutVsA.ebind (OutVsA.liftE (OutVsA.gets _)) fun o =>
    OutVsA.throwOpt _ o

theorem ptLookupN_vsA : ∀ (n : Nat) (level : VmLevel) (pt : ObjRef) (v : VSpaceRef) (t : ObjRef),
    OutVsA (ptLookupFromLevelN (Z := Unit) n level pt v t).run
  | 0, level, pt, v, t => by
    rw [ptLookupFromLevelN]
    exact OutVsA.ebind (OutVsA.unlessE (OutVsA.throw _)) fun _ => OutVsA.throw _
  | n + 1, level, pt, v, t => by
    rw [ptLookupFromLevelN]
    refine OutVsA.ebind (OutVsA.unlessE (OutVsA.throw _)) fun _ => ?_
    refine OutVsA.ebind (OutVsA.retOk _) fun _ => ?_
    refine OutVsA.ebind (OutVsA.liftE (OutVsA.getsThe _)) fun _ => ?_
    refine OutVsA.ebind (OutVsA.unlessE (OutVsA.throw _)) fun _ => ?_
    refine OutVsA.ebind (OutVsA.retOk _) fun ptr => ?_
    by_cases hp : ptr = t
    · rw [if_pos hp]; exact OutVsA.retOk _
    · rw [if_neg hp]; exact ptLookupN_vsA n _ _ _ _

/-- **l4v's `unmap_page` is a `VsSpecA` step.** -/
theorem unmapPage_vsA (sz : VMPageSize) (asid : Asid) (v : VSpaceRef) (p : ObjRef) :
    OutVsA (unmapPage (Z := Unit) sz asid v p) := by
  unfold unmapPage
  refine OutVsA.catch ?_ fun _ => OutVsA.pure _
  refine OutVsA.ebind (findVs_vsA _) fun _ => ?_
  refine OutVsA.ebind (OutVsA.liftE (OutVsA.getsThe _)) fun x => ?_
  obtain ⟨lev, slot⟩ := x
  refine OutVsA.ebind (OutVsA.unlessE (OutVsA.throw _)) fun _ => ?_
  refine OutVsA.ebind (OutVsA.liftE (OutVsA.getsMap _ _)) fun _ => ?_
  refine OutVsA.ebind (OutVsA.unlessE (OutVsA.throw _)) fun _ => ?_
  refine OutVsA.ebind (OutVsA.liftE (storePte_vsA _ _ _)) fun _ => ?_
  refine OutVsA.ebind (OutVsA.liftE (liftOp_vsA _)) fun _ => ?_
  exact OutVsA.liftE (invTlbVa_vsA _ _)

/-- **l4v's `unmap_page_table` is a `VsSpecA` step.** -/
theorem unmapPageTable_vsA (asid : Asid) (v : VSpaceRef) (pt : ObjRef) :
    OutVsA (unmapPageTable (Z := Unit) asid v pt) := by
  unfold unmapPageTable ptLookupFromLevel
  refine OutVsA.catch ?_ fun _ => OutVsA.pure _
  refine OutVsA.ebind (findVs_vsA _) fun _ => ?_
  refine OutVsA.ebind (ptLookupN_vsA _ _ _ _ _) fun x => ?_
  obtain ⟨slot, level⟩ := x
  refine OutVsA.ebind (OutVsA.liftE (storePte_vsA _ _ _)) fun _ => ?_
  refine OutVsA.ebind (OutVsA.liftE (liftOp_vsA _)) fun _ => ?_
  exact OutVsA.liftE (invTlb_vsA _)

end

end Fl4ProofsA64.P3
