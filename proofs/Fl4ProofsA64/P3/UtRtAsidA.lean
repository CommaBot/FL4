/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): the spec body of a creation keeps the ASID table (the
heap bundle's `asid`; the same walk as `utRtBody_umA`).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtRtUmA

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Classical

noncomputable section

open Fl4SpecA64 Fl4Spec

/-- Every outcome of `m` keeps the user memory. -/
def UtAsA {α : Type} (m : NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (m σ).1 → r.2.archState.armAsidTable = σ.archState.armAsidTable

theorem UtAsA.bind {α β : Type} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : UtAsA m)
    (hf : ∀ a, UtAsA (f a)) : UtAsA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact (hf x.1 x.2 r hr).trans (hm σ x hx)

theorem UtAsA.state {α : Type} {m : NonDet (State Unit) α} (h : ∀ σ r, r ∈ (m σ).1 → r.2 = σ) : UtAsA m :=
  fun σ r hr => by rw [h σ r hr]

theorem UtAsA.pure {α : Type} (a : α) : UtAsA (Pure.pure a : NonDet (State Unit) α) :=
  .state fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem UtAsA.gets {α : Type} (g : State Unit → α) : UtAsA (NonDet.gets g) :=
  .state fun σ r h => by obtain rfl : r = (g σ, σ) := h; rfl

theorem UtAsA.fail {α : Type} : UtAsA (NonDet.fail : NonDet (State Unit) α) :=
  fun _ _ h => absurd h (Set.notMem_empty _)

theorem UtAsA.assert (P : Prop) : UtAsA (NonDet.assert P : NonDet (State Unit) Unit) :=
  .state fun _ _ h => by obtain ⟨-, rfl⟩ := h; rfl

theorem UtAsA.assertOpt {α : Type} (o : Option α) : UtAsA (NonDet.assertOpt o : NonDet (State Unit) α) := by
  cases o
  · exact UtAsA.fail
  · exact .state fun σ r h => by obtain rfl : r = (_, σ) := h; rfl

theorem ut_getCap_asA (sl : CslotPtr) : UtAsA (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  have go : UtAsA (getObject (Z := Unit) oref) := .state fun _ _ h => (getObject_mem h).1
  refine UtAsA.bind go fun obj => ?_
  cases obj <;> dsimp only <;> first
    | exact UtAsA.bind UtAsA.fail fun _ => UtAsA.assertOpt _
    | exact UtAsA.bind (UtAsA.pure _) fun _ => UtAsA.assertOpt _
    | exact UtAsA.bind (UtAsA.assert _) fun _ => UtAsA.bind (UtAsA.pure _) fun _ => UtAsA.assertOpt _

theorem ut_setCap_asA (cap : Cap) (sl : CslotPtr) : UtAsA (setCap (Z := Unit) cap sl) := fun σ r hr => by
  obtain ⟨oref, cref⟩ := sl
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, -⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 hr
  subst e1
  have key : ∀ o : KernelObject, r ∈ ((Pure.pure o >>= fun o' => setObject (Z := Unit) oref o') σ1).1 →
      r.2.archState.armAsidTable = σ1.archState.armAsidTable := by
    intro o h
    obtain ⟨y, hy, h⟩ := mem_bindA.1 h
    obtain rfl : y = (o, σ1) := hy
    obtain ⟨o0, -, hr2⟩ := setObject_mem h
    rw [hr2]
  have kfail : ∀ f : KernelObject → NonDet (State Unit) Unit, r ∈ ((NonDet.fail >>= f) σ1).1 → False := by
    intro f h
    obtain ⟨y, hy, -⟩ := mem_bindA.1 h
    exact absurd hy (Set.notMem_empty _)
  cases obj with
  | cnode sz cn =>
    simp only at hr
    split_ifs at hr
    · exact key _ hr
    · exact (kfail _ hr).elim
  | tcb t =>
    simp only at hr
    split_ifs at hr <;>
      first
      | exact (kfail _ hr).elim
      | exact key _ hr
  | _ =>
    try simp only at hr
    exact (kfail _ hr).elim

theorem ut_setCdt_asA (t : Cdt) : UtAsA (setCdt (Z := Unit) t) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ, σ) := hx
  obtain rfl : r = ((), { σ with cdt := t }) := hr
  exact rfl

theorem ut_modify_asA {g : State Unit → State Unit} (h : ∀ σ, (g σ).archState.armAsidTable = σ.archState.armAsidTable) :
    UtAsA (NonDet.modify g) := fun σ r hr => by
  obtain rfl : r = ((), g σ) := hr
  exact h σ

theorem ut_setOriginal_asA (sl : CslotPtr) (v : Bool) : UtAsA (setOriginal (Z := Unit) sl v) :=
  UtAsA.bind (UtAsA.gets _) fun _ => ut_modify_asA fun _ =>
    rfl

theorem ut_doExtendedOp_asA (eop : DetExtMonad Unit) : UtAsA (doExtendedOp (Z := Unit) eop) := by
  unfold doExtendedOp
  refine UtAsA.bind (.state fun σ r h => by obtain rfl : r = (σ, σ) := h; rfl) fun _ => ?_
  refine UtAsA.bind (.state fun σ r h => by rw [h.2]) fun _ => ut_modify_asA fun _ =>
    rfl

theorem ut_createCap_asA (t : ApiObjectType) (bits : Nat) (src : CslotPtr) (dev : Bool) (x : CslotPtr × ObjRef) :
    UtAsA (createCap (Z := Unit) t bits src dev x) := by
  obtain ⟨dest, oref⟩ := x
  unfold createCap
  exact UtAsA.bind (UtAsA.gets _) fun _ => UtAsA.bind (UtAsA.gets _) fun _ => UtAsA.bind (ut_setCdt_asA _) fun _ =>
    UtAsA.bind (ut_doExtendedOp_asA _) fun _ => UtAsA.bind (ut_setOriginal_asA _ _) fun _ => ut_setCap_asA _ _

theorem ut_mapMx_asA {α : Type} {f : α → NonDet (State Unit) Unit} (h : ∀ a, UtAsA (f a)) (l : List α) :
    UtAsA (NonDet.mapMx f l) := by
  induction l with
  | nil => unfold NonDet.mapMx; exact UtAsA.pure _
  | cons a l ih => unfold NonDet.mapMx; exact UtAsA.bind (h a) fun _ => ih

/-- A machine operation keeps the ASID table. -/
theorem ut_doMachineOp_asA {α : Type} (mop : NonDet MachineState α) : UtAsA (doMachineOp (Z := Unit) mop) := fun σ r hr => by
  unfold doMachineOp at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ.machineState, σ) := hx
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  have ey : y.2 = σ := hy.2
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  obtain rfl : z = ((), { y.2 with machineState := y.1.2 }) := hz
  obtain rfl : r = (y.1.1, { y.2 with machineState := y.1.2 }) := hr
  show y.2.archState.armAsidTable = _
  rw [ey]

theorem ut_initArch_asA (t : ApiObjectType) (dev : Bool) (ptr : ObjRef) (n sz : Nat) (refs : List ObjRef) :
    UtAsA (initArchObjects (Z := Unit) t dev ptr n sz refs) := by
  unfold initArchObjects
  split_ifs
  · exact ut_mapMx_asA (fun _ => ut_doMachineOp_asA _) _
  · exact ut_mapMx_asA (fun _ => ut_doMachineOp_asA _) _
  · exact UtAsA.pure _

theorem ut_retRegion_asA (t : ApiObjectType) (ptr : ObjRef) (n bits : Nat) (dev : Bool) :
    UtAsA (retypeRegionWith (Z := Unit) fl4ObjBitsApi ptr n bits t dev) := fun σ r hr => by
  rw [(utRetRegion_invA _ _ _ _ _ _ hr).2]
  split_ifs
  · rfl
  · exact rfl

/-- **The body keeps the ASID table.** -/
theorem utRtBody_asidA {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType} {objSz : Nat}
    {slots : List CslotPtr} {dev : Bool} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1) :
    r.2.archState.armAsidTable = σ.archState.armAsidTable := by
  have h : UtAsA (utRtBodyA srcSlot base retypeBase t objSz slots dev) := by
    unfold utRtBodyA
    exact UtAsA.bind (ut_getCap_asA _) fun _ => UtAsA.bind (UtAsA.pure _) fun _ => UtAsA.bind (UtAsA.pure _) fun _ =>
      UtAsA.bind (ut_setCap_asA _ _) fun _ => UtAsA.bind (ut_retRegion_asA _ _ _ _ _) fun _ =>
        UtAsA.bind (ut_initArch_asA _ _ _ _ _ _) fun _ => ut_mapMx_asA (fun x => ut_createCap_asA _ _ _ _ x) _
  exact h σ r hr

end

end Fl4ProofsA64.P3
