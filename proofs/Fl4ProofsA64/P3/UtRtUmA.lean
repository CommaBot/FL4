/-
P3 (aarch64, A64-P3 Untyped, full-record post, assembly): **the body of `invoke_untyped` keeps the spec's user
memory** (`UtNewObjA.um`; the sibling of `UtRtGlobA`'s walk). Its only machine operations are cache cleans, which
`machineOpLift` confines to the rest of the machine state.

* `utRtBody_umA`: every outcome of `utRtBodyA` keeps `underlyingMemory`.

No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtRtGlobA
import Fl4ProofsA64.P3.DelAsidSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Classical

noncomputable section

open Fl4SpecA64 Fl4Spec

/-- Every outcome of `m` keeps the user memory. -/
def UtUA {α : Type} (m : NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (m σ).1 → r.2.machineState.underlyingMemory = σ.machineState.underlyingMemory

theorem UtUA.bind {α β : Type} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : UtUA m)
    (hf : ∀ a, UtUA (f a)) : UtUA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact (hf x.1 x.2 r hr).trans (hm σ x hx)

theorem UtUA.state {α : Type} {m : NonDet (State Unit) α} (h : ∀ σ r, r ∈ (m σ).1 → r.2 = σ) : UtUA m :=
  fun σ r hr => by rw [h σ r hr]

theorem UtUA.pure {α : Type} (a : α) : UtUA (Pure.pure a : NonDet (State Unit) α) :=
  .state fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem UtUA.gets {α : Type} (g : State Unit → α) : UtUA (NonDet.gets g) :=
  .state fun σ r h => by obtain rfl : r = (g σ, σ) := h; rfl

theorem UtUA.fail {α : Type} : UtUA (NonDet.fail : NonDet (State Unit) α) :=
  fun _ _ h => absurd h (Set.notMem_empty _)

theorem UtUA.assert (P : Prop) : UtUA (NonDet.assert P : NonDet (State Unit) Unit) :=
  .state fun _ _ h => by obtain ⟨-, rfl⟩ := h; rfl

theorem UtUA.assertOpt {α : Type} (o : Option α) : UtUA (NonDet.assertOpt o : NonDet (State Unit) α) := by
  cases o
  · exact UtUA.fail
  · exact .state fun σ r h => by obtain rfl : r = (_, σ) := h; rfl

theorem ut_getCap_umA (sl : CslotPtr) : UtUA (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  have go : UtUA (getObject (Z := Unit) oref) := .state fun _ _ h => (getObject_mem h).1
  refine UtUA.bind go fun obj => ?_
  cases obj <;> dsimp only <;> first
    | exact UtUA.bind UtUA.fail fun _ => UtUA.assertOpt _
    | exact UtUA.bind (UtUA.pure _) fun _ => UtUA.assertOpt _
    | exact UtUA.bind (UtUA.assert _) fun _ => UtUA.bind (UtUA.pure _) fun _ => UtUA.assertOpt _

theorem ut_setCap_umA (cap : Cap) (sl : CslotPtr) : UtUA (setCap (Z := Unit) cap sl) := fun σ r hr => by
  obtain ⟨oref, cref⟩ := sl
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, -⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 hr
  subst e1
  have key : ∀ o : KernelObject, r ∈ ((Pure.pure o >>= fun o' => setObject (Z := Unit) oref o') σ1).1 →
      r.2.machineState.underlyingMemory = σ1.machineState.underlyingMemory := by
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

theorem ut_setCdt_umA (t : Cdt) : UtUA (setCdt (Z := Unit) t) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ, σ) := hx
  obtain rfl : r = ((), { σ with cdt := t }) := hr
  exact rfl

theorem ut_modify_umA {g : State Unit → State Unit} (h : ∀ σ, (g σ).machineState.underlyingMemory = σ.machineState.underlyingMemory) :
    UtUA (NonDet.modify g) := fun σ r hr => by
  obtain rfl : r = ((), g σ) := hr
  exact h σ

theorem ut_setOriginal_umA (sl : CslotPtr) (v : Bool) : UtUA (setOriginal (Z := Unit) sl v) :=
  UtUA.bind (UtUA.gets _) fun _ => ut_modify_umA fun _ =>
    rfl

theorem ut_doExtendedOp_umA (eop : DetExtMonad Unit) : UtUA (doExtendedOp (Z := Unit) eop) := by
  unfold doExtendedOp
  refine UtUA.bind (.state fun σ r h => by obtain rfl : r = (σ, σ) := h; rfl) fun _ => ?_
  refine UtUA.bind (.state fun σ r h => by rw [h.2]) fun _ => ut_modify_umA fun _ =>
    rfl

theorem ut_createCap_umA (t : ApiObjectType) (bits : Nat) (src : CslotPtr) (dev : Bool) (x : CslotPtr × ObjRef) :
    UtUA (createCap (Z := Unit) t bits src dev x) := by
  obtain ⟨dest, oref⟩ := x
  unfold createCap
  exact UtUA.bind (UtUA.gets _) fun _ => UtUA.bind (UtUA.gets _) fun _ => UtUA.bind (ut_setCdt_umA _) fun _ =>
    UtUA.bind (ut_doExtendedOp_umA _) fun _ => UtUA.bind (ut_setOriginal_umA _ _) fun _ => ut_setCap_umA _ _

theorem ut_mapMx_umA {α : Type} {f : α → NonDet (State Unit) Unit} (h : ∀ a, UtUA (f a)) (l : List α) :
    UtUA (NonDet.mapMx f l) := by
  induction l with
  | nil => unfold NonDet.mapMx; exact UtUA.pure _
  | cons a l ih => unfold NonDet.mapMx; exact UtUA.bind (h a) fun _ => ih

/-- A machine operation confined to the rest of the machine state keeps the user memory. -/
def UtMopA {α : Type} (mop : NonDet MachineState α) : Prop :=
  ∀ ms r, r ∈ (mop ms).1 → r.2.underlyingMemory = ms.underlyingMemory

theorem ut_machineOpLift_keepA (f : MachineRestMonad Unit) : UtMopA (machineOpLift f) := fun ms r hr => by
  obtain ⟨mr, e⟩ := (machineOpLift_restA f ms).2.2 r hr
  rw [e]

theorem ut_doMachineOp_umA {α : Type} {mop : NonDet MachineState α} (h : UtMopA mop) :
    UtUA (doMachineOp (Z := Unit) mop) := fun σ r hr => by
  unfold doMachineOp at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ.machineState, σ) := hx
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  have ey : y.2 = σ := hy.2
  have hm : y.1 ∈ (mop σ.machineState).1 := hy.1
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  obtain rfl : z = ((), { y.2 with machineState := y.1.2 }) := hz
  obtain rfl : r = (y.1.1, { y.2 with machineState := y.1.2 }) := hr
  exact h _ _ hm

theorem ut_initArch_umA (t : ApiObjectType) (dev : Bool) (ptr : ObjRef) (n sz : Nat) (refs : List ObjRef) :
    UtUA (initArchObjects (Z := Unit) t dev ptr n sz refs) := by
  unfold initArchObjects
  split_ifs
  · exact ut_mapMx_umA (fun _ => ut_doMachineOp_umA (ut_machineOpLift_keepA _)) _
  · exact ut_mapMx_umA (fun _ => ut_doMachineOp_umA (ut_machineOpLift_keepA _)) _
  · exact UtUA.pure _

theorem ut_retRegion_umA (t : ApiObjectType) (ptr : ObjRef) (n bits : Nat) (dev : Bool) :
    UtUA (retypeRegionWith (Z := Unit) fl4ObjBitsApi ptr n bits t dev) := fun σ r hr => by
  rw [(utRetRegion_invA _ _ _ _ _ _ hr).2]
  split_ifs
  · rfl
  · exact rfl

/-- **The body keeps the user memory.** -/
theorem utRtBody_umA {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType} {objSz : Nat}
    {slots : List CslotPtr} {dev : Bool} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1) : r.2.machineState.underlyingMemory = σ.machineState.underlyingMemory := by
  have h : UtUA (utRtBodyA srcSlot base retypeBase t objSz slots dev) := by
    unfold utRtBodyA
    exact UtUA.bind (ut_getCap_umA _) fun _ => UtUA.bind (UtUA.pure _) fun _ => UtUA.bind (UtUA.pure _) fun _ =>
      UtUA.bind (ut_setCap_umA _ _) fun _ => UtUA.bind (ut_retRegion_umA _ _ _ _ _) fun _ =>
        UtUA.bind (ut_initArch_umA _ _ _ _ _ _) fun _ => ut_mapMx_umA (fun x => ut_createCap_umA _ _ _ _ x) _
  exact h σ r hr

end

end Fl4ProofsA64.P3
