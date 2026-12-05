/-
P3 (aarch64, A64-P3 Untyped, Stage 4 dispatch): **the body of `invoke_untyped` keeps the spec's last machine time**
(the sibling of `UtRtUmA`'s walk for `underlyingMemory`; the dispatch's `BodyOKA` reads it). Its only machine operations
are cache cleans, which `machineOpLift` confines to the rest of the machine state.

* `utRtBody_lastA`: every outcome of `utRtBodyA` keeps `lastMachineTime`.

No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtRtGlobA
import Fl4ProofsA64.P3.DelAsidSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Classical

noncomputable section

open Fl4SpecA64 Fl4Spec

/-- Every outcome of `m` keeps the last machine time. -/
def UtLA {α : Type} (m : NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (m σ).1 → r.2.machineState.lastMachineTime = σ.machineState.lastMachineTime

theorem UtLA.bind {α β : Type} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : UtLA m)
    (hf : ∀ a, UtLA (f a)) : UtLA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact (hf x.1 x.2 r hr).trans (hm σ x hx)

theorem UtLA.state {α : Type} {m : NonDet (State Unit) α} (h : ∀ σ r, r ∈ (m σ).1 → r.2 = σ) : UtLA m :=
  fun σ r hr => by rw [h σ r hr]

theorem UtLA.pure {α : Type} (a : α) : UtLA (Pure.pure a : NonDet (State Unit) α) :=
  .state fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem UtLA.gets {α : Type} (g : State Unit → α) : UtLA (NonDet.gets g) :=
  .state fun σ r h => by obtain rfl : r = (g σ, σ) := h; rfl

theorem UtLA.fail {α : Type} : UtLA (NonDet.fail : NonDet (State Unit) α) :=
  fun _ _ h => absurd h (Set.notMem_empty _)

theorem UtLA.assert (P : Prop) : UtLA (NonDet.assert P : NonDet (State Unit) Unit) :=
  .state fun _ _ h => by obtain ⟨-, rfl⟩ := h; rfl

theorem UtLA.assertOpt {α : Type} (o : Option α) : UtLA (NonDet.assertOpt o : NonDet (State Unit) α) := by
  cases o
  · exact UtLA.fail
  · exact .state fun σ r h => by obtain rfl : r = (_, σ) := h; rfl

theorem ut_getCap_lmA (sl : CslotPtr) : UtLA (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  have go : UtLA (getObject (Z := Unit) oref) := .state fun _ _ h => (getObject_mem h).1
  refine UtLA.bind go fun obj => ?_
  cases obj <;> dsimp only <;> first
    | exact UtLA.bind UtLA.fail fun _ => UtLA.assertOpt _
    | exact UtLA.bind (UtLA.pure _) fun _ => UtLA.assertOpt _
    | exact UtLA.bind (UtLA.assert _) fun _ => UtLA.bind (UtLA.pure _) fun _ => UtLA.assertOpt _

theorem ut_setCap_lmA (cap : Cap) (sl : CslotPtr) : UtLA (setCap (Z := Unit) cap sl) := fun σ r hr => by
  obtain ⟨oref, cref⟩ := sl
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, -⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 hr
  subst e1
  have key : ∀ o : KernelObject, r ∈ ((Pure.pure o >>= fun o' => setObject (Z := Unit) oref o') σ1).1 →
      r.2.machineState.lastMachineTime = σ1.machineState.lastMachineTime := by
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

theorem ut_setCdt_lmA (t : Cdt) : UtLA (setCdt (Z := Unit) t) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ, σ) := hx
  obtain rfl : r = ((), { σ with cdt := t }) := hr
  exact rfl

theorem ut_modify_lmA {g : State Unit → State Unit} (h : ∀ σ, (g σ).machineState.lastMachineTime = σ.machineState.lastMachineTime) :
    UtLA (NonDet.modify g) := fun σ r hr => by
  obtain rfl : r = ((), g σ) := hr
  exact h σ

theorem ut_setOriginal_lmA (sl : CslotPtr) (v : Bool) : UtLA (setOriginal (Z := Unit) sl v) :=
  UtLA.bind (UtLA.gets _) fun _ => ut_modify_lmA fun _ =>
    rfl

theorem ut_doExtendedOp_lmA (eop : DetExtMonad Unit) : UtLA (doExtendedOp (Z := Unit) eop) := by
  unfold doExtendedOp
  refine UtLA.bind (.state fun σ r h => by obtain rfl : r = (σ, σ) := h; rfl) fun _ => ?_
  refine UtLA.bind (.state fun σ r h => by rw [h.2]) fun _ => ut_modify_lmA fun _ =>
    rfl

theorem ut_createCap_lmA (t : ApiObjectType) (bits : Nat) (src : CslotPtr) (dev : Bool) (x : CslotPtr × ObjRef) :
    UtLA (createCap (Z := Unit) t bits src dev x) := by
  obtain ⟨dest, oref⟩ := x
  unfold createCap
  exact UtLA.bind (UtLA.gets _) fun _ => UtLA.bind (UtLA.gets _) fun _ => UtLA.bind (ut_setCdt_lmA _) fun _ =>
    UtLA.bind (ut_doExtendedOp_lmA _) fun _ => UtLA.bind (ut_setOriginal_lmA _ _) fun _ => ut_setCap_lmA _ _

theorem ut_mapMx_lmA {α : Type} {f : α → NonDet (State Unit) Unit} (h : ∀ a, UtLA (f a)) (l : List α) :
    UtLA (NonDet.mapMx f l) := by
  induction l with
  | nil => unfold NonDet.mapMx; exact UtLA.pure _
  | cons a l ih => unfold NonDet.mapMx; exact UtLA.bind (h a) fun _ => ih

/-- A machine operation confined to the rest of the machine state keeps the last machine time. -/
def UtMopLA {α : Type} (mop : NonDet MachineState α) : Prop :=
  ∀ ms r, r ∈ (mop ms).1 → r.2.lastMachineTime = ms.lastMachineTime

theorem ut_machineOpLift_keepLA (f : MachineRestMonad Unit) : UtMopLA (machineOpLift f) := fun ms r hr => by
  obtain ⟨mr, e⟩ := (machineOpLift_restA f ms).2.2 r hr
  rw [e]

theorem ut_doMachineOp_lmA {α : Type} {mop : NonDet MachineState α} (h : UtMopLA mop) :
    UtLA (doMachineOp (Z := Unit) mop) := fun σ r hr => by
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

theorem ut_initArch_lmA (t : ApiObjectType) (dev : Bool) (ptr : ObjRef) (n sz : Nat) (refs : List ObjRef) :
    UtLA (initArchObjects (Z := Unit) t dev ptr n sz refs) := by
  unfold initArchObjects
  split_ifs
  · exact ut_mapMx_lmA (fun _ => ut_doMachineOp_lmA (ut_machineOpLift_keepLA _)) _
  · exact ut_mapMx_lmA (fun _ => ut_doMachineOp_lmA (ut_machineOpLift_keepLA _)) _
  · exact UtLA.pure _

theorem ut_retRegion_lmA (t : ApiObjectType) (ptr : ObjRef) (n bits : Nat) (dev : Bool) :
    UtLA (retypeRegionWith (Z := Unit) fl4ObjBitsApi ptr n bits t dev) := fun σ r hr => by
  rw [(utRetRegion_invA _ _ _ _ _ _ hr).2]
  split_ifs
  · rfl
  · exact rfl

/-- **The body keeps the last machine time.** -/
theorem utRtBody_lastA {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType} {objSz : Nat}
    {slots : List CslotPtr} {dev : Bool} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1) : r.2.machineState.lastMachineTime = σ.machineState.lastMachineTime := by
  have h : UtLA (utRtBodyA srcSlot base retypeBase t objSz slots dev) := by
    unfold utRtBodyA
    exact UtLA.bind (ut_getCap_lmA _) fun _ => UtLA.bind (UtLA.pure _) fun _ => UtLA.bind (UtLA.pure _) fun _ =>
      UtLA.bind (ut_setCap_lmA _ _) fun _ => UtLA.bind (ut_retRegion_lmA _ _ _ _ _) fun _ =>
        UtLA.bind (ut_initArch_lmA _ _ _ _ _ _) fun _ => ut_mapMx_lmA (fun x => ut_createCap_lmA _ _ _ _ x) _
  exact h σ r hr

end

end Fl4ProofsA64.P3
