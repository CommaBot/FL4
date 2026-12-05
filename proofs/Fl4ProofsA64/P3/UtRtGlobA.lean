/-
P3 (aarch64, A64-P3 Untyped W5, spec side): **what the body of `invoke_untyped` keeps of the spec state the relation
reads**.

* `utRtBody_globA`: every outcome of `utRtBodyA` keeps the globals (`SpecGlobA`).

No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtRtCapsA
import Fl4ProofsA64.P3.FrameA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Classical

noncomputable section

open Fl4SpecA64 Fl4Spec

/-- Every outcome of `m` keeps the globals. -/
def UtGA {α : Type} (m : NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (m σ).1 → SpecGlobA σ r.2

theorem UtGA.bind {α β : Type} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : UtGA m)
    (hf : ∀ a, UtGA (f a)) : UtGA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact (hm σ x hx).trans (hf x.1 x.2 r hr)

theorem UtGA.state {α : Type} {m : NonDet (State Unit) α} (h : ∀ σ r, r ∈ (m σ).1 → r.2 = σ) : UtGA m :=
  fun σ r hr => by rw [h σ r hr]; exact SpecGlobA.refl σ

theorem UtGA.pure {α : Type} (a : α) : UtGA (Pure.pure a : NonDet (State Unit) α) :=
  .state fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem UtGA.gets {α : Type} (g : State Unit → α) : UtGA (NonDet.gets g) :=
  .state fun σ r h => by obtain rfl : r = (g σ, σ) := h; rfl

theorem UtGA.fail {α : Type} : UtGA (NonDet.fail : NonDet (State Unit) α) :=
  fun _ _ h => absurd h (Set.notMem_empty _)

theorem UtGA.assert (P : Prop) : UtGA (NonDet.assert P : NonDet (State Unit) Unit) :=
  .state fun _ _ h => by obtain ⟨-, rfl⟩ := h; rfl

theorem UtGA.assertOpt {α : Type} (o : Option α) : UtGA (NonDet.assertOpt o : NonDet (State Unit) α) := by
  cases o
  · exact UtGA.fail
  · exact .state fun σ r h => by obtain rfl : r = (_, σ) := h; rfl

theorem ut_getCap_gA (sl : CslotPtr) : UtGA (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  have go : UtGA (getObject (Z := Unit) oref) := .state fun _ _ h => (getObject_mem h).1
  refine UtGA.bind go fun obj => ?_
  cases obj <;> dsimp only <;> first
    | exact UtGA.bind UtGA.fail fun _ => UtGA.assertOpt _
    | exact UtGA.bind (UtGA.pure _) fun _ => UtGA.assertOpt _
    | exact UtGA.bind (UtGA.assert _) fun _ => UtGA.bind (UtGA.pure _) fun _ => UtGA.assertOpt _

theorem ut_setCap_gA (cap : Cap) (sl : CslotPtr) : UtGA (setCap (Z := Unit) cap sl) := fun σ r hr => by
  obtain ⟨oref, cref⟩ := sl
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, -⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 hr
  subst e1
  have key : ∀ o : KernelObject, r ∈ ((Pure.pure o >>= fun o' => setObject (Z := Unit) oref o') σ1).1 →
      SpecGlobA σ1 r.2 := by
    intro o h
    obtain ⟨y, hy, h⟩ := mem_bindA.1 h
    obtain rfl : y = (o, σ1) := hy
    obtain ⟨o0, -, hr2⟩ := setObject_mem h
    rw [hr2]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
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

theorem ut_setCdt_gA (t : Cdt) : UtGA (setCdt (Z := Unit) t) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ, σ) := hx
  obtain rfl : r = ((), { σ with cdt := t }) := hr
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem ut_modify_gA {g : State Unit → State Unit} (h : ∀ σ, SpecGlobA σ (g σ)) :
    UtGA (NonDet.modify g) := fun σ r hr => by
  obtain rfl : r = ((), g σ) := hr
  exact h σ

theorem ut_setOriginal_gA (sl : CslotPtr) (v : Bool) : UtGA (setOriginal (Z := Unit) sl v) :=
  UtGA.bind (UtGA.gets _) fun _ => ut_modify_gA fun _ =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem ut_doExtendedOp_gA (eop : DetExtMonad Unit) : UtGA (doExtendedOp (Z := Unit) eop) := by
  unfold doExtendedOp
  refine UtGA.bind (.state fun σ r h => by obtain rfl : r = (σ, σ) := h; rfl) fun _ => ?_
  refine UtGA.bind (.state fun σ r h => by rw [h.2]) fun _ => ut_modify_gA fun _ =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem ut_createCap_gA (t : ApiObjectType) (bits : Nat) (src : CslotPtr) (dev : Bool) (x : CslotPtr × ObjRef) :
    UtGA (createCap (Z := Unit) t bits src dev x) := by
  obtain ⟨dest, oref⟩ := x
  unfold createCap
  exact UtGA.bind (UtGA.gets _) fun _ => UtGA.bind (UtGA.gets _) fun _ => UtGA.bind (ut_setCdt_gA _) fun _ =>
    UtGA.bind (ut_doExtendedOp_gA _) fun _ => UtGA.bind (ut_setOriginal_gA _ _) fun _ => ut_setCap_gA _ _

theorem ut_mapMx_gA {α : Type} {f : α → NonDet (State Unit) Unit} (h : ∀ a, UtGA (f a)) (l : List α) :
    UtGA (NonDet.mapMx f l) := by
  induction l with
  | nil => unfold NonDet.mapMx; exact UtGA.pure _
  | cons a l ih => unfold NonDet.mapMx; exact UtGA.bind (h a) fun _ => ih

theorem ut_doMachineOp_gA {α : Type} (mop : NonDet MachineState α) : UtGA (doMachineOp (Z := Unit) mop) := by
  unfold doMachineOp
  exact UtGA.bind (UtGA.gets _) fun _ => UtGA.bind (.state fun σ r h => by rw [h.2]) fun _ =>
    UtGA.bind (ut_modify_gA fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩) fun _ =>
      UtGA.pure _

theorem ut_initArch_gA (t : ApiObjectType) (dev : Bool) (ptr : ObjRef) (n sz : Nat) (refs : List ObjRef) :
    UtGA (initArchObjects (Z := Unit) t dev ptr n sz refs) := by
  unfold initArchObjects
  split_ifs
  · exact ut_mapMx_gA (fun _ => ut_doMachineOp_gA _) _
  · exact ut_mapMx_gA (fun _ => ut_doMachineOp_gA _) _
  · exact UtGA.pure _

theorem ut_retRegion_gA (t : ApiObjectType) (ptr : ObjRef) (n bits : Nat) (dev : Bool) :
    UtGA (retypeRegionWith (Z := Unit) fl4ObjBitsApi ptr n bits t dev) := fun σ r hr => by
  rw [(utRetRegion_invA _ _ _ _ _ _ hr).2]
  split_ifs
  · exact SpecGlobA.refl σ
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **The body keeps the globals.** -/
theorem utRtBody_globA {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType} {objSz : Nat}
    {slots : List CslotPtr} {dev : Bool} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1) : SpecGlobA σ r.2 := by
  have h : UtGA (utRtBodyA srcSlot base retypeBase t objSz slots dev) := by
    unfold utRtBodyA
    exact UtGA.bind (ut_getCap_gA _) fun _ => UtGA.bind (UtGA.pure _) fun _ => UtGA.bind (UtGA.pure _) fun _ =>
      UtGA.bind (ut_setCap_gA _ _) fun _ => UtGA.bind (ut_retRegion_gA _ _ _ _ _) fun _ =>
        UtGA.bind (ut_initArch_gA _ _ _ _ _ _) fun _ => ut_mapMx_gA (fun x => ut_createCap_gA _ _ _ _ x) _
  exact h σ r hr

end

end Fl4ProofsA64.P3
