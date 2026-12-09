/-
P3 (AArch64, Stage 6 `dev`, D2): **the spec side of a device Retype**: the outcome of `invoke_untyped`'s body for a
device Untyped (a device Untyped or device frame retype) split in two stages for `JStage3A`.

* `UtMsA`: the body of a device retype keeps the whole machine state (`initArchObjects` is a no-op for a device
  Untyped / frame).
* `utDevBody_splitA`: every outcome `r.2` of the body (`utRtBodyA … true`) is, off the new object addresses, a
  slot-only step `SpecSlotA σ σ1` (CNode contents, CDT, original caps) from the start state; `σ1` has the new
  addresses still free and `r.2` adds the default objects (`UtNewObjA σ1 r.2`). The first stage is what
  `JStage3A.of_slotWBfA` consumes, the second is a growth by data pages at addresses no record object names.

No named premise. New module.
-/
import Fl4ProofsA64.P3.UtDevNewA
import Fl4ProofsA64.P3.UtDevGrowA
import Fl4ProofsA64.P3.UtApSpecObjA
import Fl4ProofsA64.P3.UtRtUmA
import Fl4ProofsA64.P3.UtRtCapsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Classical

noncomputable section

open Fl4SpecA64 Fl4Spec

/-- Every outcome of `m` keeps the whole machine state. -/
def UtMsA {α : Type} (m : NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (m σ).1 → r.2.machineState = σ.machineState

theorem UtMsA.bind {α β : Type} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : UtMsA m)
    (hf : ∀ a, UtMsA (f a)) : UtMsA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact (hf x.1 x.2 r hr).trans (hm σ x hx)

theorem UtMsA.state {α : Type} {m : NonDet (State Unit) α} (h : ∀ σ r, r ∈ (m σ).1 → r.2 = σ) : UtMsA m :=
  fun σ r hr => by rw [h σ r hr]

theorem UtMsA.pure {α : Type} (a : α) : UtMsA (Pure.pure a : NonDet (State Unit) α) :=
  .state fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem UtMsA.gets {α : Type} (g : State Unit → α) : UtMsA (NonDet.gets g) :=
  .state fun σ r h => by obtain rfl : r = (g σ, σ) := h; rfl

theorem UtMsA.fail {α : Type} : UtMsA (NonDet.fail : NonDet (State Unit) α) :=
  fun _ _ h => absurd h (Set.notMem_empty _)

theorem UtMsA.assert (P : Prop) : UtMsA (NonDet.assert P : NonDet (State Unit) Unit) :=
  .state fun _ _ h => by obtain ⟨-, rfl⟩ := h; rfl

theorem UtMsA.assertOpt {α : Type} (o : Option α) : UtMsA (NonDet.assertOpt o : NonDet (State Unit) α) := by
  cases o
  · exact UtMsA.fail
  · exact .state fun σ r h => by obtain rfl : r = (_, σ) := h; rfl

theorem ut_getCap_msA (sl : CslotPtr) : UtMsA (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  have go : UtMsA (getObject (Z := Unit) oref) := .state fun _ _ h => (getObject_mem h).1
  refine UtMsA.bind go fun obj => ?_
  cases obj <;> dsimp only <;> first
    | exact UtMsA.bind UtMsA.fail fun _ => UtMsA.assertOpt _
    | exact UtMsA.bind (UtMsA.pure _) fun _ => UtMsA.assertOpt _
    | exact UtMsA.bind (UtMsA.assert _) fun _ => UtMsA.bind (UtMsA.pure _) fun _ => UtMsA.assertOpt _

theorem ut_setCap_msDevA (cap : Cap) (sl : CslotPtr) : UtMsA (setCap (Z := Unit) cap sl) := fun σ r hr => by
  obtain ⟨oref, cref⟩ := sl
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, -⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 hr
  subst e1
  have key : ∀ o : KernelObject, r ∈ ((Pure.pure o >>= fun o' => setObject (Z := Unit) oref o') σ1).1 →
      r.2.machineState = σ1.machineState := by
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

theorem ut_setCdt_msA (t : Cdt) : UtMsA (setCdt (Z := Unit) t) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ, σ) := hx
  obtain rfl : r = ((), { σ with cdt := t }) := hr
  exact rfl

theorem ut_modify_msA {g : State Unit → State Unit} (h : ∀ σ, (g σ).machineState = σ.machineState) :
    UtMsA (NonDet.modify g) := fun σ r hr => by
  obtain rfl : r = ((), g σ) := hr
  exact h σ

theorem ut_setOriginal_msA (sl : CslotPtr) (v : Bool) : UtMsA (setOriginal (Z := Unit) sl v) :=
  UtMsA.bind (UtMsA.gets _) fun _ => ut_modify_msA fun _ =>
    rfl

theorem ut_doExtendedOp_msA (eop : DetExtMonad Unit) : UtMsA (doExtendedOp (Z := Unit) eop) := by
  unfold doExtendedOp
  refine UtMsA.bind (.state fun σ r h => by obtain rfl : r = (σ, σ) := h; rfl) fun _ => ?_
  refine UtMsA.bind (.state fun σ r h => by rw [h.2]) fun _ => ut_modify_msA fun _ =>
    rfl

theorem ut_createCap_msA (t : ApiObjectType) (bits : Nat) (src : CslotPtr) (dev : Bool) (x : CslotPtr × ObjRef) :
    UtMsA (createCap (Z := Unit) t bits src dev x) := by
  obtain ⟨dest, oref⟩ := x
  unfold createCap
  exact UtMsA.bind (UtMsA.gets _) fun _ => UtMsA.bind (UtMsA.gets _) fun _ => UtMsA.bind (ut_setCdt_msA _) fun _ =>
    UtMsA.bind (ut_doExtendedOp_msA _) fun _ => UtMsA.bind (ut_setOriginal_msA _ _) fun _ => ut_setCap_msDevA _ _

theorem ut_mapMx_msA {α : Type} {f : α → NonDet (State Unit) Unit} (h : ∀ a, UtMsA (f a)) (l : List α) :
    UtMsA (NonDet.mapMx f l) := by
  induction l with
  | nil => unfold NonDet.mapMx; exact UtMsA.pure _
  | cons a l ih => unfold NonDet.mapMx; exact UtMsA.bind (h a) fun _ => ih


theorem ut_initArch_msA (t : ApiObjectType) (ptr : ObjRef) (n sz : Nat) (refs : List ObjRef)
    (hty : t = .untyped ∨ isFrameType t = true) :
    UtMsA (initArchObjects (Z := Unit) t true ptr n sz refs) := by
  have h2 : ¬ (t ∈ ({.archObject .pageTableObj, .archObject .vspaceObj} : Set ApiObjectType)) := by
    intro hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl <;> rcases hty with h | h <;> simp [isFrameType, archIsFrameType] at h
  unfold initArchObjects
  rw [if_neg (by simp), if_neg h2]
  exact UtMsA.pure _

theorem ut_retRegion_msA (t : ApiObjectType) (ptr : ObjRef) (n bits : Nat) (dev : Bool) :
    UtMsA (retypeRegionWith (Z := Unit) fl4ObjBitsApi ptr n bits t dev) := fun σ r hr => by
  rw [(utRetRegion_invA _ _ _ _ _ _ hr).2]
  split_ifs
  · rfl
  · exact rfl

/-- **The body of a device retype keeps the machine state.** -/
theorem utRtBody_msA {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType} {objSz : Nat}
    {slots : List CslotPtr} {σ : State Unit} {r : Unit × State Unit} (hty : t = .untyped ∨ isFrameType t = true)
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots true σ).1) :
    r.2.machineState = σ.machineState := by
  have h : UtMsA (utRtBodyA srcSlot base retypeBase t objSz slots true) := by
    unfold utRtBodyA
    exact UtMsA.bind (ut_getCap_msA _) fun _ => UtMsA.bind (UtMsA.pure _) fun _ => UtMsA.bind (UtMsA.pure _) fun _ =>
      UtMsA.bind (ut_setCap_msDevA _ _) fun _ => UtMsA.bind (ut_retRegion_msA _ _ _ _ _) fun _ =>
        UtMsA.bind (ut_initArch_msA _ _ _ _ _ hty) fun _ => ut_mapMx_msA (fun x => ut_createCap_msA _ _ _ _ x) _
  exact h σ r hr

section split
variable {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType} {objSz : Nat} {slots : List CslotPtr}
  {σ : State Unit} {r : Unit × State Unit}

set_option maxHeartbeats 4000000 in
/-- **The two stages of a device retype's spec outcome** (module docstring). -/
theorem utDevBody_splitA (hty : t = .untyped ∨ isFrameType t = true)
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots true σ).1)
    {rS : Nat} {csS : CnodeContents} (hS : σ.kheap srcSlot.1 = some (.cnode rS csS)) {capS : Cap}
    (hSwf : wellFormedCnodeN rS csS) (hcapS : csS srcSlot.2 = some capS)
    (hSa : srcSlot.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    (hd : ∀ d ∈ slots, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    (hfree : ∀ q ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t, t ≠ .untyped → σ.kheap q = none) :
    ∃ σ1 : State Unit, SpecSlotA σ σ1 ∧
      DpGrowA σ1 r.2 (fun q => t ≠ .untyped ∧ q ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
        (defaultObject t true objSz σ.curDomain) ∧
      σ1.machineState = σ.machineState ∧ σ1.cdt = r.2.cdt ∧ σ1.isOriginalCap = r.2.isOriginalCap ∧
      σ1.curDomain = σ.curDomain ∧
      (∀ q, (∀ r cs, σ.kheap q ≠ some (.cnode r cs)) → σ1.kheap q = σ.kheap q) ∧
      (∀ q rr cs, σ1.kheap q = some (.cnode rr cs) → wellFormedCnodeN rr cs →
        ∃ cs0, σ.kheap q = some (.cnode rr cs0) ∧ wellFormedCnodeN rr cs0) := by
  classical
  obtain ⟨hdom, hCn, hNew, hK, hcdt, horig, hcd⟩ := utRtBody_invA hr hS hcapS hSa hd
  have O := utRtBody_newObjA hr hS hcapS hSa hd hfree
  have ms : r.2.machineState = σ.machineState := utRtBody_msA hty hr
  have G := utRtBody_globA hr
  set P : ObjRef → Prop := fun q => t ≠ .untyped ∧ q ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t
    with hP
  let σ1 : State Unit := { r.2 with kheap := fun q => if P q then σ.kheap q else r.2.kheap q }
  have e1 : ∀ q, ¬ P q → σ1.kheap q = r.2.kheap q := fun q h => if_neg h
  have e2 : ∀ q, P q → σ1.kheap q = σ.kheap q := fun q h => if_pos h
  have hnp : ∀ q, ¬ P q → t = .untyped ∨ q ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t :=
    fun q h => by
      by_cases ht : t = .untyped
      · exact Or.inl ht
      · exact Or.inr fun hq => h ⟨ht, hq⟩
  have srcNe : ∀ q, σ.kheap q = none → q ≠ srcSlot.1 := fun q h e => by rw [e, hS] at h; cases h
  have eqA : ∀ q, q ≠ srcSlot.1 → ∀ u : KernelObject, (setObjA σ srcSlot.1 u).kheap q = σ.kheap q :=
    fun q h u => Function.update_of_ne h ..
  have hnone : ∀ q, ¬ P q → σ.kheap q = none → r.2.kheap q = none := by
    intro q hq h0
    have e := srcNe q h0
    have h1 := hK q (hnp q hq) (fun sz cn k => by rw [eqA q e _, h0] at k; cases k)
    rw [h1, eqA q e _]
    exact h0
  have hcn : ∀ q, ¬ P q → ∀ sz cn, σ.kheap q = some (.cnode sz cn) → ∃ cn', r.2.kheap q = some (.cnode sz cn') := by
    intro q hq sz cn h
    by_cases e : q = srcSlot.1
    · subst e
      rw [hS] at h
      have h' := Option.some.inj h
      injection h' with e1 e2
      subst e1
      exact ⟨_, (hCn srcSlot.1 rS _ (hnp _ hq) (Function.update_self ..)).1⟩
    · exact ⟨_, (hCn q sz cn (hnp q hq) ((eqA q e _).trans h)).1⟩
  have SS : SpecSlotA σ σ1 := by
    refine ⟨SpecGlobA.ofKey G.key, fun p => ?_⟩
    by_cases hp : P p
    · exact Or.inl (e2 p hp)
    · obtain h0 | ⟨ko, hσ⟩ : σ.kheap p = none ∨ ∃ ko, σ.kheap p = some ko := by
        cases h : σ.kheap p <;> simp
      · exact Or.inl (by rw [e1 p hp, hnone p hp h0, h0])
      · by_cases hc : ∃ sz cn, ko = .cnode sz cn
        · obtain ⟨sz, cn, rfl⟩ := hc
          obtain ⟨cn', h'⟩ := hcn p hp sz cn hσ
          exact Or.inr (Or.inl ⟨sz, cn, cn', hσ, by rw [e1 p hp]; exact h'⟩)
        · exact Or.inl (by
            rw [e1 p hp, hσ]
            exact O.keep p ko hσ (fun sz cn e => hc ⟨sz, cn, e⟩))
  have hkeepNc : ∀ q, (∀ r cs, σ.kheap q ≠ some (.cnode r cs)) → σ1.kheap q = σ.kheap q := by
    intro q hq
    by_cases hp : P q
    · exact e2 q hp
    · rw [e1 q hp]
      cases hσ : σ.kheap q with
      | none => exact hnone q hp hσ
      | some ko => exact O.keep q ko hσ (fun r cs e => hq r cs (by rw [hσ, e]))
  have hcnBack : ∀ q rr cs, σ1.kheap q = some (.cnode rr cs) → wellFormedCnodeN rr cs →
      ∃ cs0, σ.kheap q = some (.cnode rr cs0) ∧ wellFormedCnodeN rr cs0 := by
    intro q rr cs h wf
    have hp : ¬ P q := fun hp => by rw [e2 q hp, hfree q hp.2 hp.1] at h; cases h
    rw [e1 q hp] at h
    have og := hnp q hp
    by_cases c : ∃ sz cn, (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
        (some (.untypedCap true base (bitsOf capS) (unat (retypeBase + BitVec.ofNat 64 slots.length <<<
          fl4ObjBitsApi t objSz - base))))))).kheap q = some (.cnode sz cn)
    swap
    · rw [hK q og (fun sz cn k => c ⟨sz, cn, k⟩)] at h
      exact absurd ⟨rr, cs, h⟩ c
    obtain ⟨sz, cn, k⟩ := c
    obtain ⟨e, dm⟩ := hCn q sz cn og k
    rw [e] at h
    injection (Option.some.inj h) with k1 k2
    have wfc : wellFormedCnodeN rr cn := by
      unfold wellFormedCnodeN at wf ⊢
      rw [← wf, ← k2]
      ext j
      exact (not_congr (dm j)).symm
    by_cases es : q = srcSlot.1
    · have k' := k
      rw [es] at k'
      unfold setObjA at k'
      simp only [Function.update_self, Option.some.injEq] at k'
      injection k' with a1 a2
      refine ⟨csS, ?_, ?_⟩
      · rw [es, hS, a1, k1]
      · rw [← k1, ← a1]
        exact hSwf
    · refine ⟨cn, ?_, wfc⟩
      have k' : σ.kheap q = some (.cnode sz cn) := (Function.update_of_ne es _ _).symm.trans k
      rw [k', k1]
  refine ⟨σ1, SS, ?_, ms, rfl, rfl, G.dom, hkeepNc, hcnBack⟩
  refine ⟨fun q hq => (e1 q hq).symm, fun q hp => by rw [e2 q hp]; exact hfree q hp.2 hp.1, fun q hp => O.new q hp, SpecGlobA.ofKey rfl,
    rfl, rfl, rfl, fun ⟨q, hq⟩ => ?_⟩
  obtain ⟨dv, pg, hd⟩ : ∃ dv pg, defaultObject t true objSz σ.curDomain = .archObj (.dataPage dv pg) := by
    have ht : t ≠ .untyped := hq.1
    rcases hty with h | h
    · exact absurd h ht
    · cases t with
      | archObject a => cases a <;> simp [isFrameType, archIsFrameType, defaultObject, defaultArchObject] at h ⊢
      | _ => simp [isFrameType] at h
  exact ⟨dv, pg, hd⟩

end split

end

end Fl4ProofsA64.P3
