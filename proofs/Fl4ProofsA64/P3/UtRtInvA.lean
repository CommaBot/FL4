/-
P3 (aarch64, A64-P3 Untyped W3, spec side): **the whole of FL4's `invoke_untyped` keeps SC objects and data pages**
off the new addresses, and has `retype_region`'s defaults at them (lead 01:35Z).

* `UtLeafKeepA σ σ'`: each heap entry is unchanged, or is neither before nor after an SC or a data page.
* `set_cap`, `create_cap`, `init_arch_objects` (cache maintenance only, for every type, VSpace ones included) and
  FL4's `vcpu::init` step all satisfy it, for every outcome.
* `utRetRegion_invA`: every outcome of `retype_region`.
* `utRtBodyA`: the body of `invoke_untyped` after its reset (`utInvoke_eqA`, by definition).
  **`utRtBody_leafA`**: every outcome is `σ →(leaf-keeping) σ1 →(retype_region) →(leaf-keeping)`.
* **`utInvoke_scSizeA`**, **`utInvoke_dataPageA`**: `scSize` after the body, and `utEnd_devFrDisjA`'s `hσ`.

`resetUntypedCap` (when the invocation resets) is `UtResetLoopA`'s and is not covered here. No named premise.
-/
import Fl4ProofsA64.P3.UtRtSpecA
import Fl4ProofsA64.P3.SpecFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Classical

noncomputable section

open Fl4SpecA64 Fl4Spec

/-- An SC object or a data page. -/
def UtLeafA (o : Option KernelObject) : Prop :=
  (∃ y k, o = some (.schedContext y k)) ∨ ∃ d pg, o = some (.archObj (.dataPage d pg))

/-- Every heap entry is kept, or is no SC or data page before and after. -/
def UtLeafKeepA (σ σ' : State Unit) : Prop :=
  ∀ q, σ'.kheap q = σ.kheap q ∨ (¬ UtLeafA (σ.kheap q) ∧ ¬ UtLeafA (σ'.kheap q))

theorem UtLeafKeepA.of_kheap {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : UtLeafKeepA σ σ' :=
  fun q => Or.inl (by rw [h])

theorem UtLeafKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : UtLeafKeepA σ1 σ2) (h2 : UtLeafKeepA σ2 σ3) :
    UtLeafKeepA σ1 σ3 := fun q => by
  rcases h1 q with a | ⟨a, a'⟩ <;> rcases h2 q with b | ⟨b, b'⟩
  · exact Or.inl (b.trans a)
  · exact Or.inr ⟨a ▸ b, b'⟩
  · exact Or.inr ⟨a, b ▸ a'⟩
  · exact Or.inr ⟨a, b'⟩

/-- A leaf entry is the same before and after. -/
theorem UtLeafKeepA.iff {σ σ' : State Unit} (h : UtLeafKeepA σ σ') {q : ObjRef} {o : KernelObject}
    (hl : UtLeafA (some o)) : σ'.kheap q = some o ↔ σ.kheap q = some o := by
  rcases h q with e | ⟨a, b⟩
  · rw [e]
  · exact ⟨fun e => absurd (e ▸ hl) b, fun e => absurd (e ▸ hl) a⟩

/-- Every outcome of `m` keeps the leaves. -/
def UtKA {α : Type} (m : NonDet (State Unit) α) : Prop := ∀ σ r, r ∈ (m σ).1 → UtLeafKeepA σ r.2

theorem UtKA.bind {α β : Type} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : UtKA m)
    (hf : ∀ a, UtKA (f a)) : UtKA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  exact (hm σ x hx).trans (hf x.1 x.2 r hr)

/-- A computation that does not change the heap. -/
theorem UtKA.heap {α : Type} {m : NonDet (State Unit) α} (h : ∀ σ r, r ∈ (m σ).1 → r.2.kheap = σ.kheap) :
    UtKA m := fun σ r hr => .of_kheap (h σ r hr)

theorem UtKA.pure {α : Type} (a : α) : UtKA (Pure.pure a : NonDet (State Unit) α) :=
  .heap fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem UtKA.gets {α : Type} (g : State Unit → α) : UtKA (NonDet.gets g) :=
  .heap fun σ r h => by obtain rfl : r = (g σ, σ) := h; rfl

theorem UtKA.modify {g : State Unit → State Unit} (h : ∀ σ, (g σ).kheap = σ.kheap) : UtKA (NonDet.modify g) :=
  .heap fun σ r hr => by obtain rfl : r = ((), g σ) := hr; exact h σ

theorem UtKA.fail {α : Type} : UtKA (NonDet.fail : NonDet (State Unit) α) :=
  fun _ _ h => absurd h (Set.notMem_empty _)

theorem UtKA.assert (P : Prop) : UtKA (NonDet.assert P : NonDet (State Unit) Unit) :=
  .heap fun _ _ h => by obtain ⟨-, rfl⟩ := h; rfl

theorem UtKA.assertOpt {α : Type} (o : Option α) : UtKA (NonDet.assertOpt o : NonDet (State Unit) α) := by
  cases o
  · exact UtKA.fail
  · exact .heap fun σ r h => by obtain rfl : r = (_, σ) := h; rfl

theorem ut_getCap_kA (sl : CslotPtr) : UtKA (getCap (Z := Unit) sl) := by
  obtain ⟨oref, cref⟩ := sl
  have go : UtKA (getObject (Z := Unit) oref) := .heap fun _ _ h => by rw [(getObject_mem h).1]
  refine UtKA.bind go fun obj => ?_
  cases obj <;> dsimp only <;> first
    | exact UtKA.bind UtKA.fail fun _ => UtKA.assertOpt _
    | exact UtKA.bind (UtKA.pure _) fun _ => UtKA.assertOpt _
    | exact UtKA.bind (UtKA.assert _) fun _ => UtKA.bind (UtKA.pure _) fun _ => UtKA.assertOpt _

theorem ut_setCap_kA (cap : Cap) (sl : CslotPtr) : UtKA (setCap (Z := Unit) cap sl) := fun σ r hr => by
  obtain ⟨oref, cref⟩ := sl
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 e2 hr
  subst e1
  have nl : ∀ o : KernelObject, ((∃ r cs, o = .cnode r cs) ∨ ∃ t, o = .tcb t) → ¬ UtLeafA (some o) := by
    rintro o (⟨r, cs, rfl⟩ | ⟨t, rfl⟩) (⟨y, k, e⟩ | ⟨d, pg, e⟩) <;> cases e
  have key : ∀ o, ((∃ r cs, o = .cnode r cs) ∨ ∃ t, o = .tcb t) → ((∃ r cs, obj = .cnode r cs) ∨ ∃ t, obj = .tcb t) →
      r ∈ ((Pure.pure o >>= fun o' => setObject (Z := Unit) oref o') σ1).1 → UtLeafKeepA σ1 r.2 := by
    intro o ho hobj h
    obtain ⟨y, hy, h⟩ := mem_bindA.1 h
    obtain rfl : y = (o, σ1) := hy
    obtain ⟨o0, -, hr2⟩ := setObject_mem h
    rw [hr2]
    intro q
    by_cases hq : q = oref
    · subst hq
      refine Or.inr ⟨by rw [e2]; exact nl _ hobj, ?_⟩
      simp only [Function.update_self]
      exact nl _ ho
    · exact Or.inl (Function.update_of_ne hq ..)
  have kfail : ∀ f : KernelObject → NonDet (State Unit) Unit, r ∈ ((NonDet.fail >>= f) σ1).1 → False := by
    intro f h
    obtain ⟨y, hy, -⟩ := mem_bindA.1 h
    exact absurd hy (Set.notMem_empty _)
  cases obj with
  | cnode sz cn =>
    simp only at hr
    split_ifs at hr
    · exact key _ (Or.inl ⟨_, _, rfl⟩) (Or.inl ⟨_, _, rfl⟩) hr
    · exact (kfail _ hr).elim
  | tcb t =>
    simp only at hr
    split_ifs at hr <;>
      first
      | exact (kfail _ hr).elim
      | exact key _ (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩) hr
  | _ =>
    try simp only at hr
    exact (kfail _ hr).elim

theorem ut_setCdt_kA (t : Cdt) : UtKA (setCdt (Z := Unit) t) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ, σ) := hx
  obtain rfl : r = ((), { σ with cdt := t }) := hr
  exact .of_kheap rfl

theorem ut_setOriginal_kA (sl : CslotPtr) (v : Bool) : UtKA (setOriginal (Z := Unit) sl v) :=
  UtKA.bind (UtKA.gets _) fun _ => UtKA.modify fun _ => rfl

theorem ut_doExtendedOp_kA (eop : DetExtMonad Unit) : UtKA (doExtendedOp (Z := Unit) eop) := by
  unfold doExtendedOp
  refine UtKA.bind (.heap fun σ r h => by obtain rfl : r = (σ, σ) := h; rfl) fun _ => ?_
  refine UtKA.bind (.heap fun σ r h => by rw [h.2]) fun _ => UtKA.modify fun _ => rfl

theorem ut_createCap_kA (t : ApiObjectType) (bits : Nat) (src : CslotPtr) (dev : Bool) (x : CslotPtr × ObjRef) :
    UtKA (createCap (Z := Unit) t bits src dev x) := by
  obtain ⟨dest, oref⟩ := x
  unfold createCap
  exact UtKA.bind (UtKA.gets _) fun _ => UtKA.bind (UtKA.gets _) fun _ => UtKA.bind (ut_setCdt_kA _) fun _ =>
    UtKA.bind (ut_doExtendedOp_kA _) fun _ => UtKA.bind (ut_setOriginal_kA _ _) fun _ => ut_setCap_kA _ _

theorem ut_mapMx_kA {α : Type} {f : α → NonDet (State Unit) Unit} (h : ∀ a, UtKA (f a)) (l : List α) :
    UtKA (NonDet.mapMx f l) := by
  induction l with
  | nil => unfold NonDet.mapMx; exact UtKA.pure _
  | cons a l ih => unfold NonDet.mapMx; exact UtKA.bind (h a) fun _ => ih

theorem ut_doMachineOp_kA {α : Type} (mop : NonDet MachineState α) : UtKA (doMachineOp (Z := Unit) mop) := by
  unfold doMachineOp
  exact UtKA.bind (UtKA.gets _) fun _ => UtKA.bind (.heap fun σ r h => by rw [h.2]) fun _ =>
    UtKA.bind (UtKA.modify fun _ => rfl) fun _ => UtKA.pure _

/-- `init_arch_objects` is cache maintenance only, for every type. -/
theorem ut_initArch_kA (t : ApiObjectType) (dev : Bool) (ptr : ObjRef) (n sz : Nat) (refs : List ObjRef) :
    UtKA (initArchObjects (Z := Unit) t dev ptr n sz refs) := by
  unfold initArchObjects
  split_ifs
  · exact ut_mapMx_kA (fun _ => ut_doMachineOp_kA _) _
  · exact ut_mapMx_kA (fun _ => ut_doMachineOp_kA _) _
  · exact UtKA.pure _

/-- FL4's `vcpu::init` step rewrites VCPU objects only. -/
theorem ut_vcpuInit_kA (refs : List ObjRef) :
    UtKA (NonDet.mapMx (fun v => (do
      let vcpu ← getVcpu (Z := Unit) v
      setVcpu v (fl4VcpuInit vcpu) : NonDet (State Unit) Unit)) refs) := by
  refine ut_mapMx_kA (fun v σ r hr => ?_) _
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have hv : x.2 = σ ∧ ∃ w, σ.kheap v = some (.archObj (.vcpu w)) := by
    change x ∈ ((NonDet.gets (vcpusOf (Z := Unit)) >>= fun m => NonDet.assertOpt (m v)) σ).1 at hx
    obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
    obtain rfl : y = (vcpusOf σ, σ) := hy
    simp only at hx
    cases h : vcpusOf σ v with
    | none => rw [h] at hx; exact absurd hx (Set.notMem_empty _)
    | some w =>
      rw [h] at hx
      obtain rfl : x = (w, σ) := hx
      refine ⟨rfl, w, ?_⟩
      cases hk : σ.kheap v with
      | none => simp [vcpusOf, aobjsOf, optMap, hk] at h
      | some o =>
        cases o <;> simp [vcpusOf, aobjsOf, optMap, aobjOf, hk] at h
        rename_i ao
        cases ao <;> simp [vcpuOf] at h
        rw [h]
  obtain ⟨e, w, hw⟩ := hv
  obtain ⟨o0, -, h2⟩ := setObject_mem hr
  rw [h2, e]
  intro q
  by_cases hq : q = v
  · subst hq
    refine Or.inr ⟨(by rw [hw]; rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h), ?_⟩
    simp only [Function.update_self]
    rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
  · exact Or.inl (Function.update_of_ne hq ..)

/-- Every outcome of `retype_region`. -/
theorem utRetRegion_invA (t : ApiObjectType) (ptr : ObjRef) (n bits : Nat) (dev : Bool) (σ : State Unit)
    {r : List ObjRef × State Unit} (hr : r ∈ (retypeRegionWith (Z := Unit) fl4ObjBitsApi ptr n bits t dev σ).1) :
    r.1 = fl4RetypeAddrs fl4ObjBitsApi ptr n bits t ∧
      r.2 = if t = .untyped then σ else utRetStA t dev bits (fl4RetypeAddrs fl4ObjBitsApi ptr n bits t) σ := by
  unfold retypeRegionWith at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (2 ^ fl4ObjBitsApi t bits, σ) := hx
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (fl4RetypeAddrs fl4ObjBitsApi ptr n bits t, σ) := hx
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : r = (fl4RetypeAddrs fl4ObjBitsApi ptr n bits t, x.2) := hr
  refine ⟨rfl, ?_⟩
  show x.2 = _
  by_cases h : t = .untyped
  · rw [ite_eq_left h]
    rw [show NonDet.when (t ≠ .untyped) _ = (NonDet.pure () : NonDet (State Unit) Unit) from
      ite_eq_right (fun g => g h)] at hx
    obtain rfl : x = ((), σ) := hx
    rfl
  · rw [ite_eq_right h]
    unfold NonDet.when at hx
    rw [ite_eq_left (show t ≠ .untyped from h)] at hx
    obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
    obtain rfl : y = (σ.kheap, σ) := hy
    obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
    obtain rfl : y = (σ.curDomain, σ) := hy
    obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
    obtain rfl : y = ((fl4RetypeAddrs fl4ObjBitsApi ptr n bits t).foldr
      (fun p kh => Function.update kh p (some (defaultObject t dev bits σ.curDomain))) σ.kheap, σ) := hy
    obtain rfl : x = ((), utRetStA t dev bits (fl4RetypeAddrs fl4ObjBitsApi ptr n bits t) σ) := hx
    rfl

/-- The body of FL4's `invoke_untyped` after its reset. -/
def utRtBodyA (srcSlot : CslotPtr) (base retypeBase : Word) (newType : ApiObjectType) (objSz : Nat)
    (slots : List CslotPtr) (isDevice : Bool) : NonDet (State Unit) Unit := do
  let cap ← getCap (Z := Unit) srcSlot
  let totalObjectSize ← Pure.pure (BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi newType objSz)
  let freeRef ← Pure.pure (retypeBase + totalObjectSize)
  setCap (.untypedCap isDevice base (bitsOf cap) (unat (freeRef - base))) srcSlot
  let orefs ← retypeRegionWith fl4ObjBitsApi retypeBase slots.length objSz newType isDevice
  initArchObjects newType isDevice retypeBase slots.length objSz orefs
  NonDet.mapMx (createCap newType objSz srcSlot isDevice) (slots.zip orefs)

theorem utInvoke_eqA (srcSlot : CslotPtr) (reset : Bool) (base retypeBase : Word) (newType : ApiObjectType)
    (objSz : Nat) (slots : List CslotPtr) (isDevice : Bool) :
    fl4InvokeUntyped (Z := Unit) (.retype srcSlot reset base retypeBase newType objSz slots isDevice) =
      (do
        NonDetE.whenE reset (resetUntypedCap srcSlot)
        NonDetE.liftE (utRtBodyA srcSlot base retypeBase newType objSz slots isDevice)) := rfl

/-- **Every outcome of the body**: leaf-keeping, `retype_region`, leaf-keeping. -/
theorem utRtBody_leafA {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType} (ht : t ≠ .untyped)
    {objSz : Nat} {slots : List CslotPtr} {dev : Bool} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1) :
    ∃ σ1, UtLeafKeepA σ σ1 ∧
      UtLeafKeepA (utRetStA t dev objSz (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t) σ1) r.2 := by
  unfold utRtBodyA at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have kget := ut_getCap_kA srcSlot σ x hx
  obtain ⟨cap, σ0⟩ := x
  simp only at kget hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain rfl : y = (BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz, σ0) := hy
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain rfl : y = (retypeBase + BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz, σ0) := hy
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  have k1 := ut_setCap_kA _ _ σ0 y hy
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  obtain ⟨-, e2⟩ := utRetRegion_invA _ _ _ _ _ _ hz
  rw [ite_eq_right ht] at e2
  refine ⟨y.2, kget.trans k1, ?_⟩
  rw [← e2]
  refine (UtKA.bind (ut_initArch_kA _ _ _ _ _ _) fun _ => ?_) z.2 r hr
  exact ut_mapMx_kA (fun x => ut_createCap_kA _ _ _ _ x) _

/-- An untyped retype keeps every leaf. -/
theorem utRtBody_leaf0A {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType} (ht : t = .untyped)
    {objSz : Nat} {slots : List CslotPtr} {dev : Bool} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1) : UtLeafKeepA σ r.2 := by
  unfold utRtBodyA at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have kget := ut_getCap_kA srcSlot σ x hx
  obtain ⟨cap, σ0⟩ := x
  simp only at kget hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain rfl : y = (BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz, σ0) := hy
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain rfl : y = (retypeBase + BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz, σ0) := hy
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  have k1 := ut_setCap_kA _ _ σ0 y hy
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  obtain ⟨-, e2⟩ := utRetRegion_invA _ _ _ _ _ _ hz
  rw [ite_eq_left ht] at e2
  refine (kget.trans k1).trans ?_
  rw [← e2]
  refine (UtKA.bind (ut_initArch_kA _ _ _ _ _ _) fun _ => ?_) z.2 r hr
  exact ut_mapMx_kA (fun x => ut_createCap_kA _ _ _ _ x) _

/-- Leaves off the new addresses are kept by the body. -/
theorem utRtBody_offA {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType}
    {objSz : Nat} {slots : List CslotPtr} {dev : Bool} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1) {q : ObjRef}
    (hq : q ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t) {o : KernelObject}
    (hl : UtLeafA (some o)) : r.2.kheap q = some o ↔ σ.kheap q = some o := by
  by_cases ht : t = .untyped
  · exact (utRtBody_leaf0A ht hr).iff hl
  obtain ⟨σ1, k1, k2⟩ := utRtBody_leafA ht hr
  rw [k2.iff hl, utRetSt_kheapA, ite_eq_right hq, k1.iff hl]

/-- **`scSize` after the body** (spec side by `invoke_untyped`'s outcome; heap side by `UtEnd`). -/
theorem utInvoke_scSizeA {S : Type} {st : machine.Store S} [L : LawfulStore st] {H H1 H' : Heap}
    {Cs OS OS1 : Set U64} {s0 s1 s' : S} {slot p sb : U64} {dev : Bool} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) (hus : us.val < 64)
    {srcSlot : CslotPtr} {base : Word} {slots : List CslotPtr} (hlen : slots.length = win.val) {m : McState}
    {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot base (specPtr aligned) t us.val slots dev σ).1)
    (h : ∀ c ∈ H1.scs, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) →
      n + minSchedContextBits ≤ H1.scBits c ∧
        (NotIdleScA m (scNameA m c) → n + minSchedContextBits = H1.scBits c))
    (hfree : ∀ j, j < win.val → H1 (bjA aligned (zA nt.val us) j) = none)
    (hanchor : ∀ j, j < win.val → specPtr (bjA aligned (zA nt.val us) j) ≠ idleScPtr)
    {c0 : U64} (hid : m.idleScOf m.curCore = specPtr c0) (hc0 : c0 ∈ H1.scs) :
    ∀ c ∈ H'.scs, ∀ x n, r.2.kheap (scNameA m c) = some (.schedContext x n) →
      n + minSchedContextBits ≤ H'.scBits c ∧
        (NotIdleScA m (scNameA m c) → n + minSchedContextBits = H'.scBits c) := by
  have hidle : ∀ j, j < win.val → specPtr (bjA aligned (zA nt.val us) j) ≠ m.idleScOf m.curCore :=
    fun j hj => utRet_idleScA hid hc0 (hfree j hj)
  have leaf : ∀ (x : SchedContext) (n : Nat), UtLeafA (some (.schedContext x n)) :=
    fun x n => Or.inl ⟨x, n, rfl⟩
  by_cases ht : t = .untyped
  · have n0 : nt.val = 0 := (objTypeOfA_some htt us.val).2.2.2.1.1 ht
    intro c hc x n hx
    rw [(utRtBody_leaf0A ht hr).iff (leaf x n)] at hx
    obtain ⟨z, hz⟩ := hc
    rcases U.ex c _ hz with old | ⟨-, j, -, -, hk⟩
    · have es : H'.scBits c = H1.scBits c := by unfold Heap.scBits; rw [old, hz]
      rw [es]; exact h c ⟨z, old⟩ x n hx
    · have := (newKind_sc hk).1
      exfalso; omega
  obtain ⟨σ1, k1, k2⟩ := utRtBody_leafA ht hr
  rw [hlen] at k2
  obtain ⟨hold, hnew⟩ := utRetSpec_scA htt hus (len := win.val) (H1 := H1) (m := m) σ1 dev hfree hanchor hidle
  intro c hc x n hx
  rw [k2.iff (leaf x n)] at hx
  obtain ⟨z, hz⟩ := hc
  rcases U.ex c _ hz with old | ⟨hd, j, hj, e, hk⟩
  · have es : H'.scBits c = H1.scBits c := by unfold Heap.scBits; rw [old, hz]
    rw [hold c ⟨z, old⟩] at hx
    rw [k1.iff (leaf x n)] at hx
    rw [es]; exact h c ⟨z, old⟩ x n hx
  · obtain ⟨h5, rfl⟩ := newKind_sc hk
    rw [e] at hx hz ⊢
    rw [hnew h5 j hj] at hx
    cases hx
    have es : H'.scBits (bjA aligned (zA nt.val us) j) = us.val := by unfold Heap.scBits; rw [hz]
    have := U.A.sc h5
    rw [es]
    have : minSchedContextBits = 7 := rfl
    exact ⟨by omega, fun _ => by omega⟩

/-- **`utEnd_devFrDisjA`'s spec premise** for the body: data pages off the untyped's free part are kept. -/
theorem utInvoke_dataPageA {nt us aligned p sb fi1 : U64} {t : ApiObjectType} (htt : objTypeOfA nt.val = some t)
    (hus : us.val < 64) {srcSlot : CslotPtr} {base : Word} {slots : List CslotPtr}
    {dev : Bool} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot base (specPtr aligned) t us.val slots dev σ).1)
    (hin : ∀ j, j < slots.length → p.val + fi1.val ≤ (bjA aligned (zA nt.val us) j).val ∧
      (bjA aligned (zA nt.val us) j).val < p.val + 2 ^ sb.val) :
    ∀ q : U64, ¬ (p.val + fi1.val ≤ q.val ∧ q.val < p.val + 2 ^ sb.val) →
      ∀ d pg, σ.kheap (specPtr q) = some (.archObj (.dataPage d pg)) →
        r.2.kheap (specPtr q) = some (.archObj (.dataPage d pg)) := by
  intro q hq d pg h
  refine (utRtBody_offA hr (fun m => ?_) (Or.inr ⟨d, pg, rfl⟩)).2 h
  rw [utRet_addrs_memA htt hus] at m
  obtain ⟨j, hj, e⟩ := m
  exact hq (ut_specPtr_injA e ▸ hin j hj)

end

end Fl4ProofsA64.P3
