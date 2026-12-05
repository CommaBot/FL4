/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): **the spec side of the IPC bundle** at an outcome of the
spec's retype body.

* `utRtBody_newObjA`: the outcome is a `UtNewObjA`: the new addresses were free and hold the default object, every
  other object that is no CNode is kept.
* `utRtBody_irqA`: the outcome keeps `SpecIrqA`. The new addresses are no IRQ-node address (`haddr`: for the IRQs of
  FL4 the node objects are occupied; for the others it is the record's `IrqRelA.nodeHi`) and no destination CNode is
  an IRQ node (`hdst`: destination CNodes have a nonzero radix).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtRtCapsA
import Fl4ProofsA64.P3.UtRtGlobA
import Fl4ProofsA64.P3.UtRtUmA
import Fl4ProofsA64.P3.UtFullIpcA
import Fl4ProofsA64.P3.UtChunkA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Fl4Spec Classical

noncomputable section

section
variable {σ : State Unit} {r : Unit × State Unit} {srcSlot : CslotPtr} {base retypeBase : Word}
  {t : ApiObjectType} {objSz : Nat} {slots : List CslotPtr} {dev : Bool}

/-- A slot of a fold of default-cap writes holds the old cap or a default cap of a pair of the list. -/
theorem utWritesA_casesA {t : ApiObjectType} {bits : Nat} {dev : Bool} {q : ObjRef} {idx : CnodeIndex}
    (l : List (CslotPtr × ObjRef)) (cn : CnodeContents) :
    utWritesA t bits dev l q cn idx = cn idx ∨
      ∃ x ∈ l, x.1 = (q, idx) ∧ utWritesA t bits dev l q cn idx = some (defaultCap t x.2 bits dev) := by
  induction l generalizing cn with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    have step : utWritesA t bits dev (a :: l) q cn = utWritesA t bits dev l q
        (if a.1.1 = q then Function.update cn a.1.2 (some (defaultCap t a.2 bits dev)) else cn) := by
      unfold utWritesA
      rw [List.foldl_cons]
    rw [step]
    rcases ih (if a.1.1 = q then Function.update cn a.1.2 (some (defaultCap t a.2 bits dev)) else cn) with h | h
    · by_cases ha : a.1.1 = q
      · rw [ite_eq_left ha] at h ⊢
        by_cases hi : idx = a.1.2
        · refine Or.inr ⟨a, List.mem_cons_self .., Prod.ext ha hi.symm, ?_⟩
          rw [h, hi, Function.update_self]
        · refine Or.inl ?_
          rw [h, Function.update_of_ne hi]
      · rw [ite_eq_right ha] at h ⊢
        exact Or.inl h
    · obtain ⟨x, hx, e1, e2⟩ := h
      exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, e1, e2⟩

/-- Only a capability-table default cap is a CNode cap. -/
theorem utDefaultCap_cnodeA {t : ApiObjectType} {o p : ObjRef} {bits n : Nat} {dev : Bool} {g : List Bool}
    (h : defaultCap t o bits dev = .cnodeCap p n g) : t = .capTableObject ∧ o = p := by
  cases t with
  | capTableObject =>
    injection h with h1
    exact ⟨rfl, h1⟩
  | _ => exact Fl4SpecA64.Cap.noConfusion h

/-- A default object holds no CNode cap. -/
theorem utDefaultObject_capA {t : ApiObjectType} (ht : t ≠ .untyped) {dev : Bool} {n : Nat} {d : Domain}
    {b : CnodeIndex} {a : Fl4SpecA64.Cap} (h : capOf (defaultObject t dev n d) b = some a) : a = .nullCap := by
  cases t with
  | untyped => exact absurd rfl ht
  | capTableObject =>
    change emptyCnode n b = some a at h
    unfold emptyCnode at h
    split_ifs at h
    exact (Option.some.inj h).symm
  | tcbObject =>
    change tcbCnodeMap (defaultTcb d) b = some a at h
    unfold tcbCnodeMap at h
    simp only [Function.update_apply] at h
    split_ifs at h <;> (cases h <;> rfl)
  | _ => cases h

/-- A default object that is a CNode is the empty CNode of a capability table. -/
theorem utDefaultObject_cnodeA {t : ApiObjectType} (ht : t ≠ .untyped) {dev : Bool} {n sz : Nat} {d : Domain}
    {cs : CnodeContents} (h : defaultObject t dev n d = .cnode sz cs) : sz = n ∧ cs = emptyCnode n := by
  cases t with
  | untyped => exact absurd rfl ht
  | capTableObject =>
    change KernelObject.cnode n (emptyCnode n) = .cnode sz cs at h
    injection h with h1 h2
    exact ⟨h1.symm, h2.symm⟩
  | tcbObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | endpointObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | notificationObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | schedContextObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | replyObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | archObject aobj => exact Fl4SpecA64.KernelObject.noConfusion h

variable (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1)
  {rS : Nat} {csS : CnodeContents} (hS : σ.kheap srcSlot.1 = some (.cnode rS csS))
include hr hS

/-- **The outcome of the body is a `UtNewObjA`** (module docstring). -/
theorem utRtBody_newObjA {capS : Fl4SpecA64.Cap} (hcapS : csS srcSlot.2 = some capS)
    (hSa : srcSlot.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    (hd : ∀ d ∈ slots, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    (hfree : ∀ q ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t, t ≠ .untyped → σ.kheap q = none) :
    UtNewObjA σ r.2 (fun q => t ≠ .untyped ∧ q ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
      (defaultObject t dev objSz σ.curDomain) := by
  obtain ⟨-, hCn, hNew, hK, -, -, -⟩ := utRtBody_invA hr hS hcapS hSa hd
  -- an old object that is no CNode is at no destination or source, so the body keeps it
  have srcNe : ∀ q ko, (∀ sz cn, ko ≠ .cnode sz cn) → σ.kheap q = some ko → q ≠ srcSlot.1 := by
    intro q ko ne h e
    rw [e, hS] at h
    exact ne _ _ (Option.some.inj h).symm
  have eqA : ∀ q, q ≠ srcSlot.1 → ∀ u : Fl4SpecA64.Cap,
      (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2 (some u)))).kheap q = σ.kheap q :=
    fun q h u => Function.update_of_ne h ..
  refine
    { fresh := fun p g => hfree p g.2 g.1
      new := fun p g => hNew g.1 p g.2
      keep := fun p ko h ne => ?_
      back := fun p ko h ne => ?_
      glob := utRtBody_globA hr
      um := utRtBody_umA hr }
  · have off : t = .untyped ∨ p ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t := by
      by_cases g : t = .untyped
      · exact Or.inl g
      exact Or.inr fun m => by rw [hfree p m g] at h; cases h
    have e := srcNe p ko ne h
    rw [hK p off (fun sz cn k => by
      rw [eqA p e, h] at k
      exact ne _ _ (Option.some.inj k)), eqA p e]
    exact h
  · by_cases g : t = .untyped ∨ p ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t
    · refine Or.inl ?_
      by_cases c : ∃ sz cn, (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2 (some
          (.untypedCap dev base (bitsOf capS) (unat (retypeBase +
            BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz - base))))))).kheap p = some (.cnode sz cn)
      · obtain ⟨sz, cn, k⟩ := c
        rw [(hCn p sz cn g k).1] at h
        exact absurd (Option.some.inj h).symm (ne _ _)
      · rw [hK p g (fun sz cn k => c ⟨sz, cn, k⟩)] at h
        by_cases e : p = srcSlot.1
        · exact absurd ⟨rS, _, by rw [e]; exact Function.update_self ..⟩ c
        · rwa [eqA p e] at h
    · have gt : t ≠ .untyped := fun e => g (Or.inl e)
      have gp : p ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t := by
        by_contra k
        exact g (Or.inr k)
      refine Or.inr ⟨⟨gt, gp⟩, ?_⟩
      rw [hNew gt p gp] at h
      exact (Option.some.inj h).symm

/-- **The outcome of the body keeps `SpecIrqA`** (module docstring). -/
theorem utRtBody_irqA (hI : SpecIrqA σ) {d0 : Bool} {sbS i0 : Nat}
    (hcapS : csS srcSlot.2 = some (.untypedCap d0 base sbS i0)) (hSwf : wellFormedCnodeN rS csS)
    (hSa : srcSlot.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    (hd : ∀ d ∈ slots, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    (hdb : d0 = dev)
    (haddr : t ≠ .untyped → ∀ i : Irq, σ.interruptIrqNode i ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase
      slots.length objSz t)
    (hdst : ∀ irq : Irq, irq.toNat < fl4IrqCount → ∀ d ∈ slots, d.1 ≠ σ.interruptIrqNode irq) :
    SpecIrqA r.2 := by
  obtain ⟨-, hCn, hNew, hK, -, -, -⟩ := utRtBody_invA hr hS hcapS hSa hd
  have G := utRtBody_globA hr
  subst hdb
  have eb : bitsOf (.untypedCap d0 base sbS i0) = sbS := rfl
  rw [eb] at hCn hK
  obtain ⟨idx', hidx⟩ : ∃ i' : Nat, i' = unat (retypeBase + BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz -
      base) := ⟨_, rfl⟩
  rw [← hidx] at hCn hK
  have Ha : SpecIrqA (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
      (some (.untypedCap d0 base sbS idx'))))) := ut_specIrq_setA (d' := d0) (i' := idx') hI hS hSwf hcapS
  have nd : (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
      (some (.untypedCap d0 base sbS idx'))))).interruptIrqNode = σ.interruptIrqNode := rfl
  have off : ∀ i : Irq, t = .untyped ∨ σ.interruptIrqNode i ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase
      slots.length objSz t := fun i => by
    by_cases g : t = .untyped
    · exact Or.inl g
    exact Or.inr (haddr g i)
  -- the IRQ nodes of FL4's IRQs are as before the objects are created
  have keepLow : ∀ i : Irq, i.toNat < fl4IrqCount →
      r.2.kheap (σ.interruptIrqNode i) = (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
        (some (.untypedCap d0 base sbS idx'))))).kheap (σ.interruptIrqNode i) := by
    intro i hi
    obtain ⟨cs, k, -⟩ := Ha.node.1.2 i hi
    rw [nd] at k
    rw [(hCn _ 0 cs (off i) k).1, k]
    congr 2
    funext b
    refine utWritesA_off _ cs fun x hx e => ?_
    have m : x.1 ∈ slots := (List.of_mem_zip (show (x.1, x.2) ∈ _ from hx)).1
    exact hdst i hi x.1 m (congrArg Prod.fst e)
  have nr : r.2.interruptIrqNode = σ.interruptIrqNode := G.irqN
  refine ⟨⟨⟨?_, fun i hi => ?_⟩, fun i hi n h => ?_⟩, fun i hi o b a ho hb => ?_, fun p o b a ho hb => ?_⟩
  · rw [nr]
    exact Ha.node.1.1
  · obtain ⟨cs, k, w⟩ := Ha.node.1.2 i hi
    rw [nd] at k
    refine ⟨cs, ?_, w⟩
    rw [nr, keepLow i hi]
    exact k
  · obtain ⟨cs, k, w⟩ := h
    rw [nr] at k
    refine Ha.node.2 i hi n ?_
    by_cases c : ∃ sz cn, (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
        (some (.untypedCap d0 base sbS idx'))))).kheap (σ.interruptIrqNode i) = some (.cnode sz cn)
    · obtain ⟨sz, cn, g⟩ := c
      obtain ⟨e, dm⟩ := hCn _ sz cn (off i) g
      rw [e] at k
      injection (Option.some.inj k) with e1 e2
      subst e1
      refine ⟨cn, by rw [nd]; exact g, ?_⟩
      unfold wellFormedCnodeN at w ⊢
      rw [← w, ← e2]
      ext j
      show cn j ≠ none ↔ utWritesA t objSz d0 _ _ cn j ≠ none
      exact (not_congr (dm j)).symm
    · rw [hK _ (off i) (fun sz cn g => c ⟨sz, cn, g⟩)] at k
      exact absurd ⟨n, cs, k⟩ c
  · rw [nr, keepLow i hi] at ho
    exact Ha.slot i hi o b a (by rw [nd]; exact ho) hb
  · rw [nr]
    by_cases g : t ≠ .untyped ∧ p ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t
    · rw [hNew g.1 p g.2] at ho
      rw [← Option.some.inj ho] at hb
      rw [utDefaultObject_capA g.1 hb]
      rintro ⟨_, _, _, _, e⟩
      cases e
    have og : t = .untyped ∨ p ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t := by
      by_cases e : t = .untyped
      · exact Or.inl e
      exact Or.inr fun m => g ⟨e, m⟩
    by_cases c : ∃ sz cn, (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
        (some (.untypedCap d0 base sbS idx'))))).kheap p = some (.cnode sz cn)
    · obtain ⟨sz, cn, k⟩ := c
      rw [(hCn p sz cn og k).1] at ho
      rw [← Option.some.inj ho] at hb
      change utWritesA t objSz d0 _ p cn b = some a at hb
      rcases utWritesA_casesA (t := t) (bits := objSz) (dev := d0) (q := p) (idx := b)
          (slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)) cn with h | ⟨x, hx, -, h⟩
      · rw [h] at hb
        have := Ha.ref p _ b a k hb
        rwa [nd] at this
      · rw [h] at hb
        rintro ⟨irq, hirq, n, gd, e⟩
        rw [← Option.some.inj hb] at e
        obtain ⟨et, eo⟩ := utDefaultCap_cnodeA e
        have m : x.2 ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t :=
          (List.of_mem_zip (show (x.1, x.2) ∈ _ from hx)).2
        rw [eo] at m
        exact haddr (by rw [et]; simp) irq m
    · rw [hK p og (fun sz cn k => c ⟨sz, cn, k⟩)] at ho
      have := Ha.ref p o b a ho hb
      rwa [nd] at this

end

end

end Fl4ProofsA64.P3
