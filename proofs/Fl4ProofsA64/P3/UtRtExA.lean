/-
P3 (aarch64, A64-P3 Untyped, non-emptiness): **the spec's `invoke_untyped` body has an outcome**.

The decode-level tops say of every outcome of `utRtBodyA` that the record holds after it; these lemmas give an outcome,
so those statements are not vacuous.

* `utRtBody_exA`: from CNode source and destination slots (`UtSlotOkA`) and, for a type that creates objects, free new
  addresses.
* `utRt_neA`: those inputs from the record `JStage3A` at the creation start and the decode's facts.

The cache maintenance of `init_arch_objects` needs no premise: `machine_op_lift` ignores failure. No named premise.
New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtRtRecA
import Fl4ProofsA64.P3.UtRtFrontA
import Fl4ProofsA64.P3.EmptyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

/-- A CNode slot of the spec heap: `get_cap` and `set_cap` on it have outcomes. -/
def UtSlotOkA (σ : State Unit) (sl : CslotPtr) : Prop :=
  ∃ cs, σ.kheap sl.1 = some (.cnode sl.2.length cs) ∧ wellFormedCnodeN sl.2.length cs

/-- `set_cap` of a CNode slot has an outcome: it keeps every CNode slot and every empty address. -/
theorem utSlotOk_setCapA {σ : State Unit} {sl : CslotPtr} (h : UtSlotOkA σ sl) (a : Cap) :
    ∃ σ', ((), σ') ∈ (setCap (Z := Unit) a sl σ).1 ∧ (∀ d, UtSlotOkA σ d → UtSlotOkA σ' d) ∧
      (∀ q, σ.kheap q = none → σ'.kheap q = none) := by
  obtain ⟨cs, hk, hwf⟩ := h
  refine ⟨_, setCap_cnode_memA a hk hwf rfl, fun d hd => ?_, fun q hq => ?_⟩
  · obtain ⟨cs', hk', hwf'⟩ := hd
    by_cases e : d.1 = sl.1
    · have g := hk'
      rw [e, hk] at g
      injection g with g
      injection g with el ec
      refine ⟨Function.update cs sl.2 (some a), ?_, ?_⟩
      · show Function.update σ.kheap sl.1 _ d.1 = _
        rw [e, Function.update_self, el]
      · rw [← el]; exact wf_updA a hwf rfl
    · exact ⟨cs', by show Function.update σ.kheap sl.1 _ d.1 = _; rw [Function.update_of_ne e]; exact hk', hwf'⟩
  · have e : q ≠ sl.1 := fun e => by rw [e, hk] at hq; cases hq
    show Function.update σ.kheap sl.1 _ q = none
    rw [Function.update_of_ne e]; exact hq

/-- `create_cap` into a CNode slot has an outcome, which keeps every CNode slot. -/
theorem utCreateCap_exA (t : ApiObjectType) (bits : Nat) (src : CslotPtr) (dev : Bool) {σ : State Unit}
    {x : CslotPtr × ObjRef} (h : UtSlotOkA σ x.1) :
    ∃ σ', ((), σ') ∈ (createCap (Z := Unit) t bits src dev x σ).1 ∧ ∀ d, UtSlotOkA σ d → UtSlotOkA σ' d := by
  obtain ⟨dest, oref⟩ := x
  let σ1 : State Unit := { σ with cdt := Function.update σ.cdt dest (some src) }
  let σ2 : State Unit := { σ1 with isOriginalCap := Function.update σ1.isOriginalCap dest true }
  have h2 : UtSlotOkA σ2 dest := h
  obtain ⟨σ3, m, keep, -⟩ := utSlotOk_setCapA h2 (defaultCap t oref bits dev)
  refine ⟨σ3, ?_, fun d hd => keep d hd⟩
  unfold createCap
  refine mem_bindA.2 ⟨(σ.cdt dest, σ), rfl, ?_⟩
  refine mem_bindA.2 ⟨(σ.cdt, σ), rfl, ?_⟩
  refine mem_bindA.2 ⟨((), σ1), mem_bindA.2 ⟨(σ, σ), rfl, rfl⟩, ?_⟩
  refine mem_bindA.2 ⟨((), σ1), doExtendedOp_memA _ _, ?_⟩
  refine mem_bindA.2 ⟨((), σ2), mem_bindA.2 ⟨(σ1.isOriginalCap, σ1), rfl, rfl⟩, ?_⟩
  exact m

/-- The `create_cap` loop over CNode slots has an outcome. -/
theorem utCreateCaps_exA (t : ApiObjectType) (bits : Nat) (src : CslotPtr) (dev : Bool)
    (l : List (CslotPtr × ObjRef)) : ∀ σ : State Unit, (∀ x ∈ l, UtSlotOkA σ x.1) →
      ∃ r, r ∈ (NonDet.mapMx (createCap (Z := Unit) t bits src dev) l σ).1 := by
  induction l with
  | nil => exact fun σ _ => ⟨((), σ), rfl⟩
  | cons a l ih =>
    intro σ h
    obtain ⟨σ', m, keep⟩ := utCreateCap_exA t bits src dev (h a List.mem_cons_self)
    obtain ⟨r, hr⟩ := ih σ' fun x hx => keep _ (h x (List.mem_cons_of_mem _ hx))
    exact ⟨r, mem_bindA.2 ⟨((), σ'), m, hr⟩⟩

/-- A lifted machine operation has an outcome, which keeps the heap (`ignore_failure`). -/
theorem utMachineOp_exA (f : MachineRestMonad Unit) (σ : State Unit) :
    ∃ σ', ((), σ') ∈ (doMachineOp (Z := Unit) (machineOpLift f) σ).1 ∧ σ'.kheap = σ.kheap := by
  have ne : ∀ s, ∃ x, x ∈ (ignoreFailure f s).1 := fun s => by
    unfold ignoreFailure
    split_ifs with h
    · exact ⟨_, rfl⟩
    · exact Set.nonempty_iff_ne_empty.2 h
  have lift : ∀ ms : MachineState, ∃ ms', ((), ms') ∈ (machineOpLift f ms).1 := fun ms => by
    obtain ⟨⟨⟨⟩, mr⟩, h⟩ := ne ms.machineStateRest
    refine ⟨{ ms with machineStateRest := mr }, ?_⟩
    unfold machineOpLift machineRestLift
    refine ⟨(ms.machineStateRest, ms), rfl, ?_⟩
    refine ⟨(((), mr), ms), ⟨h, rfl⟩, ?_⟩
    exact ⟨((), { ms with machineStateRest := mr }), rfl, rfl⟩
  obtain ⟨ms', h⟩ := lift σ.machineState
  refine ⟨{ σ with machineState := ms' }, ?_, rfl⟩
  unfold doMachineOp
  refine mem_bindA.2 ⟨(σ.machineState, σ), rfl, ?_⟩
  refine mem_bindA.2 ⟨(((), ms'), σ), ⟨h, rfl⟩, ?_⟩
  exact mem_bindA.2 ⟨((), { σ with machineState := ms' }), rfl, rfl⟩

private theorem utMapMx_heap_exA {α : Type} {g : α → NonDet (State Unit) Unit}
    (h : ∀ a σ, ∃ σ', ((), σ') ∈ (g a σ).1 ∧ σ'.kheap = σ.kheap) (l : List α) :
    ∀ σ : State Unit, ∃ σ', ((), σ') ∈ (NonDet.mapMx g l σ).1 ∧ σ'.kheap = σ.kheap := by
  induction l with
  | nil => exact fun σ => ⟨σ, rfl, rfl⟩
  | cons a l ih =>
    intro σ
    obtain ⟨σ1, m1, e1⟩ := h a σ
    obtain ⟨σ2, m2, e2⟩ := ih σ1
    exact ⟨σ2, mem_bindA.2 ⟨((), σ1), m1, m2⟩, e2.trans e1⟩

/-- `init_arch_objects` has an outcome, which keeps the heap. -/
theorem utInitArch_exA (t : ApiObjectType) (dev : Bool) (ptr : ObjRef) (n sz : Nat) (refs : List ObjRef)
    (σ : State Unit) :
    ∃ σ', ((), σ') ∈ (initArchObjects (Z := Unit) t dev ptr n sz refs σ).1 ∧ σ'.kheap = σ.kheap := by
  unfold initArchObjects
  split_ifs
  · exact utMapMx_heap_exA (fun _ s => utMachineOp_exA _ s) _ _
  · exact utMapMx_heap_exA (fun _ s => utMachineOp_exA _ s) _ _
  · exact ⟨σ, rfl, rfl⟩

/-- **The body has an outcome.** -/
theorem utRtBody_exA {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType} {objSz : Nat}
    {slots : List CslotPtr} {dev : Bool} {σ : State Unit} (hS : UtSlotOkA σ srcSlot)
    (hD : ∀ d ∈ slots, UtSlotOkA σ d)
    (hfree : t ≠ .untyped → ∀ q ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t, σ.kheap q = none) :
    ∃ r, r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1 := by
  obtain ⟨csS, hkS, hwfS⟩ := id hS
  obtain ⟨cap, hcap⟩ : ∃ c, csS srcSlot.2 = some c := by
    have g : srcSlot.2 ∈ dom csS := by rw [hwfS]; exact rfl
    exact Option.ne_none_iff_exists'.1 g
  have hg := getCap_cnode_memA (σ := σ) (idx := srcSlot.2) hkS hwfS hcap
  obtain ⟨σ1, m1, keep1, free1⟩ := utSlotOk_setCapA hS (.untypedCap dev base (bitsOf cap)
    (unat (retypeBase + BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz - base)))
  -- `retype_region`
  obtain ⟨orefs, σ2, m2, keep2⟩ : ∃ orefs σ2,
      (orefs, σ2) ∈ (retypeRegionWith (Z := Unit) fl4ObjBitsApi retypeBase slots.length objSz t dev σ1).1 ∧
        ∀ d, d ∈ slots → UtSlotOkA σ2 d := by
    by_cases ht : t = .untyped
    · refine ⟨fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t, σ1, ?_, fun d hd => keep1 _ (hD d hd)⟩
      unfold retypeRegionWith
      refine mem_bindA.2 ⟨(_, σ1), rfl, mem_bindA.2 ⟨(_, σ1), rfl, ?_⟩⟩
      refine mem_bindA.2 ⟨((), σ1), ?_, rfl⟩
      unfold NonDet.when
      rw [ite_eq_right (fun g => g ht)]
      rfl
    · refine ⟨_, _, utRetRegion_memA ht _ _ _ _ σ1, fun d hd => ?_⟩
      obtain ⟨cs, hk, hwf⟩ := keep1 _ (hD d hd)
      refine ⟨cs, ?_, hwf⟩
      rw [utRetSt_kheapA, ite_eq_right (fun g => ?_)]
      · exact hk
      · rw [free1 _ (hfree ht _ g)] at hk; cases hk
  obtain ⟨σ3, m3, e3⟩ := utInitArch_exA t dev retypeBase slots.length objSz orefs σ2
  obtain ⟨r, m4⟩ := utCreateCaps_exA t objSz srcSlot dev (slots.zip orefs) σ3 fun x hx => by
    obtain ⟨cs, hk, hwf⟩ := keep2 _ (List.of_mem_zip hx).1
    exact ⟨cs, by rw [e3]; exact hk, hwf⟩
  refine ⟨r, ?_⟩
  unfold utRtBodyA
  refine mem_bindA.2 ⟨(cap, σ), hg, ?_⟩
  refine mem_bindA.2 ⟨(_, σ), rfl, mem_bindA.2 ⟨(_, σ), rfl, ?_⟩⟩
  refine mem_bindA.2 ⟨((), σ1), m1, ?_⟩
  refine mem_bindA.2 ⟨(orefs, σ2), m2, ?_⟩
  exact mem_bindA.2 ⟨((), σ3), m3, m4⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N Ep Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The body has an outcome at a creation start**: the record there, the untyped cap in slot `x`, a window above its
free index, and CNode source and destination slots. -/
theorem utRt_neA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n J5 J7 s a σ m)
    {x : obj.Slot} {p sb fi nt us aligned : U64} {win : Nat} (hx : x ∈ OS)
    (hc : capA st s x = .Untyped p sb fi false) (W : UtWinZA nt aligned (zA nt.val us) win)
    (h1 : p.val + fi.val ≤ aligned.val) (h2 : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) (hus : us.val < 64)
    {srcSlot : CslotPtr} (hsrc : ∃ q, srcSlot.1 = specPtr q ∧ Z.th q = some (.cnode srcSlot.2.length))
    {slots : List CslotPtr} (hlen : slots.length = win)
    (hdst : ∀ d ∈ slots, ∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length)) (base : Word) :
    ∃ r, r ∈ (utRtBodyA srcSlot base (specPtr aligned) t us.val slots false σ).1 := by
  have ok : ∀ d : CslotPtr, (∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length)) → UtSlotOkA σ d := by
    rintro d ⟨q, e, hq⟩
    obtain ⟨cs, hk, hwf, -⟩ := J.j.1.st.cnode q _ hq
    exact ⟨cs, by rw [e]; exact hk, hwf⟩
  refine utRtBody_exA (ok _ hsrc) (fun d hd => ok _ (hdst d hd)) fun _ q hq => ?_
  rw [hlen, utRet_addrs_memA htt hus] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  have v := utRt_newValA W hj
  exact J.specFree.heap _ ⟨x, hx, p, sb, fi, false, hc, trivial, by omega, by omega⟩

end

/-- The creation window of a decode: aligned to the object size, and table and page objects at least a page. -/
theorem utWinZ_decA {nt us aligned : U64} {win : Nat} (hn : nt.val < 15) (hus : us.val < 64)
    (hz : (zA nt.val us).val < 64) (hpf : aligned.val + win * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hal : aligned.val % 2 ^ (zA nt.val us).val = 0) : UtWinZA nt aligned (zA nt.val us) win := by
  refine ⟨hz, hpf, hal, fun h => ?_, fun h => ?_⟩
  · rw [zA_valA nt us hn hus]
    unfold zOfA
    rcases h with h | h <;> rw [h] <;> simp
  · rw [zA_valA nt us hn hus]
    unfold zOfA
    rcases h with h | h <;> rw [h] <;> simp

end

end Fl4ProofsA64.P3
