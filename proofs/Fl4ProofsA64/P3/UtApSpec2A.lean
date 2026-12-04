/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): **the rest of the spec-side bundle**. `utRt_specInA`
left the idle node words, the new original caps, the CNodes and the body's preconditions; here they come from the
record and the body's outcome, so `UtAsmSpecInA` of a RAM creation has no side hypothesis.

* `utWritesA_hitA`: a slot written by some pair of the list holds a default cap after the fold.
* `utRtBody_origA`: every original cap after the body is an old one at an unchanged slot, or sits on an object that
  existed before (the source or a destination) and is not null.
* `utRt_specAllA`: the bundle.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtApSpecA
import Fl4ProofsA64.P3.UtApSchedA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-- A slot written by some pair of the list holds a default cap after the fold of writes. -/
theorem utWritesA_hitA {t : ApiObjectType} {bits : Nat} {dev : Bool} {q : ObjRef} {idx : CnodeIndex}
    (l : List (CslotPtr × ObjRef)) (cn : CnodeContents) (h : ∃ x ∈ l, x.1 = (q, idx)) :
    ∃ o, utWritesA t bits dev l q cn idx = some (defaultCap t o bits dev) := by
  induction l generalizing cn with
  | nil =>
    obtain ⟨x, hx, -⟩ := h
    cases hx
  | cons a l ih =>
    have step : utWritesA t bits dev (a :: l) q cn = utWritesA t bits dev l q
        (if a.1.1 = q then Function.update cn a.1.2 (some (defaultCap t a.2 bits dev)) else cn) := by
      unfold utWritesA
      rw [List.foldl_cons]
    rw [step]
    by_cases later : ∃ x ∈ l, x.1 = (q, idx)
    · exact ih _ later
    · obtain ⟨x, hx, e⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx'
      swap
      · exact absurd ⟨x, hx', e⟩ later
      have off : ∀ y ∈ l, y.1 ≠ (q, idx) := fun y hy e' => later ⟨y, hy, e'⟩
      have e1 : x.1.1 = q := by rw [e]
      have e2 : x.1.2 = idx := by rw [e]
      refine ⟨x.2, ?_⟩
      rw [utWritesA_off l _ off, ite_eq_left e1, e2, Function.update_self]

/-- A default cap is never null. -/
theorem utDefaultCap_neNullA (t : ApiObjectType) (o : ObjRef) (bits : Nat) (dev : Bool) :
    defaultCap t o bits dev ≠ .nullCap := by
  cases t with
  | archObject a =>
    intro h
    exact Fl4SpecA64.Cap.noConfusion h
  | _ => exact fun h => Fl4SpecA64.Cap.noConfusion h

section
variable {σ : State Unit} {r : Unit × State Unit} {srcSlot : CslotPtr} {base retypeBase : Word}
  {t : ApiObjectType} {objSz : Nat} {slots : List CslotPtr} {dev : Bool}

/-- **The original caps after the body** (module docstring). `horig`: an old original slot is a slot of an object
that is a CNode or a TCB of the old spec heap. -/
theorem utRtBody_origA
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1)
    {rS : Nat} {csS : CnodeContents} (hS : σ.kheap srcSlot.1 = some (.cnode rS csS))
    (hSwf : wellFormedCnodeN rS csS) {d0 : Bool} {w : Word} {sbS iS : Nat}
    (hcapS : csS srcSlot.2 = some (.untypedCap d0 w sbS iS))
    (hSa : srcSlot.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    (hd : ∀ d ∈ slots, (∃ cn, σ.kheap d.1 = some (.cnode d.2.length cn) ∧ wellFormedCnodeN d.2.length cn) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    (hold : ∀ sl, σ.isOriginalCap sl = true → sl.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    (hlen : slots.length ≤ (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t).length) :
    ∀ sl, r.2.isOriginalCap sl = true →
      (σ.isOriginalCap sl = true ∧ specCapAtA r.2 sl = specCapAtA σ sl) ∨
        ((sl = srcSlot ∨ sl ∈ slots) ∧ specCapAtA r.2 sl ≠ some .nullCap) ∨
        (σ.isOriginalCap sl = true ∧ specCapAtA σ sl = none ∧ specCapAtA r.2 sl ≠ some .nullCap) := by
  have hd' : ∀ d ∈ slots, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t := fun d h => by
    obtain ⟨⟨cn, k, -⟩, g⟩ := hd d h
    exact ⟨⟨_, cn, k⟩, g⟩
  obtain ⟨-, hCn, -, hK, -, horig, -⟩ := utRtBody_invA hr hS hcapS hSa hd'
  have eb : bitsOf (.untypedCap d0 w sbS iS) = sbS := rfl
  rw [eb] at hCn hK
  obtain ⟨idx', hidx⟩ : ∃ i' : Nat, i' = unat (retypeBase + BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz -
      base) := ⟨_, rfl⟩
  rw [← hidx] at hCn hK
  -- the source after the body, when it is no destination
  have srcA : (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
      (some (.untypedCap dev base sbS idx'))))).kheap srcSlot.1 = some (.cnode rS (Function.update csS srcSlot.2
      (some (.untypedCap dev base sbS idx')))) := Function.update_self ..
  have eqA : ∀ q, q ≠ srcSlot.1 → (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
      (some (.untypedCap dev base sbS idx'))))).kheap q = σ.kheap q := fun q h => Function.update_of_ne h ..
  have domS : dom (Function.update csS srcSlot.2 (some (.untypedCap dev base sbS idx'))) = dom csS := by
    ext j
    by_cases j1 : j = srcSlot.2
    · subst j1
      show _ ≠ none ↔ _ ≠ none
      rw [Function.update_self, hcapS]
      simp
    · show _ ≠ none ↔ _ ≠ none
      rw [Function.update_of_ne j1]
  have wfS : wellFormedCnodeN rS (Function.update csS srcSlot.2 (some (.untypedCap dev base sbS idx'))) := by
    unfold wellFormedCnodeN at hSwf ⊢
    rw [domS]
    exact hSwf
  -- a CNode of the state after the source rewrite, off the new objects
  have cnodeR : ∀ q sz cn, q ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t →
      (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2 (some (.untypedCap dev base sbS idx'))))).kheap
        q = some (.cnode sz cn) → wellFormedCnodeN sz cn → ∀ idx,
      specCapAtA r.2 (q, idx) = utWritesA t objSz dev
        (slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)) q cn idx := by
    intro q sz cn off k wf idx
    obtain ⟨e, dm⟩ := hCn q sz cn (Or.inr off) k
    have wf' : wellFormedCnodeN sz (utWritesA t objSz dev
        (slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)) q cn) := by
      unfold wellFormedCnodeN at wf ⊢
      rw [← wf]
      ext j
      exact not_congr (dm j)
    unfold specCapAtA
    simp only [e]
    rw [ite_eq_left wf']
  intro sl h
  rw [horig sl] at h
  by_cases mem : sl ∈ slots
  · refine Or.inr (Or.inl ⟨Or.inr mem, ?_⟩)
    obtain ⟨⟨cn, k, wf⟩, off⟩ := hd sl mem
    have hit : ∃ x ∈ slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t), x.1 = (sl.1, sl.2) := by
      have : sl ∈ (slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)).map Prod.fst := by
        rw [List.map_fst_zip hlen]
        exact mem
      obtain ⟨x, hx, e⟩ := List.mem_map.1 this
      exact ⟨x, hx, e⟩
    by_cases es : sl.1 = srcSlot.1
    · have k' : (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
          (some (.untypedCap dev base sbS idx'))))).kheap sl.1 = some (.cnode rS (Function.update csS srcSlot.2
          (some (.untypedCap dev base sbS idx')))) := by rw [es]; exact srcA
      have kk := k
      rw [es, hS] at kk
      injection (Option.some.inj kk) with k1 k2
      have wf' : wellFormedCnodeN rS (Function.update csS srcSlot.2 (some (.untypedCap dev base sbS idx'))) := wfS
      have e := cnodeR sl.1 rS _ off k' wf' sl.2
      obtain ⟨o, g⟩ := utWritesA_hitA (t := t) (bits := objSz) (dev := dev) _
        (Function.update csS srcSlot.2 (some (.untypedCap dev base sbS idx'))) hit
      rw [show specCapAtA r.2 sl = specCapAtA r.2 (sl.1, sl.2) from rfl, e, g]
      exact fun c => utDefaultCap_neNullA _ _ _ _ (Option.some.inj c)
    · have k' := (eqA sl.1 es).trans k
      have e := cnodeR sl.1 _ cn off k' wf sl.2
      obtain ⟨o, g⟩ := utWritesA_hitA (t := t) (bits := objSz) (dev := dev) _ cn hit
      rw [show specCapAtA r.2 sl = specCapAtA r.2 (sl.1, sl.2) from rfl, e, g]
      exact fun c => utDefaultCap_neNullA _ _ _ _ (Option.some.inj c)
  rw [ite_eq_right mem] at h
  have off := hold sl h
  -- no destination writes this slot
  have noW : ∀ q idx, (q, idx) = sl → ∀ x ∈ slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t),
      x.1 ≠ (q, idx) := by
    intro q idx e x hx e'
    have m : x.1 ∈ slots := (List.of_mem_zip (show (x.1, x.2) ∈ _ from hx)).1
    rw [e', e] at m
    exact mem m
  by_cases es : sl = srcSlot
  · refine Or.inr (Or.inl ⟨Or.inl es, ?_⟩)
    have off' : srcSlot.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t := by rw [← es]; exact off
    have e := cnodeR srcSlot.1 rS _ off' srcA wfS srcSlot.2
    have ep : specCapAtA r.2 sl = specCapAtA r.2 (srcSlot.1, srcSlot.2) := by rw [es]
    rw [ep, e, utWritesA_off _ _ (noW _ _ es.symm), Function.update_self]
    exact fun c => Fl4SpecA64.Cap.noConfusion (Option.some.inj c)
  refine Or.inl ⟨h, ?_⟩
  by_cases c : ∃ sz cn, (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
      (some (.untypedCap dev base sbS idx'))))).kheap sl.1 = some (.cnode sz cn)
  swap
  · have ne : sl.1 ≠ srcSlot.1 := fun e => c ⟨rS, _, by rw [e]; exact srcA⟩
    unfold specCapAtA
    rw [hK _ (Or.inr off) (fun sz cn k => c ⟨sz, cn, k⟩), eqA _ ne]
  obtain ⟨sz, cn, k⟩ := c
  obtain ⟨e, dm⟩ := hCn sl.1 sz cn (Or.inr off) k
  have wfi : wellFormedCnodeN sz (utWritesA t objSz dev
      (slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)) sl.1 cn) ↔
      wellFormedCnodeN sz cn := by
    unfold wellFormedCnodeN
    have : dom (utWritesA t objSz dev (slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t))
        sl.1 cn) = dom cn := by
      ext j
      exact not_congr (dm j)
    rw [this]
  have wv : utWritesA t objSz dev (slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t))
      sl.1 cn sl.2 = cn sl.2 := utWritesA_off _ _ (noW _ _ rfl)
  have eR : specCapAtA r.2 sl = if wellFormedCnodeN sz cn then cn sl.2 else none := by
    unfold specCapAtA
    simp only [e, wfi, wv]
  by_cases es1 : sl.1 = srcSlot.1
  · rw [es1, srcA] at k
    injection (Option.some.inj k) with k1 k2
    have ei : sl.2 ≠ srcSlot.2 := fun c => es (Prod.ext es1 c)
    rw [eR, ← k1, ← k2, ite_eq_left wfS, Function.update_of_ne ei]
    unfold specCapAtA
    rw [es1, hS]
    simp only
    rw [ite_eq_left hSwf]
  · rw [eqA _ es1] at k
    rw [eR]
    unfold specCapAtA
    rw [k]

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ : State Unit} {m : McState} {x p sb fi : U64}
  {nt us aligned win : U64} {G' : MdbGhostA} {Tn Cn Vn : Set U64}

/-- **The spec-side bundle of a RAM creation** (module docstring). -/
theorem utRt_specAllA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (w : WritesIn st s s' (UtCrtWA st H OS s nt aligned (zA nt.val us) win.val))
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) (hus : us.val < 64)
    {srcSlot : CslotPtr} (hxc : cslotAddrA srcSlot = x)
    (hsrcS : ∃ q, srcSlot.1 = specPtr q ∧ Z.th q = some (.cnode srcSlot.2.length))
    {slots : List CslotPtr} (hlen : slots.length = win.val)
    (hdst : ∀ d ∈ slots, ∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length))
    {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot (specPtr p) (specPtr aligned) t us.val slots false σ).1) :
    UtAsmSpecInA st Z (utRtZA Z G' nt us aligned win.val Tn Cn Vn) OS s s' σ r.2 m (utRtMA m Tn) nt us aligned
      win.val := by
  have hn : nt.val < 15 := (objTypeOfA_some htt us.val).1
  have Cl : UtClrA st Z H s aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    utRt_winClrA J hx hc h1 h2
  have anchor : ∀ j, j < win.val → specPtr (bjA aligned (zA nt.val us) j) ≠ Fl4SpecA64.idleScPtr := by
    intro j hj
    have v := utRt_newValA W hj
    exact utRet_anchorA (st := st) J.idleAnchor hx hc (by omega) (by omega)
  have thFree : ∀ q, UtNewA false nt us aligned win.val q → Z.th q = none := utRt_ipcFreeA J hx hc W h1 h2
  have memA : ∀ q, q ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t ↔
      UtNewSpA aligned (zA nt.val us) win.val q := fun q => by
    rw [hlen, utRet_addrs_memA htt hus]
    rfl
  have thOff : ∀ q k, Z.th q = some k → ¬ UtNewSpA aligned (zA nt.val us) win.val (specPtr q) := fun q k hq =>
    utRt_relOffA (m := m) J Cl W rfl rfl anchor (Or.inl ⟨q, by rw [hq]; simp, rfl⟩)
  have specFree : ∀ q, UtNewSpA aligned (zA nt.val us) win.val q → σ.kheap q = none := by
    rintro q ⟨j, hj, rfl⟩
    exact utRt_ipcSpecFreeA J hx hc W h1 h2 ⟨j, hj, rfl⟩
  obtain ⟨qS, eqS, hqS⟩ := hsrcS
  obtain ⟨csS, hkS, hSwf, hsS⟩ := J.j.1.st.cnode qS _ hqS
  rw [← eqS] at hkS
  obtain ⟨capS, hcapS, hrelS⟩ := hsS srcSlot.2 rfl
  have eS : ∃ bb ii : Nat, capS = .untypedCap false (specPtr p) bb ii := by
    have ea : slotAddrA (specPtr qS) (Fl4SpecA64.ofBl srcSlot.2) = x := by rw [← hxc]; unfold cslotAddrA; rw [eqS]
    rw [ea, capAtA_eq, hc] at hrelS
    exact ⟨_, _, (show absCapA (.Untyped p sb fi false) = capS from hrelS.2).symm⟩
  obtain ⟨bS, iS, eS⟩ := eS
  rw [eS] at hcapS
  have dstCn : ∀ d ∈ slots, (∃ cn, σ.kheap d.1 = some (.cnode d.2.length cn) ∧ wellFormedCnodeN d.2.length cn) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := by
    intro d hd
    obtain ⟨q, eq, hq⟩ := hdst d hd
    obtain ⟨cs, hk, wf, -⟩ := J.j.1.st.cnode q _ hq
    rw [eq, memA]
    exact ⟨⟨cs, hk, wf⟩, thOff q _ hq⟩
  have hSa : srcSlot.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := by
    rw [eqS, memA]
    exact thOff qS _ hqS
  have hd : ∀ d ∈ slots, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := fun d h => by
    obtain ⟨⟨cn, k, -⟩, g⟩ := dstCn d h
    exact ⟨⟨_, cn, k⟩, g⟩
  have grow : ∀ q k, Z.th q = some k → utRtThA Z.th false nt us aligned win.val q = some k := fun q k h =>
    utRtTh_growA thFree h
  -- an original slot of the old state is a slot of `th`, off the new addresses
  have origOff : ∀ sl, σ.isOriginalCap sl = true →
      AbsSlotA Z.th sl ∧ sl.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := by
    intro sl h
    have A := J.origLive sl h
    obtain ⟨q, e, g⟩ := id A
    refine ⟨A, ?_⟩
    rw [memA, e]
    rcases g with g | ⟨g, -⟩ <;> exact thOff q _ g
  have notFree : ∀ q kd, Z.th q = some kd → ∀ y : U64, UtFreeA st OS s (fun _ => True) y.val →
      specPtr q ≠ specPtr y := by
    intro q kd hq y hy e
    have eq := ut_specPtr_injA e
    subst eq
    have none := J.specFree.heap q hy
    cases kd with
    | cnode rr =>
      obtain ⟨cs, hk, -⟩ := J.j.1.st.cnode q _ hq
      rw [hk] at none
      cases none
    | tcb =>
      obtain ⟨y, hk, -⟩ := J.j.1.st.tcb q hq
      rw [hk] at none
      cases none
    | other z =>
      obtain ⟨u, hu, q0, b0, f0, d0, hc0, -, l1, l2⟩ := hy
      have d := J.objAlloc q z (Or.inr (Or.inr (Or.inl ⟨_, hq, rfl⟩))) u hu q0 b0 f0 d0 hc0
      have := J.thPos q z hq
      rcases d with d | d | ⟨-, d⟩ <;> omega
  have keepAbs : ∀ sl, AbsSlotA Z.th sl → AbsSlotA (utRtThA Z.th false nt us aligned win.val) sl := by
    rintro sl ⟨q, e, g | ⟨g, i⟩⟩
    · exact ⟨q, e, Or.inl (grow q _ g)⟩
    · exact ⟨q, e, Or.inr ⟨grow q _ g, i⟩⟩
  have addrsLen : slots.length ≤
      (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t).length := by
    unfold fl4RetypeAddrs
    rw [List.length_map, List.length_range]
  have O := utRtBody_origA hr hkS hSwf hcapS hSa dstCn (fun sl h => (origOff sl h).2) addrsLen
  refine utRt_specInA J hr hkS hcapS hSa hd (fun q h g => ?_) thFree (fun q h g y => ?_) (fun c hc' o ho => ?_)
    (fun sl h => ?_) (fun q rr cs h wf => ?_)
  · rw [memA] at h
    obtain ⟨j, hj, e⟩ := h
    have eq := ut_specPtr_injA e
    subst eq
    have v := utRt_newValA W hj
    refine ⟨v.1, v.2, fun z => ?_⟩
    rw [z] at htt
    simp [objTypeOfA, eq_comm] at htt
    exact g htt
  · obtain ⟨y, hy⟩ := y
    have et : t = .tcbObject := by
      cases t with
      | untyped => exact absurd rfl g
      | tcbObject => rfl
      | capTableObject => exact Fl4SpecA64.KernelObject.noConfusion hy
      | endpointObject => exact Fl4SpecA64.KernelObject.noConfusion hy
      | notificationObject => exact Fl4SpecA64.KernelObject.noConfusion hy
      | schedContextObject => exact Fl4SpecA64.KernelObject.noConfusion hy
      | replyObject => exact Fl4SpecA64.KernelObject.noConfusion hy
      | archObject o => exact Fl4SpecA64.KernelObject.noConfusion hy
    have n1 : nt.val = 1 := by
      rw [et] at htt
      revert htt
      unfold objTypeOfA archDataToObjType
      intro htt
      interval_cases hv : nt.val <;> simp at htt <;> rfl
    rw [memA] at h
    obtain ⟨j, hj, e⟩ := h
    rw [e, fl4Ptr_specPtr, utRtTh_newA ⟨rfl, by omega, by omega, j, hj, rfl⟩]
    unfold utKindA
    rw [ite_eq_left n1]
  · have eb : L.nodeAt s' c o = L.nodeAt s c o := by
      unfold LawfulStore.nodeAt
      rw [w.1]
    rw [eb]
    have o1 : o.val < 4288 ∧ o.val % 8 = 0 ∧ o.val ≠ 88 := by
      rcases ho with rfl | rfl <;> simp [layout.node.IDLE_THREAD, layout.node.IDLE_SC]
    have nc := J.sq.nodes c hc'
    have al : Aligned (L.nodeAt s c o) := by
      show _ % 8 = 0
      rw [nodeAt_val nc o1.1]
      have := nc.align
      omega
    have Of := utRt_nodeOffA J hc' o1.1 rfl al (utRt_nodeNeNwA J hc' o1.1 o1.2.2)
    refine w.mem_eq al ?_
    rintro (h | ⟨-, g1, g2⟩ | h | ⟨u, hu, h⟩)
    · exact Of.1 h
    · rw [nodeAt_val nc o1.1] at g1 g2
      rcases Cl.nodes c hc' with g | g <;> omega
    · exact Of.2.2 h
    · exact Of.2.1 u hu h
  · rcases O sl h with ⟨g, e⟩ | ⟨g, ne⟩ | ⟨g, e, ne⟩
    · exact Or.inl ⟨g, e⟩
    · have A : AbsSlotA Z.th sl := by
        rcases g with rfl | g
        · exact ⟨qS, eqS, Or.inl hqS⟩
        · obtain ⟨q, eq, hq⟩ := hdst sl g
          exact ⟨q, eq, Or.inl hq⟩
      refine Or.inr ⟨fun y hy => ?_, keepAbs sl A, ne⟩
      obtain ⟨q, eq, hq | ⟨hq, -⟩⟩ := A <;> (rw [eq]; exact notFree q _ hq y hy)
    · obtain ⟨A, -⟩ := origOff sl g
      refine Or.inr ⟨fun y hy => ?_, keepAbs sl A, ne⟩
      obtain ⟨q, eq, hq | ⟨hq, -⟩⟩ := A <;> (rw [eq]; exact notFree q _ hq y hy)
  · by_cases g : t ≠ .untyped ∧ q ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t
    · have hNew := (utRtBody_invA hr hkS hcapS hSa hd).2.2.1
      rw [hNew g.1 q g.2] at h
      obtain ⟨e1, e2⟩ := utDefaultObject_cnodeA g.1 (Option.some.inj h)
      have et : t = .capTableObject := by
        have h' := Option.some.inj h
        cases t with
        | untyped => exact absurd rfl g.1
        | capTableObject => rfl
        | tcbObject => exact Fl4SpecA64.KernelObject.noConfusion h'
        | endpointObject => exact Fl4SpecA64.KernelObject.noConfusion h'
        | notificationObject => exact Fl4SpecA64.KernelObject.noConfusion h'
        | schedContextObject => exact Fl4SpecA64.KernelObject.noConfusion h'
        | replyObject => exact Fl4SpecA64.KernelObject.noConfusion h'
        | archObject o => exact Fl4SpecA64.KernelObject.noConfusion h'
      have n4 : nt.val = 4 := by
        rw [et] at htt
        revert htt
        unfold objTypeOfA archDataToObjType
        intro htt
        interval_cases hv : nt.val <;> simp at htt <;> rfl
      have m' := g.2
      rw [memA] at m'
      obtain ⟨j, hj, e⟩ := m'
      refine Or.inr ?_
      rw [e, fl4Ptr_specPtr, utRtTh_newA ⟨rfl, by omega, by omega, j, hj, rfl⟩, e1]
      unfold utKindA
      rw [ite_eq_right (by omega), ite_eq_left n4]
    refine Or.inl ?_
    have og : t = .untyped ∨ q ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := by
      by_cases e : t = .untyped
      · exact Or.inl e
      · exact Or.inr fun mem => g ⟨e, mem⟩
    obtain ⟨-, hCn, -, hK, -, -, -⟩ := utRtBody_invA hr hkS hcapS hSa hd
    by_cases c : ∃ sz cn, (setObjA σ srcSlot.1 (.cnode srcSlot.2.length (Function.update csS srcSlot.2 (some
        (.untypedCap false (specPtr p) (bitsOf (.untypedCap false (specPtr p) bS iS)) (unat (specPtr aligned +
          BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t us.val - specPtr p))))))).kheap q = some (.cnode sz cn)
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
      · rw [es, hkS, a1, k1]
      · rw [← k1, ← a1]
        exact hSwf
    · refine ⟨cn, ?_, wfc⟩
      have k' : σ.kheap q = some (.cnode sz cn) := (Function.update_of_ne es _ _).symm.trans k
      rw [k', k1]

end

end

end Fl4ProofsA64.P3
