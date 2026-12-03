/-
P3 (aarch64, A64-P3 Untyped W5): **the post-creation cap writes in `StateRelA`**, wired to A64 P1's `UtEnd`
(lead 01:47Z, items 1–2).

* `utArgs_dstOffA`: under a reset (a childless untyped) the destination slots lie off its region: each is covered
  by a CNode cap (`retype_dest.covC`), which is not a descendant (`reset_offCov`).
* `utCreateCap_invA`, `utMapCreate_invA`, `utRtBody_invA`: every outcome of the spec body after the reset — which
  CNode slots hold what, the `cdt` and original-cap updates.
* **`utEnd_stateRelA`**: `StateRelA` at the typed heap after the Retype, at FL4's final state and the spec's
  outcome. Old slots keep their cap (`CrtE.keep`), the untyped slot holds the lowered untyped, each destination the
  new object's cap (`CrtE.new`); new CNode words are zero (`CrtE.zero`), new TCB slot words (`DbgX`).

Hypotheses: `hsub` (the record's slots are in `OS1`, closure item A), the spec / FL4 slot correspondence (`hsrcS`,
`hdst`), `hsrcRel` (the lowered untyped's cap relation: FL4's new free index against the spec's), `hnewRel`
(`utNewCap_relA`). No named premise.
-/
import Fl4ProofsA64.P3.UtRtWitA
import Fl4ProofsA64.P3.UtRtInvA
import Fl4ProofsA64.P1.MdbLiveU
import Fl4ProofsA64.P1.MdbUtR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Item 1: the destinations under a reset -/

theorem utArgs_dstOffA {S : Type} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
    {Cs Sg Rp Nt OS : Set U64} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev) {reset : Bool} {aligned nt us dest off win : U64}
    (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (he : ∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) :
    ∀ j, j < win.val → djA dest off j ∈ OffR p.val (p.val + 2 ^ sb.val) OS := by
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, -⟩ := id hU
  have hm := R.stz.1.1
  have hdc := untyped.retype_dest.covC R.os R.ty hm (R.ext x hxm hx0) erd
  have hR := R.stz.1.2.1
  obtain ⟨G, par, hM, -, -, -, -, hT, hU'⟩ := id hm
  have hTA : TreeA st OS G par s0 := ⟨hM, hT, hU'⟩
  obtain ⟨v, hv⟩ := he
  have hnd := cdt.ensure_no_children.noDesc R.os hTA R.src R.cap (hR slot R.src (by rw [R.cap]; rfl)) hv
  intro j hj
  obtain ⟨hdO, z, hz, p', r', g', b', ez, hcv⟩ := hdc j hj
  refine ⟨hdO, reset_offCov hU' R.src R.cap hnd hz ?_⟩
  rw [ez]; exact hcv

/-- The destinations are distinct (their new caps have distinct bases). -/
theorem utEnd_dstInjA {S : Type} {st : machine.Store S} [L : LawfulStore st] {H H1 H' : Heap} {Cs OS OS1 : Set U64}
    {s0 s1 s' : S} {slot p sb : U64} {dev : Bool} {lo hi : Nat} {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) {j l : Nat}
    (hj : j < win.val) (hl : l < win.val) (e : djA dest off j = djA dest off l) : j = l := by
  have h := U.E.new j hj
  rw [e, U.E.new l hl] at h
  have := congrArg ptrA h
  rw [newCapA_ptr, newCapA_ptr] at this
  have v := congrArg UScalar.val this
  rw [(utEnd_bjA U hl).1, (utEnd_bjA U hj).1] at v
  have hX : 0 < 2 ^ (zA nt.val us).val := Nat.two_pow_pos _
  exact (Nat.eq_of_mul_eq_mul_right hX (by omega : l * 2 ^ (zA nt.val us).val = j * 2 ^ (zA nt.val us).val)).symm

/-! ## The spec's cap writes -/

open Fl4SpecA64 Fl4Spec

/-- `create_cap` into a CNode slot. -/
theorem utCreateCap_invA {t : ApiObjectType} {bits : Nat} {src dest : CslotPtr} {dev : Bool} {oref : ObjRef}
    {σ : State Unit} {r : Unit × State Unit} (hr : r ∈ (createCap (Z := Unit) t bits src dev (dest, oref) σ).1)
    {sz : Nat} {cn : CnodeContents} (hk : σ.kheap dest.1 = some (.cnode sz cn)) :
    dest.2 ∈ dom cn ∧ r.2.kheap = Function.update σ.kheap dest.1
        (some (.cnode sz (Function.update cn dest.2 (some (defaultCap t oref bits dev))))) ∧
      r.2.cdt = Function.update σ.cdt dest (some src) ∧
      r.2.isOriginalCap = Function.update σ.isOriginalCap dest true ∧ r.2.curDomain = σ.curDomain := by
  unfold createCap at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ.cdt dest, σ) := hx
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (σ.cdt, σ) := hx
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  obtain rfl : y = (σ, σ) := hy
  obtain rfl : x = ((), { σ with cdt := Function.update σ.cdt dest (some src) }) := hx
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have hx' : x.2.kheap = σ.kheap ∧ x.2.cdt = Function.update σ.cdt dest (some src) ∧
      x.2.isOriginalCap = σ.isOriginalCap ∧ x.2.curDomain = σ.curDomain := by
    unfold doExtendedOp at hx
    obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
    obtain rfl : y = (_, _) := hy
    obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
    have ey := hy.2
    obtain ⟨⟨u, es⟩, σy⟩ := y
    simp only at ey hx
    subst ey
    obtain rfl : x = ((), _) := hx
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u0, σ1⟩ := x
  simp only at hx' hr
  obtain ⟨k1, c1, o1, d1⟩ := hx'
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  obtain rfl : y = (σ1.isOriginalCap, σ1) := hy
  obtain rfl : x = ((), { σ1 with isOriginalCap := Function.update σ1.isOriginalCap dest true }) := hx
  -- `set_cap` on the CNode
  obtain ⟨oref', cref⟩ := dest
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := getObject_mem hz
  obtain ⟨obj, σ2⟩ := z
  simp only at e1 e2 hr hk
  subst e1
  have ho : obj = .cnode sz cn := by
    have : σ1.kheap oref' = some (.cnode sz cn) := by rw [k1]; exact hk
    exact Option.some.inj (e2.symm.trans this)
  subst ho
  simp only at hr
  split_ifs at hr with hc
  · obtain ⟨w, hw, hr⟩ := mem_bindA.1 hr
    obtain rfl : w = (KernelObject.cnode sz (Function.update cn cref (some (defaultCap t oref bits dev))), _) := hw
    obtain ⟨o0, -, h2⟩ := setObject_mem hr
    refine ⟨hc.1, ?_, ?_, ?_, ?_⟩ <;> rw [h2]
    · simp only [k1]
    · exact c1
    · simp only [o1]
    · exact d1
  · obtain ⟨w, hw, -⟩ := mem_bindA.1 hr
    exact absurd hw (Set.notMem_empty _)

/-- The contents of CNode `q` after the writes `l`. -/
def utWritesA (t : ApiObjectType) (bits : Nat) (dev : Bool) (l : List (CslotPtr × ObjRef)) (q : ObjRef)
    (cn : CnodeContents) : CnodeContents :=
  l.foldl (fun cn x => if x.1.1 = q then Function.update cn x.1.2 (some (defaultCap t x.2 bits dev)) else cn) cn

theorem utWritesA_off {t : ApiObjectType} {bits : Nat} {dev : Bool} {q : ObjRef} {idx : CnodeIndex}
    (l : List (CslotPtr × ObjRef)) (cn : CnodeContents) (h : ∀ x ∈ l, x.1 ≠ (q, idx)) :
    utWritesA t bits dev l q cn idx = cn idx := by
  induction l generalizing cn with
  | nil => rfl
  | cons a l ih =>
    unfold utWritesA at ih ⊢
    rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    split_ifs with ha
    · exact Function.update_of_ne (fun e => h a (List.mem_cons_self ..) (Prod.ext ha e.symm)) ..
    · rfl

theorem utWritesA_on {t : ApiObjectType} {bits : Nat} {dev : Bool} {q : ObjRef} {idx : CnodeIndex}
    (l : List (CslotPtr × ObjRef)) (cn : CnodeContents) (hnd : (l.map Prod.fst).Nodup) {o : ObjRef}
    (h : ((q, idx), o) ∈ l) : utWritesA t bits dev l q cn idx = some (defaultCap t o bits dev) := by
  induction l generalizing cn with
  | nil => cases h
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 h with e | h'
    · subst e
      have off : ∀ x ∈ l, x.1 ≠ (q, idx) := fun x hx e => hnd.1 (by
        have := List.mem_map_of_mem (f := Prod.fst) hx
        rw [e] at this; exact this)
      have e1 : utWritesA t bits dev (((q, idx), o) :: l) q cn =
          utWritesA t bits dev l q (Function.update cn idx (some (defaultCap t o bits dev))) := by
        unfold utWritesA
        rw [List.foldl_cons, ite_eq_left rfl]
      rw [e1, utWritesA_off l _ off]
      exact Function.update_self ..
    · exact ih _ hnd.2 h'

/-- Every outcome of the `create_cap` loop over CNode slots. -/
theorem utMapCreate_invA {t : ApiObjectType} {bits : Nat} {src : CslotPtr} {dev : Bool}
    (l : List (CslotPtr × ObjRef)) (σ : State Unit)
    (hc : ∀ x ∈ l, ∃ sz cn, σ.kheap x.1.1 = some (.cnode sz cn)) {r : Unit × State Unit}
    (hr : r ∈ (NonDet.mapMx (createCap (Z := Unit) t bits src dev) l σ).1) :
    (∀ q sz cn, σ.kheap q = some (.cnode sz cn) →
        r.2.kheap q = some (.cnode sz (utWritesA t bits dev l q cn)) ∧
          ∀ idx, (utWritesA t bits dev l q cn idx = none ↔ cn idx = none)) ∧
      (∀ q, (∀ sz cn, σ.kheap q ≠ some (.cnode sz cn)) → r.2.kheap q = σ.kheap q) ∧
      (∀ x, r.2.cdt x = if x ∈ l.map Prod.fst then some src else σ.cdt x) ∧
      (∀ x, r.2.isOriginalCap x = if x ∈ l.map Prod.fst then true else σ.isOriginalCap x) ∧
      r.2.curDomain = σ.curDomain := by
  induction l generalizing σ with
  | nil =>
    unfold NonDet.mapMx at hr
    obtain rfl : r = ((), σ) := hr
    exact ⟨fun q sz cn h => ⟨h, fun _ => Iff.rfl⟩, fun _ _ => rfl, fun x => by simp, fun x => by simp, rfl⟩
  | cons a l ih =>
    obtain ⟨dest, oref⟩ := a
    unfold NonDet.mapMx at hr
    obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
    obtain ⟨sz0, cn0, h0⟩ := hc _ (List.mem_cons_self ..)
    obtain ⟨hdom, k1, c1, o1, d1⟩ := utCreateCap_invA hx h0
    -- the CNodes stay CNodes
    have kh : ∀ q sz cn, σ.kheap q = some (.cnode sz cn) → x.2.kheap q = some (.cnode sz
        (if dest.1 = q then Function.update cn dest.2 (some (defaultCap t oref bits dev)) else cn)) := by
      intro q sz cn h
      rw [k1]
      by_cases e : dest.1 = q
      · subst e
        rw [h0] at h
        cases h
        rw [ite_eq_left rfl, Function.update_self]
      · rw [ite_eq_right e, Function.update_of_ne (Ne.symm e)]; exact h
    have knon : ∀ q, (∀ sz cn, σ.kheap q ≠ some (.cnode sz cn)) → x.2.kheap q = σ.kheap q := by
      intro q h
      rw [k1]
      exact Function.update_of_ne (fun e => h sz0 cn0 (by rw [e]; exact h0)) ..
    obtain ⟨A, B, C, D, E⟩ := ih x.2 (fun y hy => by
      obtain ⟨sz, cn, h⟩ := hc y (List.mem_cons_of_mem _ hy)
      exact ⟨sz, _, kh _ _ _ h⟩) hr
    refine ⟨fun q sz cn h => ?_, fun q h => ?_, fun y => ?_, fun y => ?_, E.trans d1⟩
    · obtain ⟨a1, a2⟩ := A q sz _ (kh q sz cn h)
      refine ⟨a1, fun idx => (a2 idx).trans ?_⟩
      split_ifs with e
      · subst e
        rw [h0] at h
        cases h
        by_cases ei : idx = dest.2
        · subst ei
          rw [Function.update_self]
          have : cn0 dest.2 ≠ none := hdom
          exact ⟨fun h => by simp at h, fun h => absurd h this⟩
        · rw [Function.update_of_ne ei]
      · exact Iff.rfl
    · have h' : ∀ sz cn, x.2.kheap q ≠ some (.cnode sz cn) := fun sz cn => by rw [knon q h]; exact h sz cn
      exact (B q h').trans (knon q h)
    · rw [C y, c1]
      by_cases e : y ∈ l.map Prod.fst
      · rw [ite_eq_left e, ite_eq_left (show y ∈ List.map Prod.fst ((dest, oref) :: l) from List.mem_cons_of_mem _ e)]
      · rw [ite_eq_right e]
        by_cases e' : y = dest
        · subst e'; rw [Function.update_self, ite_eq_left (by simp)]
        · rw [Function.update_of_ne e', ite_eq_right (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨e', e⟩)]
    · rw [D y, o1]
      by_cases e : y ∈ l.map Prod.fst
      · rw [ite_eq_left e, ite_eq_left (show y ∈ List.map Prod.fst ((dest, oref) :: l) from List.mem_cons_of_mem _ e)]
      · rw [ite_eq_right e]
        by_cases e' : y = dest
        · subst e'; rw [Function.update_self, ite_eq_left (by simp)]
        · rw [Function.update_of_ne e', ite_eq_right (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨e', e⟩)]

/-- A machine operation keeps the heap, the CDT, the original-cap map and the current domain. -/
theorem ut_mop_frameA {α : Type} (mop : NonDet MachineState α) (s : State Unit) (q : α × State Unit)
    (hq : q ∈ (doMachineOp (Z := Unit) mop s).1) : q.2.kheap = s.kheap ∧ q.2.cdt = s.cdt ∧
      q.2.isOriginalCap = s.isOriginalCap ∧ q.2.curDomain = s.curDomain := by
  let F : State Unit → State Unit → Prop := fun a b => b.kheap = a.kheap ∧ b.cdt = a.cdt ∧
    b.isOriginalCap = a.isOriginalCap ∧ b.curDomain = a.curDomain
  have tr : ∀ a b c, F a b → F b c → F a c := fun a b c h1 h2 =>
    ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
  have refl : ∀ a, F a a := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have bind : ∀ {β γ : Type} (m : NonDet (State Unit) β) (f : β → NonDet (State Unit) γ),
      (∀ a r, r ∈ (m a).1 → F a r.2) → (∀ x a r, r ∈ (f x a).1 → F a r.2) →
      ∀ a r, r ∈ ((m >>= f) a).1 → F a r.2 := by
    intro β γ m f hm hf a r hr
    obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
    exact tr _ _ _ (hm a x hx) (hf x.1 x.2 r hr)
  have : ∀ a r, r ∈ (doMachineOp (Z := Unit) mop a).1 → F a r.2 := by
    unfold doMachineOp
    refine bind _ _ (fun a r h => by obtain rfl : r = (a.machineState, a) := h; exact refl _) fun _ => ?_
    refine bind _ _ (fun a r h => by rw [h.2]; exact refl _) fun _ => ?_
    refine bind _ _ (fun a r h => by obtain rfl : r = ((), _) := h; exact ⟨rfl, rfl, rfl, rfl⟩) fun _ => ?_
    exact fun a r h => by obtain rfl : r = (_, a) := h; exact refl _
  exact this s q hq

/-- **Every outcome of the body** over CNode source and destination slots off the new addresses. -/
theorem utRtBody_invA {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType}
    {objSz : Nat} {slots : List CslotPtr} {dev : Bool} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1)
    {rS : Nat} {csS : CnodeContents} (hS : σ.kheap srcSlot.1 = some (.cnode rS csS)) {capS : Cap}
    (hcapS : csS srcSlot.2 = some capS)
    (hSa : srcSlot.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    (hd : ∀ d ∈ slots, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t) :
    let addrs := fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t
    let l := slots.zip addrs
    let u : Cap := .untypedCap dev base (bitsOf capS)
      (unat (retypeBase + BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz - base))
    let σa := setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2 (some u)))
    srcSlot.2 ∈ dom csS ∧
    (∀ q sz cn, t = .untyped ∨ q ∉ addrs → σa.kheap q = some (.cnode sz cn) →
        r.2.kheap q = some (.cnode sz (utWritesA t objSz dev l q cn)) ∧
          ∀ idx, (utWritesA t objSz dev l q cn idx = none ↔ cn idx = none)) ∧
      (t ≠ .untyped → ∀ q ∈ addrs, r.2.kheap q = some (defaultObject t dev objSz σ.curDomain)) ∧
      (∀ q, t = .untyped ∨ q ∉ addrs → (∀ sz cn, σa.kheap q ≠ some (.cnode sz cn)) → r.2.kheap q = σa.kheap q) ∧
      (∀ x, r.2.cdt x = if x ∈ slots then some srcSlot else σ.cdt x) ∧
      (∀ x, r.2.isOriginalCap x = if x ∈ slots then true else σ.isOriginalCap x) ∧
      r.2.curDomain = σ.curDomain := by
  intro addrs l u σa
  unfold utRtBodyA at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have hxv : x = (capS, σ) := by
    obtain ⟨e2, o, ho, hc⟩ := getCap_memA hx
    rw [hS] at ho
    cases ho
    exact Prod.ext (Option.some.inj (hc.symm.trans (show capOf (.cnode rS csS) srcSlot.2 = some capS from hcapS))) e2
  subst hxv
  simp only at hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain rfl : y = (BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz, σ) := hy
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain rfl : y = (retypeBase + BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz, σ) := hy
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  have hsc : srcSlot.2 ∈ dom csS ∧ y.2 = σa := by
    obtain ⟨o, c⟩ := srcSlot
    obtain ⟨z, hz, hy⟩ := mem_bindA.1 hy
    obtain ⟨e1, e2⟩ := getObject_mem hz
    obtain ⟨obj, σ1⟩ := z
    simp only at e1 e2 hy hS
    subst e1
    obtain rfl : obj = .cnode rS csS := Option.some.inj (e2.symm.trans hS)
    simp only at hy
    split_ifs at hy with hc
    · obtain ⟨w, hw, hy⟩ := mem_bindA.1 hy
      obtain rfl : w = (KernelObject.cnode rS (Function.update csS c (some u)), σ1) := hw
      obtain ⟨o0, -, h2⟩ := setObject_mem hy
      exact ⟨hc.1, h2⟩
    · obtain ⟨w, hw, -⟩ := mem_bindA.1 hy
      exact absurd hw (Set.notMem_empty _)
  obtain ⟨hdomS, ey⟩ := hsc
  obtain ⟨u0, σy⟩ := y
  simp only at ey hr
  subst ey
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := utRetRegion_invA _ _ _ _ _ _ hz
  obtain ⟨orefs, σb⟩ := z
  simp only at e1 e2 hr
  subst e1
  obtain ⟨w, hw, hr⟩ := mem_bindA.1 hr
  have wk : w.2.kheap = σb.kheap ∧ w.2.cdt = σb.cdt ∧ w.2.isOriginalCap = σb.isOriginalCap ∧
      w.2.curDomain = σb.curDomain := by
    have mm : ∀ (f : ObjRef → NonDet (State Unit) Unit),
        (∀ a s q, q ∈ (f a s).1 → q.2.kheap = s.kheap ∧ q.2.cdt = s.cdt ∧ q.2.isOriginalCap = s.isOriginalCap ∧
          q.2.curDomain = s.curDomain) → ∀ (l : List ObjRef) (s : State Unit) (q : Unit × State Unit),
        q ∈ (NonDet.mapMx f l s).1 → q.2.kheap = s.kheap ∧ q.2.cdt = s.cdt ∧
          q.2.isOriginalCap = s.isOriginalCap ∧ q.2.curDomain = s.curDomain := by
      intro f hf l
      induction l with
      | nil =>
        intro s q hq
        unfold NonDet.mapMx at hq
        obtain rfl : q = ((), s) := hq
        exact ⟨rfl, rfl, rfl, rfl⟩
      | cons a l ih =>
        intro s q hq
        unfold NonDet.mapMx at hq
        obtain ⟨b, hb, hq⟩ := mem_bindA.1 hq
        obtain ⟨a1, a2, a3, a4⟩ := hf a s b hb
        obtain ⟨b1, b2, b3, b4⟩ := ih b.2 q hq
        exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩
    unfold initArchObjects at hw
    split_ifs at hw
    · exact mm _ (fun a s q hq => ut_mop_frameA _ s q hq) _ _ _ hw
    · exact mm _ (fun a s q hq => ut_mop_frameA _ s q hq) _ _ _ hw
    · obtain rfl : w = ((), σb) := hw
      exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨wk1, wk2, wk3, wk4⟩ := wk
  -- the heap the `create_cap` loop starts from
  have kb : ∀ q, w.2.kheap q =
      if t ≠ .untyped ∧ q ∈ addrs then some (defaultObject t dev objSz σ.curDomain) else σa.kheap q := by
    intro q
    rw [wk1, e2]
    by_cases h : t = .untyped
    · rw [ite_eq_left h, ite_eq_right (fun g => g.1 h)]
    · rw [ite_eq_right h, utRetSt_kheapA]
      by_cases hq : q ∈ addrs
      · rw [ite_eq_left (show t ≠ .untyped ∧ q ∈ addrs from ⟨h, hq⟩)]
        exact ite_eq_left hq
      · rw [ite_eq_right (show ¬ (t ≠ .untyped ∧ q ∈ addrs) from fun g => hq g.2)]
        exact ite_eq_right hq
  have eb : σb.cdt = σ.cdt ∧ σb.isOriginalCap = σ.isOriginalCap ∧ σb.curDomain = σ.curDomain := by
    rw [e2]
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have zipfst : l.map Prod.fst = slots := by
    refine List.map_fst_zip ?_
    simp [addrs, fl4RetypeAddrs]
  have hcn : ∀ x ∈ l, ∃ sz cn, w.2.kheap x.1.1 = some (.cnode sz cn) := by
    intro x hx
    have hx1 : x.1 ∈ slots := by rw [← zipfst]; exact List.mem_map_of_mem hx
    obtain ⟨⟨sz, cn, h⟩, ha⟩ := hd _ hx1
    rw [kb, ite_eq_right (fun g => ha g.2)]
    by_cases e : x.1.1 = srcSlot.1
    · exact ⟨rS, _, by rw [e]; exact Function.update_self ..⟩
    · exact ⟨sz, cn, (Function.update_of_ne e ..).trans h⟩
  obtain ⟨A, B, C, D, E⟩ := utMapCreate_invA l w.2 hcn hr
  refine ⟨hdomS, fun q sz cn hq h => ?_, fun ht q hq => ?_, fun q hq h => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · exact A q sz cn (by rw [kb, ite_eq_right (fun g => hq.elim g.1 (fun n => n g.2))]; exact h)
  · have nc : ∀ sz cn, w.2.kheap q ≠ some (defaultObject t dev objSz σ.curDomain) →
        w.2.kheap q ≠ some (.cnode sz cn) := fun sz cn h =>
        absurd (by rw [kb, ite_eq_left (show t ≠ .untyped ∧ q ∈ addrs from ⟨ht, hq⟩)]) h
    by_cases hcnode : ∃ sz cn, w.2.kheap q = some (.cnode sz cn)
    · obtain ⟨sz, cn, h⟩ := hcnode
      have off : ∀ idx, utWritesA t objSz dev l q cn idx = cn idx := fun idx =>
        utWritesA_off l cn fun x hx e => by
          have hx1 : x.1 ∈ slots := by rw [← zipfst]; exact List.mem_map_of_mem hx
          exact (hd _ hx1).2 (by rw [e]; exact hq)
      rw [(A q sz cn h).1, funext off, ← h, kb, ite_eq_left (show t ≠ .untyped ∧ q ∈ addrs from ⟨ht, hq⟩)]
    · rw [B q (fun sz cn h => hcnode ⟨sz, cn, h⟩), kb, ite_eq_left (show t ≠ .untyped ∧ q ∈ addrs from ⟨ht, hq⟩)]
  · have : w.2.kheap q = σa.kheap q := by rw [kb, ite_eq_right (fun g => hq.elim g.1 (fun n => n g.2))]
    rw [B q (fun sz cn => by rw [this]; exact h sz cn), this]
  · rw [C x, zipfst, wk2, eb.1]
  · rw [D x, zipfst, wk3, eb.2.1]
  · rw [E, wk4, eb.2.2]

/-- The old objects' part of `utEnd_stateRelA`, over an abstract lowered-untyped cap `u`, write list `l` and set of
new addresses `New`. -/
theorem utStateOldA {S : Type} {st : machine.Store S} [L : LawfulStore st] {H1 : Heap} {Sg OS1 : Set U64}
    {s1 s' : S} {slot p sb : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (E : CrtE st H1 Sg OS1 s1 s' slot p sb dev aligned nt us dest off win)
    {th : TypedHeapA} {ksb : U64} (P : PlaceA th ksb) (hsub : ∀ y, IsSlotA th y → y ∈ OS1)
    {σ : State Unit} (hS : StateRelA th (L.mem s1) σ) {t : ApiObjectType} {srcSlot : CslotPtr}
    {slots : List CslotPtr} (hlen : slots.length = win.val) {r : State Unit} {u : Cap}
    {l : List (CslotPtr × ObjRef)} {New : ObjRef → Prop}
    {qS : U64} (eqS : srcSlot.1 = specPtr qS) {csS : CnodeContents}
    (hkS : σ.kheap srcSlot.1 = some (.cnode srcSlot.2.length csS)) {capS : Cap} (hcapS : csS srcSlot.2 = some capS)
    (newOff : ∀ q k, th q = some k → ¬ New (specPtr q))
    (hC : ∀ q sz cn, ¬ New q → (setObjA σ srcSlot.1 (.cnode srcSlot.2.length
        (Function.update csS srcSlot.2 (some u)))).kheap q = some (.cnode sz cn) →
      r.kheap q = some (.cnode sz (utWritesA t us.val dev l q cn)) ∧
        ∀ idx, (utWritesA t us.val dev l q cn idx = none ↔ cn idx = none))
    (hK : ∀ q, ¬ New q → (∀ sz cn, (setObjA σ srcSlot.1 (.cnode srcSlot.2.length
        (Function.update csS srcSlot.2 (some u)))).kheap q ≠ some (.cnode sz cn)) →
      r.kheap q = (setObjA σ srcSlot.1 (.cnode srcSlot.2.length (Function.update csS srcSlot.2 (some u)))).kheap q)
    (hsa : cslotAddrA srcSlot = slot) (absS : AbsSlotA th srcSlot)
    (hdst : ∀ j (h : j < slots.length), cslotAddrA (slots[j]'h) = djA dest off j ∧
      ∃ q, (slots[j]'h).1 = specPtr q ∧ th q = some (.cnode (slots[j]'h).2.length))
    (zipfst : l.map Prod.fst = slots) (nd : slots.Nodup)
    (hzip : ∀ j (h : j < slots.length), (slots[j]'h, specPtr (bjA aligned (zA nt.val us) j)) ∈ l)
    (hsrcRel : CapRelA (capA st s' slot) u)
    (hnewRel : ∀ j, j < win.val → CapRelA (newCapA nt.val (bjA aligned (zA nt.val us) j) us dev)
      (defaultCap t (specPtr (bjA aligned (zA nt.val us) j)) us.val dev)) :
    StateRelA th (L.mem s') r := by
  have absD : ∀ j (h : j < slots.length), AbsSlotA th (slots[j]'h) := fun j h => by
    obtain ⟨-, q, eq, hq⟩ := hdst j h
    exact ⟨q, eq, Or.inl hq⟩
  have cA : ∀ y, capAtA (L.mem s') y = capA st s' y ∧ capAtA (L.mem s1) y = capA st s1 y :=
    fun y => ⟨capAtA_eq .., capAtA_eq ..⟩
  have keep : ∀ sl, AbsSlotA th sl → sl ≠ srcSlot → sl ∉ slots → ∀ oc,
      SlotRelA (L.mem s1) (cslotAddrA sl) oc → SlotRelA (L.mem s') (cslotAddrA sl) oc := by
    intro sl habs hne hnd oc ⟨ac, e, hrel⟩
    refine ⟨ac, e, ?_⟩
    have hos := hsub _ (habs.isSlot P)
    have ys : cslotAddrA sl ≠ slot := fun e => hne (cslotAddrA_inj P habs absS (e.trans hsa.symm))
    have yd : ∀ j, j < win.val → cslotAddrA sl ≠ djA dest off j := fun j hj e => by
      have hj' : j < slots.length := by omega
      have := cslotAddrA_inj P habs (absD j hj') (e.trans (hdst j hj').1.symm)
      exact hnd (this ▸ List.getElem_mem hj')
    rw [(cA _).1, E.keep _ hos ys yd, ← (cA _).2]; exact hrel
  refine ⟨fun q rd hq => ?_, fun q hq => ?_⟩
  · obtain ⟨cs, hk, hwf, hs⟩ := hS.cnode q rd hq
    obtain ⟨cs', hk', hdom', hsl⟩ : ∃ cs', (setObjA σ srcSlot.1 (.cnode srcSlot.2.length
        (Function.update csS srcSlot.2 (some u)))).kheap (specPtr q) = some (.cnode rd cs') ∧
        (∀ idx, cs' idx = none ↔ cs idx = none) ∧
        ∀ idx : List Bool, idx.length = rd → ((specPtr q, idx) = srcSlot → cs' idx = some u)
          ∧ ((specPtr q, idx) ≠ srcSlot → cs' idx = cs idx) := by
      by_cases e : specPtr q = srcSlot.1
      · have eq : q = qS := ut_specPtr_injA (e.trans eqS)
        subst eq
        rw [← e] at hkS
        rw [hk] at hkS
        injection hkS with h1
        injection h1 with h2 h3
        subst h3
        refine ⟨_, by rw [e, h2]; exact Function.update_self .., fun idx => ?_, fun idx _ => ⟨fun es => ?_,
          fun es => ?_⟩⟩
        · by_cases ei : idx = srcSlot.2
          · subst ei
            rw [Function.update_self]
            exact ⟨fun h => by simp at h, fun h => by rw [hcapS] at h; cases h⟩
          · rw [Function.update_of_ne ei]
        · rw [← es]; exact Function.update_self ..
        · exact Function.update_of_ne (fun ei => es (Prod.ext e ei)) ..
      · refine ⟨cs, (Function.update_of_ne e ..).trans hk, fun _ => Iff.rfl, fun idx _ => ⟨fun es => ?_,
          fun _ => rfl⟩⟩
        exact absurd (congrArg Prod.fst es) e
    obtain ⟨hf, hdm⟩ := hC (specPtr q) rd cs' (newOff q _ hq) hk'
    refine ⟨_, hf, ?_, fun idx hl => ?_⟩
    · unfold wellFormedCnodeN at hwf ⊢
      rw [← hwf]
      ext i
      show utWritesA t us.val dev _ (specPtr q) cs' i ≠ none ↔ cs i ≠ none
      rw [Ne, Ne, hdm i, hdom' i]
    have habs : AbsSlotA th (specPtr q, idx) := ⟨q, rfl, Or.inl (hl ▸ hq)⟩
    have ea : slotAddrA (specPtr q) (ofBl idx) = cslotAddrA (specPtr q, idx) := rfl
    rw [ea]
    by_cases hd : (specPtr q, idx) ∈ slots
    · obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hd
      have hj' : j < win.val := by omega
      have hz := hzip j hj
      rw [ej] at hz
      refine ⟨_, utWritesA_on _ _ (by rw [zipfst]; exact nd) hz, ?_⟩
      rw [(cA _).1, ← ej, (hdst j hj).1, E.new j hj']
      exact hnewRel j hj'
    · rw [utWritesA_off _ _ (fun x hx e => hd (by rw [← e, ← zipfst]; exact List.mem_map_of_mem hx))]
      obtain ⟨a, b⟩ := hsl idx hl
      by_cases es : (specPtr q, idx) = srcSlot
      · refine ⟨_, a es, ?_⟩
        rw [(cA _).1, es, hsa]
        exact hsrcRel
      · rw [b es]
        exact keep _ habs es hd _ (hs idx hl)
  · obtain ⟨x, hk, hs⟩ := hS.tcb q hq
    have ne : specPtr q ≠ srcSlot.1 := fun e => by rw [e, hkS] at hk; cases hk
    have ka : (setObjA σ srcSlot.1 (.cnode srcSlot.2.length (Function.update csS srcSlot.2 (some u)))).kheap
        (specPtr q) = some (.tcb x) := (Function.update_of_ne ne ..).trans hk
    refine ⟨x, (hK _ (newOff q _ hq) (fun sz cn h => by rw [ka] at h; cases h)).trans ka, fun i hi => ?_⟩
    have habs : AbsSlotA th (specPtr q, tcbCnodeIndex i) := ⟨q, rfl, Or.inr ⟨hq, i, hi, rfl⟩⟩
    have ea : slotAddrA (specPtr q) (BitVec.ofNat 64 i) = cslotAddrA (specPtr q, tcbCnodeIndex i) := by
      have hi7 : i < 7 := hi
      unfold cslotAddrA
      rw [ofBl_tcbIdx i (by omega)]
    rw [ea]
    refine keep _ habs (fun e => ne (congrArg Prod.fst e)) (fun m => ?_) _ (ea ▸ hs i hi)
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
    obtain ⟨-, q', eq', hq'⟩ := hdst j hj
    rw [e] at eq'
    rw [ut_specPtr_injA eq', hq'] at hq
    cases hq

/-! ## `StateRelA` after the cap writes -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`StateRelA` after the Retype**: FL4's final state against the spec's outcome, at the new typed heap. -/
theorem utEnd_stateRelA {H H1 H' : Heap} {Cs OS OS1 : Set U64} {s0 s1 s' : S} {slot p sb : U64} {dev : Bool}
    {lo hi : Nat} {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    {th : TypedHeapA} {ksb : U64} (P : PlaceA th ksb) (hsub : ∀ y, IsSlotA th y → y ∈ OS1)
    {σ : State Unit} (hS : StateRelA th (L.mem s1) σ)
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) (hus : us.val < 64)
    {srcSlot : CslotPtr} {base : Word} {slots : List CslotPtr} (hlen : slots.length = win.val)
    {r : Unit × State Unit} (hr : r ∈ (utRtBodyA srcSlot base (specPtr aligned) t us.val slots dev σ).1)
    (hsrcS : cslotAddrA srcSlot = slot ∧ ∃ q, srcSlot.1 = specPtr q ∧ th q = some (.cnode srcSlot.2.length))
    (hdst : ∀ j (h : j < slots.length), cslotAddrA (slots[j]'h) = djA dest off j ∧
      ∃ q, (slots[j]'h).1 = specPtr q ∧ th q = some (.cnode (slots[j]'h).2.length))
    (hsn : ∀ j, j < win.val → djA dest off j ≠ slot)
    (hfree : ∀ j, j < win.val → th (bjA aligned (zA nt.val us) j) = none)
    (hal : aligned.val % 8 = 0) (hc47 : nt.val = 4 → us.val ≤ 47)
    (hsrcRel : ∀ capS, σ.kheap srcSlot.1 ≠ none → (∃ rS cs, σ.kheap srcSlot.1 = some (.cnode rS cs) ∧
        cs srcSlot.2 = some capS) →
      CapRelA (capA st s' slot) (.untypedCap dev base (bitsOf capS)
        (unat (specPtr aligned + BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t us.val - base))))
    (hnewRel : ∀ j, j < win.val → CapRelA (newCapA nt.val (bjA aligned (zA nt.val us) j) us dev)
      (defaultCap t (specPtr (bjA aligned (zA nt.val us) j)) us.val dev)) :
    StateRelA (utRtThA th dev nt us aligned win.val) (L.mem s') r.2 := by
  have hn : nt.val < 15 := (objTypeOfA_some htt us.val).1
  obtain ⟨hsa, qS, eqS, hqS⟩ := hsrcS
  obtain ⟨csS, hkS, hwfS, hsS⟩ := hS.cnode qS _ hqS
  rw [← eqS] at hkS
  obtain ⟨capS, hcapS, -⟩ := hsS srcSlot.2 rfl
  have newOff : ∀ q k, th q = some k →
      specPtr q ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := by
    intro q k hq m
    rw [hlen, utRet_addrs_memA htt hus] at m
    obtain ⟨j, hj, e⟩ := m
    rw [ut_specPtr_injA e, hfree j hj] at hq
    cases hq
  have hdc : ∀ d ∈ slots, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨-, q, eq, hq⟩ := hdst j hj
    obtain ⟨cs, hk, -⟩ := hS.cnode q _ hq
    rw [eq]
    exact ⟨⟨_, cs, hk⟩, newOff q _ hq⟩
  obtain ⟨hdomS, hC, hN, hK, -, -, hcd⟩ := utRtBody_invA hr hkS hcapS (eqS ▸ newOff qS _ hqS) hdc
  have absS : AbsSlotA th srcSlot := ⟨qS, eqS, Or.inl hqS⟩
  have absD : ∀ j (h : j < slots.length), AbsSlotA th (slots[j]'h) := fun j h => by
    obtain ⟨-, q, eq, hq⟩ := hdst j h
    exact ⟨q, eq, Or.inl hq⟩
  have snd : srcSlot ∉ slots := fun m => by
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
    exact hsn j (by omega) (by rw [← (hdst j hj).1, e, hsa])
  have nd : slots.Nodup := by
    refine List.nodup_iff_injective_get.2 fun a b e => ?_
    have ea := (hdst a.1 a.2).1
    have eb := (hdst b.1 b.2).1
    have e' : slots[a.1]'a.2 = slots[b.1]'b.2 := e
    rw [e', eb] at ea
    exact Fin.ext (utEnd_dstInjA U (by omega) (by omega) ea.symm)
  have zipfst : (slots.zip (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t)).map Prod.fst
      = slots := by
    refine List.map_fst_zip ?_
    simp [fl4RetypeAddrs]
  have old : StateRelA th (L.mem s') r.2 := by
    refine utStateOldA U.E P hsub hS hlen (u := .untypedCap dev base (bitsOf capS)
      (unat (specPtr aligned + BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t us.val - base)))
      (l := slots.zip (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t))
      (New := fun q => q ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t)
      eqS hkS hcapS newOff (fun q sz cn hq h => hC q sz cn (Or.inr hq) h) (fun q hq h => hK q (Or.inr hq) h) hsa absS hdst zipfst nd (fun j hj => ?_)
      (hsrcRel capS (by rw [hkS]; simp) ⟨_, csS, hkS, hcapS⟩) hnewRel
    have ha : j < (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t).length := by
      simpa [fl4RetypeAddrs] using hj
    have eaddr : (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t)[j]'ha =
        specPtr (bjA aligned (zA nt.val us) j) := by
      simp only [fl4RetypeAddrs, List.getElem_map, List.getElem_range, utRet_bitsA htt hus]
      exact utRet_ptrA _ _ _
    have hjz : j < (slots.zip (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t)).length := by
      rw [List.length_zip]; exact lt_min hj ha
    have := List.getElem_mem hjz
    rwa [List.getElem_zip, eaddr] at this
  have hbj : ∀ j, j < win.val → (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      aligned.val + j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by
    intro j hj
    have h1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    have := U.A.aw
    have := U.A.pf
    exact ⟨(utEnd_bjA U hj).1, by omega⟩
  -- an untyped retype makes no object: the typed heap is unchanged
  by_cases ht : t = .untyped
  · have n0 : nt.val = 0 := (objTypeOfA_some htt us.val).2.2.2.1.1 ht
    have e : utRtThA th dev nt us aligned win.val = th := by
      funext q
      exact ite_eq_right (fun h => h.2.1 n0)
    rw [e]
    exact old
  have res := utRt_stateRelA (th := th) (dev := dev) (aligned := aligned) (len := win.val) htt hus old P hfree hbj hal
    hc47 (fun _ _ => ⟨rfl, rfl⟩)
    (fun h4 hd w ha h1 h2 => U.E.zero hd (by unfold WKA; omega) w ha h1 h2)
    (fun h1 _ j hj K hK hK8 => (U.X.2.2 j hj h1).2.2.2.2.2 K hK hK8)
  have ek : (utRetStA t dev us.val (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) win.val us.val t) r.2).kheap =
      r.2.kheap := by
    funext q
    rw [utRetSt_kheapA]
    split_ifs with h
    · rw [hN ht q (by rw [hlen]; exact h), hcd]
    · rfl
  exact ⟨fun q rd hq => by rw [← ek]; exact res.cnode q rd hq, fun q hq => by rw [← ek]; exact res.tcb q hq⟩

end

end

end Fl4ProofsA64.P3
