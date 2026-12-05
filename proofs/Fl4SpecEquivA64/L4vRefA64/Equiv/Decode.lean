/-
Machine-checked equivalence between `L4vRefA64.Spec.ArchDecode_A` +
`L4vRefA64.Spec.Decode_A` and `Fl4SpecA64/Decode.lean`.

Covers all `ArchDecode_A` and `Decode_A` definitions plus:
- **Delta #6b (`decodeVsInvFlush_delta`)**: explicit divergence theorem against
  unmodified `ArchDecode_A.decode_vs_inv_flush`, which checks `v_end > pptrUserTop`
  (`0x0000_FFFF_FFFF_FFFF`), whereas `Fl4SpecA64.decodeVsInvFlush` checks
  `v_end > userVtop` (`0x0000_FFFF_FFFF_F000`). On `args = [0, pptrUserTop]` with an
  unmapped VSRoot page table cap, unmodified l4v throws `InvalidCapability 0` while
  `Fl4SpecA64` throws `IllegalOperation`.
- Patched `decode_vs_inv_flush_p`, `decode_fr_inv_map_p`, `decode_pt_inv_map_p`
  (Delta #6a/6b), `decode_untyped_invocation_p` (Delta #1d + Delta #4), and
  `decode_invocation_p` composing all 6 deltas cleanly with `patched_decodeInvocation_equiv`.
-/
import Fl4SpecA64.Decode
import L4vRefA64.Spec.ArchDecode_A
import L4vRefA64.Spec.Decode_A
import L4vRefA64.Patched
import L4vRefA64.Equiv.Interrupt

namespace L4vRefA64.Equiv.Decode

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Patched
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Invocations
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.CSpaceAcc
open L4vRefA64.Equiv.ArchVCPU
open L4vRefA64.Equiv.Retype
open L4vRefA64.Equiv.ArchVSpace
open L4vRefA64.Equiv.TcbAcc
open L4vRefA64.Equiv.IpcCancel
open L4vRefA64.Equiv.SchedContext
open L4vRefA64.Equiv.CSpace
open L4vRefA64.Equiv.Arch
open L4vRefA64.Equiv.Schedule
open L4vRefA64.Equiv.Tcb
open L4vRefA64.Equiv.Ipc
open L4vRefA64.Equiv.Interrupt
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## General helper lemmas for `Decode` -/

@[simp] private theorem holLtNat_iff (a b : Nat) : HolOrd.ltVal a b ↔ a < b := Iff.rfl
@[simp] private theorem holLeNat_iff (a b : Nat) : HolOrd.leVal a b ↔ a ≤ b := Iff.rfl
@[simp] private theorem holLtBv_iff {w : Nat} (a b : BitVec w) : HolOrd.ltVal a b ↔ a < b := Iff.rfl
@[simp] private theorem holLeBv_iff {w : Nat} (a b : BitVec w) : HolOrd.leVal a b ↔ a ≤ b := Iff.rfl

private theorem holBindE_assoc {σ ε α β γ : Type}
    (m : HolNonDet σ (Sum ε α)) (f : α → HolNonDet σ (Sum ε β)) (g : β → HolNonDet σ (Sum ε γ)) :
    holBindE (holBindE m f) g = holBindE m (fun a => holBindE (f a) g) := by
  funext s
  apply Prod.ext
  · ext ⟨r, s'⟩
    simp only [holBindE, holBind, holThrowError, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, s1⟩, ⟨⟨y, s2⟩, hm, hf⟩, hg⟩
      refine ⟨⟨y, s2⟩, hm, ?_⟩
      cases y with
      | inl e =>
        simp only [] at hf
        rcases hf with ⟨rfl, rfl⟩
        simp only [] at hg
        rcases hg with ⟨rfl, rfl⟩
        rfl
      | inr a => exact ⟨⟨x, s1⟩, hf, hg⟩
    · rintro ⟨⟨y, s2⟩, hm, hfg⟩
      cases y with
      | inl e =>
        simp only [] at hfg
        rcases hfg with ⟨rfl, rfl⟩
        exact ⟨⟨Sum.inl e, s'⟩, ⟨⟨Sum.inl e, s'⟩, hm, rfl⟩, rfl⟩
      | inr a =>
        rcases hfg with ⟨⟨x, s1⟩, hf, hg⟩
        exact ⟨⟨x, s1⟩, ⟨⟨Sum.inr a, s2⟩, hm, hf⟩, hg⟩
  · apply Bool.eq_iff_iff.mpr
    have hfail : ∀ {α' β' : Type} (m' : HolNonDet σ (Sum ε α')) (f' : α' → HolNonDet σ (Sum ε β')) (s0 : σ),
        (holBindE m' f' s0).2 = true ↔
          (m' s0).2 = true ∨ ∃ x ∈ (m' s0).1,
            match x.1 with
            | Sum.inl _ => False
            | Sum.inr a => (f' a x.2).2 = true := by
      intro α' β' m' f' s0
      unfold holBindE holBind
      rw [decide_eq_true_eq]
      apply or_congr_right
      apply exists_congr; intro x
      apply and_congr_right; intro _
      cases x.1 with
      | inl e => simp [holThrowError, holReturn]
      | inr a => rfl
    rw [hfail, hfail, hfail]
    constructor
    · rintro ((hm | ⟨⟨y, s2⟩, hm, hf⟩) | ⟨⟨x, s1⟩, hmem, hgx⟩)
      · exact Or.inl hm
      · refine Or.inr ⟨⟨y, s2⟩, hm, ?_⟩
        cases y with
        | inl e => exact False.elim hf
        | inr a => dsimp only; rw [hfail]; exact Or.inl hf
      · simp only [holBindE, holBind, holThrowError, Set.mem_ofPred_eq] at hmem
        rcases hmem with ⟨⟨y, s2⟩, hm, hf⟩
        refine Or.inr ⟨⟨y, s2⟩, hm, ?_⟩
        cases y with
        | inl e =>
          simp only [] at hf
          rcases hf with ⟨rfl, rfl⟩
          exact False.elim hgx
        | inr a =>
          dsimp only; rw [hfail]
          exact Or.inr ⟨⟨x, s1⟩, hf, hgx⟩
    · rintro (hm | ⟨⟨y, s2⟩, hm, hfg⟩)
      · exact Or.inl (Or.inl hm)
      · cases y with
        | inl e => exact False.elim hfg
        | inr a =>
          dsimp only at hfg
          rw [hfail] at hfg
          rcases hfg with hf | ⟨⟨x, s1⟩, hf, hg⟩
          · exact Or.inl (Or.inr ⟨⟨Sum.inr a, s2⟩, hm, hf⟩)
          · refine Or.inr ⟨⟨x, s1⟩, ?_, hg⟩
            simp only [holBindE, holBind, Set.mem_ofPred_eq]
            exact ⟨⟨Sum.inr a, s2⟩, hm, hf⟩

private theorem holBindE_returnOk {σ ε α β : Type} (a : α) (g : α → HolNonDet σ (Sum ε β)) :
    holBindE (holReturnOk a) g = g a := by
  funext s
  apply Prod.ext
  · ext ⟨r, s'⟩
    simp [holBindE, holBind, holReturnOk, holReturn]
  · simp [holBindE, holBind, holReturnOk, holReturn]

private theorem holBindE_throwError {σ ε α β : Type} (e : ε) (g : α → HolNonDet σ (Sum ε β)) :
    holBindE (holThrowError e) g = holThrowError e := by
  funext s
  apply Prod.ext
  · ext ⟨r, s'⟩
    simp [holBindE, holBind, holThrowError, holReturn]
  · simp [holBindE, holBind, holThrowError, holReturn]

private theorem mrele_liftE_fail {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop} :
    MRelE Rs Re Ra holFail (NonDetE.liftE NonDet.fail) := by
  intro sH sL _
  refine ⟨?_, ?_, ?_⟩
  · change (holFail sH).2 = true ↔ ((NonDet.bind NonDet.fail fun a => NonDet.pure (Except.ok a)) sL).2
    simp [holFail, NonDet.bind, NonDet.fail, Set.mem_empty_iff_false]
  · intro aH sH' hm; simp [holFail, Set.mem_empty_iff_false] at hm
  · intro aL sL' hm
    change (aL, sL') ∈ ((NonDet.bind NonDet.fail fun a => NonDet.pure (Except.ok a)) sL).1 at hm
    simp [NonDet.bind, NonDet.fail, Set.mem_empty_iff_false] at hm

private theorem mrele_kbindE_throwError {σH σL εH εL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Rb : βH → βL → Prop}
    {eH : εH} {eL : εL} (he : Re eH eL)
    {gH : αH → HolNonDet σH (Sum εH βH)} {gL : αL → NonDetE σL εL βL} :
    MRelE Rs Re Rb (holBindE (holThrowError eH) gH)
      (NonDetE.throwError eL >>= gL) :=
  mrele_bindE (Ra := fun _ _ => False) (mrele_throwError he) (fun _ _ h => False.elim h)

private theorem mrele_kbindE_whenE_throw' {σH σL εH εL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Rb : βH → βL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P)
    {eH : εH} {eL : εL} (he : Re eH eL)
    {gH : HolNonDet σH (Sum εH βH)} {gL : NonDetE σL εL βL}
    (hg : ¬P → MRelE Rs Re Rb gH gL) :
    MRelE Rs Re Rb (holBindE (holWhenE b (holThrowError eH)) (holKBind gH))
      (NonDetE.whenE P (NonDetE.throwError eL) >>= fun _ => gL) := by
  by_cases hp : P
  · have hb : b = true := h.mpr hp
    unfold holWhenE NonDetE.whenE
    simp only [hb, hp, ite_true]
    exact mrele_kbindE_throwError he
  · have hb : b = false := Bool.eq_false_iff.mpr (mt h.mp hp)
    unfold holWhenE NonDetE.whenE
    simp only [hb, hp, ite_false]
    exact mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) (hg hp)

private theorem mrele_kbindE_unlessE_throw' {σH σL εH εL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Rb : βH → βL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P)
    {eH : εH} {eL : εL} (he : Re eH eL)
    {gH : HolNonDet σH (Sum εH βH)} {gL : NonDetE σL εL βL}
    (hg : P → MRelE Rs Re Rb gH gL) :
    MRelE Rs Re Rb (holBindE (holUnlessE b (holThrowError eH)) (holKBind gH))
      (NonDetE.unlessE P (NonDetE.throwError eL) >>= fun _ => gL) := by
  by_cases hp : P
  · have hb : b = true := h.mpr hp
    unfold holUnlessE NonDetE.unlessE
    simp only [hb, hp, ite_true]
    exact mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) (hg hp)
  · have hb : b = false := Bool.eq_false_iff.mpr (mt h.mp hp)
    unfold holUnlessE NonDetE.unlessE
    simp only [hb, hp, ite_false]
    exact mrele_kbindE_throwError he

private theorem mrele_kbindE_assertE' {σH σL εH εL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Rb : βH → βL → Prop}
    {b : Bool} {P : Prop} (h : b = true ↔ P)
    {gH : HolNonDet σH (Sum εH βH)} {gL : NonDetE σL εL βL}
    (hg : P → MRelE Rs Re Rb gH gL) :
    MRelE Rs Re Rb (holBindE (holAssertE b) (holKBind gH))
      (NonDetE.assertE P >>= fun _ => gL) := by
  by_cases hp : P
  · exact mrele_kbindE (mrele_assertE h) (hg hp)
  · have hb : b = false := Bool.eq_false_iff.mpr (mt h.mp hp)
    refine mrele_bindE (Ra := fun _ _ => False) ?_ (fun _ _ hFalse => False.elim hFalse)
    intro sH sL _
    refine ⟨?_, ?_, ?_⟩
    · change (holAssertE b sH).2 ↔
        ((NonDet.bind (NonDet.assert P) fun a => NonDet.pure (Except.ok a)) sL).2
      simp [holAssertE, holLiftE, holLiftM, holAssert, holBind, NonDet.assert, NonDet.bind,
        hb, hp, Set.mem_empty_iff_false]
    · intro aH sH' hm
      simp [holAssertE, holLiftE, holLiftM, holAssert, holBind, hb] at hm
    · intro aL sL' hm
      change (aL, sL') ∈ ((NonDet.bind (NonDet.assert P) fun a => NonDet.pure (Except.ok a)) sL).1 at hm
      simp [NonDet.assert, NonDet.bind, hp, Set.mem_empty_iff_false] at hm

private theorem the_getElem_map {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β) (xs : List α) (i : Nat) (hi : i < xs.length) :
    the ((xs.map f)[i]?) = f (holNth xs i) := by
  simp only [List.getElem?_map, holNth, holTheOpt, List.getElem?_eq_getElem hi, Option.map_some, the]

private theorem the_head_map {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β) (xs : List α) (hne : xs ≠ []) :
    the ((xs.map f).head?) = f (holHd xs) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x _ => rfl

private theorem ucast_irq_eq_of_le_383 (w : Word) (h : w.toNat ≤ 383) :
    Fl4SpecA64.ucast Fl4SpecA64.irqLen w = embIrq (holUcast (w := 9) w) := by
  apply BitVec.eq_of_toNat_eq
  unfold Fl4SpecA64.ucast Fl4SpecA64.irqLen Fl4SpecA64.irqBits embIrq holUcast
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

private theorem ucast_sgiTarget_eq_of_le_7 (w : Word) (h : w.toNat ≤ 7) :
    Fl4SpecA64.ucast 32 w = embSgiTarget (holUcast (w := 3) w) := by
  apply BitVec.eq_of_toNat_eq
  unfold Fl4SpecA64.ucast embSgiTarget holUcast
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

private theorem dom_embAsidPool (pool : BitVec 9 → Option Arch_Structs_A.asid_pool_entry) :
    Fl4SpecA64.dom (embAsidPool pool) = holDom pool := by
  ext x
  cases h : pool x <;> simp [Fl4SpecA64.dom, holDom, embAsidPool, h]

private theorem head_map_fst {α β γ : Type} (f : β → γ) (xs : List (α × β)) :
    (xs.map fun (x, y) => (x, f y)).head?.map Prod.fst = xs.head?.map Prod.fst := by
  cases xs <;> rfl

private theorem freeAsidPoolSelect_map (pool : BitVec 9 → Option Arch_Structs_A.asid_pool_entry)
    (base : Asid)
    (hne : ∃ x : AsidLowIndex, Fl4SpecA64.ucast Fl4SpecA64.asidRepLen x + base ≠ 0 ∧ pool x = none) :
    Fl4SpecA64.freeAsidPoolSelect (embAsidPool pool) base =
      Fl4SpecA64.freeAsidPoolSelect pool base := by
  unfold Fl4SpecA64.freeAsidPoolSelect
  have hassocs : Fl4SpecA64.assocs (embAsidPool pool) =
      (Fl4SpecA64.assocs pool).map (fun (x, y) => (x, y.map embAsidPoolEntry)) := by
    unfold Fl4SpecA64.assocs
    rw [List.map_map]
    rfl
  rw [hassocs]
  have hfilt : ∀ (ys : List (AsidLowIndex × Option Arch_Structs_A.asid_pool_entry)),
      (ys.map fun (x, y) => (x, y.map embAsidPoolEntry)).filter
        (fun (x, y) => decide (Fl4SpecA64.ucast Fl4SpecA64.asidRepLen x + base ≠ 0 ∧ y = none)) =
      (ys.filter
        (fun (x, y) => decide (Fl4SpecA64.ucast Fl4SpecA64.asidRepLen x + base ≠ 0 ∧ y = none))).map
        (fun (x, y) => (x, y.map embAsidPoolEntry)) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons p ys ih =>
      rcases p with ⟨x, y⟩
      simp only [List.map_cons, List.filter_cons]
      have hcond : decide (Fl4SpecA64.ucast Fl4SpecA64.asidRepLen x + base ≠ 0 ∧
            y.map embAsidPoolEntry = none) =
          decide (Fl4SpecA64.ucast Fl4SpecA64.asidRepLen x + base ≠ 0 ∧ y = none) := by
        cases y <;> simp
      rw [hcond]
      by_cases hb : decide (Fl4SpecA64.ucast Fl4SpecA64.asidRepLen x + base ≠ 0 ∧ y = none) = true
      · rw [ite_eq_left hb, ite_eq_left hb, List.map_cons, ih]
      · rw [ite_eq_right hb, ite_eq_right hb, ih]
  rw [hfilt]
  have hmem : ∃ p, p ∈ (Fl4SpecA64.assocs pool).filter
      (fun (x, y) => decide (Fl4SpecA64.ucast Fl4SpecA64.asidRepLen x + base ≠ 0 ∧ y = none)) := by
    rcases hne with ⟨x, hx1, hx2⟩
    refine ⟨(x, pool x), List.mem_filter.mpr ⟨?_, by dsimp only; rw [decide_eq_true_eq]; exact ⟨hx1, hx2⟩⟩⟩
    unfold Fl4SpecA64.assocs Fl4SpecA64.wordEnum
    refine List.mem_map.mpr ⟨x, ?_, rfl⟩
    exact List.mem_map.mpr ⟨x.toNat, List.mem_range.mpr x.isLt, by simp [BitVec.ofNat_toNat]⟩
  generalize hz : (List.filter
      (fun (x, y) => decide (Fl4SpecA64.ucast Fl4SpecA64.asidRepLen x + base ≠ 0 ∧ y = none))
      (Fl4SpecA64.assocs pool)) = zs at hmem ⊢
  cases zs with
  | nil => rcases hmem with ⟨_, hm⟩; cases hm
  | cons p ps => rfl

/-! ## Enumeration helpers on `GenInvocationLabels` -/

theorem genInvocationLabels_fromEnum_eq (l : InvocationLabels_H.gen_invocation_labels) :
    Fl4SpecA64.GenInvocationLabels.fromEnum (embGenInvocationLabels l) = holFromEnum l := by
  unfold Fl4SpecA64.GenInvocationLabels.fromEnum holFromEnum
  change GenInvocationLabels.enum.idxOf (embGenInvocationLabels l) =
    holTheIndex InvocationLabels_H.enum_gen_invocation_labels l
  rw [← genInvocationLabels_enum_eq]
  have hidx : ∀ (xs : List InvocationLabels_H.gen_invocation_labels)
      (y : InvocationLabels_H.gen_invocation_labels),
      y ∈ xs → (xs.map embGenInvocationLabels).idxOf (embGenInvocationLabels y) = holTheIndex xs y := by
    intro xs y hy
    induction xs with
    | nil => cases hy
    | cons x xs ih =>
      simp only [List.map_cons, List.idxOf_cons, holTheIndex]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : (embGenInvocationLabels x == embGenInvocationLabels y) = false := by
          simp [embGenInvocationLabels_injective.eq_iff, hxy]
        have hne' : x ≠ y := hxy
        simp only [hne, show (x = y) ↔ False from by simp [hne'],
          Bool.false_eq_true, ite_false]
        have hy' : y ∈ xs := by
          cases hy with
          | head => exact absurd rfl hne'
          | tail _ hm => exact hm
        rw [ih hy']
  exact hidx _ l (by cases l <;> simp [InvocationLabels_H.enum_gen_invocation_labels])

private theorem map_holNth_range'_decode {α β : Type} [Nonempty α] [Nonempty β] (f : α → β)
    (xs : List α) (s k : Nat) (h : s + k ≤ xs.length) :
    (List.range' s k).map (fun i => the ((xs.map f)[i]?)) =
      ((List.range' s k).map (fun i => holNth xs i)).map f := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.range', List.map_cons, List.map_cons, List.map_cons]
    congr 1
    · simp only [List.getElem?_map, holNth, holTheOpt]
      have hlt : s < xs.length := by omega
      rw [List.getElem?_eq_getElem hlt]
      rfl
    · exact ih (s + 1) (by omega)

theorem genInvocationLabels_uptoEnum_eq (a b : InvocationLabels_H.gen_invocation_labels) :
    Fl4SpecA64.GenInvocationLabels.uptoEnum (embGenInvocationLabels a) (embGenInvocationLabels b) =
      (holUptoEnum a b).map embGenInvocationLabels := by
  unfold Fl4SpecA64.GenInvocationLabels.uptoEnum Fl4SpecA64.GenInvocationLabels.toEnum
    holUptoEnum holListUpt holToEnum
  rw [genInvocationLabels_fromEnum_eq, genInvocationLabels_fromEnum_eq, ← genInvocationLabels_enum_eq]
  change (List.range' (holFromEnum a) (holFromEnum b + 1 - holFromEnum a)).map
      (fun i => the ((InvocationLabels_H.enum_gen_invocation_labels.map embGenInvocationLabels)[i]?)) =
    ((List.range' (holFromEnum a) (holFromEnum b + 1 - holFromEnum a)).map
      (fun i => holNth InvocationLabels_H.enum_gen_invocation_labels i)).map embGenInvocationLabels
  have hlen : InvocationLabels_H.enum_gen_invocation_labels.length = 39 := by
    simp [InvocationLabels_H.enum_gen_invocation_labels]
  have hb : holFromEnum b < 39 := by
    cases b <;>
      simp [holFromEnum, HolEnum.enumList, InvocationLabels_H.enum_gen_invocation_labels, holTheIndex]
  by_cases hle : holFromEnum a ≤ holFromEnum b + 1
  · exact map_holNth_range'_decode embGenInvocationLabels _ _ _ (by omega)
  · have hsub : holFromEnum b + 1 - holFromEnum a = 0 := by omega
    simp [hsub]

theorem mem_uptoEnum_genInvocationLabels_iff (x a b : InvocationLabels_H.gen_invocation_labels) :
    holMember x (holListSet (holUptoEnum a b)) = true ↔
      embGenInvocationLabels x ∈
        Fl4SpecA64.GenInvocationLabels.uptoEnum (embGenInvocationLabels a) (embGenInvocationLabels b) := by
  rw [genInvocationLabels_uptoEnum_eq, holMember_eq_true, holListSet]
  constructor
  · intro hx; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  · intro hx
    rcases List.mem_map.mp hx with ⟨y, hy, heq⟩
    have := embGenInvocationLabels_injective heq
    subst this; exact hy

/-! ## Pure `ArchDecode_A` helpers -/

theorem pageBase_eq (vaddr : VSpaceRef) (vmsize : MachineTypes.vmpage_size) :
    Fl4SpecA64.pageBase vaddr (embVMPageSize vmsize) = ArchDecode_A.page_base vaddr vmsize := by
  unfold Fl4SpecA64.pageBase ArchDecode_A.page_base
  rw [pageBitsForSize_eq]; rfl

theorem sgiTargetValid_eq (hc : ConfigRel) (t : Word) :
    Fl4SpecA64.sgiTargetValid t ↔ ArchDecode_A.sgi_target_valid t = true := by
  unfold Fl4SpecA64.sgiTargetValid ArchDecode_A.sgi_target_valid
  rw [gicNumTargets_eq hc, holLe_eq_true]
  rfl

theorem makeUserPte_eq (addr : Paddr) (attr : Set ArchVMAttributes_A.vm_attribute)
    (rights crights : Set CapRights_A.rights) (vmSize : MachineTypes.vmpage_size) :
    Fl4SpecA64.makeUserPte addr (embVMAttrs attr) (embRightsSet rights) (embRightsSet crights)
        (embVMPageSize vmSize) =
      embPTE (ArchDecode_A.make_user_pte addr attr rights crights vmSize) := by
  unfold Fl4SpecA64.makeUserPte ArchDecode_A.make_user_pte
  simp only [holLet, embPTE]
  have hsz : decide (embVMPageSize vmSize = .armSmallPage) =
      holEq vmSize .ARMSmallPage := by
    cases vmSize <;> simp [embVMPageSize, holEq]
  rw [hsz]
  congr 1
  ext a
  obtain ⟨aH, rfl⟩ : ∃ aH, a = embVMAttribute aH := ⟨unembVMAttribute a, (embVMAttribute_unemb a).symm⟩
  have hcr : Rights.allowRead ∉ embRightsSet crights ↔
      holNot (holMember CapRights_A.rights.AllowRead crights) = true := by
    simp only [holNot_eq_true, ne_eq, holMember_eq_true]
    change embRights CapRights_A.rights.AllowRead ∉ embRightsSet crights ↔ _
    exact not_congr (embRightsSet_mem CapRights_A.rights.AllowRead crights)
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, embVMAttrs_mem,
    HolSub.subVal, holInsert, HolCompleteLattice.holBot]
  by_cases h : Rights.allowRead ∉ embRightsSet crights
  · have hH : holNot (holMember CapRights_A.rights.AllowRead crights) = true := hcr.mp h
    simp only [h, hH, holIf_true]
    cases aH <;> simp [embVMAttribute, Set.insert, Set.mem_empty_iff_false]
  · have hH : holNot (holMember CapRights_A.rights.AllowRead crights) = false :=
      Bool.eq_false_iff.mpr (mt hcr.mpr h)
    simp only [h, ite_false, hH, holIf_false]
    cases aH <;> simp [embVMAttribute, Set.insert, Set.mem_empty_iff_false]

theorem labelToFlushType_eq_flush (label : Data)
    (hfl : ArchLabelFuns_H.isPageFlushLabel (InvocationLabels_A.invocation_type label) = true ∨
           ArchLabelFuns_H.isVSpaceFlushLabel (InvocationLabels_A.invocation_type label) = true) :
    Fl4SpecA64.labelToFlushType label = embFlushType (ArchDecode_A.label_to_flush_type label) := by
  unfold Fl4SpecA64.labelToFlushType ArchDecode_A.label_to_flush_type
  rw [invocationType_eq]
  cases h : InvocationLabels_A.invocation_type label with
  | GenInvocationLabel g =>
    rw [h] at hfl
    simp [ArchLabelFuns_H.isPageFlushLabel, ArchLabelFuns_H.isVSpaceFlushLabel,
      InvocationLabels_H.case_invocation_label] at hfl
  | ArchInvocationLabel a =>
    rw [h] at hfl
    cases a <;>
      simp [embInvocationLabel, embArchInvocationLabel, embFlushType,
        InvocationLabels_H.case_invocation_label,
        ArchInvocationLabels_H.case_arch_invocation_label,
        ArchLabelFuns_H.isPageFlushLabel, ArchLabelFuns_H.isVSpaceFlushLabel] at hfl ⊢

theorem levelOfVmsize_eq (vmsz : MachineTypes.vmpage_size) :
    Fl4SpecA64.levelOfVmsize (embVMPageSize vmsz) = ArchDecode_A.level_of_vmsize vmsz := by
  cases vmsz <;> rfl

theorem vmsizeOfLevel_eq (level : Fin 5) :
    Fl4SpecA64.vmsizeOfLevel level = embVMPageSize (ArchDecode_A.vmsize_of_level level) := by
  unfold Fl4SpecA64.vmsizeOfLevel ArchDecode_A.vmsize_of_level
  change (if level = (0 : Fin 5) then VMPageSize.armSmallPage
    else if level = (1 : Fin 5) then VMPageSize.armLargePage else VMPageSize.armHugePage) = _
  by_cases h0 : level = (0 : Fin 5)
  · have h0H : holEq level (HolZero.zeroVal (α := Fin 5)) = true := (holEq_eq_true level 0).mpr h0
    rw [ite_eq_left h0, h0H, holIf_true]; rfl
  · have h0H : holEq level (HolZero.zeroVal (α := Fin 5)) = false :=
      Bool.eq_false_iff.mpr (mt (holEq_eq_true level 0).mp h0)
    rw [ite_eq_right h0, h0H, holIf_false]
    by_cases h1 : level = (1 : Fin 5)
    · have h1H : holEq level (HolOne.oneVal (α := Fin 5)) = true := (holEq_eq_true level 1).mpr h1
      rw [ite_eq_left h1, h1H, holIf_true]; rfl
    · have h1H : holEq level (HolOne.oneVal (α := Fin 5)) = false :=
        Bool.eq_false_iff.mpr (mt (holEq_eq_true level 1).mp h1)
      rw [ite_eq_right h1, h1H, holIf_false]; rfl

theorem lookupFrame_equiv (vspace : ObjRef) (vaddr : VSpaceRef) :
    LookupRel PtesOfRel (ProdRel (FunRel embVMPageSize) Eq)
      (ArchDecode_A.lookup_frame vspace vaddr)
      (Fl4SpecA64.lookupFrame vspace vaddr) := by
  unfold ArchDecode_A.lookup_frame Fl4SpecA64.lookupFrame
  refine lookup_bind (ptLookupSlot_equiv vspace vaddr) ?_
  rintro ⟨levelH, slotH⟩ ⟨levelL, slotL⟩ h
  cases h
  simp only [holCaseProd_eq]
  refine lookup_bind (fun psH psL hps => by
    unfold Reader_Option_Monad.oapply2 Fl4SpecA64.oapply2
    rw [levelType_eq]
    exact (optRel_funRel embPTE _ _).mpr (hps (Arch_Structs_A.level_type levelH) slotH)) ?_
  intro pteH pteL hpte
  subst hpte
  cases pteH with
  | PagePTE addr small attrs rights =>
    have hisP : (Arch_Structs_A.pte.PagePTE addr small attrs rights).is_PagePTE = true ↔
        (embPTE (.PagePTE addr small attrs rights)).isPagePTE = true := by
      simp [Arch_Structs_A.pte.is_PagePTE, Fl4SpecA64.PTE.isPagePTE, embPTE]
    dsimp only [Lookup.oassert, Lookup.oreturn, Lookup.ofail]
    refine lookup_bind (lookup_oassert hisP) ?_
    intro _ _ _
    have hle : holLe levelH (HolNumeral.ofNatVal (α := Fin 5) 2) = true ↔ levelH ≤ (2 : Fin 5) := by
      rw [holLe_eq_true]; rfl
    refine lookup_bind (Ra := Eq) (fun psH psL _ => by
      change OptRel Eq (holOAssert (holLe levelH (HolNumeral.ofNatVal (α := Fin 5) 2)) psH)
        ((if levelH ≤ (2 : Fin 5) then Lookup.oreturn () else Lookup.ofail) psL)
      by_cases h : levelH ≤ (2 : Fin 5)
      · have hH : holLe levelH (HolNumeral.ofNatVal (α := Fin 5) 2) = true := hle.mpr h
        rw [ite_eq_left h]
        simp [holOAssert, holOReturn, Lookup.oreturn, hH, OptRel]
      · have hH : holLe levelH (HolNumeral.ofNatVal (α := Fin 5) 2) = false :=
          Bool.eq_false_iff.mpr (mt hle.mp h)
        rw [ite_eq_right h]
        simp [holOAssert, holOFail, Lookup.ofail, hH, OptRel]) ?_
    intro _ _ _ psH psL _
    refine ⟨vmsizeOfLevel_eq levelH, ?_⟩
    dsimp only
    simp [Arch_Structs_A.pte_base_addr, Fl4SpecA64.pteBaseAddr, embPTE,
      Arch_Structs_A.pte.is_PageTablePTE, Fl4SpecA64.PTE.isPageTablePTE,
      Arch_Structs_A.pte.pte_page_addr, Fl4SpecA64.PTE.ptePageAddr,
      Arch_Structs_A.case_pte, holIf]
  | InvalidPTE | PageTablePTE _ =>
    refine lookup_bind (Ra := fun _ _ => False) (fun _ _ _ => by
      simp [holOAssert, holOFail, Lookup.oassert, Lookup.ofail, OptRel, embPTE,
        Arch_Structs_A.pte.is_PagePTE, Fl4SpecA64.PTE.isPagePTE]) (fun _ _ h => False.elim h)

theorem archDataToObjType_eq (n : Nat) :
    Fl4SpecA64.archDataToObjType n = (ArchDecode_A.arch_data_to_obj_type n).map embAObjectType := by
  unfold Fl4SpecA64.archDataToObjType ArchDecode_A.arch_data_to_obj_type
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp [embAObjectType, holEq, HolZero.zeroVal, HolOne.oneVal, HolNumeral.ofNatVal,
      holIf_true, holIf_false]
  | n + 6 =>
    simp [holEq, HolZero.zeroVal, HolOne.oneVal, HolNumeral.ofNatVal, holIf_false]

/-! ## Pure `Decode_A` predicates -/

theorem hasHandlerRights_iff (cap : Structures_A.cap)
    (hep : Structures_A.is_ep_cap cap = true) :
    Fl4SpecA64.hasHandlerRights (embCap cap) ↔ Decode_A.has_handler_rights cap = true := by
  cases cap with
  | EndpointCap ptr badge R =>
    unfold Fl4SpecA64.hasHandlerRights Decode_A.has_handler_rights
    simp only [embCap, Fl4SpecA64.capRights, Structures_A.cap_rights, 
      holConj_eq_true, holMember_eq_true, holNot_eq_true, ne_eq, holEq_eq_true]
    have hsend : Fl4SpecA64.AllowSend ∈ embRightsSet R ↔ CapRights_A.AllowSend ∈ R := by
      change embRights CapRights_A.AllowSend ∈ embRightsSet R ↔ _
      exact embRightsSet_mem CapRights_A.AllowSend R
    have hinter : ({Rights.allowGrant, Rights.allowGrantReply} ∩ embRightsSet R ≠ ∅) ↔
        (HolCompleteLattice.holInf
          (holInsert CapRights_A.rights.AllowGrant
            (holInsert CapRights_A.rights.AllowGrantReply HolCompleteLattice.holBot)) R ≠
          HolCompleteLattice.holBot) := by
      have hiff : ({Rights.allowGrant, Rights.allowGrantReply} ∩ embRightsSet R = ∅) ↔
          (HolCompleteLattice.holInf
            (holInsert CapRights_A.rights.AllowGrant
              (holInsert CapRights_A.rights.AllowGrantReply HolCompleteLattice.holBot)) R =
            HolCompleteLattice.holBot) := by
        constructor
        · intro hempty
          ext rH
          have hmem : embRights rH ∉ ({Rights.allowGrant, Rights.allowGrantReply} ∩ embRightsSet R) := by
            rw [hempty]; exact Set.notMem_empty _
          simp only [HolCompleteLattice.holInf, HolCompleteLattice.holBot, holInsert,
            Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          intro ⟨h1, h2⟩
          apply hmem
          refine ⟨?_, (embRightsSet_mem rH R).mpr h2⟩
          cases rH <;> simp [embRights, Set.insert] at h1 ⊢
        · intro hempty
          ext r
          obtain ⟨rH, rfl⟩ : ∃ rH, r = embRights rH := ⟨unembRights r, (embRights_unemb r).symm⟩
          have hmem : rH ∉ HolCompleteLattice.holInf
              (holInsert CapRights_A.rights.AllowGrant
                (holInsert CapRights_A.rights.AllowGrantReply HolCompleteLattice.holBot)) R := by
            rw [hempty]; exact Set.notMem_empty _
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          intro ⟨h1, h2⟩
          apply hmem
          refine ⟨?_, (embRightsSet_mem rH R).mp h2⟩
          cases rH <;> simp [embRights, holInsert, HolCompleteLattice.holBot, Set.insert] at h1 ⊢
      exact not_congr hiff
    simp only [ne_eq] at hinter
    rw [hsend, hinter]
  | _ => simp [Structures_A.is_ep_cap] at hep

theorem validFaultHandler_iff (cap : Structures_A.cap) :
    Fl4SpecA64.validFaultHandler (embCap cap) ↔ Decode_A.valid_fault_handler cap = true := by
  unfold Fl4SpecA64.validFaultHandler Decode_A.valid_fault_handler
  simp only [HolCompleteLattice.holSup, HolCompleteLattice.holInf, Bool.or_eq_true, Bool.and_eq_true,
    holEq_eq_true]
  rw [isEpCap_eq]
  have hnull : Cap.nullCap = embCap cap ↔ Structures_A.cap.NullCap = cap := by
    cases cap <;> simp [embCap]
  rw [hnull]
  by_cases hep : Structures_A.is_ep_cap cap = true
  · rw [hasHandlerRights_iff cap hep]
  · simp [hep]

/-! ## Monadic `ArchDecode_A` and `Decode_A` equivalences -/

section
variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel (ser.exstRel (RestRel := RestRel))

private theorem mrele_kbindE_archCheckIrq (hc : ConfigRel) (irqWord : Data)
    {βH βL : Type} {Rb : βH → βL → Prop}
    {gH : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error βH)}
    {gL : SEMonad ZL βL}
    (hg : irqWord.toNat ≤ 383 → MRelE SR (FunRel embSyscallError) Rb gH gL) :
    MRelE SR (FunRel embSyscallError) Rb
      (holBindE (VCPU_A.arch_check_irq irqWord) (holKBind gH))
      (Fl4SpecA64.archCheckIrq irqWord >>= fun _ => gL) := by
  unfold VCPU_A.arch_check_irq Fl4SpecA64.archCheckIrq
  have hmin : Fl4SpecA64.ucast 64 Fl4SpecA64.minIRQ = holUcast (w := 64) Platform.minIRQ := by
    rw [minIRQ_eq]; rfl
  have hmax := maxIRQ_64_eq hc
  simp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_
    (by simp [FunRel, embSyscallError, hmin, hmax]) fun hok => hg ?_
  · rw [hmin, hmax]
    simp [holDisj_eq_true, holLt_eq_true, HolOrd.ltVal, gt_iff_lt]
  · have hnotgt : ¬ (irqWord > Fl4SpecA64.maxIRQ (w := 64)) := fun hgt => hok (Or.inl hgt)
    have hmax383 : (Fl4SpecA64.maxIRQ (w := 64) : BitVec 64) = (383 : BitVec 64) := by
      rw [hmax]; rfl
    rw [hmax383] at hnotgt
    have hnat : ¬ (383 < irqWord.toNat) := fun hlt => hnotgt (BitVec.lt_def.mpr hlt)
    omega

/-! ### Patched CSpace lookup/empty helpers (Delta #4) -/

def ensure_empty_p (slot : CslotPtr) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Unit) :=
  holBindE (holLiftE (get_cap_p slot)) fun cap =>
    holWhenE (holNot (holEq cap .NullCap)) (holThrowError .DeleteFirst)

theorem patched_ensureEmpty_equiv (slot : CslotPtr) :
    MRelE SR (FunRel embSyscallError) Eq
      (ensure_empty_p slot) (Fl4SpecA64.ensureEmpty slot) := by
  unfold ensure_empty_p Fl4SpecA64.ensureEmpty
  refine mrele_bindE (mrele_liftE (patched_getCap_equiv slot)) fun cH cL hc => ?_
  subst hc
  have hneq : holNot (holEq cH .NullCap) = true ↔ embCap cH ≠ .nullCap := by
    cases cH <;> simp [embCap, holNot, holEq]
  exact mrele_whenE hneq fun _ => mrele_throwError rfl

def lookup_source_slot_p := lookup_slot_for_cnode_op_p (ZH := ZH) true

theorem patched_lookupTargetSlot_equiv (croot : Structures_A.cap) (ptr : CapRef) (depth : Nat) :
    MRelE SR (FunRel embSyscallError) Eq
      (lookup_target_slot_p croot ptr depth)
      (Fl4SpecA64.lookupTargetSlot (embCap croot) ptr depth) :=
  patched_lookupSlotForCnodeOp_equiv false croot ptr depth

theorem patched_lookupSourceSlot_equiv (croot : Structures_A.cap) (ptr : CapRef) (depth : Nat) :
    MRelE SR (FunRel embSyscallError) Eq
      (lookup_source_slot_p croot ptr depth)
      (Fl4SpecA64.lookupSourceSlot (embCap croot) ptr depth) :=
  patched_lookupSlotForCnodeOp_equiv true croot ptr depth

theorem patched_lookupPivotSlot_equiv (croot : Structures_A.cap) (ptr : CapRef) (depth : Nat) :
    MRelE SR (FunRel embSyscallError) Eq
      (lookup_pivot_slot_p croot ptr depth)
      (Fl4SpecA64.lookupPivotSlot (embCap croot) ptr depth) :=
  patched_lookupSlotForCnodeOp_equiv true croot ptr depth

/-! ### `ArchDecode_A` -/

theorem checkVpAlignment_equiv (sz : MachineTypes.vmpage_size) (vptr : Word) :
    MRelE SR (FunRel embSyscallError) Eq
      (ArchDecode_A.check_vp_alignment sz vptr)
      (Fl4SpecA64.checkVpAlignment (embVMPageSize sz) vptr) := by
  unfold ArchDecode_A.check_vp_alignment Fl4SpecA64.checkVpAlignment
  rw [pageBitsForSize_eq]
  exact mrele_unlessE (isAligned_iff vptr _) fun _ => mrele_throwError rfl

theorem checkVspaceRoot_equiv (cap : Structures_A.cap) (argNo : Nat) :
    MRelE SR (FunRel embSyscallError) Eq
      (ArchDecode_A.check_vspace_root cap argNo)
      (Fl4SpecA64.checkVspaceRoot (embCap cap) argNo) := by
  unfold ArchDecode_A.check_vspace_root Fl4SpecA64.checkVspaceRoot
  cases cap with
  | ArchObjectCap ac =>
    cases ac with
    | PageTableCap pt ptT mapped =>
      cases ptT with
      | VSRootPT_T =>
        cases mapped with
        | none => exact mrele_throwError rfl
        | some p => exact mrele_returnOk rfl
      | NormalPT_T => exact mrele_throwError rfl
    | _ => exact mrele_throwError rfl
  | _ => exact mrele_throwError rfl

def arch_decode_irq_control_invocation_p (label : Data) (args : List Data) (src_slot : CslotPtr)
    (cps : List Structures_A.cap) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_irq_control_invocation) :=
  if holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMIRQIssueIRQHandlerTrigger) = true then
    if 4 ≤ args.length ∧ 1 ≤ cps.length then
      let irq_word := holNth args 0
      let trigger := holNth args 1
      let index := holNth args 2
      let depth := holNth args 3
      let cnode := holNth cps 0
      let irq : BitVec 9 := holUcast (w := 9) irq_word
      holBindE (VCPU_A.arch_check_irq irq_word) (holKBind
        (holBindE (holLiftE (KHeap_A.is_irq_active irq)) fun irq_active =>
          holBindE (holWhenE irq_active (holThrowError .RevokeFirst)) (holKBind
            (holBindE (lookup_target_slot_p cnode (Machine_A.data_to_cptr index) (holUnsigned depth)) fun dest_slot =>
              holBindE (ensure_empty_p dest_slot) (holKBind
                (holReturnOk (.ARMIRQControlInvocation irq dest_slot src_slot (holNot (holEq trigger 0)))))))))
    else holThrowError .TruncatedMessage
  else if holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMIRQIssueSGISignal) = true then
    if 4 ≤ args.length ∧ 1 ≤ cps.length then
      let irq_word := holNth args 0
      let target_word := holNth args 1
      let index := holNth args 2
      let depth := holNth args 3
      let cnode := holNth cps 0
      holBindE (Exceptions_A.range_check irq_word 0 (HolSub.subVal (holOfNat Platform.numSGIs) 1)) (holKBind
        (holBindE (holUnlessE (ArchDecode_A.sgi_target_valid target_word) (holThrowError (.InvalidArgument 1))) (holKBind
          (holBindE (lookup_target_slot_p cnode (Machine_A.data_to_cptr index) (holUnsigned depth)) fun dest_slot =>
            holBindE (ensure_empty_p dest_slot) (holKBind
              (holReturnOk (.IssueSGISignal (holUcast (w := 4) irq_word) (holUcast (w := 3) target_word) src_slot dest_slot)))))))
    else holThrowError .TruncatedMessage
  else holThrowError .IllegalOperation

theorem patched_archDecodeIrqControlInvocation_equiv (hc : ConfigRel)
    (label : Data) (args : List Data) (srcSlot : CslotPtr)
    (cps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchIrqControlInv)
      (arch_decode_irq_control_invocation_p label args srcSlot cps)
      (Fl4SpecA64.archDecodeIrqControlInvocation label args srcSlot (cps.map embCap)) := by
  unfold arch_decode_irq_control_invocation_p Fl4SpecA64.archDecodeIrqControlInvocation
  have hlbl1 : holEq (InvocationLabels_A.invocation_type label)
      (.ArchInvocationLabel .ARMIRQIssueIRQHandlerTrigger) = true ↔
      Fl4SpecA64.invocationType label = .archInvocationLabel .armIRQIssueIRQHandlerTrigger := by
    rw [invocationType_eq, holEq_eq_true]
    exact embInvocationLabel_injective.eq_iff.symm
  by_cases h1 : holEq (InvocationLabels_A.invocation_type label)
      (.ArchInvocationLabel .ARMIRQIssueIRQHandlerTrigger) = true
  · have h1L := hlbl1.mp h1
    rw [ite_eq_left h1, ite_eq_left h1L]
    by_cases hlen : 4 ≤ args.length ∧ 1 ≤ cps.length
    · have hlenL : args.length ≥ 4 ∧ (cps.map embCap).length ≥ 1 := by simp [hlen]
      rw [ite_eq_left hlen, ite_eq_left hlenL]
      have hc0 : the ((cps.map embCap)[0]?) = embCap (holNth cps 0) :=
        the_getElem_map embCap cps 0 (by omega)
      rw [hc0]
      refine mrele_kbindE_archCheckIrq hc (holNth args 0) fun hle383 => ?_
      have hirq : Fl4SpecA64.ucast Fl4SpecA64.irqLen (the args[0]?) =
          embIrq (holUcast (w := 9) (holNth args 0)) :=
        ucast_irq_eq_of_le_383 (holNth args 0) hle383
      rw [hirq]
      refine mrele_bindE (mrele_liftE (isIrqActive_equiv _)) fun actH actL hact => ?_
      subst hact
      refine mrele_kbindE (mrele_whenE (by rfl) fun _ => mrele_throwError rfl) ?_
      refine mrele_bindE (patched_lookupTargetSlot_equiv (holNth cps 0) _ _) fun dsH dsL hds => ?_
      subst hds
      refine mrele_kbindE (patched_ensureEmpty_equiv dsH) ?_
      refine mrele_returnOk ?_
      simp only [FunRel, embArchIrqControlInv]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp [holNot_eq_true, holEq_eq_true]
      rfl
    · have hlenL : ¬(args.length ≥ 4 ∧ (cps.map embCap).length ≥ 1) := by simp [hlen]
      rw [ite_eq_right hlen, ite_eq_right hlenL]
      exact mrele_throwError rfl
  · have h1L : Fl4SpecA64.invocationType label ≠ .archInvocationLabel .armIRQIssueIRQHandlerTrigger :=
      mt hlbl1.mpr h1
    rw [ite_eq_right h1, ite_eq_right h1L]
    have hlbl2 : holEq (InvocationLabels_A.invocation_type label)
        (.ArchInvocationLabel .ARMIRQIssueSGISignal) = true ↔
        Fl4SpecA64.invocationType label = .archInvocationLabel .armIRQIssueSGISignal := by
      rw [invocationType_eq, holEq_eq_true]
      exact embInvocationLabel_injective.eq_iff.symm
    by_cases h2 : holEq (InvocationLabels_A.invocation_type label)
        (.ArchInvocationLabel .ARMIRQIssueSGISignal) = true
    · have h2L := hlbl2.mp h2
      rw [ite_eq_left h2, ite_eq_left h2L]
      by_cases hlen : 4 ≤ args.length ∧ 1 ≤ cps.length
      · have hlenL : args.length ≥ 4 ∧ (cps.map embCap).length ≥ 1 := by simp [hlen]
        rw [ite_eq_left hlen, ite_eq_left hlenL]
        have hc0 : the ((cps.map embCap)[0]?) = embCap (holNth cps 0) :=
          the_getElem_map embCap cps 0 (by omega)
        rw [hc0]
        refine mrele_kbindE (rangeCheck_equiv _ _ _) ?_
        refine mrele_kbindE_unlessE_throw' (Re := FunRel embSyscallError)
          (sgiTargetValid_eq hc _).symm rfl fun htv => ?_
        refine mrele_bindE (patched_lookupTargetSlot_equiv (holNth cps 0) _ _) fun dsH dsL hds => ?_
        subst hds
        refine mrele_kbindE (patched_ensureEmpty_equiv dsH) ?_
        refine mrele_returnOk ?_
        have hle7 : (holNth args 1).toNat ≤ 7 := by
          unfold Fl4SpecA64.sgiTargetValid at htv
          rw [gicNumTargets_eq hc] at htv
          have h8 : Platform.gicNumTargets = 8 := by
            unfold Platform.gicNumTargets Platform.gicNumTargets_bits Kernel_Config.config_ARM_GIC_V3
            decide
          rw [h8] at htv
          exact BitVec.le_def.mp htv
        have htgt : Fl4SpecA64.ucast 32 (the args[1]?) =
            embSgiTarget (holUcast (w := 3) (holNth args 1)) :=
          ucast_sgiTarget_eq_of_le_7 (holNth args 1) hle7
        simp only [FunRel, embArchIrqControlInv, htgt]
        rfl
      · have hlenL : ¬(args.length ≥ 4 ∧ (cps.map embCap).length ≥ 1) := by simp [hlen]
        rw [ite_eq_right hlen, ite_eq_right hlenL]
        exact mrele_throwError rfl
    · have h2L : Fl4SpecA64.invocationType label ≠ .archInvocationLabel .armIRQIssueSGISignal :=
        mt hlbl2.mpr h2
      rw [ite_eq_right h2, ite_eq_right h2L]
      exact mrele_throwError rfl

def decode_fr_inv_map_p (_label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extra_caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  match cap with
  | .FrameCap p R pgsz dev mapped_address =>
    if 2 < args.length ∧ 0 < extra_caps.length then
      let vaddr := holNth args 0
      let rights_mask := holNth args 1
      let attr := holNth args 2
      let vspace_cap := (holNth extra_caps 0).1
      holBindE (ArchDecode_A.check_vspace_root vspace_cap 1) fun (pt, asid) =>
        holBindE (Exceptions_A.lookup_error_on_failure false (ArchVSpace_A.find_vspace_for_asid asid)) fun pt' =>
          holBindE (holWhenE (holNot (holEq pt' pt)) (holThrowError (.InvalidCapability 1))) (holKBind
            (holBindE (ArchDecode_A.check_vp_alignment pgsz vaddr) (holKBind
              (holBindE (holReturnOk (MachineTypes.pageBitsForSize pgsz)) fun pg_bits =>
                holBindE (match mapped_address with
                  | none =>
                    holBindE (holReturnOk (HolAdd.addVal vaddr (holWordMask (w := 64) (MachineTypes.pageBitsForSize pgsz)))) fun vtop =>
                      holWhenE (holLt Patched.user_vtop vtop) (holThrowError (.InvalidArgument 0))
                  | some (asid', vaddr') =>
                    holBindE (holWhenE (holNot (holEq asid' asid)) (holThrowError (.InvalidCapability 1))) (holKBind
                      (holWhenE (holNot (holEq vaddr' vaddr)) (holThrowError (.InvalidArgument 0))))) (holKBind
                  (holBindE (holLiftE (holGetsThe fun s => ArchVSpaceAcc_A.pt_lookup_slot pt vaddr (ArchVSpaceAcc_A.ptes_of s))) fun (level, slot) =>
                    holBindE (holUnlessE (holEq (ArchVSpaceAcc_A.pt_bits_left level) pg_bits)
                      (holThrowError (.FailedLookup false (.MissingCapability (ArchVSpaceAcc_A.pt_bits_left level))))) (holKBind
                      (holBindE (holReturnOk (VMRights_A.mask_vm_rights R (CSpace_A.data_to_rights rights_mask))) fun vm_rights =>
                        holBindE (holReturnOk (ArchVMAttributes_A.attribs_from_word attr)) fun attribs =>
                          holBindE (holReturnOk (ArchDecode_A.make_user_pte (Platform.addrFromPPtr p) attribs vm_rights R pgsz)) fun pte =>
                            holReturnOk (.InvokePage (.PageMap (.FrameCap p R pgsz dev (some (asid, vaddr))) cte (pte, slot, level)))))))))))
    else holThrowError .TruncatedMessage
  | _ => holFail

theorem patched_decodeFrInvMap_equiv (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (decode_fr_inv_map_p label args cte cap extraCaps)
      (Fl4SpecA64.decodeFrInvMap label args cte (embArchCap cap)
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  cases cap with
  | FrameCap p R pgsz dev mapped =>
    unfold decode_fr_inv_map_p Fl4SpecA64.decodeFrInvMap
    simp only [embArchCap]
    by_cases hlen : 2 < args.length ∧ 0 < extraCaps.length
    · have hlenL : args.length > 2 ∧ (extraCaps.map fun p => (embCap p.1, p.2)).length > 0 := by
        simp [hlen]
      rw [ite_eq_left hlen, ite_eq_left hlenL]
      have hec0 : (the ((extraCaps.map fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2))[0]?)).1 =
          embCap (holNth extraCaps 0).1 := by
        rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 0 hlen.2]
      rw [hec0]
      refine mrele_bindE (checkVspaceRoot_equiv _ 1) ?_
      rintro ⟨ptH, asidH⟩ ⟨ptL, asidL⟩ h1
      cases h1
      refine mrele_bindE (lookupErrorOnFailure_equiv false (findVspaceForAsid_equiv asidH)) fun pt'H pt'L h2 => ?_
      subst h2
      refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
      refine mrele_kbindE (checkVpAlignment_equiv pgsz _) ?_
      refine mrele_bindE (mrele_returnOk (Ra := Eq) (pageBitsForSize_eq pgsz).symm) fun pgbH pgbL hpgb => ?_
      subst hpgb
      have htail : MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
          (holBindE (holLiftE (holGetsThe fun s => ArchVSpaceAcc_A.pt_lookup_slot ptH (holNth args 0) (ArchVSpaceAcc_A.ptes_of s))) fun (level, slot) =>
            holBindE (holUnlessE (holEq (ArchVSpaceAcc_A.pt_bits_left level) pgbH)
              (holThrowError (.FailedLookup false (.MissingCapability (ArchVSpaceAcc_A.pt_bits_left level))))) (holKBind
              (holBindE (holReturnOk (VMRights_A.mask_vm_rights R (CSpace_A.data_to_rights (holNth args 1)))) fun vm_rights =>
                holBindE (holReturnOk (ArchVMAttributes_A.attribs_from_word (holNth args 2))) fun attribs =>
                  holBindE (holReturnOk (ArchDecode_A.make_user_pte (Platform.addrFromPPtr p) attribs vm_rights R pgsz)) fun pte =>
                    holReturnOk (.InvokePage (.PageMap (.FrameCap p R pgsz dev (some (asidH, holNth args 0))) cte (pte, slot, level))))))
          (do
            let (level, slot) ← NonDetE.liftE (NonDet.getsThe fun s : State ZL =>
              Fl4SpecA64.ptLookupSlot ptH (the args[0]?) (Fl4SpecA64.ptesOf s))
            NonDetE.unlessE (Fl4SpecA64.ptBitsLeft level = pgbH) <|
              NonDetE.throwError (.failedLookup false (.missingCapability (Fl4SpecA64.ptBitsLeft level)))
            let vmRights ← NonDetE.returnOk (Fl4SpecA64.maskVmRights (embRightsSet R) (Fl4SpecA64.dataToRights (the args[1]?)))
            let attribs ← NonDetE.returnOk (Fl4SpecA64.attribsFromWord (the args[2]?))
            let pte ← NonDetE.returnOk (Fl4SpecA64.makeUserPte (Fl4SpecA64.addrFromPPtr p) attribs vmRights (embRightsSet R) (embVMPageSize pgsz))
            NonDetE.returnOk <| .invokePage <|
              .pageMap (.frameCap p (embRightsSet R) (embVMPageSize pgsz) dev (some (asidH, the args[0]?))) cte (pte, slot, level)) := by
        refine mrele_bindE (mrele_liftE (mrel_getsThe fun sH sL hs =>
          ptLookupSlot_equiv ptH (holNth args 0) _ _ (ptesOf_rel hs))) ?_
        rintro ⟨lvlH, slH⟩ ⟨lvlL, slL⟩ h3
        cases h3
        refine mrele_kbindE (mrele_unlessE (by rw [ptBitsLeft_eq lvlH, holEq_eq_true]) fun _ =>
          mrele_throwError (by rw [ptBitsLeft_eq lvlH]; rfl)) ?_
        refine mrele_bindE (mrele_returnOk (Ra := FunRel embRightsSet) (by
          change Fl4SpecA64.maskVmRights (embRightsSet R) (Fl4SpecA64.dataToRights (holNth args 1)) = _
          rw [dataToRights_eq, maskVmRights_eq])) fun vmrH vmrL hvmr => ?_
        subst hvmr
        refine mrele_bindE (mrele_returnOk (Ra := FunRel embVMAttrs) (attribsFromWord_eq _)) fun atH atL hat => ?_
        subst hat
        refine mrele_bindE (mrele_returnOk (Ra := FunRel embPTE) (by
          rw [addrFromPPtr_eq, makeUserPte_eq])) fun pteH pteL hpte => ?_
        subst hpte
        exact mrele_returnOk rfl
      cases mapped with
      | none =>
        simp only [holBindE_assoc]
        refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [pageBitsForSize_eq]; rfl)) fun vtH vtL hvt => ?_
        subst hvt
        refine mrele_kbindE (mrele_whenE (by simp only [patched_userVtop_eq, holLt_eq_true, holLtBv_iff]) fun _ => mrele_throwError rfl) ?_
        exact htail
      | some av =>
        rcases av with ⟨asidM, vaddrM⟩
        simp only [holBindE_assoc, holKBind]
        refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
        refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
        exact htail
    · have hlenL : ¬(args.length > 2 ∧ (extraCaps.map fun p => (embCap p.1, p.2)).length > 0) := by
        simp [hlen]
      rw [ite_eq_right hlen, ite_eq_right hlenL]
      exact mrele_throwError rfl
  | ASIDPoolCap _ _ | ASIDControlCap | PageTableCap _ _ _ | VCPUCap _ | SGISignalCap _ _ | SMCCap _ =>
    unfold decode_fr_inv_map_p Fl4SpecA64.decodeFrInvMap
    simp only [embArchCap]
    exact mrele_liftE_fail

theorem decodeFrInvFlush_equiv (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extraCaps : List (Structures_A.cap × CslotPtr))
    (hfl : ArchLabelFuns_H.isPageFlushLabel (InvocationLabels_A.invocation_type label) = true) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (ArchDecode_A.decode_fr_inv_flush label args cte cap extraCaps)
      (Fl4SpecA64.decodeFrInvFlush label args cte (embArchCap cap)
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  cases cap with
  | FrameCap p R pgsz dev mapped =>
    unfold ArchDecode_A.decode_fr_inv_flush Fl4SpecA64.decodeFrInvFlush
    simp only [Arch_Structs_A.case_arch_cap, embArchCap]
    refine mrele_if (by simp [holLt_eq_true, holSize_list, HolOne.oneVal]) (fun _ => ?_) (fun _ => mrele_throwError rfl)
    simp only [holLet]
    cases mapped with
    | none =>
      simp only [holCaseOption]
      exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
    | some av =>
      rcases av with ⟨asidH, vaddrH⟩
      simp only [holCaseOption]
      refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) ?_
      rintro ⟨asidH', vaddrH'⟩ ⟨asidL, vaddrL⟩ h1
      cases h1
      simp only [holCaseProd_eq]
      refine mrele_bindE (lookupErrorOnFailure_equiv false (findVspaceForAsid_equiv asidH')) fun vsH vsL hvs => ?_
      subst hvs
      refine mrele_kbindE (mrele_whenE (by rw [holLe_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
      refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [pageBitsForSize_eq]; rfl)) fun psH psL hps => ?_
      subst hps
      refine mrele_kbindE (mrele_whenE (by simp [holDisj_eq_true, holLe_eq_true, holLt_eq_true]; rfl) fun _ =>
        mrele_throwError rfl) ?_
      refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [addrFromPPtr_eq]; rfl)) fun pstH pstL hpst => ?_
      subst hpst
      refine mrele_kbindE (mrele_whenE (by
        rw [paddrBase_eq, paddrTop_eq]; simp [holDisj_eq_true, holLt_eq_true]; rfl) fun _ =>
        mrele_throwError rfl) ?_
      refine mrele_returnOk ?_
      simp only [FunRel, embArchInv, embPageInv, labelToFlushType_eq_flush label (Or.inl hfl)]
      rfl
  | ASIDPoolCap _ _ | ASIDControlCap | PageTableCap _ _ _ | VCPUCap _ | SGISignalCap _ _ | SMCCap _ =>
    unfold ArchDecode_A.decode_fr_inv_flush Fl4SpecA64.decodeFrInvFlush
    simp only [Arch_Structs_A.case_arch_cap, embArchCap]
    exact mrele_liftE_fail

def decode_frame_invocation_p (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extra_caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  if holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageMap) = true then
    decode_fr_inv_map_p label args cte cap extra_caps
  else if holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageUnmap) = true then
    holReturnOk (.InvokePage (.PageUnmap cap cte))
  else if holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageGetAddress) = true then
    holReturnOk (.InvokePage (.PageGetAddr (Arch_Structs_A.arch_cap.acap_obj cap)))
  else if ArchLabelFuns_H.isPageFlushLabel (InvocationLabels_A.invocation_type label) = true then
    ArchDecode_A.decode_fr_inv_flush label args cte cap extra_caps
  else holThrowError .IllegalOperation

theorem patched_decodeFrameInvocation_equiv (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extraCaps : List (Structures_A.cap × CslotPtr))
    (hfr : ∃ p R pgsz dev m, cap = .FrameCap p R pgsz dev m) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (decode_frame_invocation_p label args cte cap extraCaps)
      (Fl4SpecA64.decodeFrameInvocation label args cte (embArchCap cap)
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  rcases hfr with ⟨p, R, pgsz, dev, m, rfl⟩
  unfold decode_frame_invocation_p Fl4SpecA64.decodeFrameInvocation
  have hm1 : holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageMap) = true ↔
      Fl4SpecA64.invocationType label = .archInvocationLabel .armPageMap := by
    rw [invocationType_eq, holEq_eq_true]; exact embInvocationLabel_injective.eq_iff.symm
  by_cases h1 : holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageMap) = true
  · rw [ite_eq_left h1, ite_eq_left (hm1.mp h1)]
    exact patched_decodeFrInvMap_equiv label args cte _ extraCaps
  · rw [ite_eq_right h1, ite_eq_right (mt hm1.mpr h1)]
    have hm2 : holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageUnmap) = true ↔
        Fl4SpecA64.invocationType label = .archInvocationLabel .armPageUnmap := by
      rw [invocationType_eq, holEq_eq_true]; exact embInvocationLabel_injective.eq_iff.symm
    by_cases h2 : holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageUnmap) = true
    · rw [ite_eq_left h2, ite_eq_left (hm2.mp h2)]
      exact mrele_returnOk rfl
    · rw [ite_eq_right h2, ite_eq_right (mt hm2.mpr h2)]
      have hm3 : holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageGetAddress) = true ↔
          Fl4SpecA64.invocationType label = .archInvocationLabel .armPageGetAddress := by
        rw [invocationType_eq, holEq_eq_true]; exact embInvocationLabel_injective.eq_iff.symm
      by_cases h3 : holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageGetAddress) = true
      · rw [ite_eq_left h3, ite_eq_left (hm3.mp h3)]
        exact mrele_returnOk rfl
      · rw [ite_eq_right h3, ite_eq_right (mt hm3.mpr h3)]
        have hm4 : ArchLabelFuns_H.isPageFlushLabel (InvocationLabels_A.invocation_type label) = true ↔
            Fl4SpecA64.isPageFlushLabel (Fl4SpecA64.invocationType label) = true := by
          rw [invocationType_eq, isPageFlushLabel_eq]
        by_cases h4 : ArchLabelFuns_H.isPageFlushLabel (InvocationLabels_A.invocation_type label) = true
        · rw [ite_eq_left h4, ite_eq_left (hm4.mp h4)]
          exact decodeFrInvFlush_equiv label args cte _ extraCaps h4
        · rw [ite_eq_right h4, ite_eq_right (mt hm4.mpr h4)]
          exact mrele_throwError rfl

def decode_pt_inv_map_p (_label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extra_caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  match cap with
  | .PageTableCap p t mapped_address =>
    if 1 < args.length ∧ 0 < extra_caps.length then
      let vaddr := holNth args 0
      let vspace_cap := (holNth extra_caps 0).1
      holBindE (holWhenE (holNot (holEq mapped_address none)) (holThrowError (.InvalidCapability 0))) (holKBind
        (holBindE (ArchDecode_A.check_vspace_root vspace_cap 1) fun (pt, asid) =>
          holBindE (holWhenE (holLt Patched.user_vtop vaddr) (holThrowError (.InvalidArgument 0))) (holKBind
            (holBindE (Exceptions_A.lookup_error_on_failure false (ArchVSpace_A.find_vspace_for_asid asid)) fun pt' =>
              holBindE (holWhenE (holNot (holEq pt' pt)) (holThrowError (.InvalidCapability 1))) (holKBind
                (holBindE (holLiftE (holGetsThe fun s => ArchVSpaceAcc_A.pt_lookup_slot pt vaddr (ArchVSpaceAcc_A.ptes_of s))) fun (level, slot) =>
                  holBindE (holLiftE (ArchVSpaceAcc_A.get_pte (Arch_Structs_A.level_type level) slot)) fun old_pte =>
                    holBindE (holWhenE (holDisj (holEq (ArchVSpaceAcc_A.pt_bits_left level) MachineTypes.pageBits)
                        (holNot (holEq old_pte .InvalidPTE))) (holThrowError .DeleteFirst)) (holKBind
                      (holBindE (holReturnOk (.PageTablePTE (Arch_Structs_A.ppn_from_pptr p))) fun pte =>
                        holBindE (holReturnOk (.PageTableCap p t (some (asid, holWordAnd vaddr (holWordNot (holWordMask (w := 64) (ArchVSpaceAcc_A.pt_bits_left level))))))) fun cap' =>
                          holReturnOk (.InvokePageTable (.PageTableMap cap' cte pte slot level))))))))))
    else holThrowError .TruncatedMessage
  | _ => holFail

theorem patched_decodePtInvMap_equiv (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (decode_pt_inv_map_p label args cte cap extraCaps)
      (Fl4SpecA64.decodePtInvMap label args cte (embArchCap cap)
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  cases cap with
  | PageTableCap p t mapped =>
    unfold decode_pt_inv_map_p Fl4SpecA64.decodePtInvMap
    simp only [embArchCap]
    by_cases hlen : 1 < args.length ∧ 0 < extraCaps.length
    · have hlenL : args.length > 1 ∧ (extraCaps.map fun p => (embCap p.1, p.2)).length > 0 := by
        simp [hlen]
      rw [ite_eq_left hlen, ite_eq_left hlenL]
      have hec0 : (the ((extraCaps.map fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2))[0]?)).1 =
          embCap (holNth extraCaps 0).1 := by
        rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 0 hlen.2]
      rw [hec0]
      refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
      refine mrele_bindE (checkVspaceRoot_equiv _ 1) ?_
      rintro ⟨ptH, asidH⟩ ⟨ptL, asidL⟩ h1
      cases h1
      refine mrele_kbindE (mrele_whenE (by rw [patched_userVtop_eq, holLt_eq_true]; rfl) fun _ =>
        mrele_throwError rfl) ?_
      refine mrele_bindE (lookupErrorOnFailure_equiv false (findVspaceForAsid_equiv asidH)) fun pt'H pt'L h2 => ?_
      subst h2
      refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
      refine mrele_bindE (mrele_liftE (mrel_getsThe fun sH sL hs =>
        ptLookupSlot_equiv ptH (holNth args 0) _ _ (ptesOf_rel hs))) ?_
      rintro ⟨lvlH, slH⟩ ⟨lvlL, slL⟩ h3
      cases h3
      refine mrele_bindE (mrele_liftE (by rw [levelType_eq]; exact getPte_equiv _ slH)) fun pteH pteL hpte => ?_
      subst hpte
      have hbad : holDisj (holEq (ArchVSpaceAcc_A.pt_bits_left lvlH) MachineTypes.pageBits)
          (holNot (holEq pteH .InvalidPTE)) = true ↔
          Fl4SpecA64.ptBitsLeft lvlH = Fl4SpecA64.pageBits ∨ embPTE pteH ≠ .invalidPTE := by
        simp only [ptBitsLeft_eq lvlH, pageBits_eq, holDisj_eq_true, holNot_eq_true, ne_eq, holEq_eq_true]
        cases pteH <;> simp [embPTE]
      refine mrele_kbindE (mrele_whenE hbad fun _ => mrele_throwError rfl) ?_
      refine mrele_bindE (mrele_returnOk (Ra := FunRel embPTE) (by rw [ppnFromPptr_eq]; rfl)) fun npteH npteL hnpte => ?_
      subst hnpte
      refine mrele_bindE (mrele_returnOk (Ra := FunRel embArchCap) (by
        rw [ptBitsLeft_eq]; rfl)) fun c'H c'L hc' => ?_
      subst hc'
      exact mrele_returnOk rfl
    · have hlenL : ¬(args.length > 1 ∧ (extraCaps.map fun p => (embCap p.1, p.2)).length > 0) := by
        simp [hlen]
      rw [ite_eq_right hlen, ite_eq_right hlenL]
      exact mrele_throwError rfl
  | ASIDPoolCap _ _ | ASIDControlCap | FrameCap _ _ _ _ _ | VCPUCap _ | SGISignalCap _ _ | SMCCap _ =>
    unfold decode_pt_inv_map_p Fl4SpecA64.decodePtInvMap
    simp only [embArchCap]
    exact mrele_liftE_fail

def decode_page_table_invocation_p (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extra_caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  if holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageTableMap) = true then
    decode_pt_inv_map_p label args cte cap extra_caps
  else if holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageTableUnmap) = true then
    holBindE (holLiftE (IpcCancel_A.is_final_cap (.ArchObjectCap cap))) fun final =>
      holBindE (holUnlessE final (holThrowError .RevokeFirst)) (holKBind
        (holReturnOk (.InvokePageTable (.PageTableUnmap cap cte))))
  else holThrowError .IllegalOperation

theorem patched_decodePageTableInvocation_equiv (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (decode_page_table_invocation_p label args cte cap extraCaps)
      (Fl4SpecA64.decodePageTableInvocation label args cte (embArchCap cap)
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold decode_page_table_invocation_p Fl4SpecA64.decodePageTableInvocation
  have hm1 : holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageTableMap) = true ↔
      Fl4SpecA64.invocationType label = .archInvocationLabel .armPageTableMap := by
    rw [invocationType_eq, holEq_eq_true]; exact embInvocationLabel_injective.eq_iff.symm
  by_cases h1 : holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageTableMap) = true
  · rw [ite_eq_left h1, ite_eq_left (hm1.mp h1)]
    exact patched_decodePtInvMap_equiv label args cte cap extraCaps
  · rw [ite_eq_right h1, ite_eq_right (mt hm1.mpr h1)]
    have hm2 : holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageTableUnmap) = true ↔
        Fl4SpecA64.invocationType label = .archInvocationLabel .armPageTableUnmap := by
      rw [invocationType_eq, holEq_eq_true]; exact embInvocationLabel_injective.eq_iff.symm
    by_cases h2 : holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMPageTableUnmap) = true
    · rw [ite_eq_left h2, ite_eq_left (hm2.mp h2)]
      refine mrele_bindE (mrele_liftE (isFinalCap_equiv (.ArchObjectCap cap))) fun fH fL hf => ?_
      subst hf
      refine mrele_kbindE (mrele_unlessE (by rfl) fun _ => mrele_throwError rfl) ?_
      exact mrele_returnOk rfl
    · rw [ite_eq_right h2, ite_eq_right (mt hm2.mpr h2)]
      exact mrele_throwError rfl

/-! ### Delta #6b: explicit divergence of unmodified `decode_vs_inv_flush` -/

/-- **Delta #6b**: Unmodified `ArchDecode_A.decode_vs_inv_flush` checks
`v_end > pptrUserTop` (`2^44 - 1 = 0x0000_0FFF_FFFF_FFFF`), whereas
`Fl4SpecA64.decodeVsInvFlush` checks `v_end > userVtop` (`2^47 - 1 = 0x0000_7FFF_FFFF_FFFF`,
matching `vspace.rs`). On `args = [0, Fl4SpecA64.userVtop]` with an unmapped VSRoot
page table cap, unmodified l4v throws `IllegalOperation` at the upper-bound check,
while `Fl4SpecA64.decodeVsInvFlush` passes it and throws `InvalidCapability 0` in
`checkVspaceRoot`. -/
theorem decodeVsInvFlush_delta (label : Data) (cte : CslotPtr) (p : ObjRef)
    (sH : Structures_A.state ZH) (sL : State ZL) :
    ¬ MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embArchInv))
        (ArchDecode_A.decode_vs_inv_flush (tv_z := ZH) label [0, Fl4SpecA64.userVtop] cte
          (.PageTableCap p .VSRootPT_T none) [] sH)
        (ExceptT.run (Fl4SpecA64.decodeVsInvFlush label [0, Fl4SpecA64.userVtop] cte
          (embArchCap (.PageTableCap p .VSRootPT_T none)) []) sL) := by
  intro hrel
  have hppt : Platform.pptrUserTop = (0x0000_0FFF_FFFF_FFFF : BitVec 64) := by
    unfold Platform.pptrUserTop Kernel_Config.config_ARM_PA_SIZE_BITS_40 holWordMask
      holIf HolNumeral.ofNatVal
    decide
  have huv : Fl4SpecA64.userVtop = (0x0000_7FFF_FFFF_FFFF : BitVec 64) := by
    unfold Fl4SpecA64.userVtop Fl4SpecA64.fl4UserVtop
    decide
  have hmemH : (Sum.inl ExceptionTypes_A.syscall_error.IllegalOperation, sH) ∈
      (ArchDecode_A.decode_vs_inv_flush (tv_z := ZH) label [0, Fl4SpecA64.userVtop] cte
        (.PageTableCap p .VSRootPT_T none) [] sH).1 := by
    have h0 : holLt (1 : Nat) 2 = true := by
      rw [holLt_eq_true]; exact show 1 < 2 by omega
    have h1 : holLe Fl4SpecA64.userVtop (0 : BitVec 64) = false := by
      simp only [Bool.eq_false_iff, ne_eq, holLe_eq_true, huv]
      show ¬ ((0x0000_7FFF_FFFF_FFFF : BitVec 64) ≤ (0 : BitVec 64))
      decide
    have h2 : holLt Platform.pptrUserTop Fl4SpecA64.userVtop = true := by
      rw [holLt_eq_true, hppt, huv]
      show (0x0000_0FFF_FFFF_FFFF : BitVec 64) < (0x0000_7FFF_FFFF_FFFF : BitVec 64)
      decide
    unfold ArchDecode_A.decode_vs_inv_flush
    simp only [Arch_Structs_A.case_arch_cap, MachineTypes.case_pt_type, holSize_list,
      List.length_cons, List.length_nil, HolZero.zeroVal, HolOne.oneVal,
      show (0 : Nat) + 1 + 1 = 2 from rfl, h0, holIf_true, holLet,
      holNth, List.getElem?_cons_zero, List.getElem?_cons_succ,
      holTheOpt, holFunApp, holWhenE, h1, h2, ite_true, holBindE_returnOk,
      holBindE_throwError]
    simp [holBindE_returnOk, holKBind, holThrowError, holReturn]
  obtain ⟨rL, sL', hmemL, hr, _⟩ := hrel.2.1 _ _ hmemH
  have hgt : ¬ (Fl4SpecA64.userVtop > Fl4SpecA64.userVtop) := by
    rw [huv]; decide
  have hle : ¬ (Fl4SpecA64.userVtop ≤ (0 : BitVec 64)) := by
    rw [huv]; decide
  have hbindOk : ∀ {α β : Type} (a : α) (f : α → NonDetE (State ZL) SyscallError β) (s : State ZL),
      ExceptT.run (pure a >>= f) s = ExceptT.run (f a) s := by
    intro α β a f s
    simp only [Bind.bind, Pure.pure, ExceptT.bind, ExceptT.bindCont, ExceptT.pure,
      ExceptT.run, ExceptT.mk, NonDet.bind, NonDet.pure]
    apply Prod.ext
    · ext ⟨r, s'⟩; simp
    · simp
  have hbindErr : ∀ {α β : Type} (e : SyscallError) (f : α → NonDetE (State ZL) SyscallError β) (s : State ZL),
      ExceptT.run (NonDetE.throwError e >>= f) s = ({(Except.error e, s)}, False) := by
    intro α β e f s
    unfold NonDetE.throwError
    simp only [throw, MonadExceptOf.throw, throwThe, MonadExcept.throw,
      Bind.bind, Pure.pure, ExceptT.bind, ExceptT.bindCont, 
      ExceptT.run, ExceptT.mk, NonDet.bind, NonDet.pure]
    apply Prod.ext
    · ext ⟨r, s'⟩; simp [NonDet.pure]
    · simp [NonDet.pure]
  unfold Fl4SpecA64.decodeVsInvFlush Fl4SpecA64.checkVspaceRoot at hmemL
  simp only [embArchCap, embPtType, List.length_cons, List.length_nil, show 2 > 1 from by omega,
    ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ, the,
    NonDetE.whenE, NonDetE.returnOk, hle, hgt, ite_false, hbindOk, hbindErr,
    Set.mem_singleton_iff, Prod.mk.injEq] at hmemL
  rcases hmemL with ⟨hrL, _⟩
  rw [hrL] at hr
  simp [SumExceptRel, FunRel, embSyscallError] at hr

def decode_vs_inv_flush_p (label : Data) (args : List Data) (_cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (_extra_caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  match cap with
  | .PageTableCap p .VSRootPT_T _ =>
    if 1 < args.length then
      let start := holNth args 0
      let v_end := holNth args 1
      holBindE (holWhenE (holLe v_end start) (holThrowError (.InvalidArgument 1))) (holKBind
        (holBindE (holWhenE (holLt Patched.user_vtop v_end) (holThrowError .IllegalOperation)) (holKBind
          (holBindE (ArchDecode_A.check_vspace_root (.ArchObjectCap cap) 0) fun (vspace, asid) =>
            holBindE (Exceptions_A.lookup_error_on_failure false (ArchVSpace_A.find_vspace_for_asid asid)) fun vspace' =>
              holBindE (holWhenE (holNot (holEq vspace' vspace)) (holThrowError (.InvalidCapability 0))) (holKBind
                (holBindE (holLiftE (holGets fun s => ArchDecode_A.lookup_frame p start (ArchVSpaceAcc_A.ptes_of s))) fun frame_info =>
                  match frame_info with
                  | none => holReturnOk (.InvokeVSpace .VSpaceNothing)
                  | some (pgsz, paddr) =>
                    holBindE (holReturnOk (ArchVSpaceAcc_A.pt_bits_left (ArchDecode_A.level_of_vmsize pgsz))) fun bits_left =>
                      holBindE (holReturnOk (ArchDecode_A.page_base start pgsz)) fun base_start =>
                        holBindE (holReturnOk (ArchDecode_A.page_base (HolSub.subVal v_end 1) pgsz)) fun base_end =>
                          holBindE (holWhenE (holNot (holEq base_start base_end))
                              (holThrowError (.RangeError start (HolAdd.addVal base_start (holWordMask (w := 64) bits_left))))) (holKBind
                            (holBindE (holReturnOk (HolAdd.addVal paddr (holWordAnd start (holWordMask (w := 64) bits_left)))) fun pstart =>
                              holBindE (holWhenE (holDisj (holLt pstart Platform.paddrBase)
                                  (holLt Platform.paddrTop (HolAdd.addVal (HolSub.subVal v_end start) pstart)))
                                  (holThrowError .IllegalOperation)) (holKBind
                                (holReturnOk (.InvokeVSpace (.VSpaceFlush (ArchDecode_A.label_to_flush_type label)
                                  start (HolSub.subVal v_end 1) pstart vspace asid))))))))))))
    else holThrowError .TruncatedMessage
  | _ => holFail

theorem patched_decodeVsInvFlush_equiv (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extraCaps : List (Structures_A.cap × CslotPtr))
    (hfl : ArchLabelFuns_H.isVSpaceFlushLabel (InvocationLabels_A.invocation_type label) = true) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (decode_vs_inv_flush_p label args cte cap extraCaps)
      (Fl4SpecA64.decodeVsInvFlush label args cte (embArchCap cap)
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  cases cap with
  | PageTableCap p ptT mapped =>
    cases ptT with
    | VSRootPT_T =>
      unfold decode_vs_inv_flush_p Fl4SpecA64.decodeVsInvFlush
      simp only [embArchCap, embPtType]
      by_cases hlen : 1 < args.length
      · rw [ite_eq_left hlen, ite_eq_left hlen]
        refine mrele_kbindE (mrele_whenE (by rw [holLe_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
        refine mrele_kbindE (mrele_whenE (by rw [patched_userVtop_eq, holLt_eq_true]; rfl) fun _ =>
          mrele_throwError rfl) ?_
        refine mrele_bindE (checkVspaceRoot_equiv (.ArchObjectCap (.PageTableCap p .VSRootPT_T mapped)) 0) ?_
        rintro ⟨vsH, asidH⟩ ⟨vsL, asidL⟩ h1
        cases h1
        refine mrele_bindE (lookupErrorOnFailure_equiv false (findVspaceForAsid_equiv asidH)) fun vs'H vs'L hvs' => ?_
        subst hvs'
        refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
        refine mrele_bindE (mrele_liftE (mrel_gets fun sH sL hs =>
          lookupFrame_equiv p (holNth args 0) _ _ (ptesOf_rel hs))) ?_
        intro fiH fiL hfi
        cases fiH with
        | none =>
          cases fiL with
          | none => exact mrele_returnOk rfl
          | some _ => cases hfi
        | some prH =>
          cases fiL with
          | none => cases hfi
          | some prL =>
            rcases prH with ⟨pgszH, paddrH⟩
            rcases prL with ⟨pgszL, paddrL⟩
            rcases hfi with ⟨hpg, hpa⟩
            subst hpg; subst hpa
            refine mrele_bindE (mrele_returnOk (Ra := Eq) (by
              have h1 := levelOfVmsize_eq pgszH
              have h2 := ptBitsLeft_eq (ArchDecode_A.level_of_vmsize pgszH)
              exact h2.symm.trans (congrArg Fl4SpecA64.ptBitsLeft h1.symm))) fun blH blL hbl => ?_
            subst hbl
            refine mrele_bindE (mrele_returnOk (Ra := Eq) (pageBase_eq _ _).symm) fun bsH bsL hbs => ?_
            subst hbs
            refine mrele_bindE (mrele_returnOk (Ra := Eq) (pageBase_eq _ _).symm) fun beH beL hbe => ?_
            subst hbe
            refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) fun _ =>
              mrele_throwError rfl) ?_
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pstH pstL hpst => ?_
            subst hpst
            refine mrele_kbindE (mrele_whenE (by
              rw [paddrBase_eq, paddrTop_eq]; simp [holDisj_eq_true, holLt_eq_true]; rfl) fun _ =>
              mrele_throwError rfl) ?_
            refine mrele_returnOk ?_
            simp only [FunRel, embArchInv, embVSpaceInv, labelToFlushType_eq_flush label (Or.inr hfl)]
            rfl
      · rw [ite_eq_right hlen, ite_eq_right hlen]
        exact mrele_throwError rfl
    | NormalPT_T =>
      unfold decode_vs_inv_flush_p Fl4SpecA64.decodeVsInvFlush
      simp only [embArchCap, embPtType]
      exact mrele_liftE_fail
  | ASIDPoolCap _ _ | ASIDControlCap | FrameCap _ _ _ _ _ | VCPUCap _ | SGISignalCap _ _ | SMCCap _ =>
    unfold decode_vs_inv_flush_p Fl4SpecA64.decodeVsInvFlush
    simp only [embArchCap]
    exact mrele_liftE_fail

def decode_vspace_invocation_p (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extra_caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  if ArchLabelFuns_H.isVSpaceFlushLabel (InvocationLabels_A.invocation_type label) = true then
    decode_vs_inv_flush_p label args cte cap extra_caps
  else holThrowError .IllegalOperation

theorem patched_decodeVspaceInvocation_equiv (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (decode_vspace_invocation_p label args cte cap extraCaps)
      (Fl4SpecA64.decodeVspaceInvocation label args cte (embArchCap cap)
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold decode_vspace_invocation_p Fl4SpecA64.decodeVspaceInvocation
  have hm : ArchLabelFuns_H.isVSpaceFlushLabel (InvocationLabels_A.invocation_type label) = true ↔
      Fl4SpecA64.isVSpaceFlushLabel (Fl4SpecA64.invocationType label) = true := by
    rw [invocationType_eq, isVSpaceFlushLabel_eq]
  by_cases h : ArchLabelFuns_H.isVSpaceFlushLabel (InvocationLabels_A.invocation_type label) = true
  · rw [ite_eq_left h, ite_eq_left (hm.mp h)]
    exact patched_decodeVsInvFlush_equiv label args cte cap extraCaps h
  · rw [ite_eq_right h, ite_eq_right (mt hm.mpr h)]
    exact mrele_throwError rfl

def decode_asid_control_invocation_p (label : Data) (args : List Data) (_cte : CslotPtr)
    (_cap : Arch_Structs_A.arch_cap) (extra_caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  if holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMASIDControlMakePool) = true then
    if 1 < args.length ∧ 1 < extra_caps.length then
      let index := holNth args 0
      let depth := holNth args 1
      let (untyped, parent_slot) := holNth extra_caps 0
      let root := (holNth extra_caps 1).1
      holBindE (holLiftE (holGets fun s => s.arch_state.arm_asid_table)) fun asid_table =>
        holBindE (holReturnOk (HolNeg.negVal (holDom asid_table))) fun free_set =>
          holBindE (holWhenE (holEq free_set HolCompleteLattice.holBot) (holThrowError .DeleteFirst)) (holKBind
            (holBindE (holLiftE (Deterministic_A.select_ext (fun _ => Deterministic_A.free_asid_select asid_table) free_set)) fun free =>
              holBindE (holReturnOk (holWordShiftl (holUcast (w := 16) free) MiscMachine_A.asid_low_bits)) fun base =>
                holBindE (match untyped with
                  | .UntypedCap false p n _ => holReturnOk (p, n)
                  | _ => holThrowError (.InvalidCapability 1)) fun (p, n) =>
                  holBindE (if holEq n MachineTypes.pageBits = true then
                      holBindE (CSpace_A.ensure_no_children parent_slot) (holKBind (holReturnOk p))
                    else holThrowError (.InvalidCapability 1)) fun frame =>
                    holBindE (lookup_target_slot_p root (holToBl index) (holUnsigned depth)) fun dest_slot =>
                      holBindE (ensure_empty_p dest_slot) (holKBind
                        (holReturnOk (.InvokeASIDControl (.MakePool frame dest_slot parent_slot base))))))
    else holThrowError .TruncatedMessage
  else holThrowError .IllegalOperation

theorem patched_decodeAsidControlInvocation_equiv (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (decode_asid_control_invocation_p label args cte cap extraCaps)
      (Fl4SpecA64.decodeAsidControlInvocation label args cte (embArchCap cap)
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold decode_asid_control_invocation_p Fl4SpecA64.decodeAsidControlInvocation
  have hm : holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMASIDControlMakePool) = true ↔
      Fl4SpecA64.invocationType label = .archInvocationLabel .armASIDControlMakePool := by
    rw [invocationType_eq, holEq_eq_true]; exact embInvocationLabel_injective.eq_iff.symm
  by_cases h1 : holEq (InvocationLabels_A.invocation_type label) (.ArchInvocationLabel .ARMASIDControlMakePool) = true
  · rw [ite_eq_left h1, ite_eq_left (hm.mp h1)]
    by_cases hlen : 1 < args.length ∧ 1 < extraCaps.length
    · have hlenL : args.length > 1 ∧ (extraCaps.map fun p => (embCap p.1, p.2)).length > 1 := by
        simp [hlen]
      rw [ite_eq_left hlen, ite_eq_left hlenL]
      have hec0 : the ((extraCaps.map fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2))[0]?) =
          (embCap (holNth extraCaps 0).1, (holNth extraCaps 0).2) :=
        the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 0 (by omega)
      have hec1 : (the ((extraCaps.map fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2))[1]?)).1 =
          embCap (holNth extraCaps 1).1 := by
        rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 1 hlen.2]
      rw [hec0, hec1]
      refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => by
        unfold Fl4SpecA64.asidTable; rw [hs.archState_eq]; rfl)) fun atH atL hat => ?_
      subst hat
      refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rfl)) fun fsH fsL hfs => ?_
      subst hfs
      refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
      refine mrele_bindE (mrele_liftE (selectExt_equiv (Rd := Eq)
        (fun _ _ _ => (freeAsidSelect_eq atH).symm) (setRel_eq fsH) (fun _ _ h => by subst h; rfl))) fun freeH freeL hfree => ?_
      subst hfree
      refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [asidLowBits_eq]; rfl)) fun bH bL hb => ?_
      subst hb
      rcases h0 : (holNth extraCaps 0) with ⟨ucap, pslot⟩
      simp only [holNth, holTheOpt] at h0
      rw [h0]
      cases ucap with
      | UntypedCap dev p n f =>
        cases dev with
        | false =>
          refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) ?_
          rintro ⟨pH, nH⟩ ⟨pL, nL⟩ hpn
          cases hpn
          dsimp only
          by_cases hn : holEq nH MachineTypes.pageBits = true
          · have hnL : nH = Fl4SpecA64.pageBits := by rw [pageBits_eq]; exact (holEq_eq_true nH _).mp hn
            rw [ite_eq_left hn, ite_eq_left hnL]
            simp only [holBindE_assoc, holKBind]
            refine mrele_kbindE (ensureNoChildren_equiv pslot) ?_
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun frH frL hfr => ?_
            subst hfr
            refine mrele_bindE (patched_lookupTargetSlot_equiv (holNth extraCaps 1).1 _ _) fun dsH dsL hds => ?_
            subst hds
            refine mrele_kbindE (patched_ensureEmpty_equiv dsH) ?_
            exact mrele_returnOk rfl
          · have hnL : nH ≠ Fl4SpecA64.pageBits := by rw [pageBits_eq]; exact mt (holEq_eq_true nH _).mpr hn
            rw [ite_eq_right hn, ite_eq_right hnL]
            exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
        | true =>
          exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
      | _ =>
        exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
    · have hlenL : ¬(args.length > 1 ∧ (extraCaps.map fun p => (embCap p.1, p.2)).length > 1) := by
        simp [hlen]
      rw [ite_eq_right hlen, ite_eq_right hlenL]
      exact mrele_throwError rfl
  · rw [ite_eq_right h1, ite_eq_right (mt hm.mpr h1)]
    exact mrele_throwError rfl

theorem decodeAsidPoolInvocation_equiv (label : Data) (args : List Data) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extraCaps : List (Structures_A.cap × CslotPtr))
    (hap : ∃ p base, cap = .ASIDPoolCap p base) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (ArchDecode_A.decode_asid_pool_invocation label args cte cap extraCaps)
      (Fl4SpecA64.decodeAsidPoolInvocation label args cte (embArchCap cap)
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  rcases hap with ⟨p, base, rfl⟩
  unfold ArchDecode_A.decode_asid_pool_invocation Fl4SpecA64.decodeAsidPoolInvocation
  dsimp only [holFunApp]
  refine mrele_if (by rw [invocationType_eq, holEq_eq_true]; exact embInvocationLabel_injective.eq_iff.symm)
    (fun _ => ?_) (fun _ => mrele_throwError rfl)
  refine mrele_if (by simp [holLt_eq_true, holSize_list, HolZero.zeroVal]) (fun hlen => ?_) (fun _ => mrele_throwError rfl)
  have hlenH : 0 < extraCaps.length := by simpa using hlen
  have hec0 : the ((extraCaps.map fun p => (embCap p.1, p.2))[0]?) =
      (embCap (holNth extraCaps 0).1, (holNth extraCaps 0).2) :=
    the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 0 hlenH
  simp only [holLet, holCaseProd_eq, embArchCap, Arch_Structs_A.arch_cap.acap_obj,
    Arch_Structs_A.arch_cap.acap_asid_base, Fl4SpecA64.ArchCap.acapObj,
    Fl4SpecA64.ArchCap.acapAsidBase, hec0]
  cases (holNth extraCaps 0).1 with
  | ArchObjectCap ac =>
    cases ac with
    | PageTableCap pt ptT mapped =>
      cases ptT with
      | VSRootPT_T =>
        cases mapped with
        | none =>
          simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, MachineTypes.case_pt_type,
            holCaseOption, embCap, embArchCap, embPtType]
          refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => by
            unfold Fl4SpecA64.asidTable; rw [hs.archState_eq]; rfl)) fun atH atL hat => ?_
          subst hat
          refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [asidHighBitsOf_eq])) fun ppH ppL hpp => ?_
          subst hpp
          refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
          · rw [holEq_eq_true]
          have hthe : the ppH = holTheOpt ppH := by
            cases ppH with
            | none => exact absurd rfl hne
            | some _ => rfl
          refine mrele_kbindE (mrele_whenE (by simp only [hthe, holNot_eq_true, ne_eq, holEq_eq_true]) fun _ =>
            mrele_throwError rfl) ?_
          refine mrele_bindE (mrele_liftE (getAsidPool_equiv p)) fun poolH poolL hpool => ?_
          subst hpool
          have hfsEq : ((Fl4SpecA64.dom (embAsidPool poolH))ᶜ ∩
              {x : AsidLowIndex | (Fl4SpecA64.ucast Fl4SpecA64.asidRepLen x : Asid) + base ≠ 0}) =
            HolCompleteLattice.holInf (HolNeg.negVal (holDom poolH))
              (holCollect fun x_1 : BitVec 9 =>
                holNot (holEq (HolAdd.addVal (holUcast (w := 16) x_1) base) (HolZero.zeroVal (α := BitVec 16)))) := by
            rw [dom_embAsidPool]
            ext x
            simp [HolCompleteLattice.holInf, HolNeg.negVal, holCollect, holNot_eq_true, holEq_eq_true,
              Fl4SpecA64.ucast, Fl4SpecA64.asidRepLen, holUcast, HolAdd.addVal, HolZero.zeroVal]
          refine mrele_bindE
            (Ra := fun sH sL => sH = sL ∧
              sL = (Fl4SpecA64.dom (embAsidPool poolH))ᶜ ∩
                {x : AsidLowIndex | (Fl4SpecA64.ucast Fl4SpecA64.asidRepLen x : Asid) + base ≠ 0})
            (mrele_returnOk ⟨hfsEq.symm, rfl⟩) fun fsH fsL hfs => ?_
          rcases hfs with ⟨rfl, hfsDef⟩
          refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hfsne => ?_
          · rw [holEq_eq_true]; rfl
          have hnePool : ∃ x : AsidLowIndex,
              Fl4SpecA64.ucast Fl4SpecA64.asidRepLen x + base ≠ 0 ∧ poolH x = none := by
            have ⟨x, hx⟩ : ∃ x, x ∈ fsH := by
              by_contra hall
              apply hfsne
              ext y; simp only [Set.mem_empty_iff_false, iff_false]
              exact fun hy => hall ⟨y, hy⟩
            rw [hfsDef] at hx
            rcases hx with ⟨hnotdom, hnz⟩
            refine ⟨x, hnz, ?_⟩
            cases hp : poolH x with
            | none => rfl
            | some e =>
              exfalso; apply hnotdom
              simp [Fl4SpecA64.dom, embAsidPool, hp]
          refine mrele_bindE (mrele_liftE (selectExt_equiv (Rd := Eq)
            (fun _ _ _ => by rw [freeAsidPoolSelect_map poolH base hnePool, freeAsidPoolSelect_eq])
            (setRel_eq fsH) (fun _ _ h => by subst h; rfl))) fun offH offL hoff => ?_
          subst hoff
          exact mrele_returnOk rfl
        | some _ =>
          simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, MachineTypes.case_pt_type,
            holCaseOption, embCap, embArchCap]
          exact mrele_throwError rfl
      | NormalPT_T =>
        simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, MachineTypes.case_pt_type,
          embCap, embArchCap]
        exact mrele_throwError rfl
    | _ =>
      simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, embCap, embArchCap]
      exact mrele_throwError rfl
  | _ =>
    simp only [Structures_A.case_cap, embCap]
    exact mrele_throwError rfl

theorem decodeSgiSignalInvocation_equiv (acap : Arch_Structs_A.arch_cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (ArchDecode_A.decode_sgi_signal_invocation acap)
      (Fl4SpecA64.decodeSgiSignalInvocation (embArchCap acap)) := by
  cases acap <;>
    unfold ArchDecode_A.decode_sgi_signal_invocation Fl4SpecA64.decodeSgiSignalInvocation <;>
    simp only [Arch_Structs_A.case_arch_cap, embArchCap]
  all_goals try exact mrele_liftE_fail
  exact mrele_returnOk rfl

theorem decodeSmcInvocation_equiv (label : Data) (args : List Data) (acap : Arch_Structs_A.arch_cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (ArchDecode_A.decode_smc_invocation label args acap)
      (Fl4SpecA64.decodeSmcInvocation label args (embArchCap acap)) := by
  unfold ArchDecode_A.decode_smc_invocation Fl4SpecA64.decodeSmcInvocation
  dsimp only [holFunApp]
  refine mrele_kbindE (mrele_unlessE
    (by rw [invocationType_eq, holEq_eq_true]; exact embInvocationLabel_injective.eq_iff.symm)
    fun _ => mrele_throwError rfl) ?_
  have hnum : Fl4SpecA64.numSMCRegs = MachineOps.numSMCRegs := rfl
  refine mrele_kbindE (mrele_unlessE (by rw [hnum, holLe_eq_true]; simp [holSize_list]) fun _ => mrele_throwError rfl) ?_
  have his : acap.is_SMCCap = true ↔ (embArchCap acap).isSMCCap = true := by
    cases acap <;> simp [Arch_Structs_A.arch_cap.is_SMCCap, Fl4SpecA64.ArchCap.isSMCCap, embArchCap]
  refine mrele_kbindE_assertE' his fun hsmc => ?_
  have hbdg : (embArchCap acap).acapSmcBadge = acap.acap_smc_badge := by
    cases acap <;> simp [Fl4SpecA64.ArchCap.isSMCCap, embArchCap] at hsmc ⊢
    rfl
  refine mrele_bindE (mrele_returnOk (Ra := Eq) hbdg.symm) fun bH bL hb => ?_
  subst hb
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun idH idL hid => ?_
  subst hid
  refine mrele_kbindE (mrele_whenE (by simp [holConj_eq_true, holNot_eq_true, holEq_eq_true, HolZero.zeroVal])
    fun _ => mrele_throwError rfl) ?_
  exact mrele_returnOk rfl

def arch_decode_invocation_p (label : Data) (args : List Data) (_x_slot : CapRef) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extra_caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error ArchInvocation_A.arch_invocation) :=
  match cap with
  | .ASIDPoolCap _ _ => ArchDecode_A.decode_asid_pool_invocation label args cte cap extra_caps
  | .ASIDControlCap => decode_asid_control_invocation_p label args cte cap extra_caps
  | .FrameCap _ _ _ _ _ => decode_frame_invocation_p label args cte cap extra_caps
  | .PageTableCap _ .VSRootPT_T _ => decode_vspace_invocation_p label args cte cap extra_caps
  | .PageTableCap _ .NormalPT_T _ => decode_page_table_invocation_p label args cte cap extra_caps
  | .VCPUCap _ => VCPU_A.decode_vcpu_invocation label args cap extra_caps
  | .SGISignalCap _ _ => ArchDecode_A.decode_sgi_signal_invocation cap
  | .SMCCap _ => ArchDecode_A.decode_smc_invocation label args cap

theorem patched_archDecodeInvocation_equiv (hc : ConfigRel)
    (label : Data) (args : List Data) (xSlot : CapRef) (cte : CslotPtr)
    (cap : Arch_Structs_A.arch_cap) (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embArchInv)
      (arch_decode_invocation_p label args xSlot cte cap extraCaps)
      (Fl4SpecA64.archDecodeInvocation label args xSlot cte (embArchCap cap)
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  cases cap with
  | ASIDPoolCap p b =>
    exact decodeAsidPoolInvocation_equiv label args cte (.ASIDPoolCap p b) extraCaps ⟨p, b, rfl⟩
  | ASIDControlCap =>
    exact patched_decodeAsidControlInvocation_equiv label args cte .ASIDControlCap extraCaps
  | FrameCap p R sz d m =>
    exact patched_decodeFrameInvocation_equiv label args cte (.FrameCap p R sz d m) extraCaps ⟨p, R, sz, d, m, rfl⟩
  | PageTableCap p ptT m =>
    cases ptT with
    | VSRootPT_T => exact patched_decodeVspaceInvocation_equiv label args cte (.PageTableCap p .VSRootPT_T m) extraCaps
    | NormalPT_T => exact patched_decodePageTableInvocation_equiv label args cte (.PageTableCap p .NormalPT_T m) extraCaps
  | VCPUCap p =>
    exact decodeVcpuInvocation_equiv hc label args (.VCPUCap p) extraCaps
  | SGISignalCap i t =>
    exact decodeSgiSignalInvocation_equiv (.SGISignalCap i t)
  | SMCCap b =>
    exact decodeSmcInvocation_equiv label args (.SMCCap b)

/-! ### `Decode_A`: CNode -/

def decode_cnode_invocation_p (label : Data) (args : List Data) (cap : Structures_A.cap)
    (excaps : List Structures_A.cap) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.cnode_invocation) :=
  holBindE (holUnlessE (holMember (InvocationLabels_A.gen_invocation_type label)
      (holListSet (holUptoEnum .CNodeRevoke .CNodeRotate))) (holThrowError .IllegalOperation)) (holKBind
    (holBindE (holWhenE (holLt args.length 2) (holThrowError .TruncatedMessage)) (holKBind
      (holBindE (holReturnOk (Machine_A.data_to_cptr (holNth args 0))) fun index =>
        holBindE (holReturnOk (Machine_A.data_to_nat (holNth args 1))) fun bits =>
          holBindE (holReturnOk (args.drop 2)) fun args1 =>
            holBindE (lookup_target_slot_p cap index bits) fun dest_slot =>
              if 2 ≤ args1.length ∧ 0 < excaps.length ∧
                  holMember (InvocationLabels_A.gen_invocation_type label)
                    (holListSet (holUptoEnum .CNodeCopy .CNodeMutate)) = true then
                holBindE (holReturnOk (Machine_A.data_to_cptr (holNth args1 0))) fun src_index =>
                  holBindE (holReturnOk (Machine_A.data_to_nat (holNth args1 1))) fun src_depth =>
                    holBindE (holReturnOk (args1.drop 2)) fun args2 =>
                      holBindE (holReturnOk (holNth excaps 0)) fun src_root_cap =>
                        holBindE (ensure_empty_p dest_slot) (holKBind
                          (holBindE (lookup_source_slot_p src_root_cap src_index src_depth) fun src_slot =>
                            holBindE (holLiftE (get_cap_p src_slot)) fun src_cap =>
                              holBindE (holWhenE (holEq src_cap .NullCap)
                                (holThrowError (.FailedLookup true (.MissingCapability src_depth)))) (holKBind
                                (holBindE (match InvocationLabels_A.gen_invocation_type label, args2 with
                                  | .CNodeCopy, rw :: _ =>
                                    holBindE (holReturnOk (CSpace_A.data_to_rights rw)) fun rights =>
                                      holReturnOk (rights, none, false)
                                  | .CNodeMint, rw :: cd :: _ =>
                                    holBindE (holReturnOk (CSpace_A.data_to_rights rw)) fun rights =>
                                      holReturnOk (rights, some cd, false)
                                  | .CNodeMove, _ => holReturnOk (CapRights_A.all_rights, none, true)
                                  | .CNodeMutate, cd :: _ => holReturnOk (CapRights_A.all_rights, some cd, true)
                                  | _, _ => holThrowError .TruncatedMessage) fun (rights, cap_data, is_move) =>
                                  holBindE (holReturnOk (Structures_A.mask_cap rights src_cap)) fun src_cap1 =>
                                    holBindE ((if is_move then holReturnOk else CSpace_A.derive_cap src_slot)
                                        (match cap_data with
                                         | some w => CSpace_A.update_cap_data is_move w src_cap1
                                         | none => src_cap1)) fun new_cap =>
                                      holBindE (holWhenE (holEq new_cap .NullCap) (holThrowError .IllegalOperation)) (holKBind
                                        (holReturnOk ((if is_move then Invocations_A.cnode_invocation.MoveCall else .InsertCall)
                                          new_cap src_slot dest_slot)))))))
              else if holEq (InvocationLabels_A.gen_invocation_type label) .CNodeRevoke = true then
                holReturnOk (.RevokeCall dest_slot)
              else if holEq (InvocationLabels_A.gen_invocation_type label) .CNodeDelete = true then
                holReturnOk (.DeleteCall dest_slot)
              else if holEq (InvocationLabels_A.gen_invocation_type label) .CNodeCancelBadgedSends = true then
                holBindE (holLiftE (get_cap_p dest_slot)) fun cap1 =>
                  holBindE (holUnlessE (CSpace_A.has_cancel_send_rights cap1) (holThrowError .IllegalOperation)) (holKBind
                    (holReturnOk (.CancelBadgedSendsCall cap1)))
              else if holEq (InvocationLabels_A.gen_invocation_type label) .CNodeRotate = true ∧
                  5 < args1.length ∧ 1 < excaps.length then
                holBindE (holReturnOk (holNth args1 0)) fun pivot_new_data =>
                  holBindE (holReturnOk (Machine_A.data_to_cptr (holNth args1 1))) fun pivot_index =>
                    holBindE (holReturnOk (Machine_A.data_to_nat (holNth args1 2))) fun pivot_depth =>
                      holBindE (holReturnOk (holNth args1 3)) fun src_new_data =>
                        holBindE (holReturnOk (Machine_A.data_to_cptr (holNth args1 4))) fun src_index =>
                          holBindE (holReturnOk (Machine_A.data_to_nat (holNth args1 5))) fun src_depth =>
                            holBindE (holReturnOk (holNth excaps 0)) fun pivot_root_cap =>
                              holBindE (holReturnOk (holNth excaps 1)) fun src_root_cap =>
                                holBindE (lookup_source_slot_p src_root_cap src_index src_depth) fun src_slot =>
                                  holBindE (lookup_pivot_slot_p pivot_root_cap pivot_index pivot_depth) fun pivot_slot =>
                                    holBindE (holWhenE (holDisj (holEq pivot_slot src_slot) (holEq pivot_slot dest_slot))
                                      (holThrowError .IllegalOperation)) (holKBind
                                      (holBindE (holUnlessE (holEq src_slot dest_slot) (ensure_empty_p dest_slot)) (holKBind
                                        (holBindE (holLiftE (get_cap_p src_slot)) fun src_cap =>
                                          holBindE (holWhenE (holEq src_cap .NullCap)
                                            (holThrowError (.FailedLookup true (.MissingCapability src_depth)))) (holKBind
                                            (holBindE (holLiftE (get_cap_p pivot_slot)) fun pivot_cap =>
                                              holBindE (holWhenE (holEq pivot_cap .NullCap)
                                                (holThrowError (.FailedLookup false (.MissingCapability pivot_depth)))) (holKBind
                                                (holBindE (holReturnOk (CSpace_A.update_cap_data true src_new_data src_cap)) fun new_src_cap =>
                                                  holBindE (holReturnOk (CSpace_A.update_cap_data true pivot_new_data pivot_cap)) fun new_pivot_cap =>
                                                    holBindE (holWhenE (holEq new_src_cap .NullCap) (holThrowError .IllegalOperation)) (holKBind
                                                      (holBindE (holWhenE (holEq new_pivot_cap .NullCap) (holThrowError .IllegalOperation)) (holKBind
                                                        (holReturnOk (.RotateCall new_src_cap new_pivot_cap src_slot pivot_slot dest_slot)))))))))))))
              else holThrowError .TruncatedMessage))))

theorem patched_decodeCnodeInvocation_equiv (label : Data) (args : List Data)
    (cap : Structures_A.cap) (excaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embCnodeInv)
      (decode_cnode_invocation_p label args cap excaps)
      (Fl4SpecA64.decodeCnodeInvocation label args (embCap cap) (excaps.map embCap)) := by
  unfold decode_cnode_invocation_p Fl4SpecA64.decodeCnodeInvocation
  refine mrele_kbindE (mrele_unlessE
    (by rw [genInvocationType_eq]; exact mem_uptoEnum_genInvocationLabels_iff _ .CNodeRevoke .CNodeRotate)
    fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE (mrele_whenE (by rw [holLt_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun idxH idxL hidx => ?_
  subst hidx
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun bitsH bitsL hbits => ?_
  subst hbits
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun a1H a1L ha1 => ?_
  subst ha1
  refine mrele_bindE (patched_lookupTargetSlot_equiv cap idxH bitsH) fun dsH dsL hds => ?_
  subst hds
  have hcond1 : (2 ≤ a1H.length ∧ 0 < excaps.length ∧
        holMember (InvocationLabels_A.gen_invocation_type label)
          (holListSet (holUptoEnum .CNodeCopy .CNodeMutate)) = true) ↔
      (a1H.length ≥ 2 ∧ (excaps.map embCap).length > 0 ∧
        Fl4SpecA64.genInvocationType label ∈
          Fl4SpecA64.GenInvocationLabels.uptoEnum .cnodeCopy .cnodeMutate) := by
    rw [genInvocationType_eq, mem_uptoEnum_genInvocationLabels_iff _ .CNodeCopy .CNodeMutate,
      List.length_map]
    rfl
  by_cases h1 : 2 ≤ a1H.length ∧ 0 < excaps.length ∧
      holMember (InvocationLabels_A.gen_invocation_type label)
        (holListSet (holUptoEnum .CNodeCopy .CNodeMutate)) = true
  · rw [ite_eq_left h1, ite_eq_left (hcond1.mp h1)]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun siH siL hsi => ?_
    subst hsi
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun sdH sdL hsd => ?_
    subst hsd
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun a2H a2L ha2 => ?_
    subst ha2
    refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_getElem_map embCap excaps 0 h1.2.1))
      fun srH srL hsr => ?_
    subst hsr
    refine mrele_kbindE (patched_ensureEmpty_equiv dsH) ?_
    refine mrele_bindE (patched_lookupSourceSlot_equiv srH siH sdH) fun ssH ssL hss => ?_
    subst hss
    refine mrele_bindE (mrele_liftE (patched_getCap_equiv ssH)) fun scH scL hsc => ?_
    subst hsc
    have hnull : holEq scH .NullCap = true ↔ embCap scH = .nullCap := by
      cases scH <;> simp [embCap, holEq]
    refine mrele_kbindE (mrele_whenE hnull fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (Ra := ProdRel (FunRel embRightsSet) (ProdRel Eq Eq)) (by
      rw [genInvocationType_eq]
      cases InvocationLabels_A.gen_invocation_type label with
      | CNodeCopy =>
        cases a2H with
        | nil => exact mrele_throwError rfl
        | cons rw tl =>
          refine mrele_bindE (mrele_returnOk (Ra := FunRel embRightsSet) (dataToRights_eq rw)) fun rH rL hr => ?_
          subst hr
          exact mrele_returnOk ⟨rfl, rfl, rfl⟩
      | CNodeMint =>
        cases a2H with
        | nil => exact mrele_throwError rfl
        | cons rw tl =>
          cases tl with
          | nil => exact mrele_throwError rfl
          | cons cd tl2 =>
            refine mrele_bindE (mrele_returnOk (Ra := FunRel embRightsSet) (dataToRights_eq rw)) fun rH rL hr => ?_
            subst hr
            exact mrele_returnOk ⟨rfl, rfl, rfl⟩
      | CNodeMove =>
        exact mrele_returnOk ⟨allRights_eq, rfl, rfl⟩
      | CNodeMutate =>
        cases a2H with
        | nil => exact mrele_throwError rfl
        | cons cd tl => exact mrele_returnOk ⟨allRights_eq, rfl, rfl⟩
      | _ => exact mrele_throwError rfl) ?_
    rintro ⟨rH, cdH, imH⟩ ⟨rL, cdL, imL⟩ ⟨hr, hcd, him⟩
    subst hr; subst hcd; subst him
    refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (maskCap_eq rH scH)) fun sc1H sc1L hsc1 => ?_
    subst hsc1
    refine mrele_bindE (Ra := FunRel embCap) ?_ fun ncH ncL hnc => ?_
    · cases imH with
      | true =>
        cases cdH with
        | none => exact mrele_returnOk rfl
        | some w => exact mrele_returnOk (updateCapData_eq true w sc1H)
      | false =>
        cases cdH with
        | none => exact deriveCap_equiv ssH sc1H
        | some w =>
          dsimp only
          rw [updateCapData_eq false w sc1H]
          exact deriveCap_equiv ssH _
    subst hnc
    have hncNull : holEq ncH .NullCap = true ↔ embCap ncH = .nullCap := by
      cases ncH <;> simp [embCap, holEq]
    refine mrele_kbindE (mrele_whenE hncNull fun _ => mrele_throwError rfl) ?_
    cases imH <;> exact mrele_returnOk rfl
  · rw [ite_eq_right h1, ite_eq_right (mt hcond1.mpr h1)]
    have hmRev : holEq (InvocationLabels_A.gen_invocation_type label) .CNodeRevoke = true ↔
        Fl4SpecA64.genInvocationType label = .cnodeRevoke := by
      rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm
    by_cases h2 : holEq (InvocationLabels_A.gen_invocation_type label) .CNodeRevoke = true
    · rw [ite_eq_left h2, ite_eq_left (hmRev.mp h2)]; exact mrele_returnOk rfl
    · rw [ite_eq_right h2, ite_eq_right (mt hmRev.mpr h2)]
      have hmDel : holEq (InvocationLabels_A.gen_invocation_type label) .CNodeDelete = true ↔
          Fl4SpecA64.genInvocationType label = .cnodeDelete := by
        rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm
      by_cases h3 : holEq (InvocationLabels_A.gen_invocation_type label) .CNodeDelete = true
      · rw [ite_eq_left h3, ite_eq_left (hmDel.mp h3)]; exact mrele_returnOk rfl
      · rw [ite_eq_right h3, ite_eq_right (mt hmDel.mpr h3)]
        have hmCan : holEq (InvocationLabels_A.gen_invocation_type label) .CNodeCancelBadgedSends = true ↔
            Fl4SpecA64.genInvocationType label = .cnodeCancelBadgedSends := by
          rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm
        by_cases h4 : holEq (InvocationLabels_A.gen_invocation_type label) .CNodeCancelBadgedSends = true
        · rw [ite_eq_left h4, ite_eq_left (hmCan.mp h4)]
          refine mrele_bindE (mrele_liftE (patched_getCap_equiv dsH)) fun c1H c1L hc1 => ?_
          subst hc1
          refine mrele_kbindE (mrele_unlessE (hasCancelSendRights_iff c1H) fun _ =>
            mrele_throwError rfl) ?_
          exact mrele_returnOk rfl
        · rw [ite_eq_right h4, ite_eq_right (mt hmCan.mpr h4)]
          have hmRot : (holEq (InvocationLabels_A.gen_invocation_type label) .CNodeRotate = true ∧
                5 < a1H.length ∧ 1 < excaps.length) ↔
              (Fl4SpecA64.genInvocationType label = .cnodeRotate ∧ a1H.length > 5 ∧
                (excaps.map embCap).length > 1) := by
            rw [genInvocationType_eq, holEq_eq_true, List.length_map,
              embGenInvocationLabels_injective.eq_iff.symm]
            rfl
          by_cases h5 : holEq (InvocationLabels_A.gen_invocation_type label) .CNodeRotate = true ∧
              5 < a1H.length ∧ 1 < excaps.length
          · rw [ite_eq_left h5, ite_eq_left (hmRot.mp h5)]
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pndH pndL hpnd => ?_
            subst hpnd
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun piH piL hpi => ?_
            subst hpi
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pdH pdL hpd => ?_
            subst hpd
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun sndH sndL hsnd => ?_
            subst hsnd
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun siH siL hsi => ?_
            subst hsi
            refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun sdH sdL hsd => ?_
            subst hsd
            refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_getElem_map embCap excaps 0 (by omega)))
              fun prH prL hpr => ?_
            subst hpr
            refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_getElem_map embCap excaps 1 h5.2.2))
              fun srH srL hsr => ?_
            subst hsr
            refine mrele_bindE (patched_lookupSourceSlot_equiv srH siH sdH) fun ssH ssL hss => ?_
            subst hss
            refine mrele_bindE (patched_lookupPivotSlot_equiv prH piH pdH) fun psH psL hps => ?_
            subst hps
            refine mrele_kbindE (mrele_whenE (by simp [holDisj_eq_true, holEq_eq_true])
              fun _ => mrele_throwError rfl) ?_
            refine mrele_kbindE (mrele_unlessE (by rw [holEq_eq_true]) fun _ =>
              patched_ensureEmpty_equiv dsH) ?_
            refine mrele_bindE (mrele_liftE (patched_getCap_equiv ssH)) fun scH scL hsc => ?_
            subst hsc
            have hscNull : holEq scH .NullCap = true ↔ embCap scH = .nullCap := by
              cases scH <;> simp [embCap, holEq]
            refine mrele_kbindE (mrele_whenE hscNull fun _ => mrele_throwError rfl) ?_
            refine mrele_bindE (mrele_liftE (patched_getCap_equiv psH)) fun pcH pcL hpc => ?_
            subst hpc
            have hpcNull : holEq pcH .NullCap = true ↔ embCap pcH = .nullCap := by
              cases pcH <;> simp [embCap, holEq]
            refine mrele_kbindE (mrele_whenE hpcNull fun _ => mrele_throwError rfl) ?_
            refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (updateCapData_eq true sndH scH))
              fun nscH nscL hnsc => ?_
            subst hnsc
            refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (updateCapData_eq true pndH pcH))
              fun npcH npcL hnpc => ?_
            subst hnpc
            have hnscNull : holEq nscH .NullCap = true ↔ embCap nscH = .nullCap := by
              cases nscH <;> simp [embCap, holEq]
            have hnpcNull : holEq npcH .NullCap = true ↔ embCap npcH = .nullCap := by
              cases npcH <;> simp [embCap, holEq]
            refine mrele_kbindE (mrele_whenE hnscNull fun _ => mrele_throwError rfl) ?_
            refine mrele_kbindE (mrele_whenE hnpcNull fun _ => mrele_throwError rfl) ?_
            exact mrele_returnOk rfl
          · rw [ite_eq_right h5, ite_eq_right (mt hmRot.mpr h5)]
            exact mrele_throwError rfl

/-! ### `Decode_A`: threads -/

theorem decodeReadRegisters_equiv (data : List Data) (ptr : ObjRef) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_read_registers data (.ThreadCap ptr))
      (Fl4SpecA64.decodeReadRegisters data (embCap (.ThreadCap ptr))) := by
  unfold Decode_A.decode_read_registers Fl4SpecA64.decodeReadRegisters
  cases data with
  | nil => exact mrele_throwError rfl
  | cons flags tl =>
    cases tl with
    | nil => exact mrele_throwError rfl
    | cons n rest =>
      simp only [holCaseList, Structures_A.case_cap, embCap]
      have hlen : (Fl4SpecA64.frameRegisters.length + Fl4SpecA64.gpRegisters.length) =
          HolAdd.addVal (holSize MachineTypes.frameRegisters) (holSize MachineTypes.gpRegisters) := by
        rw [frameRegisters_eq, gpRegisters_eq]; simp [HolAdd.addVal]
      refine mrele_kbindE (by rw [hlen]; exact rangeCheck_equiv n 1 _) ?_
      refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pH pL hp => ?_
      subst hp
      refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.curThread_eq.symm)) fun selfH selfL hself => ?_
      subst hself
      refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
      exact mrele_returnOk rfl

theorem decodeCopyRegisters_equiv (data : List Data) (ptr : ObjRef)
    (extraCaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_copy_registers data (.ThreadCap ptr) extraCaps)
      (Fl4SpecA64.decodeCopyRegisters data (embCap (.ThreadCap ptr)) (extraCaps.map embCap)) := by
  unfold Decode_A.decode_copy_registers Fl4SpecA64.decodeCopyRegisters
  cases data with
  | nil => exact mrele_throwError rfl
  | cons flags rest =>
    simp only [holCaseList, embCap]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun s0H s0L hs0 => ?_
    subst hs0
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun s1H s1L hs1 => ?_
    subst hs1
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun s2H s2L hs2 => ?_
    subst hs2
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun s3H s3L hs3 => ?_
    subst hs3
    have hnil : holEq extraCaps [] = true ↔ extraCaps.map embCap = [] := by
      cases extraCaps <;> simp [holEq]
    refine mrele_kbindE (mrele_whenE hnil fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (by
      cases extraCaps with
      | nil => exact mrele_throwError rfl
      | cons c cs =>
        cases c with
        | ThreadCap p => exact mrele_returnOk (Ra := Eq) rfl
        | _ => exact mrele_throwError rfl) fun stH stL hst => ?_
    subst hst
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pH pL hp => ?_
    subst hp
    exact mrele_returnOk rfl

theorem decodeWriteRegisters_equiv (data : List Data) (ptr : ObjRef) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_write_registers data (.ThreadCap ptr))
      (Fl4SpecA64.decodeWriteRegisters data (embCap (.ThreadCap ptr))) := by
  unfold Decode_A.decode_write_registers Fl4SpecA64.decodeWriteRegisters
  cases data with
  | nil => exact mrele_throwError rfl
  | cons flags tl =>
    cases tl with
    | nil => exact mrele_throwError rfl
    | cons n values =>
      simp only [holCaseList, Structures_A.case_cap, embCap]
      refine mrele_kbindE (mrele_whenE (by rw [holLt_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
      refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pH pL hp => ?_
      subst hp
      refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.curThread_eq.symm)) fun selfH selfL hself => ?_
      subst hself
      refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
      exact mrele_returnOk rfl

theorem checkPrio_equiv (newPrio : Data) (authTcb : ObjRef) :
    MRelE SR (FunRel embSyscallError) Eq
      (Decode_A.check_prio newPrio authTcb)
      (Fl4SpecA64.checkPrio newPrio authTcb) := by
  unfold Decode_A.check_prio Fl4SpecA64.checkPrio
  refine mrele_bindE (mrele_liftE (threadGet_equiv (Ra := Eq) (fun _ => rfl) authTcb)) fun mH mL hm => ?_
  subst hm
  exact mrele_whenE (by rw [holLt_eq_true]; rfl) fun _ => mrele_throwError rfl

theorem decodeSetPriority_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_priority args cap slot extraCaps)
      (Fl4SpecA64.decodeSetPriority args (embCap cap) slot
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_set_priority Fl4SpecA64.decodeSetPriority
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holDisj_eq_true, holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hec0 : (the ((extraCaps.map fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2))[0]?)).1 =
      embCap (holNth extraCaps 0).1 := by
    rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 0 (by simp only [List.length_map] at hne; omega)]
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun prH prL hpr => ?_
  subst hpr
  rw [hec0]
  cases (holNth extraCaps 0).1 with
  | ThreadCap tcbPtr =>
    simp only [Structures_A.case_cap]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun authH authL hauth => ?_
    subst hauth
    refine mrele_kbindE (checkPrio_equiv _ authH) ?_
    exact mrele_returnOk (by rw [objRefOf_eq]; rfl)
  | _ =>
    simp only [Structures_A.case_cap]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

theorem decodeSetMcpriority_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_mcpriority args cap slot extraCaps)
      (Fl4SpecA64.decodeSetMcpriority args (embCap cap) slot
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_set_mcpriority Fl4SpecA64.decodeSetMcpriority
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holDisj_eq_true, holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hec0 : (the ((extraCaps.map fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2))[0]?)).1 =
      embCap (holNth extraCaps 0).1 := by
    rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 0 (by simp only [List.length_map] at hne; omega)]
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun mH mL hm => ?_
  subst hm
  rw [hec0]
  cases (holNth extraCaps 0).1 with
  | ThreadCap tcbPtr =>
    simp only [Structures_A.case_cap]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun authH authL hauth => ?_
    subst hauth
    refine mrele_kbindE (checkPrio_equiv _ authH) ?_
    exact mrele_returnOk (by rw [objRefOf_eq]; rfl)
  | _ =>
    simp only [Structures_A.case_cap]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

private def IsThreadControlCaps : Invocations_A.tcb_invocation → Prop
  | .ThreadControlCaps _ _ _ _ _ _ _ => True
  | _ => False

private theorem decodeSetIpcBuffer_equiv_strong (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excs : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (fun iH iL => iL = embTcbInv iH ∧ IsThreadControlCaps iH)
      (Decode_A.decode_set_ipc_buffer args cap slot excs)
      (Fl4SpecA64.decodeSetIpcBuffer args (embCap cap) slot
        (excs.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_set_ipc_buffer Fl4SpecA64.decodeSetIpcBuffer
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun _ => ?_
  · simp [holEq_eq_true, holSize_list, HolZero.zeroVal]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hec0 : the ((excs.map fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2))[0]?) =
      (embCap (holNth excs 0).1, (holNth excs 0).2) :=
    the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) excs 0
      (by simp only [List.length_map] at hne; omega)
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun bufH bufL hbuf => ?_
  subst hbuf
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq) (by rw [hec0]; exact ⟨rfl, rfl⟩)) ?_
  rintro ⟨bcH, bsH⟩ ⟨bcL, bsL⟩ ⟨hbc, hbs⟩
  subst hbc; subst hbs
  simp only [holCaseProd_eq]
  refine mrele_bindE (Ra := OptRel (ProdRel (FunRel embCap) Eq)) ?_ fun nbH nbL hnb => ?_
  · refine mrele_if (by rw [holEq_eq_true]; rfl) (fun _ => mrele_returnOk trivial) fun _ => ?_
    refine mrele_bindE (deriveCap_equiv bsH bcH) fun bcapH bcapL hbcap => ?_
    subst hbcap
    refine mrele_kbindE (checkValidIpcBuffer_equiv bufH bcapH) ?_
    exact mrele_returnOk ⟨rfl, rfl⟩
  · refine mrele_returnOk ⟨?_, trivial⟩
    rw [objRefOf_eq]
    simp only [embTcbInv]
    congr 1; congr 1; congr 1
    cases nbH <;> cases nbL <;> simp [OptRel, ProdRel, FunRel] at hnb ⊢
    exact Prod.ext hnb.1 hnb.2.symm

theorem decodeSetIpcBuffer_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excs : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_ipc_buffer args cap slot excs)
      (Fl4SpecA64.decodeSetIpcBuffer args (embCap cap) slot
        (excs.map fun p => (embCap p.1, p.2))) :=
  mrel_conseq_res (decodeSetIpcBuffer_equiv_strong args cap slot excs) fun xH xL hx => by
    cases xH <;> cases xL <;> simp [SumExceptRel] at hx ⊢
    · exact hx
    · exact hx.1

theorem checkHandlerEp_equiv (pos : Nat) (hCap : Structures_A.cap) (hSlot : CslotPtr) :
    MRelE SR (FunRel embSyscallError) (ProdRel (FunRel embCap) Eq)
      (Decode_A.check_handler_ep pos (hCap, hSlot))
      (Fl4SpecA64.checkHandlerEp pos (embCap hCap, hSlot)) := by
  unfold Decode_A.check_handler_ep Fl4SpecA64.checkHandlerEp
  refine mrele_kbindE (mrele_unlessE (validFaultHandler_iff hCap).symm fun _ =>
    mrele_throwError rfl) ?_
  exact mrele_returnOk ⟨rfl, rfl⟩

def decode_cv_space_p (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excaps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.tcb_invocation) :=
  holBindE (holWhenE (holDisj (holLt args.length 2) (holLt excaps.length 2)) (holThrowError .TruncatedMessage)) (holKBind
    (holBindE (holReturnOk (holNth args 0)) fun croot_data =>
      holBindE (holReturnOk (holNth args 1)) fun vroot_data =>
        holBindE (holReturnOk (holNth excaps 0)) fun croot_arg =>
          holBindE (holReturnOk (holNth excaps 1)) fun vroot_arg =>
            holBindE (holLiftE (holLiftM holNot (slot_cap_long_running_delete_p (Tcb_A.get_tcb_ctable_ptr (Structures_A.obj_ref_of cap))))) fun can_chg_cr =>
              holBindE (holLiftE (holLiftM holNot (slot_cap_long_running_delete_p (Tcb_A.get_tcb_vtable_ptr (Structures_A.obj_ref_of cap))))) fun can_chg_vr =>
                holBindE (holUnlessE (holConj can_chg_cr can_chg_vr) (holThrowError .IllegalOperation)) (holKBind
                  (holBindE (holReturnOk croot_arg.1) fun croot_cap =>
                    holBindE (holReturnOk croot_arg.2) fun croot_slot =>
                      holBindE (CSpace_A.derive_cap croot_slot
                          ((if holEq croot_data 0 = true then id else CSpace_A.update_cap_data false croot_data) croot_cap)) fun croot_cap' =>
                        holBindE (holUnlessE (Structures_A.is_cnode_cap croot_cap') (holThrowError .IllegalOperation)) (holKBind
                          (holBindE (holReturnOk (croot_cap', croot_slot)) fun croot =>
                            holBindE (holReturnOk vroot_arg.1) fun vroot_cap =>
                              holBindE (holReturnOk vroot_arg.2) fun vroot_slot =>
                                holBindE (CSpace_A.derive_cap vroot_slot
                                    ((if holEq vroot_data 0 = true then id else CSpace_A.update_cap_data false vroot_data) vroot_cap)) fun vroot_cap' =>
                                  holBindE (holUnlessE (ArchVSpace_A.is_valid_vtable_root vroot_cap') (holThrowError .IllegalOperation)) (holKBind
                                    (holBindE (holReturnOk (vroot_cap', vroot_slot)) fun vroot =>
                                      holReturnOk (.ThreadControlCaps (Structures_A.obj_ref_of cap) slot none none (some croot) (some vroot) none)))))))))

private theorem patched_decodeCvSpace_equiv_strong (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (fun iH iL => iL = embTcbInv iH ∧ IsThreadControlCaps iH)
      (decode_cv_space_p args cap slot excaps)
      (Fl4SpecA64.decodeCvSpace args (embCap cap) slot
        (excaps.map fun p => (embCap p.1, p.2))) := by
  unfold decode_cv_space_p Fl4SpecA64.decodeCvSpace
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hge => ?_
  · simp [holDisj_eq_true, holLt_eq_true, List.length_map]
  have hgeE : 2 ≤ excaps.length := by simp only [List.length_map] at hge; omega
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun cdH cdL hcd => ?_
  subst hcd
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun vdH vdL hvd => ?_
  subst hvd
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) excaps 0 (by omega)]; exact ⟨rfl, rfl⟩)) fun crH crL hcr => ?_
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) excaps 1 (by omega)]; exact ⟨rfl, rfl⟩)) fun vrH vrL hvr => ?_
  have hnotL : ∀ mH mL, MRel SR Eq mH mL →
      MRel SR Eq (holLiftM holNot mH) (NonDet.liftM not mL) := by
    intro mH mL hm
    unfold holLiftM NonDet.liftM
    exact mrel_bind hm fun bH bL hb => by subst hb; exact mrel_return (by cases bH <;> rfl)
  refine mrele_bindE (mrele_liftE (hnotL _ _ (by
    rw [objRefOf_eq, getTcbCtablePtr_eq]
    exact patched_slotCapLongRunningDelete_equiv _))) fun ccrH ccrL hccr => ?_
  subst hccr
  refine mrele_bindE (mrele_liftE (hnotL _ _ (by
    rw [objRefOf_eq, getTcbVtablePtr_eq]
    exact patched_slotCapLongRunningDelete_equiv _))) fun cvrH cvrL hcvr => ?_
  subst hcvr
  refine mrele_kbindE (mrele_unlessE (by simp [holConj_eq_true]) fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) hcr.1) fun crcH crcL hcrc => ?_
  subst hcrc
  refine mrele_bindE (mrele_returnOk (Ra := Eq) hcr.2) fun crsH crsL hcrs => ?_
  subst hcrs
  have hcrUpd : (if cdH = 0 then id else Fl4SpecA64.updateCapData false cdH) (embCap crcH) =
      embCap ((if holEq cdH 0 = true then id else CSpace_A.update_cap_data false cdH) crcH) := by
    by_cases h0 : cdH = 0
    · have h0H : holEq cdH 0 = true := (holEq_eq_true cdH 0).mpr h0
      rw [ite_eq_left h0, ite_eq_left h0H]; rfl
    · have h0H : holEq cdH 0 ≠ true := mt (holEq_eq_true cdH 0).mp h0
      rw [ite_eq_right h0, ite_eq_right h0H]
      exact updateCapData_eq false cdH crcH
  refine mrele_bindE (by rw [hcrUpd]; exact deriveCap_equiv crsH _) fun crc'H crc'L hcrc' => ?_
  subst hcrc'
  refine mrele_kbindE (mrele_unlessE (by rw [isCnodeCap_eq]) fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq) ⟨rfl, rfl⟩) fun crootH crootL hcroot => ?_
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) hvr.1) fun vrcH vrcL hvrc => ?_
  subst hvrc
  refine mrele_bindE (mrele_returnOk (Ra := Eq) hvr.2) fun vrsH vrsL hvrs => ?_
  subst hvrs
  have hvrUpd : (if vdH = 0 then id else Fl4SpecA64.updateCapData false vdH) (embCap vrcH) =
      embCap ((if holEq vdH 0 = true then id else CSpace_A.update_cap_data false vdH) vrcH) := by
    by_cases h0 : vdH = 0
    · have h0H : holEq vdH 0 = true := (holEq_eq_true vdH 0).mpr h0
      rw [ite_eq_left h0, ite_eq_left h0H]; rfl
    · have h0H : holEq vdH 0 ≠ true := mt (holEq_eq_true vdH 0).mp h0
      rw [ite_eq_right h0, ite_eq_right h0H]
      exact updateCapData_eq false vdH vrcH
  refine mrele_bindE (by rw [hvrUpd]; exact deriveCap_equiv vrsH _) fun vrc'H vrc'L hvrc' => ?_
  subst hvrc'
  refine mrele_kbindE (mrele_unlessE (by rw [isValidVtableRoot_eq]) fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq) ⟨rfl, rfl⟩) fun vrootH vrootL hvroot => ?_
  refine mrele_returnOk ?_
  rw [objRefOf_eq]
  rcases crootH with ⟨c1, c2⟩; rcases crootL with ⟨c1L, c2L⟩
  rcases vrootH with ⟨v1, v2⟩; rcases vrootL with ⟨v1L, v2L⟩
  rcases hcroot with ⟨hc1, hc2⟩; rcases hvroot with ⟨hv1, hv2⟩
  subst hc1; subst hc2; subst hv1; subst hv2
  exact ⟨rfl, trivial⟩

theorem patched_decodeCvSpace_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (decode_cv_space_p args cap slot excaps)
      (Fl4SpecA64.decodeCvSpace args (embCap cap) slot
        (excaps.map fun p => (embCap p.1, p.2))) :=
  mrel_conseq_res (patched_decodeCvSpace_equiv_strong args cap slot excaps) fun xH xL hx => by
    cases xH <;> cases xL <;> simp [SumExceptRel] at hx ⊢
    · exact hx
    · exact hx.1

def decode_set_space_p (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excaps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.tcb_invocation) :=
  holBindE (holWhenE (holDisj (holLt args.length 2) (holLt excaps.length 3)) (holThrowError .TruncatedMessage)) (holKBind
    (holBindE (decode_cv_space_p (args.take 2) cap slot ((excaps.drop 1).take 2)) fun space =>
      holBindE (holReturnOk (holNth excaps 0)) fun fh_arg =>
        holBindE (Decode_A.check_handler_ep 1 fh_arg) fun fault_handler =>
          holReturnOk (.ThreadControlCaps (Structures_A.obj_ref_of cap) slot (some fault_handler) none
            space.tc_new_croot space.tc_new_vroot none)))

theorem patched_decodeSetSpace_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (excaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (decode_set_space_p args cap slot excaps)
      (Fl4SpecA64.decodeSetSpace args (embCap cap) slot
        (excaps.map fun p => (embCap p.1, p.2))) := by
  unfold decode_set_space_p Fl4SpecA64.decodeSetSpace
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hge => ?_
  · simp [holDisj_eq_true, holLt_eq_true, List.length_map]
  have hgeE : 3 ≤ excaps.length := by simp only [List.length_map] at hge; omega
  have hmapDT : ((excaps.map fun p => (embCap p.1, p.2)).drop 1).take 2 =
      ((excaps.drop 1).take 2).map fun p => (embCap p.1, p.2) := by
    rw [List.map_take, List.map_drop]
  refine mrele_bindE (by rw [hmapDT]; exact patched_decodeCvSpace_equiv_strong (args.take 2) cap slot ((excaps.drop 1).take 2))
    fun spH spL hsp => ?_
  rcases hsp with ⟨rfl, htc⟩
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) excaps 0 (by omega)]; exact ⟨rfl, rfl⟩)) fun fhH fhL hfh => ?_
  rcases fhH with ⟨fcH, fsH⟩; rcases fhL with ⟨fcL, fsL⟩
  rcases hfh with ⟨hfc, hfs⟩; subst hfc; subst hfs
  refine mrele_bindE (checkHandlerEp_equiv 1 fcH fsH) fun resH resL hres => ?_
  rcases resH with ⟨rcH, rsH⟩; rcases resL with ⟨rcL, rsL⟩
  rcases hres with ⟨hrc, hrs⟩; subst hrc; subst hrs
  refine mrele_returnOk ?_
  rw [objRefOf_eq]
  cases spH <;> simp [IsThreadControlCaps] at htc
  rfl

theorem decodeUpdateSc_equiv (cap : Structures_A.cap) (slot : CslotPtr) (scCap : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) Eq
      (Decode_A.decode_update_sc cap slot scCap)
      (Fl4SpecA64.decodeUpdateSc (embCap cap) slot (embCap scCap)) := by
  unfold Decode_A.decode_update_sc Fl4SpecA64.decodeUpdateSc
  dsimp only [holFunApp]
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (objRefOf_eq cap).symm) fun tpH tpL htp => ?_
  subst htp
  refine mrele_bindE (mrele_liftE (getTcbObjRef_equiv (fun _ => rfl) tpH)) fun tscH tscL htsc => ?_
  subst htsc
  have hfin : ∀ (scoH : Option ObjRef),
      MRelE SR (FunRel embSyscallError) Eq
        (holReturnOk (holIf (holNot (holEq tscH scoH)) (some scoH) none))
        (NonDetE.returnOk (if tscH ≠ scoH then some scoH else none)) := by
    intro scoH
    refine mrele_returnOk ?_
    by_cases h : tscH ≠ scoH
    · have hH : holNot (holEq tscH scoH) = true := by simp [holNot_eq_true, holEq_eq_true, h]
      rw [ite_eq_left h, hH, holIf_true]
    · have hH : holNot (holEq tscH scoH) = false := Bool.eq_false_iff.mpr (by simp [holNot_eq_true, holEq_eq_true, h])
      rw [ite_eq_right h, hH, holIf_false]
  cases scCap with
  | NullCap =>
    simp only [Structures_A.case_cap, embCap, holBindE_assoc, holKBind]
    refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.curThread_eq.symm)) fun ctH ctL hct => ?_
    subst hct
    refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun scoH scoL hsco => ?_
    subst hsco
    exact hfin scoH
  | SchedContextCap scPtr scSz =>
    simp only [Structures_A.case_cap, embCap, holBindE_assoc, holKBind]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (objRefOf_eq (.SchedContextCap scPtr scSz)).symm) fun spH spL hsp => ?_
    subst hsp
    refine mrele_bindE (mrele_liftE (getScObjRef_equiv (fun _ => rfl) spH)) fun stH stL hst => ?_
    subst hst
    refine mrele_kbindE (mrele_whenE
      (by simp [holConj_eq_true, holDisj_eq_true, holNot_eq_true, holEq_eq_true])
      fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_liftE (isBlocked_equiv tpH)) fun bH bL hb => ?_
    subst hb
    refine mrele_bindE (mrele_liftE (getScReleased_equiv spH)) fun rH rL hr => ?_
    subst hr
    refine mrele_kbindE (mrele_whenE (by simp [holConj_eq_true, holNot_eq_true])
      fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun scoH scoL hsco => ?_
    subst hsco
    exact hfin scoH
  | _ =>
    simp only [Structures_A.case_cap, embCap]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

def decode_tcb_configure_p (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (extra_caps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.tcb_invocation) :=
  holBindE (holWhenE (holLt args.length 3) (holThrowError .TruncatedMessage)) (holKBind
    (holBindE (holWhenE (holLt extra_caps.length 3) (holThrowError .TruncatedMessage)) (holKBind
      (holBindE (holReturnOk (holNth args 2)) fun buffer =>
        holBindE (holReturnOk (holNth extra_caps 2)) fun buffer_cap =>
          holBindE (Decode_A.decode_set_ipc_buffer [buffer] cap slot [buffer_cap]) fun set_params =>
            holBindE (decode_cv_space_p (args.take 2) cap slot (extra_caps.take 2)) fun set_space =>
              holReturnOk (.ThreadControlCaps (Structures_A.obj_ref_of cap) slot none none
                set_space.tc_new_croot set_space.tc_new_vroot set_params.tc_new_buffer)))))

theorem patched_decodeTcbConfigure_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (decode_tcb_configure_p args cap slot extraCaps)
      (Fl4SpecA64.decodeTcbConfigure args (embCap cap) slot
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold decode_tcb_configure_p Fl4SpecA64.decodeTcbConfigure
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun _ => ?_
  · simp [holLt_eq_true]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hge => ?_
  · simp [holLt_eq_true, List.length_map]
  have hgeE : 3 ≤ extraCaps.length := by simp only [List.length_map] at hge; omega
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun bufH bufL hbuf => ?_
  subst hbuf
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 2 (by omega)]; exact ⟨rfl, rfl⟩)) fun bcH bcL hbc => ?_
  rcases bcH with ⟨cH, sH⟩; rcases bcL with ⟨cL, sL⟩
  rcases hbc with ⟨hc, hs⟩; subst hc; subst hs
  refine mrele_bindE (by
    have h1 := decodeSetIpcBuffer_equiv_strong (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
      [bufH] cap slot [(cH, sH)]
    simpa using h1) fun spH spL hsp => ?_
  rcases hsp with ⟨rfl, htc1⟩
  have hmapT : (extraCaps.map fun p => (embCap p.1, p.2)).take 2 =
      (extraCaps.take 2).map fun p => (embCap p.1, p.2) := by
    rw [List.map_take]
  refine mrele_bindE (by rw [hmapT]; exact patched_decodeCvSpace_equiv_strong (args.take 2) cap slot (extraCaps.take 2))
    fun ssH ssL hss => ?_
  rcases hss with ⟨rfl, htc2⟩
  refine mrele_returnOk ?_
  rw [objRefOf_eq]
  cases ssH <;> simp [IsThreadControlCaps] at htc2
  cases spH <;> simp [IsThreadControlCaps] at htc1
  rfl

theorem decodeSetTimeoutEp_equiv (cap : Structures_A.cap) (slot : CslotPtr)
    (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_timeout_ep cap slot extraCaps)
      (Fl4SpecA64.decodeSetTimeoutEp (embCap cap) slot
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_set_timeout_ep Fl4SpecA64.decodeSetTimeoutEp
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hge => ?_
  · simp [holLt_eq_true, holSize_list, HolOne.oneVal, List.length_map]
  have hgeE : 1 ≤ extraCaps.length := by simp only [List.length_map] at hge; omega
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 0 (by omega)]; exact ⟨rfl, rfl⟩)) fun thH thL hth => ?_
  rcases thH with ⟨cH, sH⟩; rcases thL with ⟨cL, sL⟩
  rcases hth with ⟨hc, hs⟩; subst hc; subst hs
  refine mrele_bindE (checkHandlerEp_equiv 1 cH sH) fun resH resL hres => ?_
  rcases resH with ⟨rcH, rsH⟩; rcases resL with ⟨rcL, rsL⟩
  rcases hres with ⟨hrc, hrs⟩; subst hrc; subst hrs
  exact mrele_returnOk (by rw [objRefOf_eq]; rfl)

theorem decodeBindNotification_equiv (cap : Structures_A.cap)
    (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_bind_notification cap extraCaps)
      (Fl4SpecA64.decodeBindNotification (embCap cap)
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  cases cap with
  | ThreadCap tcb =>
    unfold Decode_A.decode_bind_notification Fl4SpecA64.decodeBindNotification
    dsimp only [holFunApp, Structures_A.case_cap]
    change MRelE SR (FunRel embSyscallError) (FunRel embTcbInv) _
      (do
        NonDetE.whenE ((extraCaps.map fun p => (embCap p.1, p.2)).length = 0) (NonDetE.throwError .truncatedMessage)
        let nTFN ← NonDetE.liftE (Fl4SpecA64.getTcbObjRef Fl4SpecA64.Tcb.tcbBoundNotification tcb)
        match nTFN with
        | some _ => NonDetE.throwError .illegalOperation
        | none => NonDetE.returnOk ()
        let (ntfnptr, rights) ← match (the ((extraCaps.map fun p => (embCap p.1, p.2)).head?)).1 with
          | .notificationCap ptr _ r => NonDetE.returnOk (ptr, r)
          | _ => NonDetE.throwError .illegalOperation
        NonDetE.whenE (Fl4SpecA64.AllowRecv ∉ rights) (NonDetE.throwError .illegalOperation)
        let ntfn ← NonDetE.liftE (Fl4SpecA64.getNotification ntfnptr)
        match ntfn.ntfnObj, ntfn.ntfnBoundTcb with
        | .idleNtfn, none => NonDetE.returnOk ()
        | .activeNtfn _, none => NonDetE.returnOk ()
        | _, _ => NonDetE.throwError .illegalOperation
        NonDetE.returnOk (.notificationControl tcb (some ntfnptr)))
    refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
    · simp [holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
    have hneE : extraCaps ≠ [] := by intro h; simp [h] at hne
    refine mrele_bindE (mrele_liftE (getTcbObjRef_equiv (fun _ => rfl) tcb)) fun nH nL hn => ?_
    subst hn
    cases nH with
    | some _ =>
      simp only [holCaseOption]
      exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
    | none =>
      simp only [holCaseOption]
      refine mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) ?_
      have hhd : (the ((extraCaps.map fun p => (embCap p.1, p.2)).head?)).1 =
          embCap (holHd extraCaps).1 := by
        rw [the_head_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps hneE]
      rw [hhd]
      cases (holHd extraCaps).1 with
      | NotificationCap ptr b r =>
        refine mrele_bindE (mrele_returnOk (Ra := ProdRel Eq (FunRel embRightsSet)) ⟨rfl, rfl⟩) ?_
        rintro ⟨npH, rH⟩ ⟨npL, rL⟩ ⟨hnp, hr⟩
        subst hnp; subst hr
        simp only [holCaseProd_eq]
        have hnr : holNot (holMember CapRights_A.AllowRecv rH) = true ↔
            Fl4SpecA64.AllowRecv ∉ embRightsSet rH := by
          simp only [holNot_eq_true, ne_eq, holMember_eq_true, AllowRecv_eq, embRightsSet_mem]
        refine mrele_kbindE (mrele_whenE hnr fun _ => mrele_throwError rfl) ?_
        refine mrele_bindE (mrele_liftE (getNotification_equiv npH)) fun ntH ntL hnt => ?_
        subst hnt
        rcases ntH with ⟨obj, bt, sc⟩
        cases obj <;> cases bt <;>
          simp only [Structures_A.case_ntfn, embNotification, embNtfn]
        all_goals try exact mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) (mrele_returnOk rfl)
        all_goals exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
      | _ =>
        exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
  | _ =>
    unfold Decode_A.decode_bind_notification Fl4SpecA64.decodeBindNotification
    simp only [Structures_A.case_cap, embCap]
    exact mrele_throwError rfl

theorem decodeUnbindNotification_equiv (cap : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_unbind_notification cap)
      (Fl4SpecA64.decodeUnbindNotification (embCap cap)) := by
  cases cap with
  | ThreadCap tcb =>
    unfold Decode_A.decode_unbind_notification Fl4SpecA64.decodeUnbindNotification
    dsimp only [holFunApp]
    simp only [Structures_A.case_cap, embCap]
    refine mrele_bindE (mrele_liftE (getTcbObjRef_equiv (fun _ => rfl) tcb)) fun nH nL hn => ?_
    subst hn
    cases nH with
    | none =>
      simp only [holCaseOption]
      exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl
    | some _ =>
      simp only [holCaseOption]
      exact mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) (mrele_returnOk rfl)
  | _ =>
    unfold Decode_A.decode_unbind_notification Fl4SpecA64.decodeUnbindNotification
    simp only [Structures_A.case_cap, embCap]
    exact mrele_throwError rfl

theorem decodeSetTlsBase_equiv (args : List Data) (cap : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_tls_base args cap)
      (Fl4SpecA64.decodeSetTlsBase args (embCap cap)) := by
  unfold Decode_A.decode_set_tls_base Fl4SpecA64.decodeSetTlsBase
  refine mrele_kbindE (mrele_whenE (by simp [holEq_eq_true, HolZero.zeroVal]) fun _ =>
    mrele_throwError rfl) ?_
  exact mrele_returnOk (by rw [objRefOf_eq]; rfl)

theorem decodeSetFlags_equiv (args : List Data) (cap : Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_flags args cap)
      (Fl4SpecA64.decodeSetFlags args (embCap cap)) := by
  unfold Decode_A.decode_set_flags Fl4SpecA64.decodeSetFlags
  refine mrele_kbindE (mrele_whenE (by simp [holLt_eq_true, holSize_list, HolNumeral.ofNatVal]) fun _ => mrele_throwError rfl) ?_
  exact mrele_returnOk (by rw [objRefOf_eq, wordToTcbFlags_eq, wordToTcbFlags_eq]; rfl)

theorem decodeSetSchedParams_equiv (args : List Data) (cap : Structures_A.cap) (slot : CslotPtr)
    (extraCaps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (Decode_A.decode_set_sched_params args cap slot extraCaps)
      (Fl4SpecA64.decodeSetSchedParams args (embCap cap) slot
        (extraCaps.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_set_sched_params Fl4SpecA64.decodeSetSchedParams
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun _ => ?_
  · simp [holLt_eq_true, holSize_list, HolNumeral.ofNatVal]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hge => ?_
  · simp [holLt_eq_true, holSize_list, HolNumeral.ofNatVal, List.length_map]
  have hgeE : 3 ≤ extraCaps.length := by simp only [List.length_map] at hge; omega
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun mH mL hm => ?_
  subst hm
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun pH pL hp => ?_
  subst hp
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 0 (by omega)]; rfl)) fun acH acL hac => ?_
  subst hac
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 1 (by omega)]; rfl)) fun scH scL hsc => ?_
  subst hsc
  refine mrele_bindE (mrele_returnOk (Ra := ProdRel (FunRel embCap) Eq)
    (by rw [the_getElem_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) extraCaps 2 (by omega)]; exact ⟨rfl, rfl⟩)) fun fhH fhL hfh => ?_
  rcases fhH with ⟨fcH, fsH⟩; rcases fhL with ⟨fcL, fsL⟩
  rcases hfh with ⟨hfc, hfs⟩; subst hfc; subst hfs
  cases acH with
  | ThreadCap tcbPtr =>
    simp only [Structures_A.case_cap]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun authH authL hauth => ?_
    subst hauth
    refine mrele_kbindE (checkPrio_equiv _ authH) ?_
    refine mrele_kbindE (checkPrio_equiv _ authH) ?_
    refine mrele_bindE (decodeUpdateSc_equiv cap slot scH) fun scooH scooL hscoo => ?_
    subst hscoo
    refine mrele_bindE (checkHandlerEp_equiv 3 fcH fsH) fun resH resL hres => ?_
    rcases resH with ⟨rcH, rsH⟩; rcases resL with ⟨rcL, rsL⟩
    rcases hres with ⟨hrc, hrs⟩; subst hrc; subst hrs
    exact mrele_returnOk (by rw [objRefOf_eq]; rfl)
  | _ =>
    simp only [Structures_A.case_cap]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

def decode_tcb_invocation_p (label : Data) (args : List Data) (cap : Structures_A.cap)
    (slot : CslotPtr) (excs : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.tcb_invocation) :=
  match InvocationLabels_A.gen_invocation_type label with
  | .TCBReadRegisters => Decode_A.decode_read_registers args cap
  | .TCBWriteRegisters => Decode_A.decode_write_registers args cap
  | .TCBCopyRegisters => Decode_A.decode_copy_registers args cap (excs.map Prod.fst)
  | .TCBConfigure => decode_tcb_configure_p args cap slot excs
  | .TCBSetPriority => Decode_A.decode_set_priority args cap slot excs
  | .TCBSetMCPriority => Decode_A.decode_set_mcpriority args cap slot excs
  | .TCBSetSchedParams => Decode_A.decode_set_sched_params args cap slot excs
  | .TCBSetTimeoutEndpoint => Decode_A.decode_set_timeout_ep cap slot excs
  | .TCBSetIPCBuffer => Decode_A.decode_set_ipc_buffer args cap slot excs
  | .TCBSetSpace => decode_set_space_p args cap slot excs
  | .TCBSuspend => holReturnOk (.Suspend (Structures_A.obj_ref_of cap))
  | .TCBResume => holReturnOk (.Resume (Structures_A.obj_ref_of cap))
  | .TCBBindNotification => Decode_A.decode_bind_notification cap excs
  | .TCBUnbindNotification => Decode_A.decode_unbind_notification cap
  | .TCBSetTLSBase => Decode_A.decode_set_tls_base args cap
  | .TCBSetFlags => Decode_A.decode_set_flags args cap
  | _ => holThrowError .IllegalOperation

theorem patched_decodeTcbInvocation_equiv (label : Data) (args : List Data) (ptr : ObjRef)
    (slot : CslotPtr) (excs : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embTcbInv)
      (decode_tcb_invocation_p label args (.ThreadCap ptr) slot excs)
      (Fl4SpecA64.decodeTcbInvocation label args (embCap (.ThreadCap ptr)) slot
        (excs.map fun p => (embCap p.1, p.2))) := by
  unfold decode_tcb_invocation_p Fl4SpecA64.decodeTcbInvocation
  rw [genInvocationType_eq]
  cases InvocationLabels_A.gen_invocation_type label
  all_goals try exact mrele_throwError rfl
  · exact decodeReadRegisters_equiv args ptr
  · exact decodeWriteRegisters_equiv args ptr
  · have hmap : (excs.map fun p => (embCap p.1, p.2)).map Prod.fst =
        (excs.map Prod.fst).map embCap := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact decodeCopyRegisters_equiv args ptr (excs.map Prod.fst)
  · exact patched_decodeTcbConfigure_equiv args (.ThreadCap ptr) slot excs
  · exact decodeSetPriority_equiv args (.ThreadCap ptr) slot excs
  · exact decodeSetMcpriority_equiv args (.ThreadCap ptr) slot excs
  · exact decodeSetSchedParams_equiv args (.ThreadCap ptr) slot excs
  · exact decodeSetTimeoutEp_equiv (.ThreadCap ptr) slot excs
  · exact decodeSetIpcBuffer_equiv args (.ThreadCap ptr) slot excs
  · exact patched_decodeSetSpace_equiv args (.ThreadCap ptr) slot excs
  · exact mrele_returnOk (by rw [objRefOf_eq]; rfl)
  · exact mrele_returnOk (by rw [objRefOf_eq]; rfl)
  · exact decodeBindNotification_equiv (.ThreadCap ptr) excs
  · exact decodeUnbindNotification_equiv (.ThreadCap ptr)
  · exact decodeSetTlsBase_equiv args (.ThreadCap ptr)
  · exact decodeSetFlags_equiv args (.ThreadCap ptr)

/-! ### `Decode_A`: domains -/

theorem decodeDomainSet_equiv (hc : ConfigRel) (args : List Data)
    (excs : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embDomainInv)
      (Decode_A.decode_domain_set args excs)
      (Fl4SpecA64.decodeDomainSet args (excs.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_domain_set Fl4SpecA64.decodeDomainSet
  dsimp only [holFunApp]
  refine mrele_bindE (Ra := Eq) ?_ fun domH domL hdom => ?_
  · cases args with
    | nil => exact mrele_throwError rfl
    | cons x xs =>
      simp only [holCaseList]
      refine mrele_kbindE (mrele_whenE (by rw [hc.numDomains_eq, holLe_eq_true]; rfl) fun _ =>
        mrele_throwError rfl) ?_
      exact mrele_returnOk rfl
  subst hdom
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hneE : excs ≠ [] := by intro h; simp [h] at hne
  have hhd : (the ((excs.map fun p => (embCap p.1, p.2)).head?)).1 =
      embCap (holHd excs).1 := by
    rw [the_head_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) excs hneE]
  rw [hhd]
  cases (holHd excs).1 with
  | ThreadCap ptr => exact mrele_returnOk rfl
  | _ => exact mrele_throwError rfl

theorem decodeDomainScheduleSetStart_equiv (args : List Data) :
    MRelE SR (FunRel embSyscallError) (FunRel embDomainInv)
      (Decode_A.decode_domain_schedule_set_start args)
      (Fl4SpecA64.decodeDomainScheduleSetStart args) := by
  unfold Decode_A.decode_domain_schedule_set_start Fl4SpecA64.decodeDomainScheduleSetStart
  dsimp only [holFunApp]
  refine mrele_kbindE (mrele_whenE (by simp [holEq_eq_true, holSize_list, HolZero.zeroVal]) fun _ =>
    mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun idxH idxL hidx => ?_
  subst hidx
  refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.domainList_eq.symm)) fun scH scL hsc => ?_
  subst hsc
  refine mrele_kbindE (mrele_whenE (by rw [holLe_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE (mrele_whenE (by rw [domainEndMarker_eq, holEq_eq_true]; rfl) fun _ =>
    mrele_throwError rfl) ?_
  exact mrele_returnOk rfl

theorem decodeDomainScheduleConfigure_equiv (hc : ConfigRel) (args : List Data) :
    MRelE SR (FunRel embSyscallError) (FunRel embDomainInv)
      (Decode_A.decode_domain_schedule_configure args)
      (Fl4SpecA64.decodeDomainScheduleConfigure args) := by
  unfold Decode_A.decode_domain_schedule_configure Fl4SpecA64.decodeDomainScheduleConfigure
  dsimp only [holFunApp]
  have htlen : Fl4SpecA64.timeArgLen = Structs_B.timeArgLen := rfl
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hge => ?_
  · rw [htlen, holLt_eq_true]; rfl
  have h2lt : 2 < args.length := by
    have h1 : Fl4SpecA64.timeArgLen = 1 := rfl
    omega
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun idxH idxL hidx => ?_
  subst hidx
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun domH domL hdom => ?_
  subst hdom
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (parseTimeArg_eq 2 args h2lt).symm) fun durH durL hdur => ?_
  subst hdur
  refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.domainList_eq.symm)) fun scH scL hsc => ?_
  subst hsc
  refine mrele_kbindE (mrele_whenE (by rw [holLe_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE (mrele_whenE (by rw [hc.numDomains_eq, holLe_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [hc.numDomains_eq]; rfl)) ?_
  have hmaxd : Fl4SpecA64.maxDomainDuration = Structures_A.max_domain_duration := by
    unfold Fl4SpecA64.maxDomainDuration Structures_A.max_domain_duration Fl4SpecA64.domainDurationLen
    rfl
  refine mrele_kbindE (mrele_whenE (by rw [hmaxd, holLt_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE (mrele_whenE (by simp [holConj_eq_true, holNot_eq_true, holEq_eq_true, HolZero.zeroVal])
    fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.domainStartIndex_eq.symm)) fun stH stL hst => ?_
  subst hst
  refine mrele_kbindE (mrele_whenE (by simp [holConj_eq_true, holEq_eq_true, HolZero.zeroVal])
    fun _ => mrele_throwError rfl) ?_
  exact mrele_returnOk rfl

theorem decodeDomainInvocation_equiv (hc : ConfigRel) (label : Data) (args : List Data)
    (excs : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embDomainInv)
      (Decode_A.decode_domain_invocation label args excs)
      (Fl4SpecA64.decodeDomainInvocation label args (excs.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_domain_invocation Fl4SpecA64.decodeDomainInvocation
  rw [genInvocationType_eq]
  cases InvocationLabels_A.gen_invocation_type label
  all_goals try exact mrele_throwError rfl
  · exact decodeDomainSet_equiv hc args excs
  · exact decodeDomainScheduleConfigure_equiv hc args
  · exact decodeDomainScheduleSetStart_equiv args

/-! ### `Decode_A`: scheduling contexts & sched control -/

theorem decodeSchedContextBind_equiv (scPtr : ObjRef) (excaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embSchedContextInv)
      (Decode_A.decode_sched_context_bind scPtr excaps)
      (Fl4SpecA64.decodeSchedContextBind scPtr (excaps.map embCap)) := by
  unfold Decode_A.decode_sched_context_bind Fl4SpecA64.decodeSchedContextBind
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hneE : excaps ≠ [] := by intro h; simp [h] at hne
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_head_map embCap excaps hneE)) fun cH cL hc => ?_
  subst hc
  refine mrele_bindE (mrele_liftE (getSchedContext_equiv scPtr)) fun scH scL hsc => ?_
  subst hsc
  cases cH with
  | ThreadCap tcbPtr =>
    simp only [Structures_A.case_cap, embCap, holBindE_assoc, holKBind]
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true, embSchedContext])
      fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_liftE (getTcbObjRef_equiv (fun _ => rfl) tcbPtr)) fun soH soL hso => ?_
    subst hso
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true])
      fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_liftE (getThreadState_equiv tcbPtr)) fun stH stL hst => ?_
    subst hst
    refine mrele_bindE (mrele_liftE (getScReleased_equiv scPtr)) fun relH relL hrel => ?_
    subst hrel
    refine mrele_kbindE (mrele_whenE (by rw [ipcQueuedThreadState_eq]; simp [holConj_eq_true, holNot_eq_true])
      fun _ => mrele_throwError rfl) ?_
    exact mrele_returnOk rfl
  | NotificationCap ntfnPtr b r =>
    simp only [Structures_A.case_cap, embCap, holBindE_assoc, holKBind]
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true, embSchedContext])
      fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_liftE (getNtfnObjRef_equiv (fun _ => rfl) ntfnPtr)) fun soH soL hso => ?_
    subst hso
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
    exact mrele_returnOk rfl
  | _ =>
    simp only [Structures_A.case_cap, embCap]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

theorem decodeSchedContextUnbindObject_equiv (scPtr : ObjRef) (excaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embSchedContextInv)
      (Decode_A.decode_sched_context_unbind_object scPtr excaps)
      (Fl4SpecA64.decodeSchedContextUnbindObject scPtr (excaps.map embCap)) := by
  unfold Decode_A.decode_sched_context_unbind_object Fl4SpecA64.decodeSchedContextUnbindObject
  dsimp only [holFunApp]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hneE : excaps ≠ [] := by intro h; simp [h] at hne
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_head_map embCap excaps hneE)) fun cH cL hc => ?_
  subst hc
  cases cH with
  | ThreadCap tcbPtr =>
    simp only [Structures_A.case_cap, embCap, holBindE_assoc, holKBind]
    refine mrele_bindE (mrele_liftE (getScObjRef_equiv (fun _ => rfl) scPtr)) fun stH stL hst => ?_
    subst hst
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true])
      fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.curThread_eq.symm)) fun ctH ctL hct => ?_
    subst hct
    refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
    exact mrele_returnOk rfl
  | NotificationCap ntfnPtr b r =>
    simp only [Structures_A.case_cap, embCap, holBindE_assoc]
    refine mrele_bindE (mrele_liftE (getScObjRef_equiv (fun _ => rfl) scPtr)) fun snH snL hsn => ?_
    subst hsn
    refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
    exact mrele_returnOk rfl
  | _ =>
    simp only [Structures_A.case_cap, embCap]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

theorem decodeSchedContextYieldTo_equiv (scPtr : ObjRef) :
    MRelE SR (FunRel embSyscallError) (FunRel embSchedContextInv)
      (Decode_A.decode_sched_context_yield_to scPtr)
      (Fl4SpecA64.decodeSchedContextYieldTo scPtr) := by
  unfold Decode_A.decode_sched_context_yield_to Fl4SpecA64.decodeSchedContextYieldTo
  dsimp only [holFunApp]
  refine mrele_bindE (mrele_liftE (getScObjRef_equiv (fun _ => rfl) scPtr)) fun stH stL hst => ?_
  subst hst
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · rw [holEq_eq_true]
  have hthe : the stH = holTheOpt stH := by
    cases stH with
    | none => exact absurd rfl hne
    | some _ => rfl
  refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.curThread_eq.symm)) fun ctH ctL hct => ?_
  subst hct
  refine mrele_kbindE (mrele_whenE (by rw [holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_liftE (by rw [hthe]; exact threadGet_equiv (Ra := Eq) (fun _ => rfl) _))
    fun prH prL hpr => ?_
  subst hpr
  refine mrele_bindE (mrele_liftE (threadGet_equiv (Ra := Eq) (fun _ => rfl) ctH)) fun mcpH mcpL hmcp => ?_
  subst hmcp
  refine mrele_kbindE (mrele_whenE (by rw [holLt_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_liftE (threadGet_equiv (Ra := Eq) (fun _ => rfl) ctH)) fun ytH ytL hyt => ?_
  subst hyt
  refine mrele_kbindE (mrele_whenE (by simp [holNot_eq_true, holEq_eq_true]) fun _ => mrele_throwError rfl) ?_
  exact mrele_returnOk rfl

theorem decodeSchedContextInvocation_equiv (label : Data) (scPtr : ObjRef)
    (excaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embSchedContextInv)
      (Decode_A.decode_sched_context_invocation label scPtr excaps)
      (Fl4SpecA64.decodeSchedContextInvocation label scPtr (excaps.map embCap)) := by
  unfold Decode_A.decode_sched_context_invocation Fl4SpecA64.decodeSchedContextInvocation
  dsimp only [holFunApp]
  rw [genInvocationType_eq]
  cases InvocationLabels_A.gen_invocation_type label
  all_goals try exact mrele_throwError rfl
  · exact decodeSchedContextBind_equiv scPtr excaps
  · refine mrele_bindE (mrele_liftE (getSchedContext_equiv scPtr)) fun scH scL hsc => ?_
    subst hsc
    refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => hs.curThread_eq.symm)) fun ctH ctL hct => ?_
    subst hct
    refine mrele_kbindE (mrele_whenE (by simp [holEq_eq_true, embSchedContext]) fun _ =>
      mrele_throwError rfl) ?_
    exact mrele_returnOk rfl
  · exact decodeSchedContextUnbindObject_equiv scPtr excaps
  · exact mrele_returnOk rfl
  · exact decodeSchedContextYieldTo_equiv scPtr

theorem decodeSchedControlInvocationFlags_equiv (ho : OpaqueRel RestRel)
    (label : Data) (args : List Data) (excaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embSchedControlInv)
      (Decode_A.decode_sched_control_invocation_flags label args excaps)
      (Fl4SpecA64.decodeSchedControlInvocationFlags label args (excaps.map embCap)) := by
  unfold Decode_A.decode_sched_control_invocation_flags Fl4SpecA64.decodeSchedControlInvocationFlags
  dsimp only [holFunApp]
  refine mrele_kbindE (mrele_unlessE
    (by rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm)
    fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hneE => ?_
  · simp [holEq_eq_true, holSize_list, HolZero.zeroVal, List.length_map]
  have hne : excaps ≠ [] := by intro h; simp [h] at hneE
  have htlen : Fl4SpecA64.timeArgLen = Structs_B.timeArgLen := rfl
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hgeA => ?_
  · rw [htlen, holLt_eq_true]; rfl
  have h0lt : 0 < args.length := by have : Fl4SpecA64.timeArgLen = 1 := rfl; omega
  have htlt : Structs_B.timeArgLen < args.length := by
    have : Fl4SpecA64.timeArgLen = 1 := rfl
    have : Structs_B.timeArgLen = 1 := rfl
    omega
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (parseTimeArgA_eq 0 args h0lt).symm) fun budH budL hbud => ?_
  subst hbud
  have hminb := MIN_BUDGET_US_eq ho
  refine mrele_kbindE (mrele_whenE (by rw [MAX_PERIOD_US_eq, holLt_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [hminb, MAX_PERIOD_US_eq]; rfl)) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [htlen]; exact (parseTimeArgA_eq _ args htlt).symm))
    fun perH perL hper => ?_
  subst hper
  refine mrele_kbindE (mrele_whenE (by rw [MAX_PERIOD_US_eq, holLt_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [hminb, MAX_PERIOD_US_eq]; rfl)) ?_
  refine mrele_kbindE (mrele_whenE (by rw [hminb, holLt_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [hminb, MAX_PERIOD_US_eq]; rfl)) ?_
  refine mrele_kbindE (mrele_whenE (by rw [hminb, holLt_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [hminb, MAX_PERIOD_US_eq]; rfl)) ?_
  refine mrele_kbindE (mrele_whenE (by rw [holLt_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [hminb]; rfl)) ?_
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_head_map embCap excaps hne)) fun tcH tcL htc => ?_
  subst htc
  refine mrele_kbindE (mrele_whenE (by rw [isSchedContextCap_eq, holNot_eq_true]) fun _ =>
    mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (objRefOf_eq tcH).symm) fun spH spL hsp => ?_
  subst hsp
  refine mrele_kbindE (mrele_assertE (by rw [MIN_REFILLS_eq, maxRefillsCap_eq, holLe_eq_true]; rfl)) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [htlen]; rfl)) fun erH erL her => ?_
  subst her
  refine mrele_kbindE (mrele_whenE (by rw [MIN_REFILLS_eq, maxRefillsCap_eq, holLt_eq_true]; rfl) fun _ =>
    mrele_throwError (by rw [MIN_REFILLS_eq, maxRefillsCap_eq]; rfl)) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [htlen]; rfl)) fun bdgH bdgL hbdg => ?_
  subst hbdg
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [htlen]; rfl)) fun flH flL hfl => ?_
  subst hfl
  exact mrele_returnOk (by rw [usToTicks_eq ho, usToTicks_eq ho, MIN_REFILLS_eq]; rfl)

/-! ### `Decode_A`: IRQ -/

def decode_irq_control_invocation_p (label : Data) (args : List Data) (src_slot : CslotPtr)
    (cps : List Structures_A.cap) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.irq_control_invocation) :=
  if holEq (InvocationLabels_A.gen_invocation_type label) .IRQIssueIRQHandler = true then
    if 3 ≤ args.length ∧ 1 ≤ cps.length then
      let irq_word := holNth args 0
      let index := holNth args 1
      let depth := holNth args 2
      let cnode := holNth cps 0
      let irq : BitVec 9 := holUcast (w := 9) irq_word
      holBindE (VCPU_A.arch_check_irq irq_word) (holKBind
        (holBindE (holLiftE (KHeap_A.is_irq_active irq)) fun irq_active =>
          holBindE (holWhenE irq_active (holThrowError .RevokeFirst)) (holKBind
            (holBindE (lookup_target_slot_p cnode (Machine_A.data_to_cptr index) (holUnsigned depth)) fun dest_slot =>
              holBindE (ensure_empty_p dest_slot) (holKBind
                (holReturnOk (.IRQControl irq dest_slot src_slot)))))))
    else holThrowError .TruncatedMessage
  else holLiftME Invocations_A.irq_control_invocation.ArchIRQControl
    (arch_decode_irq_control_invocation_p label args src_slot cps)

theorem patched_decodeIrqControlInvocation_equiv (hc : ConfigRel)
    (label : Data) (args : List Data) (srcSlot : CslotPtr)
    (cps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embIrqControlInv)
      (decode_irq_control_invocation_p label args srcSlot cps)
      (Fl4SpecA64.decodeIrqControlInvocation label args srcSlot (cps.map embCap)) := by
  unfold decode_irq_control_invocation_p Fl4SpecA64.decodeIrqControlInvocation
  have hm : holEq (InvocationLabels_A.gen_invocation_type label) .IRQIssueIRQHandler = true ↔
      Fl4SpecA64.genInvocationType label = .irqIssueIRQHandler := by
    rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm
  by_cases h1 : holEq (InvocationLabels_A.gen_invocation_type label) .IRQIssueIRQHandler = true
  · rw [ite_eq_left h1, ite_eq_left (hm.mp h1)]
    by_cases hlen : 3 ≤ args.length ∧ 1 ≤ cps.length
    · have hlenL : args.length ≥ 3 ∧ (cps.map embCap).length ≥ 1 := by simp [hlen]
      rw [ite_eq_left hlen, ite_eq_left hlenL]
      have hc0 : the ((cps.map embCap)[0]?) = embCap (holNth cps 0) :=
        the_getElem_map embCap cps 0 (by omega)
      rw [hc0]
      refine mrele_kbindE_archCheckIrq hc (holNth args 0) fun hle383 => ?_
      have hirq : Fl4SpecA64.ucast Fl4SpecA64.irqLen (the args[0]?) =
          embIrq (holUcast (w := 9) (holNth args 0)) :=
        ucast_irq_eq_of_le_383 (holNth args 0) hle383
      rw [hirq]
      refine mrele_bindE (mrele_liftE (isIrqActive_equiv _)) fun actH actL hact => ?_
      subst hact
      refine mrele_kbindE (mrele_whenE (by rfl) fun _ => mrele_throwError rfl) ?_
      refine mrele_bindE (patched_lookupTargetSlot_equiv (holNth cps 0) _ _) fun dsH dsL hds => ?_
      subst hds
      refine mrele_kbindE (patched_ensureEmpty_equiv dsH) ?_
      exact mrele_returnOk rfl
    · have hlenL : ¬(args.length ≥ 3 ∧ (cps.map embCap).length ≥ 1) := by simp [hlen]
      rw [ite_eq_right hlen, ite_eq_right hlenL]
      exact mrele_throwError rfl
  · rw [ite_eq_right h1, ite_eq_right (mt hm.mpr h1)]
    exact mrele_liftME (fun _ _ h => by subst h; rfl)
      (patched_archDecodeIrqControlInvocation_equiv hc label args srcSlot cps)

theorem decodeIrqHandlerInvocation_equiv (label : Data) (irq : BitVec 9)
    (cps : List (Structures_A.cap × CslotPtr)) :
    MRelE SR (FunRel embSyscallError) (FunRel embIrqHandlerInv)
      (Decode_A.decode_irq_handler_invocation label irq cps)
      (Fl4SpecA64.decodeIrqHandlerInvocation label (embIrq irq)
        (cps.map fun p => (embCap p.1, p.2))) := by
  unfold Decode_A.decode_irq_handler_invocation Fl4SpecA64.decodeIrqHandlerInvocation
  refine mrele_if (by rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm)
    (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm)
    (fun _ => ?_) fun _ => ?_
  · refine mrele_if (by cases cps <;> simp [holNot, holEq]) (fun hne => ?_) (fun _ => mrele_throwError rfl)
    have hneH : cps ≠ [] := by intro h; simp [h] at hne
    have hhd : the ((cps.map fun p => (embCap p.1, p.2)).head?) =
        (embCap (holHd cps).1, (holHd cps).2) :=
      the_head_map (fun p : Structures_A.cap × CslotPtr => (embCap p.1, p.2)) cps hneH
    simp only [holLet, holCaseProd_eq, hhd]
    have hcond : holConj (Structures_A.is_ntfn_cap (holHd cps).1)
        (holMember CapRights_A.AllowSend (Structures_A.cap_rights (holHd cps).1)) = true ↔
        Fl4SpecA64.isNtfnCap (embCap (holHd cps).1) = true ∧
          Fl4SpecA64.AllowSend ∈ Fl4SpecA64.capRights (embCap (holHd cps).1) := by
      rw [holConj_eq_true, isNtfnCap_eq, holMember_eq_true, AllowSend_eq]
      cases (holHd cps).1 <;>
        simp [Structures_A.is_ntfn_cap, Structures_A.cap_rights,
          Fl4SpecA64.capRights, embCap, embRightsSet_mem]
    exact mrele_if hcond (fun _ => mrele_returnOk rfl) (fun _ => mrele_throwError rfl)
  · exact mrele_if
      (by rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm)
      (fun _ => mrele_returnOk rfl) (fun _ => mrele_throwError rfl)

/-! ### `Decode_A`: untyped & top-level `decode_invocation` -/

theorem dataToObjType_equiv (ty : Data) :
    MRelE SR (FunRel embSyscallError) (FunRel embApiObjectType)
      (Decode_A.data_to_obj_type ty)
      (Fl4SpecA64.dataToObjType ty) := by
  unfold Decode_A.data_to_obj_type Fl4SpecA64.dataToObjType
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun nH nL hn => ?_
  subst hn
  refine mrele_if (by simp [holEq_eq_true, HolZero.zeroVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by simp [holEq_eq_true, HolOne.oneVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by simp [holEq_eq_true, HolNumeral.ofNatVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by simp [holEq_eq_true, HolNumeral.ofNatVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by simp [holEq_eq_true, HolNumeral.ofNatVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by simp [holEq_eq_true, HolNumeral.ofNatVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  refine mrele_if (by simp [holEq_eq_true, HolNumeral.ofNatVal]) (fun _ => mrele_returnOk rfl) fun _ => ?_
  rw [archDataToObjType_eq]
  cases ArchDecode_A.arch_data_to_obj_type (nH - 7) with
  | none => exact mrele_throwError rfl
  | some tp => exact mrele_returnOk rfl

def decode_untyped_invocation_p (label : Data) (args : List Data) (slot : CslotPtr)
    (cap : Structures_A.cap) (excaps : List Structures_A.cap) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.untyped_invocation) :=
  holBindE (holUnlessE (holEq (InvocationLabels_A.gen_invocation_type label) .UntypedRetype)
      (holThrowError .IllegalOperation)) (holKBind
    (holBindE (holWhenE (holLt args.length 6) (holThrowError .TruncatedMessage)) (holKBind
      (holBindE (holWhenE (holEq excaps.length 0) (holThrowError .TruncatedMessage)) (holKBind
        (holBindE (holReturnOk (holNth excaps 0)) fun root_cap =>
          holBindE (Decode_A.data_to_obj_type (holNth args 0)) fun new_type =>
            holBindE (holReturnOk (Machine_A.data_to_nat (holNth args 1))) fun user_obj_size =>
              holBindE (holReturnOk (Patched.obj_bits_api new_type user_obj_size)) fun object_size =>
                holBindE (holUnlessE (holConj (holLt user_obj_size Machine_Word_64_Basics.word_bits)
                    (holLe object_size Arch_Structs_A.untyped_max_bits))
                    (holThrowError (.RangeError 0 (holOfNat Arch_Structs_A.untyped_max_bits)))) (holKBind
                  (holBindE (holWhenE (holConj (holEq new_type .CapTableObject) (holEq user_obj_size 0))
                      (holThrowError (.InvalidArgument 1))) (holKBind
                    (holBindE (holWhenE (holConj (holEq new_type .Untyped) (holLt user_obj_size Arch_Structs_A.untyped_min_bits))
                        (holThrowError (.InvalidArgument 1))) (holKBind
                      (holBindE (holWhenE (holConj (holEq new_type .SchedContextObject) (holLt user_obj_size Structures_A.min_sched_context_bits))
                          (holThrowError (.InvalidArgument 1))) (holKBind
                        (holBindE (holReturnOk (Machine_A.data_to_cptr (holNth args 2))) fun node_index =>
                          holBindE (holReturnOk (Machine_A.data_to_nat (holNth args 3))) fun node_depth =>
                            holBindE (if holEq node_depth 0 = true then holReturnOk root_cap
                                else holBindE (lookup_target_slot_p root_cap node_index node_depth) fun node_slot =>
                                  holLiftE (get_cap_p node_slot)) fun node_cap =>
                              holBindE (if Structures_A.is_cnode_cap node_cap = true then holReturnOk ()
                                  else holThrowError (.FailedLookup false (.MissingCapability node_depth))) (holKBind
                                (holBindE (holReturnOk (Machine_A.data_to_nat (holNth args 4))) fun node_offset =>
                                  holBindE (holReturnOk (Machine_A.data_to_nat (holNth args 5))) fun node_window =>
                                    holBindE (holReturnOk (Structures_A.bits_of node_cap)) fun radix_bits =>
                                      holBindE (holReturnOk (2 ^ radix_bits)) fun node_size =>
                                        holBindE (holWhenE (holDisj (holLt node_offset 0) (holLt (node_size - 1) node_offset))
                                            (holThrowError (.RangeError 0 (holOfNat (node_size - 1))))) (holKBind
                                          (holBindE (holWhenE (holDisj (holLt node_window 1) (holLt (holUnsigned Kernel_Config.retypeFanOutLimit) node_window))
                                              (holThrowError (.RangeError 1 Kernel_Config.retypeFanOutLimit))) (holKBind
                                            (holBindE (holWhenE (holDisj (holLt node_window 1) (holLt (node_size - node_offset) node_window))
                                                (holThrowError (.RangeError 1 (holOfNat (node_size - node_offset))))) (holKBind
                                              (holBindE (holReturnOk (Structures_A.obj_ref_of node_cap)) fun oref =>
                                                holBindE (holReturnOk ((holListUpt node_offset (node_offset + node_window)).map (Machine_A.nat_to_cref radix_bits))) fun offsets =>
                                                  holBindE (holReturnOk (offsets.map fun cref => (oref, cref))) fun slots =>
                                                    holBindE (holMapMEx ensure_empty_p slots) (holKBind
                                                      (holBindE (holLiftE (Exceptions_A.const_on_failure false
                                                          (holBindE (CSpace_A.ensure_no_children slot) (holKBind (holReturnOk true))))) fun reset =>
                                                        holBindE (holReturnOk (if reset then 0 else Structures_A.free_index_of cap)) fun free_index =>
                                                          holBindE (holReturnOk (Retype_A.get_free_ref (Structures_A.obj_ref_of cap) free_index)) fun free_ref =>
                                                            holBindE (holReturnOk (More_Word_Operations.alignUp free_ref object_size)) fun aligned_free_ref =>
                                                              holBindE (holReturnOk (HolSub.subVal (Structures_A.obj_size cap) (holOfNat free_index))) fun untyped_free_bytes =>
                                                                holBindE (holReturnOk (holWordShiftr untyped_free_bytes object_size)) fun max_count =>
                                                                  holBindE (holWhenE (holLt (holUnsigned max_count) node_window)
                                                                      (holThrowError (.NotEnoughMemory untyped_free_bytes))) (holKBind
                                                                    (holBindE (holReturnOk (holNot (Structures_A.is_frame_type new_type))) fun not_frame =>
                                                                      holBindE (match cap with
                                                                        | .UntypedCap dev p _n _f => holReturnOk (p, dev)
                                                                        | _ => holFail) fun (ptr, is_device) =>
                                                                        holBindE (holWhenE (holConj is_device (holConj not_frame (holNot (holEq new_type .Untyped))))
                                                                            (holThrowError (.InvalidArgument 1))) (holKBind
                                                                          (holReturnOk (.Retype slot reset ptr aligned_free_ref new_type user_obj_size slots is_device)))))))))))))))))))))))))))))

theorem patched_decodeUntypedInvocation_equiv (hc : ConfigRel)
    (label : Data) (args : List Data) (slot : CslotPtr)
    (dev : Bool) (uptr : ObjRef) (usz ufi : Nat)
    (excaps : List Structures_A.cap) :
    MRelE SR (FunRel embSyscallError) (FunRel embUntypedInv)
      (decode_untyped_invocation_p label args slot (.UntypedCap dev uptr usz ufi) excaps)
      (Fl4SpecA64.decodeUntypedInvocation label args slot
        (embCap (.UntypedCap dev uptr usz ufi)) (excaps.map embCap)) := by
  unfold decode_untyped_invocation_p Fl4SpecA64.decodeUntypedInvocation
  refine mrele_kbindE (mrele_unlessE
    (by rw [genInvocationType_eq, holEq_eq_true]; exact embGenInvocationLabels_injective.eq_iff.symm)
    fun _ => mrele_throwError rfl) ?_
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun _ => ?_
  · simp [holLt_eq_true]
  refine mrele_kbindE_whenE_throw' (Re := FunRel embSyscallError) ?_ rfl fun hne => ?_
  · simp [holEq_eq_true, List.length_map]
  have h0lt : 0 < excaps.length := by simp only [List.length_map] at hne; omega
  refine mrele_bindE (mrele_returnOk (Ra := FunRel embCap) (the_getElem_map embCap excaps 0 h0lt))
    fun rcH rcL hrc => ?_
  subst hrc
  refine mrele_bindE (dataToObjType_equiv _) fun ntH ntL hnt => ?_
  subst hnt
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun usH usL hus => ?_
  subst hus
  refine mrele_bindE (mrele_returnOk (Ra := Eq) (patched_objBitsApi_eq hc ntH usH).symm) fun osH osL hos => ?_
  subst hos
  refine mrele_kbindE (mrele_unlessE
    (by rw [wordBits_eq, untypedMaxBits_eq]; simp [holConj_eq_true, holLt_eq_true, holLe_eq_true])
    fun _ => mrele_throwError (by rw [untypedMaxBits_eq]; rfl)) ?_
  have hct : holConj (holEq ntH .CapTableObject) (holEq usH 0) = true ↔
      embApiObjectType ntH = .capTableObject ∧ usH = 0 := by
    rw [holConj_eq_true, holEq_eq_true, holEq_eq_true]
    cases ntH <;> simp [embApiObjectType]
  refine mrele_kbindE (mrele_whenE hct fun _ => mrele_throwError rfl) ?_
  have hunt : holConj (holEq ntH .Untyped) (holLt usH Arch_Structs_A.untyped_min_bits) = true ↔
      embApiObjectType ntH = .untyped ∧ usH < Fl4SpecA64.untypedMinBits := by
    rw [untypedMinBits_eq, holConj_eq_true, holEq_eq_true, holLt_eq_true]
    cases ntH <;> simp [embApiObjectType]
  refine mrele_kbindE (mrele_whenE hunt fun _ => mrele_throwError rfl) ?_
  have hsc : holConj (holEq ntH .SchedContextObject) (holLt usH Structures_A.min_sched_context_bits) = true ↔
      embApiObjectType ntH = .schedContextObject ∧ usH < Fl4SpecA64.minSchedContextBits := by
    rw [minSchedContextBits_eq, holConj_eq_true, holEq_eq_true, holLt_eq_true]
    cases ntH <;> simp [embApiObjectType]
  refine mrele_kbindE (mrele_whenE hsc fun _ => mrele_throwError rfl) ?_
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun niH niL hni => ?_
  subst hni
  refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun ndH ndL hnd => ?_
  subst hnd
  refine mrele_bindE (Ra := FunRel embCap) ?_ fun ncH ncL hnc => ?_
  · by_cases h0 : ndH = 0
    · have h0H : holEq ndH 0 = true := (holEq_eq_true ndH 0).mpr h0
      rw [ite_eq_left h0, ite_eq_left h0H]
      exact mrele_returnOk rfl
    · have h0H : holEq ndH 0 ≠ true := mt (holEq_eq_true ndH 0).mp h0
      rw [ite_eq_right h0, ite_eq_right h0H]
      refine mrele_bindE (patched_lookupTargetSlot_equiv rcH niH ndH) fun nsH nsL hns => ?_
      subst hns
      exact mrele_liftE (patched_getCap_equiv nsH)
  subst hnc
  by_cases hcnode : Structures_A.is_cnode_cap ncH = true
  · have hcnodeL : Fl4SpecA64.isCnodeCap (embCap ncH) = true := by rw [isCnodeCap_eq]; exact hcnode
    rw [ite_eq_left hcnode, ite_eq_left hcnodeL]
    refine mrele_kbindE (mrele_returnOk (Ra := Eq) rfl) ?_
    obtain ⟨cnPtr, cnBits, cnGuard, rfl⟩ : ∃ p b g, ncH = .CNodeCap p b g := by
      cases ncH <;> simp [Structures_A.is_cnode_cap] at hcnode
      exact ⟨_, _, _, rfl⟩
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun noH noL hno => ?_
    subst hno
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun nwH nwL hnw => ?_
    subst hnw
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (bitsOf_cnode_eq cnPtr cnBits cnGuard).symm) fun rbH rbL hrb => ?_
    subst hrb
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun nszH nszL hnsz => ?_
    subst hnsz
    refine mrele_kbindE (mrele_whenE (by simp [holDisj_eq_true, holLt_eq_true]) fun _ =>
      mrele_throwError rfl) ?_
    refine mrele_kbindE (mrele_whenE (by
        rw [hc.retypeFanOutLimit_eq]; simp [holDisj_eq_true, holLt_eq_true, holUnsigned, Fl4SpecA64.unat])
      fun _ => mrele_throwError (by rw [hc.retypeFanOutLimit_eq]; rfl)) ?_
    refine mrele_kbindE (mrele_whenE (by simp [holDisj_eq_true, holLt_eq_true]) fun _ =>
      mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (objRefOf_eq _).symm) fun orefH orefL horef => ?_
    subst horef
    have hoff : (holListUpt noH (noH + nwH)).map (Machine_A.nat_to_cref rbH) =
        (List.range' noH (noH + nwH - noH)).map (Fl4SpecA64.natToCref rbH) := by
      unfold holListUpt
      congr 1
    refine mrele_bindE (mrele_returnOk (Ra := Eq) hoff) fun offsH offsL hoffs => ?_
    subst hoffs
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun slsH slsL hsls => ?_
    subst hsls
    refine mrele_kbindE (mrele_mapMEx (fun sH sL hs => by subst hs; exact patched_ensureEmpty_equiv sH)
      (listRel_eq slsH)) ?_
    refine mrele_bindE (mrele_liftE (constOnFailure_equiv (Ra := Eq) rfl
      (mrele_kbindE (ensureNoChildren_equiv slot) (mrele_returnOk rfl)))) fun rstH rstL hrst => ?_
    subst hrst
    have hfi : (if rstH = true then 0 else Structures_A.free_index_of (.UntypedCap dev uptr usz ufi)) =
        (if rstH = true then 0 else Fl4SpecA64.freeIndexOf (embCap (.UntypedCap dev uptr usz ufi))) := by
      rw [freeIndexOf_eq]
    refine mrele_bindE (mrele_returnOk (Ra := Eq) hfi) fun fiH fiL hfi' => ?_
    subst hfi'
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [objRefOf_eq, getFreeRef_eq])) fun frH frL hfr => ?_
    subst hfr
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (alignUp_eq frH osH).symm) fun afrH afrL hafr => ?_
    subst hafr
    have hosz : Fl4SpecA64.objSize (embCap (.UntypedCap dev uptr usz ufi)) =
        Structures_A.obj_size (.UntypedCap dev uptr usz ufi) :=
      objSize_eq_nonNtfn (.UntypedCap dev uptr usz ufi) (by intro r b rs h; cases h)
        ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro i h; cases h)⟩
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (by rw [hosz]; rfl)) fun ufbH ufbL hufb => ?_
    subst hufb
    refine mrele_bindE (mrele_returnOk (Ra := Eq) rfl) fun mcH mcL hmc => ?_
    subst hmc
    refine mrele_kbindE (mrele_whenE (by rw [holLt_eq_true]; rfl) fun _ => mrele_throwError rfl) ?_
    have hnfIff : (holNot (Structures_A.is_frame_type ntH) = true) ↔
        ¬(Fl4SpecA64.isFrameType (embApiObjectType ntH) = true) := by
      rw [holNot_eq_true, isFrameType_eq]
    refine mrele_bindE (Ra := fun b p => (b = true) ↔ p) (mrele_returnOk hnfIff) fun nfH nfL hnf => ?_
    refine mrele_bindE (mrele_returnOk (Ra := Eq) (aH := (uptr, dev)) (aL := (uptr, dev)) rfl) ?_
    rintro ⟨pH, dH⟩ ⟨pL, dL⟩ hpd
    cases hpd
    have hdev : holConj dH (holConj nfH (holNot (holEq ntH .Untyped))) = true ↔
        dH = true ∧ nfL ∧ embApiObjectType ntH ≠ .untyped := by
      simp only [holConj_eq_true, holNot_eq_true, ne_eq, holEq_eq_true, hnf]
      cases ntH <;> simp [embApiObjectType]
    refine mrele_kbindE (mrele_whenE hdev fun _ => mrele_throwError rfl) ?_
    exact mrele_returnOk rfl
  · have hcnodeL : ¬(Fl4SpecA64.isCnodeCap (embCap ncH) = true) := by rw [isCnodeCap_eq]; exact hcnode
    rw [ite_eq_right hcnode, ite_eq_right hcnodeL]
    exact mrele_kbindE_throwError (Re := FunRel embSyscallError) rfl

def decode_invocation_p (first_phase : Bool) (label : Data) (args : List Data)
    (cap_index : CapRef) (slot : CslotPtr) (cap : Structures_A.cap)
    (excaps : List (Structures_A.cap × CslotPtr)) (_buffer : Option ObjRef) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.invocation) :=
  match cap with
  | .EndpointCap ptr badge rights =>
    if holMember CapRights_A.AllowSend rights = true then
      holReturnOk (.InvokeEndpoint ptr badge
        (holMember CapRights_A.rights.AllowGrant rights)
        (holMember CapRights_A.rights.AllowGrantReply rights))
    else holThrowError (.InvalidCapability 0)
  | .NotificationCap ptr badge rights =>
    if holMember CapRights_A.AllowSend rights = true then
      holReturnOk (.InvokeNotification ptr badge)
    else holThrowError (.InvalidCapability 0)
  | .ReplyCap reply rights =>
    holReturnOk (.InvokeReply reply (holMember CapRights_A.rights.AllowGrant rights))
  | .IRQControlCap =>
    holLiftME Invocations_A.invocation.InvokeIRQControl
      (decode_irq_control_invocation_p label args slot (excaps.map Prod.fst))
  | .IRQHandlerCap irq =>
    holLiftME Invocations_A.invocation.InvokeIRQHandler
      (Decode_A.decode_irq_handler_invocation label irq excaps)
  | .ThreadCap _ptr =>
    if first_phase then holThrowError (.InvalidCapability 0)
    else holLiftME Invocations_A.invocation.InvokeTCB
      (decode_tcb_invocation_p label args cap slot excaps)
  | .DomainCap =>
    if first_phase then holThrowError (.InvalidCapability 0)
    else holLiftME Invocations_A.invocation.InvokeDomain
      (Decode_A.decode_domain_invocation label args excaps)
  | .SchedContextCap sc _sz =>
    if first_phase then holThrowError (.InvalidCapability 0)
    else holLiftME Invocations_A.invocation.InvokeSchedContext
      (Decode_A.decode_sched_context_invocation label sc (excaps.map Prod.fst))
  | .SchedControlCap =>
    if first_phase then holThrowError (.InvalidCapability 0)
    else holLiftME Invocations_A.invocation.InvokeSchedControl
      (Decode_A.decode_sched_control_invocation_flags label args (excaps.map Prod.fst))
  | .CNodeCap _ptr _bits _ =>
    if first_phase then holThrowError (.InvalidCapability 0)
    else holLiftME Invocations_A.invocation.InvokeCNode
      (decode_cnode_invocation_p label args cap (excaps.map Prod.fst))
  | .UntypedCap _dev _ptr _sz _fi =>
    holLiftME Invocations_A.invocation.InvokeUntyped
      (decode_untyped_invocation_p label args slot cap (excaps.map Prod.fst))
  | .ArchObjectCap archCap =>
    holLiftME Invocations_A.invocation.InvokeArchObject
      (arch_decode_invocation_p label args cap_index slot archCap excaps)
  | _ => holThrowError (.InvalidCapability 0)

theorem patched_decodeInvocation_equiv (hc : ConfigRel) (ho : OpaqueRel RestRel)
    (firstPhase : Bool) (label : Data) (args : List Data) (capIndex : CapRef)
    (slot : CslotPtr) (cap : Structures_A.cap)
    (excaps : List (Structures_A.cap × CslotPtr)) (buffer : Option ObjRef) :
    MRelE SR (FunRel embSyscallError) (FunRel embInvocation)
      (decode_invocation_p firstPhase label args capIndex slot cap excaps buffer)
      (Fl4SpecA64.decodeInvocation firstPhase label args capIndex slot (embCap cap)
        (excaps.map fun p => (embCap p.1, p.2)) buffer) := by
  have hmapFst : (excaps.map fun p => (embCap p.1, p.2)).map Prod.fst =
      (excaps.map Prod.fst).map embCap := by
    simp [List.map_map, Function.comp_def]
  cases cap with
  | EndpointCap ptr badge rights =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    simp only [embCap]
    have hsend : holMember CapRights_A.AllowSend rights = true ↔
        Fl4SpecA64.AllowSend ∈ embRightsSet rights := by
      rw [holMember_eq_true, AllowSend_eq, embRightsSet_mem]
    by_cases h : holMember CapRights_A.AllowSend rights = true
    · rw [ite_eq_left h, ite_eq_left (hsend.mp h)]
      refine mrele_returnOk ?_
      simp only [FunRel, embInvocation]
      have hg : decide (Rights.allowGrant ∈ embRightsSet rights) =
          holMember CapRights_A.rights.AllowGrant rights := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, holMember_eq_true]
        exact embRightsSet_mem CapRights_A.rights.AllowGrant rights
      have hgr : decide (Rights.allowGrantReply ∈ embRightsSet rights) =
          holMember CapRights_A.rights.AllowGrantReply rights := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, holMember_eq_true]
        exact embRightsSet_mem CapRights_A.rights.AllowGrantReply rights
      rw [hg, hgr]
    · rw [ite_eq_right h, ite_eq_right (mt hsend.mpr h)]
      exact mrele_throwError rfl
  | NotificationCap ptr badge rights =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    simp only [embCap]
    have hsend : holMember CapRights_A.AllowSend rights = true ↔
        Fl4SpecA64.AllowSend ∈ embRightsSet rights := by
      rw [holMember_eq_true, AllowSend_eq, embRightsSet_mem]
    by_cases h : holMember CapRights_A.AllowSend rights = true
    · rw [ite_eq_left h, ite_eq_left (hsend.mp h)]; exact mrele_returnOk rfl
    · rw [ite_eq_right h, ite_eq_right (mt hsend.mpr h)]; exact mrele_throwError rfl
  | ReplyCap reply rights =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    simp only [embCap]
    refine mrele_returnOk ?_
    simp only [FunRel, embInvocation]
    have hg : decide (Rights.allowGrant ∈ embRightsSet rights) =
        holMember CapRights_A.rights.AllowGrant rights := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, holMember_eq_true]
      exact embRightsSet_mem CapRights_A.rights.AllowGrant rights
    rw [hg]
  | IRQControlCap =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    rw [hmapFst]
    exact mrele_liftME (fun _ _ h => by change _ = _ at h; rw [h]; rfl)
      (patched_decodeIrqControlInvocation_equiv hc label args slot (excaps.map Prod.fst))
  | IRQHandlerCap irq =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    exact mrele_liftME (fun _ _ h => by change _ = _ at h; rw [h]; rfl)
      (decodeIrqHandlerInvocation_equiv label irq excaps)
  | ThreadCap ptr =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    cases firstPhase with
    | true => exact mrele_throwError rfl
    | false =>
      exact mrele_liftME (fun _ _ h => by change _ = _ at h; rw [h]; rfl)
        (patched_decodeTcbInvocation_equiv label args ptr slot excaps)
  | DomainCap =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    cases firstPhase with
    | true => exact mrele_throwError rfl
    | false =>
      exact mrele_liftME (fun _ _ h => by change _ = _ at h; rw [h]; rfl)
        (decodeDomainInvocation_equiv hc label args excaps)
  | SchedContextCap sc sz =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    rw [hmapFst]
    cases firstPhase with
    | true => exact mrele_throwError rfl
    | false =>
      exact mrele_liftME (fun _ _ h => by change _ = _ at h; rw [h]; rfl)
        (decodeSchedContextInvocation_equiv label sc (excaps.map Prod.fst))
  | SchedControlCap =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    rw [hmapFst]
    cases firstPhase with
    | true => exact mrele_throwError rfl
    | false =>
      exact mrele_liftME (fun _ _ h => by change _ = _ at h; rw [h]; rfl)
        (decodeSchedControlInvocationFlags_equiv ho label args (excaps.map Prod.fst))
  | CNodeCap ptr bits guard =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    rw [hmapFst]
    cases firstPhase with
    | true => exact mrele_throwError rfl
    | false =>
      have hcn := patched_decodeCnodeInvocation_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
        label args (.CNodeCap ptr bits guard) (excaps.map Prod.fst)
      exact mrele_liftME (Rb := FunRel embInvocation) (fun _ _ h => by change _ = _ at h; rw [h]; rfl) hcn
  | UntypedCap dev ptr sz fi =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    rw [hmapFst]
    exact mrele_liftME (fun _ _ h => by change _ = _ at h; rw [h]; rfl)
      (patched_decodeUntypedInvocation_equiv hc label args slot dev ptr sz fi (excaps.map Prod.fst))
  | ArchObjectCap archCap =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    exact mrele_liftME (fun _ _ h => by change _ = _ at h; rw [h]; rfl)
      (patched_archDecodeInvocation_equiv hc label args capIndex slot archCap excaps)
  | NullCap | Zombie _ _ _ =>
    unfold decode_invocation_p Fl4SpecA64.decodeInvocation
    simp only [embCap]
    exact mrele_throwError rfl

end
end
end L4vRefA64.Equiv.Decode
