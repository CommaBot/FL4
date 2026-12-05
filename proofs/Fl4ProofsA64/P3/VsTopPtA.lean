/-
P3 (aarch64, A64-P3 S3 gen 31, ruling 01:37Z items 1): **the page-table cap-kind top** — FL4's
`syscall::decode_invocation` on a `Cap::PageTable`, every label, against the spec's `fl4ArchDecodeInvocation` at FL4's
label (`fl4LabelOf`, as `fl4DecodeInvocation` calls it) and `fl4ArchPerformInvocation`, with one uniform outcome
(`VsTopPostA`). The x86 counterpart is `P3/VsDecTop` / `XTopJointVsMap`'s `decode_invocation_page_tableJV` (one top per
cap kind, every label, `TopPost`).

* **`VsTopPostA`** (x86 `TopPost`, A64 shape of `PtMapJPostA`): an error leaves FL4's state and arch state unchanged,
  the spec's decode has the single related error outcome (`VsErrRelA`) at `σ`; a success is an outcome `(.ok inv, σ)` of
  the spec's decode with no failure (S3 gen 33, ruling 02:15Z F2: membership, `okD_memA`; l4v's `select_ext` is
  nondeterministic), the caller's restart `σ1`, an outcome of `fl4ArchPerformInvocation inv` at `σ1`, and at FL4's returned state
  `JAtZAX` at some ghosts `Z'` (same `th`, same MDB ghost `G`), the MDB tree, and `CarryA Z → CarryA Z'`.
  Bridges: **`vsTop_ofPtMapA`** (from `PtMapJPostA` through `liftME .spec`), **`vsTop_ofFaA`** (from the unmap tops'
  `fa ⦃ JAtZAX ⦄` shape), **`mem_archNRA`** (l4v's `arch_no_return` of a page-table perform), **`run_liftME_okA`** /
  **`run_liftME_errA`**.
* **The label** (`labNA`, **`fl4LabelOf_bvA`**, **`labNA_tabA`** — FL4's numbers 47..50, 55..57 are exactly the
  VSpace labels' positions — **`labNA_geA`**, **`invType_archA`**: l4v's `invocation_type` of `specLabelWord l` is an
  arch label only for that label).
* **The spec's decoder on a page-table cap**: **`dec_ptOtherA`** (a label other than `ARMPageTableMap` /
  `ARMPageTableUnmap`: `IllegalOperation`, state unchanged) and **`dec_ptMap_specA`** (at `ARMPageTableMap` with no
  FL4-Ext first extra cap, `fl4ArchDecodeInvocation` is l4v's `decodePageTableInvocation` under `.spec`).
* **The non-Ext selector** (ruling: a clean case selector, no Stage-2 / HighVSpace Ext spec built here):
  **`NoExtXA`** — FL4's first extra cap is no `Ept`, no `HighVSpace` and no Stage-2 (`is_ept`) frame cap;
  **`NoExtXA.s1`** / **`.hi`** (the map tops' `hS1` / `hHi`), **`NoExtXA.spec`** (through `ExtraRelA`, the spec's first
  extra cap is no `.archObjectCap (.ext _)`).
* The page-table cap-kind top over all labels is `ExtMapPtA.decInv_pt_all_jA` (error outcome only, `VsErrPostA`).

This module holds the shared outcome definitions and front-end lemmas; no named premise.
-/
import Fl4ProofsA64.P3.VsArmA
import Fl4ProofsA64.P3.UnmapPtS1JA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

/-! ## The uniform outcome -/

section post
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The outcome of a VSpace cap-kind top** (module docstring; x86 `TopPost`). -/
def VsTopPostA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (m : Fl4SpecA64.McState)
    (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (s : S) (a : A) : core.result.Result Unit error.Exc × S × A → Prop
  | (.Err e, s', a') => s' = s ∧ a' = a ∧ ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e'
  | (.Ok (), s', a') => ∃ inv, ((.ok inv, σ) ∈ D.1 ∧ ¬ D.2) ∧ ∃ σ1,
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ∃ (σ' : Fl4SpecA64.State Unit) (rv : List Fl4SpecA64.Data),
        (.ok rv, σ') ∈ ((Fl4SpecA64.fl4ArchPerformInvocation (Z := Unit) inv).run σ1).1 ∧
        ∃ Z' : XSetsA, Z'.th = Z.th ∧ Z'.G = Z.G ∧ JAtZAX (L := L) AR Z' s' a' σ' m ∧
          TreeA st OS Z.G.chains Z.G.par s' ∧ (CarryA Z (L.mem s) σ → CarryA Z' (L.mem s') σ')

/-- **The error-only outcome**: an error as in `VsTopPostA`; nothing is said of success. -/
def VsErrPostA {α : Type} (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError α × Fl4SpecA64.State Unit) × Prop)
    (s : S) (a : A) : core.result.Result Unit error.Exc × S × A → Prop
  | (.Err e, s', a') => s' = s ∧ a' = a ∧ ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e'
  | (.Ok (), _, _) => True

/-- (S3 gen 33, ruling 02:15Z F2) A single decode outcome is one of the decode's outcomes. -/
theorem okD_memA {α : Type} {D : Set (Except Fl4SpecA64.SyscallError α × Fl4SpecA64.State Unit) × Prop}
    {σ : Fl4SpecA64.State Unit} {x : α} (h : D = ({(.ok x, σ)}, False)) : (.ok x, σ) ∈ D.1 ∧ ¬ D.2 := by
  subst h; exact ⟨rfl, id⟩

theorem run_liftME_okA {α β : Type} {f : α → β} {m : Fl4Spec.NonDetE (Fl4SpecA64.State Unit) Fl4SpecA64.SyscallError α}
    {σ : Fl4SpecA64.State Unit} {x : α} (h : m.run σ = ({(.ok x, σ)}, False)) :
    (Fl4Spec.NonDetE.liftME f m).run σ = ({(.ok (f x), σ)}, False) := by
  unfold Fl4Spec.NonDetE.liftME
  rw [run_bind_okD h]; rfl

theorem run_liftME_errA {α β : Type} {f : α → β} {m : Fl4Spec.NonDetE (Fl4SpecA64.State Unit) Fl4SpecA64.SyscallError α}
    {σ : Fl4SpecA64.State Unit} {e : Fl4SpecA64.SyscallError} (h : m.run σ = ({(.error e, σ)}, False)) :
    (Fl4Spec.NonDetE.liftME f m).run σ = ({(.error e, σ)}, False) := by
  unfold Fl4Spec.NonDetE.liftME
  exact run_bind_errorD h _

/-- l4v's `arch_no_return` of a page-table perform, at `fl4ArchPerformInvocation`. -/
theorem mem_archNRA {iv : Fl4SpecA64.PageTableInvocation} {σ1 σ' : Fl4SpecA64.State Unit}
    (h : ((), σ') ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) iv σ1).1) :
    (.ok ([] : List Fl4SpecA64.Data), σ') ∈
      ((Fl4SpecA64.fl4ArchPerformInvocation (Z := Unit) (.spec (.invokePageTable iv))).run σ1).1 :=
  mem_liftED (mem_bind_ndD h rfl)

/-- A page perform at `fl4ArchPerformInvocation`. -/
theorem mem_archPgA {iv : Fl4SpecA64.PageInvocation} {σ1 σ' : Fl4SpecA64.State Unit} {rv : List Fl4SpecA64.Data}
    (h : (rv, σ') ∈ (Fl4SpecA64.performPageInvocation (Z := Unit) iv σ1).1) :
    (.ok rv, σ') ∈ ((Fl4SpecA64.fl4ArchPerformInvocation (Z := Unit) (.spec (.invokePage iv))).run σ1).1 :=
  mem_liftED h

/-- An FL4-Ext VSpace perform at `fl4ArchPerformInvocation`. -/
theorem mem_archExtA {iv : Fl4SpecA64.ExtVSpaceInvocation} {σ1 σ' : Fl4SpecA64.State Unit}
    {rv : List Fl4SpecA64.Data} (h : (rv, σ') ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) iv σ1).1) :
    (.ok rv, σ') ∈ ((Fl4SpecA64.fl4ArchPerformInvocation (Z := Unit) (.extVSpace iv)).run σ1).1 :=
  mem_liftED h

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit}
  {s : S} {a : A}

theorem VsErrPostA.liftME {α β : Type} {f : α → β}
    {d : Fl4Spec.NonDetE (Fl4SpecA64.State Unit) Fl4SpecA64.SyscallError α} :
    ∀ {res}, VsErrPostA σ (d.run σ) s a res → VsErrPostA σ ((Fl4Spec.NonDetE.liftME f d).run σ) s a res
  | (.Err _, _, _), ⟨hs, ha, e', hD, he⟩ => ⟨hs, ha, e', run_liftME_errA hD, he⟩
  | (.Ok (), _, _), _ => trivial

theorem VsTopPostA.errOnly
    {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop} :
    ∀ {res}, VsTopPostA (L := L) AR Z OS m σ D s a res → VsErrPostA σ D s a res
  | (.Err _, _, _), h => h
  | (.Ok (), _, _), _ => trivial

/-- **`PtMapJPostA` through `liftME .spec`** (module docstring). -/
theorem vsTop_ofPtMapA {ptr : U64} {m0 : Fl4SpecA64.SEMonad Unit Fl4SpecA64.ArchInvocation} :
    ∀ {res}, PtMapJPostA (L := L) AR Z OS m ptr σ (m0.run σ) s a res →
      VsTopPostA (L := L) AR Z OS m σ ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.spec m0).run σ) s a res
  | (.Err _, _, _), ⟨h1, h2, e', hD, he⟩ => ⟨h1, h2, e', run_liftME_errA hD, he⟩
  | (.Ok (), _, _), ⟨h1, iv, hD, σ1, h3, σ', n, h4, J, T, C⟩ => by
    subst h1
    exact ⟨.spec (.invokePageTable iv), okD_memA (run_liftME_okA hD), σ1, h3, σ', [], mem_archNRA h4,
      { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr n }, rfl, rfl, J, T, C⟩

/-- **The unmap tops' outcome shape** (module docstring). -/
theorem vsTop_ofFaA {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop}
    {inv : Fl4SpecA64.Fl4ArchInvocation} (hD : D = ({(.ok inv, σ)}, False)) {σ1 : Fl4SpecA64.State Unit}
    (h1 : Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    {σ3 : Fl4SpecA64.State Unit} {rv : List Fl4SpecA64.Data}
    (hp : (.ok rv, σ3) ∈ ((Fl4SpecA64.fl4ArchPerformInvocation (Z := Unit) inv).run σ1).1) {s3 : S} {fa : Result A}
    (hJ : fa ⦃ a' => JAtZAX (L := L) AR Z s3 a' σ3 m ⦄) (hT3 : TreeA st OS Z.G.chains Z.G.par s3)
    (hC : CarryA Z (L.mem s) σ → CarryA Z (L.mem s3) σ3) :
    (do let a1 ← fa; ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a1)) ⦃ res =>
      VsTopPostA (L := L) AR Z OS m σ D s a res ⦄ :=
  WP.spec_bind hJ fun _ hJ1 => (WP.spec_ok _).2 ⟨inv, okD_memA hD, σ1, h1, σ3, rv, hp, Z, rfl, rfl, hJ1, hT3, hC⟩

end post

/-! ## The label -/

section lbl
open Fl4SpecA64

/-- FL4's label number `n` as the spec reads it (`fl4LabelOf`). -/
def labNA (n : Nat) : Fl4Label := (fl4Numbering[n]?).getD (.spec (.genInvocationLabel .invalidInvocation))

theorem fl4LabelOf_bvA (lbl : U64) : fl4LabelOf lbl.bv = labNA lbl.val := rfl

set_option maxRecDepth 8000 in
/-- FL4's VSpace label numbers are exactly the VSpace labels' positions. -/
theorem labNA_tabA : ∀ n, n < 74 →
    (labNA n = archL .armPageTableMap → n = 47) ∧ (labNA n = archL .armPageTableUnmap → n = 48) ∧
    (labNA n = archL .armPageMap → n = 49) ∧ (labNA n = archL .armPageUnmap → n = 50) ∧
    (labNA n = .ext .armPageDeriveSubframe → n = 55) ∧ (labNA n = .ext .armPageTestAndClearAccessed → n = 56) ∧
    (labNA n = archL .armPageGetAddress → n = 57) := by
  decide

theorem labNA_geA {n : Nat} (h : 74 ≤ n) : labNA n = .spec (.genInvocationLabel .invalidInvocation) := by
  unfold labNA
  rw [List.getElem?_eq_none (by show n ≥ 74; exact h)]; rfl

/-- A label number other than `k` is not the label at `k` (for the labels of `labNA_tabA`). -/
theorem labNA_neA {n k : Nat} {l : Fl4Label} (hl : ∀ n, n < 74 → labNA n = l → n = k)
    (hd : l ≠ .spec (.genInvocationLabel .invalidInvocation)) (h : n ≠ k) : labNA n ≠ l := fun e => by
  by_cases hn : n < 74
  · exact h (hl n hn e)
  · rw [labNA_geA (by omega)] at e; exact hd e.symm

/-- l4v's `invocation_type` of `specLabelWord l` is an arch label only for that label. -/
theorem invType_archA {l : Fl4Label} {x : ArchInvocationLabel}
    (h : invocationType (specLabelWord l) = .archInvocationLabel x) : l = archL x := by
  cases l with
  | spec y =>
    have e : invocationType (specLabelWord (.spec y)) = y := invocationType_fromEnumA y
    rw [e] at h; subst h; rfl
  | ext e =>
    have h0 : specLabelWord (.ext e) =
        BitVec.ofNat 64 (InvocationLabel.genInvocationLabel .invalidInvocation).fromEnum := by
      show (0 : Data) = _; decide
    rw [h0, invocationType_fromEnumA] at h; cases h

theorem invType_ptMapA :
    invocationType (specLabelWord (archL .armPageTableMap)) = .archInvocationLabel .armPageTableMap :=
  invocationType_fromEnumA _

end lbl

/-! ## The spec's decoder on a page-table cap -/

section dec
open Fl4SpecA64

variable (calling : Bool) (args : List Data) (xSlot : CapRef) (cte : CslotPtr) (exs : List (Cap × CslotPtr))
  {σ : State Unit}

/-- **A page-table cap at any other label: `IllegalOperation`** (module docstring). -/
theorem dec_ptOtherA (l : Fl4Label) (h1 : l ≠ archL .armPageTableMap) (h2 : l ≠ archL .armPageTableUnmap)
    (p : ObjRef) (mp : Option (Asid × VSpaceRef)) :
    (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (.pageTableCap p .normalPtT mp) exs).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg (fun h => h1 h.1), if_neg h2]
  unfold Fl4Spec.NonDetE.liftME
  refine run_bind_errorD ?_ _
  unfold archDecodeInvocation
  dsimp only
  unfold decodePageTableInvocation
  try dsimp only
  rw [if_neg (fun h => h1 (invType_archA h)), if_neg (fun h => h2 (invType_archA h))]
  rfl

/-- **`ARMPageTableMap` with no FL4-Ext first extra cap is l4v's decoder** (module docstring). -/
theorem dec_ptMap_specA (p : ObjRef) (mp : Option (Asid × VSpaceRef))
    (hN : ∀ c sl rest, exs = (c, sl) :: rest → ∀ e, c ≠ .archObjectCap (.ext e)) :
    fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageTableMap) args xSlot cte
        (.pageTableCap p .normalPtT mp) exs =
      Fl4Spec.NonDetE.liftME Fl4ArchInvocation.spec (decodePageTableInvocation (Z := Unit)
        (specLabelWord (archL .armPageTableMap)) args cte (.pageTableCap p .normalPtT mp) exs) := by
  unfold fl4ArchDecodeInvocation
  dsimp only
  by_cases h : archL .armPageTableMap = archL .armPageTableMap ∧ args.length > 1 ∧ exs.length > 0
  · rw [if_pos h]
    obtain ⟨⟨c, sl⟩, rest, rfl⟩ : ∃ e rest, exs = e :: rest := by
      cases exs with
      | nil => simp at h
      | cons e rest => exact ⟨e, rest, rfl⟩
    dsimp only [List.getElem?_cons_zero, Fl4SpecA64.the]
    split
    · exact absurd rfl (hN _ _ _ rfl _)
    · rfl
  · rw [if_neg h]
    rfl

end dec

/-! ## The non-Ext selector -/

section sel

/-- **FL4's first extra cap is no FL4-Ext VSpace cap** (module docstring). -/
def NoExtXA : capability.Cap → Prop
  | .Ept .. => False
  | .HighVSpace .. => False
  | .Frame _ _ _ _ _ true _ _ => False
  | _ => True

theorem NoExtXA.s1 {c : capability.Cap} (h : NoExtXA c) : ∀ p l mp asid va, c ≠ .Ept p l mp asid va :=
  fun _ _ _ _ _ e => by subst e; exact h

theorem NoExtXA.hi {c : capability.Cap} (h : NoExtXA c) : ∀ p mp asid, c ≠ .HighVSpace p mp asid :=
  fun _ _ _ e => by subst e; exact h

/-- Through `ExtraRelA`, the spec's first extra cap is no FL4-Ext cap. -/
theorem NoExtXA.spec {th : TypedHeapA} {mem : U64 → U64} {x0 : U64}
    {exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} (hex : ExtraRelA th mem x0 (exs.map Prod.fst))
    (hN : NoExtXA (capAtA mem x0)) :
    ∀ c sl rest, exs = (c, sl) :: rest → ∀ e, c ≠ .archObjectCap (.ext e) := by
  rintro c sl rest rfl e he
  rcases hex with ⟨-, hnil⟩ | ⟨-, -, a', rest', ⟨-, habs⟩, hm⟩
  · simp at hnil
  simp only [List.map_cons, List.cons.injEq] at hm
  obtain ⟨rfl, -⟩ := hm
  subst he
  generalize capAtA mem x0 = cc at hN habs
  cases cc with
  | Frame p sz r dev mp ept asid va =>
    cases ept
    · simp [CapEqA, absCapA, absFrameE] at habs
    · exact hN
  | Ept _ _ _ _ _ => exact hN
  | HighVSpace _ _ _ => exact hN
  | PageTable p m asid va => cases m <;> simp [CapEqA, absCapA] at habs
  | _ => simp [CapEqA, absCapA] at habs

end sel

/-! ## FL4's front end on other labels -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}
variable {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

/-- FL4's `decode_page_table` at a label other than `ARMPageTableMap` / `ARMPageTableUnmap`. -/
theorem decode_pt_otherA {ar : machine.Arch A} (lbl length slot buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (ptr asid va : U64) (mp : Bool) (h48 : lbl ≠ fl4_abi.label.ARMPageTableUnmap)
    (h47 : lbl ≠ fl4_abi.label.ARMPageTableMap) :
    vspace.decode_page_table st ar s a lbl length slot (.PageTable ptr mp asid va) buf ex =
      ok (.Err (.Sys .IllegalOperation), s, a) := by
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  have h47' : (lbl != fl4_abi.label.ARMPageTableMap) = true := bne_iff_ne.2 h47
  unfold vspace.decode_page_table
  simp only [hct, bind_ok, h48, h47', ↓reduceIte, error.illegal]

end

end

end Fl4ProofsA64.P3
