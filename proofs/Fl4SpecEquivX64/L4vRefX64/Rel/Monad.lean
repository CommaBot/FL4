/-
Compositional monad and HOL-primitive transfer library bridging
`L4vRefX64.Prim` (`Bool`-valued logic, `HolNonDet`, `HolLookup`) and
`Fl4Spec` (`Prop`-valued logic, `NonDet`, `NonDetE`).
-/
import L4vRefX64.Prim
import Fl4Spec.Monad

namespace L4vRefX64.Rel

open L4vRefX64.Prim
open Fl4Spec
open Classical

noncomputable section

/-! ## Basic HOL-to-Lean simplification lemmas -/

@[simp] theorem holNot_eq_true (b : Bool) : holNot b = true ↔ b ≠ true := by
  cases b <;> simp [holNot]

@[simp] theorem holConj_eq_true (a b : Bool) : holConj a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [holConj]

@[simp] theorem holDisj_eq_true (a b : Bool) : holDisj a b = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> simp [holDisj]

@[simp] theorem holImp_eq_true (a b : Bool) : holImp a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp [holImp]

@[simp] theorem holEq_eq_true {α : Type} (a b : α) : holEq a b = true ↔ a = b := by
  simp [holEq]

@[simp] theorem holNotEq_eq_true {α : Type} (a b : α) : holNotEq a b = true ↔ a ≠ b := by
  simp [holNotEq]

@[simp] theorem holAll_eq_true {α : Type} (P : α → Bool) :
    holAll P = true ↔ ∀ x, P x = true := by
  simp [holAll]

@[simp] theorem holEx_eq_true {α : Type} (P : α → Bool) :
    holEx P = true ↔ ∃ x, P x = true := by
  simp [holEx]

@[simp] theorem holEx1_eq_true {α : Type} (P : α → Bool) :
    holEx1 P = true ↔ ∃! x, P x = true := by
  simp [holEx1]

@[simp] theorem holIf_true {α : Type} (t e : α) : holIf true t e = t := rfl
@[simp] theorem holIf_false {α : Type} (t e : α) : holIf false t e = e := rfl
theorem holIf_eq {α : Type} (c : Bool) (t e : α) : holIf c t e = if c = true then t else e := by
  cases c <;> rfl

@[simp] theorem holLet_eq {α β : Type} (x : α) (f : α → β) : holLet x f = f x := rfl
@[simp] theorem holFunApp_eq {α β : Type} (f : α → β) (x : α) : holFunApp f x = f x := rfl
@[simp] theorem holComp_eq {α β γ : Type} (f : β → γ) (g : α → β) (x : α) :
    holComp f g x = f (g x) := rfl
@[simp] theorem holId_eq {α : Type} (x : α) : holId x = x := rfl
@[simp] theorem holKBind_eq {α β : Type} (x : α) (y : β) : holKBind x y = x := rfl

@[simp] theorem holFunUpd_eq {α β : Type} (f : α → β) (a : α) (b : β) :
    holFunUpd f a b = Function.update f a b := by
  funext x
  simp [holFunUpd, Function.update]

@[simp] theorem holCaseProd_eq {α β γ : Type} (f : α → β → γ) (p : α × β) :
    holCaseProd f p = f p.1 p.2 := by
  cases p; rfl

@[simp] theorem holCaseOption_none {α β : Type} (n : β) (s : α → β) :
    holCaseOption n s none = n := rfl
@[simp] theorem holCaseOption_some {α β : Type} (n : β) (s : α → β) (a : α) :
    holCaseOption n s (some a) = s a := rfl

@[simp] theorem holCaseSum_inl {α β γ : Type} (f : α → γ) (g : β → γ) (a : α) :
    holCaseSum f g (.inl a) = f a := rfl
@[simp] theorem holCaseSum_inr {α β γ : Type} (f : α → γ) (g : β → γ) (b : β) :
    holCaseSum f g (.inr b) = g b := rfl

@[simp] theorem holCaseBool_true {α : Type} (t f : α) : holCaseBool t f true = t := rfl
@[simp] theorem holCaseBool_false {α : Type} (t f : α) : holCaseBool t f false = f := rfl

@[simp] theorem holCaseList_nil {α β : Type} (n : β) (c : α → List α → β) :
    holCaseList n c [] = n := rfl
@[simp] theorem holCaseList_cons {α β : Type} (n : β) (c : α → List α → β) (x : α) (xs : List α) :
    holCaseList n c (x :: xs) = c x xs := rfl

@[simp] theorem holMember_eq_true {α : Type} (x : α) (S : Set α) :
    holMember x S = true ↔ x ∈ S := by
  simp [holMember]

@[simp] theorem holCollect_eq {α : Type} (P : α → Bool) :
    holCollect P = {x | P x = true} := rfl

@[simp] theorem holInsert_eq {α : Type} (x : α) (S : Set α) :
    holInsert x S = insert x S := rfl

@[simp] theorem holImage_eq {α β : Type} (f : α → β) (S : Set α) :
    holImage f S = f '' S := rfl

@[simp] theorem holLt_eq_true {α : Type} [HolOrd α] (a b : α) :
    holLt a b = true ↔ HolOrd.ltVal a b := by
  simp [holLt]

@[simp] theorem holLe_eq_true {α : Type} [HolOrd α] (a b : α) :
    holLe a b = true ↔ HolOrd.leVal a b := by
  simp [holLe]

@[simp] theorem holDvd_nat_eq_true (a b : Nat) : holDvd a b = true ↔ a ∣ b := by
  simp [holDvd, HolDvd.dvdVal]

@[simp] theorem holDvd_int_eq_true (a b : Int) : holDvd a b = true ↔ a ∣ b := by
  simp [holDvd, HolDvd.dvdVal]

@[simp] theorem holListSet_eq {α : Type} (xs : List α) : holListSet xs = {x | x ∈ xs} := rfl
@[simp] theorem holListMap_eq {α β : Type} (f : α → β) (xs : List α) :
    holListMap f xs = xs.map f := rfl
@[simp] theorem holListAppend_eq {α : Type} (xs ys : List α) :
    holListAppend xs ys = xs ++ ys := rfl
@[simp] theorem holListTake_eq {α : Type} (n : Nat) (xs : List α) :
    holListTake n xs = xs.take n := rfl
@[simp] theorem holListDrop_eq {α : Type} (n : Nat) (xs : List α) :
    holListDrop n xs = xs.drop n := rfl
@[simp] theorem holListFilter_eq {α : Type} (P : α → Bool) (xs : List α) :
    holListFilter P xs = xs.filter P := rfl
@[simp] theorem holListRev_eq {α : Type} (xs : List α) : holListRev xs = xs.reverse := rfl
@[simp] theorem holListZip_eq {α β : Type} (xs : List α) (ys : List β) :
    holListZip xs ys = xs.zip ys := rfl
@[simp] theorem holListReplicate_eq {α : Type} (n : Nat) (x : α) :
    holListReplicate n x = List.replicate n x := rfl
@[simp] theorem holListUpdate_eq {α : Type} (xs : List α) (i : Nat) (v : α) :
    holListUpdate xs i v = xs.set i v := rfl
@[simp] theorem holListButlast_eq {α : Type} (xs : List α) :
    holButlast xs = xs.dropLast := rfl
@[simp] theorem holSize_list {α : Type} (xs : List α) : holSize xs = xs.length := rfl
@[simp] theorem holSize_fin {n : Nat} (x : Fin n) : holSize x = x.val := rfl
@[simp] theorem holSize_bv {w : Nat} (x : BitVec w) : holSize x = w := rfl
@[simp] theorem holSize_nat (n : Nat) : holSize n = n := rfl

/-! ## Relations on `Option`, `Sum`/`Except`, `Prod`, `List`, `Set` -/

def OptRel {αH αL : Type} (Ra : αH → αL → Prop) : Option αH → Option αL → Prop
  | none, none => True
  | some aH, some aL => Ra aH aL
  | _, _ => False

def SumExceptRel {εH εL αH αL : Type} (Re : εH → εL → Prop) (Ra : αH → αL → Prop) :
    Sum εH αH → Except εL αL → Prop
  | .inl eH, .error eL => Re eH eL
  | .inr aH, .ok aL => Ra aH aL
  | _, _ => False

def ProdRel {αH αL βH βL : Type} (Ra : αH → αL → Prop) (Rb : βH → βL → Prop) :
    αH × βH → αL × βL → Prop :=
  fun p q => Ra p.1 q.1 ∧ Rb p.2 q.2

def SetRel {αH αL : Type} (Ra : αH → αL → Prop) (SH : Set αH) (SL : Set αL) : Prop :=
  (∀ aH ∈ SH, ∃ aL ∈ SL, Ra aH aL) ∧ (∀ aL ∈ SL, ∃ aH ∈ SH, Ra aH aL)

inductive ListRel {αH αL : Type} (Ra : αH → αL → Prop) : List αH → List αL → Prop
  | nil : ListRel Ra [] []
  | cons {aH aL asH asL} : Ra aH aL → ListRel Ra asH asL → ListRel Ra (aH :: asH) (aL :: asL)

/-- Functional relation induced by an embedding `f : αH → αL`. -/
abbrev FunRel {αH αL : Type} (f : αH → αL) : αH → αL → Prop :=
  fun aH aL => aL = f aH

theorem optRel_funRel {αH αL : Type} (f : αH → αL) (oH : Option αH) (oL : Option αL) :
    OptRel (FunRel f) oH oL ↔ oL = oH.map f := by
  cases oH <;> cases oL <;> simp [OptRel, FunRel]

theorem listRel_funRel {αH αL : Type} (f : αH → αL) (xsH : List αH) (xsL : List αL) :
    ListRel (FunRel f) xsH xsL ↔ xsL = xsH.map f := by
  induction xsH generalizing xsL with
  | nil =>
    cases xsL with
    | nil => simp [ListRel.nil]
    | cons _ _ => constructor <;> (intro h; cases h)
  | cons x xs ih =>
    cases xsL with
    | nil => constructor <;> (intro h; cases h)
    | cons y ys =>
      constructor
      · intro h; cases h with | cons h1 h2 => simp [FunRel] at h1; rw [h1, (ih ys).mp h2]; rfl
      · intro h; simp only [List.map_cons, List.cons.injEq] at h
        exact ListRel.cons h.1 ((ih ys).mpr h.2)

theorem listRel_eq {α : Type} (xs : List α) : ListRel Eq xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

theorem setRel_funRel {αH αL : Type} (f : αH → αL) (SH : Set αH) :
    SetRel (FunRel f) SH (f '' SH) := by
  constructor
  · intro aH ha; exact ⟨f aH, ⟨aH, ha, rfl⟩, rfl⟩
  · rintro aL ⟨aH, ha, rfl⟩; exact ⟨aH, ha, rfl⟩

theorem setRel_eq {α : Type} (S : Set α) : SetRel Eq S S := by
  constructor
  · intro a ha; exact ⟨a, ha, rfl⟩
  · intro a ha; exact ⟨a, ha, rfl⟩

/-! ## Exact Bidirectional Monad Bisimulation `MRel`, `MRelE`, `LookupRel` -/

/-- Exact bidirectional bisimulation between Isabelle `HolNonDet` (Bool fail flag)
and Lean `Fl4Spec.NonDet` (Prop fail flag). -/
def MRel {σH σL αH αL : Type}
    (Rs : σH → σL → Prop) (Ra : αH → αL → Prop)
    (mH : HolNonDet σH αH) (mL : NonDet σL αL) : Prop :=
  ∀ sH sL, Rs sH sL →
    ((mH sH).2 = true ↔ (mL sL).2) ∧
    (∀ aH sH', (aH, sH') ∈ (mH sH).1 → ∃ aL sL', (aL, sL') ∈ (mL sL).1 ∧ Ra aH aL ∧ Rs sH' sL') ∧
    (∀ aL sL', (aL, sL') ∈ (mL sL).1 → ∃ aH sH', (aH, sH') ∈ (mH sH).1 ∧ Ra aH aL ∧ Rs sH' sL')

/-- Exact bidirectional bisimulation for the exception monad. -/
def MRelE {σH σL εH εL αH αL : Type}
    (Rs : σH → σL → Prop) (Re : εH → εL → Prop) (Ra : αH → αL → Prop)
    (mH : HolNonDet σH (Sum εH αH)) (mL : NonDetE σL εL αL) : Prop :=
  MRel Rs (SumExceptRel Re Ra) mH (ExceptT.run mL)

/-- Exact relation for `Reader_Option_Monad` lookups. -/
def LookupRel {σH σL αH αL : Type} (Rs : σH → σL → Prop) (Ra : αH → αL → Prop)
    (fH : HolLookup σH αH) (fL : σL → Option αL) : Prop :=
  ∀ sH sL, Rs sH sL → OptRel Ra (fH sH) (fL sL)

/-! ### Strengthening / Weakening -/

theorem mrel_mono {σH σL αH αL : Type}
    {Rs Rs' : σH → σL → Prop} {Ra Ra' : αH → αL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    (h : MRel Rs Ra mH mL)
    (hpre : ∀ sH sL, Rs' sH sL → Rs sH sL)
    (hpostS : ∀ sH sL, Rs sH sL → Rs' sH sL)
    (hpostA : ∀ aH aL, Ra aH aL → Ra' aH aL) :
    MRel Rs' Ra' mH mL := by
  intro sH sL hs
  obtain ⟨hf, h1, h2⟩ := h sH sL (hpre sH sL hs)
  refine ⟨hf, ?_, ?_⟩
  · intro aH sH' hm
    obtain ⟨aL, sL', hm', ha, hs'⟩ := h1 aH sH' hm
    exact ⟨aL, sL', hm', hpostA aH aL ha, hpostS sH' sL' hs'⟩
  · intro aL sL' hm
    obtain ⟨aH, sH', hm', ha, hs'⟩ := h2 aL sL' hm
    exact ⟨aH, sH', hm', hpostA aH aL ha, hpostS sH' sL' hs'⟩

theorem mrel_conseq_res {σH σL αH αL : Type}
    {Rs : σH → σL → Prop} {Ra Ra' : αH → αL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    (h : MRel Rs Ra mH mL) (hpostA : ∀ aH aL, Ra aH aL → Ra' aH aL) :
    MRel Rs Ra' mH mL :=
  mrel_mono h (fun _ _ h => h) (fun _ _ h => h) hpostA

theorem mrel_weaken_pre {σH σL αH αL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    (h : ∀ sH sL, Rs sH sL →
      ((mH sH).2 = true ↔ (mL sL).2) ∧
      (∀ aH sH', (aH, sH') ∈ (mH sH).1 → ∃ aL sL', (aL, sL') ∈ (mL sL).1 ∧ Ra aH aL ∧ Rs sH' sL') ∧
      (∀ aL sL', (aL, sL') ∈ (mL sL).1 → ∃ aH sH', (aH, sH') ∈ (mH sH).1 ∧ Ra aH aL ∧ Rs sH' sL')) :
    MRel Rs Ra mH mL := h

/-! ### Nondet_Monad compositional rules -/

theorem mrel_return {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {aH : αH} {aL : αL} (ha : Ra aH aL) :
    MRel Rs Ra (holReturn aH) (NonDet.pure aL) := by
  intro sH sL hs
  refine ⟨by simp [holReturn, NonDet.pure], ?_, ?_⟩
  · intro xH sH' hmem
    simp [holReturn] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨aL, sL, by simp [NonDet.pure], ha, hs⟩
  · intro xL sL' hmem
    simp [NonDet.pure] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨aH, sH, by simp [holReturn], ha, hs⟩

theorem mrel_pure {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {aH : αH} {aL : αL} (ha : Ra aH aL) :
    MRel Rs Ra (holReturn aH) (pure aL) :=
  mrel_return ha

theorem mrel_bind {σH σL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    {fH : αH → HolNonDet σH βH} {fL : αL → NonDet σL βL}
    (hm : MRel Rs Ra mH mL)
    (hf : ∀ aH aL, Ra aH aL → MRel Rs Rb (fH aH) (fL aL)) :
    MRel Rs Rb (holBind mH fH) (NonDet.bind mL fL) := by
  intro sH sL hs
  obtain ⟨hmf, hm1, hm2⟩ := hm sH sL hs
  refine ⟨?_, ?_, ?_⟩
  · simp only [holBind, NonDet.bind, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨⟨aH, sH'⟩, hmem, hfail⟩)
      · exact Or.inl (hmf.mp h)
      · obtain ⟨aL, sL', hmemL, ha, hs'⟩ := hm1 aH sH' hmem
        exact Or.inr ⟨(aL, sL'), hmemL, (hf aH aL ha sH' sL' hs').1.mp hfail⟩
    · rintro (h | ⟨⟨aL, sL'⟩, hmem, hfail⟩)
      · exact Or.inl (hmf.mpr h)
      · obtain ⟨aH, sH', hmemH, ha, hs'⟩ := hm2 aL sL' hmem
        exact Or.inr ⟨(aH, sH'), hmemH, (hf aH aL ha sH' sL' hs').1.mpr hfail⟩
  · rintro bH sH'' ⟨⟨aH, sH'⟩, hmem1, hmem2⟩
    obtain ⟨aL, sL', hmem1L, ha, hs'⟩ := hm1 aH sH' hmem1
    obtain ⟨bL, sL'', hmem2L, hb, hs''⟩ := (hf aH aL ha sH' sL' hs').2.1 bH sH'' hmem2
    exact ⟨bL, sL'', ⟨(aL, sL'), hmem1L, hmem2L⟩, hb, hs''⟩
  · rintro bL sL'' ⟨⟨aL, sL'⟩, hmem1, hmem2⟩
    obtain ⟨aH, sH', hmem1H, ha, hs'⟩ := hm2 aL sL' hmem1
    obtain ⟨bH, sH'', hmem2H, hb, hs''⟩ := (hf aH aL ha sH' sL' hs').2.2 bL sL'' hmem2
    exact ⟨bH, sH'', ⟨(aH, sH'), hmem1H, hmem2H⟩, hb, hs''⟩

theorem mrel_kbind {σH σL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    {gH : HolNonDet σH βH} {gL : NonDet σL βL}
    (hm : MRel Rs Ra mH mL) (hg : MRel Rs Rb gH gL) :
    MRel Rs Rb (holBind mH (holKBind gH)) (NonDet.bind mL fun _ => gL) :=
  mrel_bind hm fun _ _ _ => hg

theorem mrel_get {σH σL : Type} {Rs : σH → σL → Prop} :
    MRel Rs Rs holGet NonDet.get := by
  intro sH sL hs
  refine ⟨by simp [holGet, NonDet.get], ?_, ?_⟩
  · intro xH sH' hmem
    simp [holGet] at hmem; rcases hmem with ⟨rfl, rfl⟩
    exact ⟨sL, sL, by simp [NonDet.get], hs, hs⟩
  · intro xL sL' hmem
    simp [NonDet.get] at hmem; rcases hmem with ⟨rfl, rfl⟩
    exact ⟨sH, sH, by simp [holGet], hs, hs⟩

theorem mrel_put {σH σL : Type} {Rs : σH → σL → Prop} {tH : σH} {tL : σL} (ht : Rs tH tL) :
    MRel Rs Eq (holPut tH) (NonDet.put tL) := by
  intro sH sL _
  refine ⟨by simp [holPut, NonDet.put], ?_, ?_⟩
  · intro xH sH' hmem
    simp [holPut] at hmem; rcases hmem with ⟨rfl, rfl⟩
    exact ⟨(), tL, by simp [NonDet.put], rfl, ht⟩
  · intro xL sL' hmem
    simp [NonDet.put] at hmem; rcases hmem with ⟨rfl, rfl⟩
    exact ⟨(), tH, by simp [holPut], rfl, ht⟩

theorem mrel_gets {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {fH : σH → αH} {fL : σL → αL} (hf : ∀ sH sL, Rs sH sL → Ra (fH sH) (fL sL)) :
    MRel Rs Ra (holGets fH) (NonDet.gets fL) := by
  intro sH sL hs
  refine ⟨by simp [holGets, NonDet.gets], ?_, ?_⟩
  · intro aH sH' hmem
    simp [holGets] at hmem; rcases hmem with ⟨rfl, rfl⟩
    exact ⟨fL sL, sL, by simp [NonDet.gets], hf _ _ hs, hs⟩
  · intro aL sL' hmem
    simp [NonDet.gets] at hmem; rcases hmem with ⟨rfl, rfl⟩
    exact ⟨fH sH, sH, by simp [holGets], hf _ _ hs, hs⟩

theorem mrel_modify {σH σL : Type} {Rs : σH → σL → Prop}
    {fH : σH → σH} {fL : σL → σL} (hf : ∀ sH sL, Rs sH sL → Rs (fH sH) (fL sL)) :
    MRel Rs Eq (holModify fH) (NonDet.modify fL) := by
  intro sH sL hs
  refine ⟨by simp [holModify, NonDet.modify], ?_, ?_⟩
  · intro aH sH' hmem
    simp [holModify] at hmem; rcases hmem with ⟨rfl, rfl⟩
    exact ⟨(), fL sL, by simp [NonDet.modify], rfl, hf sH sL hs⟩
  · intro aL sL' hmem
    simp [NonDet.modify] at hmem; rcases hmem with ⟨rfl, rfl⟩
    exact ⟨(), fH sH, by simp [holModify], rfl, hf sH sL hs⟩

theorem mrel_fail {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} :
    MRel Rs Ra (holFail : HolNonDet σH αH) (NonDet.fail : NonDet σL αL) := by
  intro sH sL _
  simp [holFail, NonDet.fail]

theorem mrel_assert {σH σL : Type} {Rs : σH → σL → Prop} {b : Bool} {P : Prop} (h : b = true ↔ P) :
    MRel Rs Eq (holAssert b) (NonDet.assert P) := by
  intro sH sL hs
  refine ⟨by cases b <;> simp [holAssert, NonDet.assert] at h ⊢ <;> tauto, ?_, ?_⟩
  · rintro aH sH' ⟨hb, heq⟩
    injection heq with h1 h2; subst h1; subst h2
    exact ⟨(), sL, ⟨h.mp hb, rfl⟩, rfl, hs⟩
  · rintro aL sL' ⟨hp, heq⟩
    injection heq with h1 h2; subst h1; subst h2
    exact ⟨(), sH, ⟨h.mpr hp, rfl⟩, rfl, hs⟩

theorem mrel_stateAssert {σH σL : Type} {Rs : σH → σL → Prop}
    {PH : σH → Bool} {PL : σL → Prop} (h : ∀ sH sL, Rs sH sL → (PH sH = true ↔ PL sL)) :
    MRel Rs Eq (holStateAssert PH) (NonDet.stateAssert PL) := by
  intro sH sL hs
  exact mrel_assert (h sH sL hs) sH sL hs

theorem mrel_assertOpt {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {oH : Option αH} {oL : Option αL} (ho : OptRel Ra oH oL) :
    MRel Rs Ra (holAssertOpt oH) (NonDet.assertOpt oL) := by
  cases oH <;> cases oL <;> simp [OptRel] at ho
  · exact mrel_fail
  · exact mrel_return ho

theorem mrel_getsThe {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {fH : σH → Option αH} {fL : σL → Option αL} (hf : LookupRel Rs Ra fH fL) :
    MRel Rs Ra (holGetsThe fH) (NonDet.getsThe fL) := by
  intro sH sL hs
  exact mrel_assertOpt (hf sH sL hs) sH sL hs

theorem mrel_getsMap {σH σL γH γL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {fH : σH → γH → Option αH} {fL : σL → γL → Option αL} {pH : γH} {pL : γL}
    (hf : ∀ sH sL, Rs sH sL → OptRel Ra (fH sH pH) (fL sL pL)) :
    MRel Rs Ra (holGetsMap fH pH) (NonDet.getsMap fL pL) := by
  unfold holGetsMap NonDet.getsMap
  intro sH sL hs
  have h1 := mrel_assertOpt (Rs := Rs) (hf sH sL hs) sH sL hs
  simpa [holBind, NonDet.bind, holGets, NonDet.gets] using h1

theorem mrel_select {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {SH : Set αH} {SL : Set αL} (hS : SetRel Ra SH SL) :
    MRel Rs Ra (holSelect SH) (NonDet.select SL) := by
  intro sH sL hs
  refine ⟨by simp [holSelect, NonDet.select], ?_, ?_⟩
  · rintro aH sH' ⟨ha, rfl⟩
    obtain ⟨aL, haL, hrel⟩ := hS.1 aH ha
    exact ⟨aL, sL, ⟨haL, rfl⟩, hrel, hs⟩
  · rintro aL sL' ⟨ha, rfl⟩
    obtain ⟨aH, haH, hrel⟩ := hS.2 aL ha
    exact ⟨aH, sH, ⟨haH, rfl⟩, hrel, hs⟩

theorem mrel_selectF {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {SH : Set αH × Bool} {SL : Set αL × Prop}
    (hfail : SH.2 = true ↔ SL.2) (hset : SetRel Ra SH.1 SL.1) :
    MRel Rs Ra (holSelectF SH) (NonDet.selectF SL) := by
  intro sH sL hs
  refine ⟨hfail, ?_, ?_⟩
  · rintro aH sH' ⟨ha, rfl⟩
    obtain ⟨aL, haL, hrel⟩ := hset.1 aH ha
    exact ⟨aL, sL, ⟨haL, rfl⟩, hrel, hs⟩
  · rintro aL sL' ⟨ha, rfl⟩
    obtain ⟨aH, haH, hrel⟩ := hset.2 aL ha
    exact ⟨aH, sH, ⟨haH, rfl⟩, hrel, hs⟩

theorem mrel_when {σH σL : Type} {Rs : σH → σL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P)
    {mH : HolNonDet σH Unit} {mL : NonDet σL Unit}
    (hm : P → MRel Rs Eq mH mL) :
    MRel Rs Eq (holWhen b mH) (NonDet.when P mL) := by
  unfold holWhen NonDet.when
  by_cases hp : P
  · have hb : b = true := h.mpr hp
    simp [hp, hb]
    exact hm hp
  · have hb : b ≠ true := fun h1 => hp (h.mp h1)
    simp [hp, hb]
    exact mrel_return rfl

theorem mrel_unless {σH σL : Type} {Rs : σH → σL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P)
    {mH : HolNonDet σH Unit} {mL : NonDet σL Unit}
    (hm : ¬P → MRel Rs Eq mH mL) :
    MRel Rs Eq (holUnless b mH) (NonDet.unless P mL) := by
  unfold holUnless NonDet.unless
  by_cases hp : P
  · have hb : b = true := h.mpr hp
    simp [hp, hb]
    exact mrel_return rfl
  · have hb : b ≠ true := fun h1 => hp (h.mp h1)
    simp [hp, hb]
    exact hm hp

theorem mrel_if {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P)
    {tH eH : HolNonDet σH αH} {tL eL : NonDet σL αL}
    (ht : P → MRel Rs Ra tH tL) (he : ¬P → MRel Rs Ra eH eL) :
    MRel Rs Ra (holIf b tH eH) (if P then tL else eL) := by
  by_cases hp : P
  · have hb : b = true := h.mpr hp
    simp [hb, hp]; exact ht hp
  · have hb : b = false := by cases b <;> simp_all
    simp [hb, hp]; exact he hp

theorem mrel_liftM {σH σL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {fH : αH → βH} {fL : αL → βL} {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    (hf : ∀ aH aL, Ra aH aL → Rb (fH aH) (fL aL)) (hm : MRel Rs Ra mH mL) :
    MRel Rs Rb (holLiftM fH mH) (NonDet.liftM fL mL) :=
  mrel_bind hm fun aH aL ha => mrel_return (hf aH aL ha)

theorem mrel_maybeM {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {fH : αH → HolNonDet σH Unit} {fL : αL → NonDet σL Unit}
    {oH : Option αH} {oL : Option αL}
    (hf : ∀ aH aL, Ra aH aL → MRel Rs Eq (fH aH) (fL aL)) (ho : OptRel Ra oH oL) :
    MRel Rs Eq (holMaybeM fH oH) (NonDet.maybeM fL oL) := by
  cases oH <;> cases oL <;> simp [OptRel] at ho
  · exact mrel_return rfl
  · exact hf _ _ ho

theorem mrel_mapM {σH σL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {fH : αH → HolNonDet σH βH} {fL : αL → NonDet σL βL}
    (hf : ∀ aH aL, Ra aH aL → MRel Rs Rb (fH aH) (fL aL))
    {xsH : List αH} {xsL : List αL} (hxs : ListRel Ra xsH xsL) :
    MRel Rs (ListRel Rb) (holMapM fH xsH) (NonDet.mapM fL xsL) := by
  induction hxs with
  | nil => exact mrel_return ListRel.nil
  | @cons aH aL asH asL ha _ ih =>
    unfold holMapM NonDet.mapM
    exact mrel_bind (hf aH aL ha) fun bH bL hb =>
      mrel_bind ih fun bsH bsL hbs =>
        mrel_return (ListRel.cons hb hbs)

theorem mrel_mapMx {σH σL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {fH : αH → HolNonDet σH βH} {fL : αL → NonDet σL βL}
    (hf : ∀ aH aL, Ra aH aL → MRel Rs Rb (fH aH) (fL aL))
    {xsH : List αH} {xsL : List αL} (hxs : ListRel Ra xsH xsL) :
    MRel Rs Eq (holMapMx fH xsH) (NonDet.mapMx fL xsL) := by
  induction hxs with
  | nil => exact mrel_return rfl
  | @cons aH aL asH asL ha _ ih =>
    unfold holMapMx NonDet.mapMx
    exact mrel_bind (hf aH aL ha) fun _ _ _ => ih

theorem mrel_zipWithM {σH σL αH αL βH βL γH γL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop} {Rc : γH → γL → Prop}
    {fH : αH → βH → HolNonDet σH γH} {fL : αL → βL → NonDet σL γL}
    (hf : ∀ aH aL, Ra aH aL → ∀ bH bL, Rb bH bL → MRel Rs Rc (fH aH bH) (fL aL bL))
    {xsH : List αH} {xsL : List αL} (hxs : ListRel Ra xsH xsL)
    {ysH : List βH} {ysL : List βL} (hys : ListRel Rb ysH ysL) :
    MRel Rs (ListRel Rc) (holZipWithM fH xsH ysH) (NonDet.zipWithM fL xsL ysL) := by
  induction hxs generalizing ysH ysL with
  | nil => cases hys <;> exact mrel_return ListRel.nil
  | @cons aH aL asH asL ha _ ih =>
    cases hys with
    | nil => exact mrel_return ListRel.nil
    | @cons bH bL bsH bsL hb hbs =>
      unfold holZipWithM NonDet.zipWithM
      exact mrel_bind (hf aH aL ha bH bL hb) fun cH cL hc =>
        mrel_bind (ih hbs) fun csH csL hcs =>
          mrel_return (ListRel.cons hc hcs)

theorem mrel_zipWithMx {σH σL αH αL βH βL γH γL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop} {Rc : γH → γL → Prop}
    {fH : αH → βH → HolNonDet σH γH} {fL : αL → βL → NonDet σL γL}
    (hf : ∀ aH aL, Ra aH aL → ∀ bH bL, Rb bH bL → MRel Rs Rc (fH aH bH) (fL aL bL))
    {xsH : List αH} {xsL : List αL} (hxs : ListRel Ra xsH xsL)
    {ysH : List βH} {ysL : List βL} (hys : ListRel Rb ysH ysL) :
    MRel Rs Eq (holZipWithMx fH xsH ysH) (NonDet.zipWithMx fL xsL ysL) := by
  induction hxs generalizing ysH ysL with
  | nil => cases hys <;> exact mrel_return rfl
  | @cons aH aL asH asL ha _ ih =>
    cases hys with
    | nil => exact mrel_return rfl
    | @cons bH bL bsH bsL hb hbs =>
      unfold holZipWithMx NonDet.zipWithMx
      exact mrel_bind (hf aH aL ha bH bL hb) fun _ _ _ => ih hbs

theorem mrel_whileLoop {σH σL αH αL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {CH : αH → σH → Bool} {CL : αL → σL → Prop}
    {BH : αH → HolNonDet σH αH} {BL : αL → NonDet σL αL}
    (hC : ∀ rH rL, Ra rH rL → ∀ sH sL, Rs sH sL → (CH rH sH = true ↔ CL rL sL))
    (hB : ∀ rH rL, Ra rH rL → MRel Rs Ra (BH rH) (BL rL))
    {rH : αH} {rL : αL} (hr : Ra rH rL) :
    MRel Rs Ra (holWhileLoop CH BH rH) (NonDet.whileLoop CL BL rL) := by
  have hRes1 : ∀ {rH sH x}, HolWhileResults CH BH rH sH x →
      ∀ rL sL, Ra rH rL → Rs sH sL →
      ∃ rL' sL', NonDet.WhileResults CL BL rL sL (rL', sL') ∧ Ra x.1 rL' ∧ Rs x.2 sL' := by
    intro rH sH x h
    induction h with
    | @done rH sH hcf =>
      intro rL sL hr hs
      have hnc : ¬CL rL sL := fun hc => by have := (hC rH rL hr sH sL hs).mpr hc; simp [hcf] at this
      exact ⟨rL, sL, .done hnc, hr, hs⟩
    | @step rH sH rH' sH' x hct hmem _ ih =>
      intro rL sL hr hs
      have hcL : CL rL sL := (hC rH rL hr sH sL hs).mp hct
      obtain ⟨rL', sL', hmemL, hr', hs'⟩ := (hB rH rL hr sH sL hs).2.1 rH' sH' hmem
      obtain ⟨rL'', sL'', hres, ha'', hs''⟩ := ih rL' sL' hr' hs'
      exact ⟨rL'', sL'', .step hcL hmemL hres, ha'', hs''⟩
  have hRes2 : ∀ {rL sL x}, NonDet.WhileResults CL BL rL sL x →
      ∀ rH sH, Ra rH rL → Rs sH sL →
      ∃ rH' sH', HolWhileResults CH BH rH sH (rH', sH') ∧ Ra rH' x.1 ∧ Rs sH' x.2 := by
    intro rL sL x h
    induction h with
    | @done rL sL hnc =>
      intro rH sH hr hs
      have hcf : CH rH sH = false := by
        cases hc : CH rH sH
        · rfl
        · exfalso; exact hnc ((hC rH rL hr sH sL hs).mp hc)
      exact ⟨rH, sH, .done hcf, hr, hs⟩
    | @step rL sL rL' sL' x hcL hmem _ ih =>
      intro rH sH hr hs
      have hct : CH rH sH = true := (hC rH rL hr sH sL hs).mpr hcL
      obtain ⟨rH', sH', hmemH, hr', hs'⟩ := (hB rH rL hr sH sL hs).2.2 rL' sL' hmem
      obtain ⟨rH'', sH'', hres, ha'', hs''⟩ := ih rH' sH' hr' hs'
      exact ⟨rH'', sH'', .step hct hmemH hres, ha'', hs''⟩
  have hReach1 : ∀ {r0H s0H rH sH}, HolWhileReach CH BH r0H s0H rH sH →
      ∀ r0L s0L, Ra r0H r0L → Rs s0H s0L →
      ∃ rL sL, NonDet.WhileReach CL BL r0L s0L rL sL ∧ Ra rH rL ∧ Rs sH sL := by
    intro r0H s0H rH sH h
    induction h with
    | start =>
      intro r0L s0L hr0 hs0
      exact ⟨r0L, s0L, .start, hr0, hs0⟩
    | @step rH sH rH' sH' _ hct hmem ih =>
      intro r0L s0L hr0 hs0
      obtain ⟨rL, sL, hreach, hr, hs⟩ := ih r0L s0L hr0 hs0
      have hcL : CL rL sL := (hC rH rL hr sH sL hs).mp hct
      obtain ⟨rL', sL', hmemL, hr', hs'⟩ := (hB rH rL hr sH sL hs).2.1 rH' sH' hmem
      exact ⟨rL', sL', .step hreach hcL hmemL, hr', hs'⟩
  have hReach2 : ∀ {r0L s0L rL sL}, NonDet.WhileReach CL BL r0L s0L rL sL →
      ∀ r0H s0H, Ra r0H r0L → Rs s0H s0L →
      ∃ rH sH, HolWhileReach CH BH r0H s0H rH sH ∧ Ra rH rL ∧ Rs sH sL := by
    intro r0L s0L rL sL h
    induction h with
    | start =>
      intro r0H s0H hr0 hs0
      exact ⟨r0H, s0H, .start, hr0, hs0⟩
    | @step rL sL rL' sL' _ hcL hmem ih =>
      intro r0H s0H hr0 hs0
      obtain ⟨rH, sH, hreach, hr, hs⟩ := ih r0H s0H hr0 hs0
      have hct : CH rH sH = true := (hC rH rL hr sH sL hs).mpr hcL
      obtain ⟨rH', sH', hmemH, hr', hs'⟩ := (hB rH rL hr sH sL hs).2.2 rL' sL' hmem
      exact ⟨rH', sH', .step hreach hct hmemH, hr', hs'⟩
  intro sH sL hs
  refine ⟨?_, ?_, ?_⟩
  · simp only [holWhileLoop, NonDet.whileLoop, decide_eq_true_eq]
    constructor
    · rintro (⟨rH', sH', hreach, hct, hfail⟩ | ⟨fH, hf0, hfstep⟩)
      · obtain ⟨rL', sL', hreachL, hr', hs'⟩ := hReach1 hreach rL sL hr hs
        exact Or.inl ⟨rL', sL', hreachL, (hC rH' rL' hr' sH' sL' hs').mp hct,
          (hB rH' rL' hr' sH' sL' hs').1.mp hfail⟩
      · -- Build matching infinite sequence fL by dependent recursion on Nat
        let stepL : ∀ n, {p : αL × σL // Ra (fH n).1 p.1 ∧ Rs (fH n).2 p.2} :=
          Nat.rec
            ⟨(rL, sL), by rw [hf0]; exact ⟨hr, hs⟩⟩
            (fun n ih =>
              let h1 := hfstep n
              let ex := (hB (fH n).1 ih.1.1 ih.2.1 (fH n).2 ih.1.2 ih.2.2).2.1
                (fH (n + 1)).1 (fH (n + 1)).2 h1.2
              ⟨(Classical.choose ex, Classical.choose (Classical.choose_spec ex)),
               (Classical.choose_spec (Classical.choose_spec ex)).2⟩)
        refine Or.inr ⟨fun n => (stepL n).1, rfl, fun n => ?_⟩
        have h1 := hfstep n
        refine ⟨(hC (fH n).1 (stepL n).1.1 (stepL n).2.1 (fH n).2 (stepL n).1.2 (stepL n).2.2).mp h1.1, ?_⟩
        exact (Classical.choose_spec (Classical.choose_spec
          ((hB (fH n).1 (stepL n).1.1 (stepL n).2.1 (fH n).2 (stepL n).1.2 (stepL n).2.2).2.1
            (fH (n + 1)).1 (fH (n + 1)).2 h1.2))).1
    · rintro (⟨rL', sL', hreach, hcL, hfail⟩ | ⟨fL, hf0, hfstep⟩)
      · obtain ⟨rH', sH', hreachH, hr', hs'⟩ := hReach2 hreach rH sH hr hs
        exact Or.inl ⟨rH', sH', hreachH, (hC rH' rL' hr' sH' sL' hs').mpr hcL,
          (hB rH' rL' hr' sH' sL' hs').1.mpr hfail⟩
      · let stepH : ∀ n, {p : αH × σH // Ra p.1 (fL n).1 ∧ Rs p.2 (fL n).2} :=
          Nat.rec
            ⟨(rH, sH), by rw [hf0]; exact ⟨hr, hs⟩⟩
            (fun n ih =>
              let h1 := hfstep n
              let ex := (hB ih.1.1 (fL n).1 ih.2.1 ih.1.2 (fL n).2 ih.2.2).2.2
                (fL (n + 1)).1 (fL (n + 1)).2 h1.2
              ⟨(Classical.choose ex, Classical.choose (Classical.choose_spec ex)),
               (Classical.choose_spec (Classical.choose_spec ex)).2⟩)
        refine Or.inr ⟨fun n => (stepH n).1, rfl, fun n => ?_⟩
        have h1 := hfstep n
        refine ⟨(hC (stepH n).1.1 (fL n).1 (stepH n).2.1 (stepH n).1.2 (fL n).2 (stepH n).2.2).mpr h1.1, ?_⟩
        exact (Classical.choose_spec (Classical.choose_spec
          ((hB (stepH n).1.1 (fL n).1 (stepH n).2.1 (stepH n).1.2 (fL n).2 (stepH n).2.2).2.2
            (fL (n + 1)).1 (fL (n + 1)).2 h1.2))).1
  · intro aH sH' hmem
    exact hRes1 hmem rL sL hr hs
  · intro aL sL' hmem
    exact hRes2 hmem rH sH hr hs

/-! ### Exception monad (`MRelE`) compositional rules -/

theorem mrele_returnOk {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {aH : αH} {aL : αL} (ha : Ra aH aL) :
    MRelE Rs Re Ra (holReturnOk aH) (NonDetE.returnOk aL) :=
  mrel_return (Ra := SumExceptRel Re Ra) ha

theorem mrele_pure {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {aH : αH} {aL : αL} (ha : Ra aH aL) :
    MRelE Rs Re Ra (holReturnOk aH) (pure aL) :=
  mrel_return (Ra := SumExceptRel Re Ra) ha

theorem mrele_throwError {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {eH : εH} {eL : εL} (he : Re eH eL) :
    MRelE Rs Re Ra (holThrowError eH) (NonDetE.throwError eL) :=
  mrel_return (Ra := SumExceptRel Re Ra) he

theorem mrele_throw {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {eH : εH} {eL : εL} (he : Re eH eL) :
    MRelE Rs Re Ra (holThrowError eH) (throw eL) :=
  mrel_return (Ra := SumExceptRel Re Ra) he

theorem mrele_liftE {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    (hm : MRel Rs Ra mH mL) :
    MRelE Rs Re Ra (holLiftE mH) (NonDetE.liftE mL) := by
  unfold MRelE holLiftE holLiftM NonDetE.liftE ExceptT.lift ExceptT.mk
  exact mrel_bind hm fun aH aL ha => mrel_return (Ra := SumExceptRel Re Ra) ha

theorem mrele_bindE {σH σL εH εL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {fH : αH → HolNonDet σH (Sum εH βH)} {fL : αL → NonDetE σL εL βL}
    (hm : MRelE Rs Re Ra mH mL)
    (hf : ∀ aH aL, Ra aH aL → MRelE Rs Re Rb (fH aH) (fL aL)) :
    MRelE Rs Re Rb (holBindE mH fH) (mL >>= fL) := by
  unfold MRelE holBindE
  have hrun : ExceptT.run (mL >>= fL) = NonDet.bind (ExceptT.run mL) (ExceptT.bindCont fL) := rfl
  rw [hrun]
  exact mrel_bind hm fun xH xL hx => by
    cases xH <;> cases xL <;> simp [SumExceptRel] at hx
    · exact mrel_return (Ra := SumExceptRel Re Rb) hx
    · exact hf _ _ hx

theorem mrele_kbindE {σH σL εH εL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {gH : HolNonDet σH (Sum εH βH)} {gL : NonDetE σL εL βL}
    (hm : MRelE Rs Re Ra mH mL) (hg : MRelE Rs Re Rb gH gL) :
    MRelE Rs Re Rb (holBindE mH (holKBind gH)) (mL >>= fun _ => gL) :=
  mrele_bindE hm fun _ _ _ => hg

theorem mrele_whenE {σH σL εH εL : Type} {Rs : σH → σL → Prop} {Re : εH → εL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P)
    {mH : HolNonDet σH (Sum εH Unit)} {mL : NonDetE σL εL Unit}
    (hm : P → MRelE Rs Re Eq mH mL) :
    MRelE Rs Re Eq (holWhenE b mH) (NonDetE.whenE P mL) := by
  unfold holWhenE NonDetE.whenE
  by_cases hp : P
  · have hb : b = true := h.mpr hp
    simp [hp, hb]; exact hm hp
  · have hb : b ≠ true := fun h1 => hp (h.mp h1)
    simp [hp, hb]; exact mrele_returnOk rfl

theorem mrele_unlessE {σH σL εH εL : Type} {Rs : σH → σL → Prop} {Re : εH → εL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P)
    {mH : HolNonDet σH (Sum εH Unit)} {mL : NonDetE σL εL Unit}
    (hm : ¬P → MRelE Rs Re Eq mH mL) :
    MRelE Rs Re Eq (holUnlessE b mH) (NonDetE.unlessE P mL) := by
  unfold holUnlessE NonDetE.unlessE
  by_cases hp : P
  · have hb : b = true := h.mpr hp
    simp [hp, hb]; exact mrele_returnOk rfl
  · have hb : b ≠ true := fun h1 => hp (h.mp h1)
    simp [hp, hb]; exact hm hp

theorem mrele_assertE {σH σL εH εL : Type} {Rs : σH → σL → Prop} {Re : εH → εL → Prop}
    {b : Bool} {P : Prop} (h : b = true ↔ P) :
    MRelE Rs Re Eq (holAssertE b) (NonDetE.assertE P) :=
  mrele_liftE (mrel_assert h)

theorem mrele_throwOpt {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {eH : εH} {eL : εL} (he : Re eH eL)
    {oH : Option αH} {oL : Option αL} (ho : OptRel Ra oH oL) :
    MRelE Rs Re Ra (holThrowOpt eH oH) (NonDetE.throwOpt eL oL) := by
  cases oH <;> cases oL <;> simp [OptRel] at ho
  · exact mrele_throwError he
  · exact mrele_returnOk ho

theorem mrele_catch {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {hH : εH → HolNonDet σH αH} {hL : εL → NonDet σL αL}
    (hm : MRelE Rs Re Ra mH mL)
    (hh : ∀ eH eL, Re eH eL → MRel Rs Ra (hH eH) (hL eL)) :
    MRel Rs Ra (holCatch mH hH) (NonDetE.catch mL hL) := by
  unfold holCatch NonDetE.catch
  exact mrel_bind hm fun xH xL hx => by
    cases xH <;> cases xL <;> simp [SumExceptRel] at hx
    · exact hh _ _ hx
    · exact mrel_return hx

theorem mrele_handleE' {σH σL εH εL εH' εL' αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Re' : εH' → εL' → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {hH : εH → HolNonDet σH (Sum εH' αH)} {hL : εL → NonDetE σL εL' αL}
    (hm : MRelE Rs Re Ra mH mL)
    (hh : ∀ eH eL, Re eH eL → MRelE Rs Re' Ra (hH eH) (hL eL)) :
    MRelE Rs Re' Ra (holHandleE' mH hH) (NonDetE.handleE mL hL) := by
  unfold MRelE holHandleE' NonDetE.handleE ExceptT.mk
  exact mrel_bind hm fun xH xL hx => by
    cases xH <;> cases xL <;> simp [SumExceptRel] at hx
    · exact hh _ _ hx
    · exact mrel_return (Ra := SumExceptRel Re' Ra) hx

theorem mrele_handleE {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {hH : εH → HolNonDet σH (Sum εH αH)} {hL : εL → NonDetE σL εL αL}
    (hm : MRelE Rs Re Ra mH mL)
    (hh : ∀ eH eL, Re eH eL → MRelE Rs Re Ra (hH eH) (hL eL)) :
    MRelE Rs Re Ra (holHandleE mH hH) (NonDetE.handleE mL hL) :=
  mrele_handleE' hm hh

theorem mrele_liftME {σH σL εH εL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {fH : αH → βH} {fL : αL → βL}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    (hf : ∀ aH aL, Ra aH aL → Rb (fH aH) (fL aL)) (hm : MRelE Rs Re Ra mH mL) :
    MRelE Rs Re Rb (holLiftME fH mH) (NonDetE.liftME fL mL) :=
  mrele_bindE hm fun aH aL ha => mrele_returnOk (hf aH aL ha)

theorem mrele_mapME {σH σL εH εL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {fH : αH → HolNonDet σH (Sum εH βH)} {fL : αL → NonDetE σL εL βL}
    (hf : ∀ aH aL, Ra aH aL → MRelE Rs Re Rb (fH aH) (fL aL))
    {xsH : List αH} {xsL : List αL} (hxs : ListRel Ra xsH xsL) :
    MRelE Rs Re (ListRel Rb) (holMapME fH xsH) (NonDetE.mapME fL xsL) := by
  induction hxs with
  | nil => exact mrele_returnOk ListRel.nil
  | @cons aH aL asH asL ha _ ih =>
    unfold holMapME NonDetE.mapME
    exact mrele_bindE (hf aH aL ha) fun bH bL hb =>
      mrele_bindE ih fun bsH bsL hbs =>
        mrele_returnOk (ListRel.cons hb hbs)

theorem mrele_mapMEx {σH σL εH εL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {fH : αH → HolNonDet σH (Sum εH βH)} {fL : αL → NonDetE σL εL βL}
    (hf : ∀ aH aL, Ra aH aL → MRelE Rs Re Rb (fH aH) (fL aL))
    {xsH : List αH} {xsL : List αL} (hxs : ListRel Ra xsH xsL) :
    MRelE Rs Re Eq (holMapMEx fH xsH) (NonDetE.mapMEx fL xsL) := by
  induction hxs with
  | nil => exact mrele_returnOk rfl
  | @cons aH aL asH asL ha _ ih =>
    unfold holMapMEx NonDetE.mapMEx
    exact mrele_bindE (hf aH aL ha) fun _ _ _ => ih

theorem mrele_if {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P)
    {tH eH : HolNonDet σH (Sum εH αH)} {tL eL : NonDetE σL εL αL}
    (ht : P → MRelE Rs Re Ra tH tL) (he : ¬P → MRelE Rs Re Ra eH eL) :
    MRelE Rs Re Ra (holIf b tH eH) (if P then tL else eL) := by
  by_cases hp : P
  · have hb : b = true := h.mpr hp
    simp [hb, hp]; exact ht hp
  · have hb : b = false := by cases b <;> simp_all
    simp [hb, hp]; exact he hp

/-! ### `Reader_Option_Monad` (`LookupRel`) compositional rules -/

theorem lookup_oreturn {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {aH : αH} {aL : αL} (ha : Ra aH aL) :
    LookupRel Rs Ra (holOReturn aH) (fun _ => some aL) :=
  fun _ _ _ => ha

theorem lookup_ofail {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} :
    LookupRel Rs Ra (holOFail : HolLookup σH αH) (fun _ => (none : Option αL)) :=
  fun _ _ _ => trivial

theorem lookup_obind {σH σL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {fH : HolLookup σH αH} {fL : σL → Option αL}
    {gH : αH → HolLookup σH βH} {gL : αL → σL → Option βL}
    (hf : LookupRel Rs Ra fH fL)
    (hg : ∀ aH aL, Ra aH aL → LookupRel Rs Rb (gH aH) (gL aL)) :
    LookupRel Rs Rb (holOBind fH gH) (fun s => match fL s with | none => none | some a => gL a s) := by
  intro sH sL hs
  have h := hf sH sL hs
  unfold holOBind
  cases h1 : fH sH <;> cases h2 : fL sL <;> simp [h1, h2, OptRel] at h ⊢
  exact hg _ _ h sH sL hs

theorem lookup_oassert {σH σL : Type} {Rs : σH → σL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) :
    LookupRel Rs Eq (holOAssert b) (fun _ => if P then some () else none) := by
  intro _ _ _
  unfold holOAssert holOReturn holOFail
  by_cases hp : P
  · have hb : b = true := h.mpr hp; simp [hp, hb, OptRel]
  · have hb : b ≠ true := fun h1 => hp (h.mp h1); simp [hp, hb, OptRel]

theorem lookup_optMap {σH σL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {fH : σH → Option αH} {fL : σL → Option αL}
    {gH : αH → Option βH} {gL : αL → Option βL}
    (hf : LookupRel Rs Ra fH fL)
    (hg : ∀ aH aL, Ra aH aL → OptRel Rb (gH aH) (gL aL)) :
    LookupRel Rs Rb (holOptMap fH gH) (fun s => (fL s).bind gL) := by
  intro sH sL hs
  have h := hf sH sL hs
  unfold holOptMap
  cases h1 : fH sH <;> cases h2 : fL sL <;> simp [h1, h2, OptRel] at h ⊢
  exact hg _ _ h

/-! ## Pointwise correspondence with run-guarded continuations -/

/-- Pointwise monad relation step (used by `mrel_bind_post` to thread state postconditions). -/
def MRelStep {σH σL αH αL : Type} (Rs : σH → σL → Prop) (Ra : αH → αL → Prop)
    (rH : Set (αH × σH) × Bool) (rL : Set (αL × σL) × Prop) : Prop :=
  (rH.2 = true ↔ rL.2) ∧
  (∀ aH sH', (aH, sH') ∈ rH.1 → ∃ aL sL', (aL, sL') ∈ rL.1 ∧ Ra aH aL ∧ Rs sH' sL') ∧
  (∀ aL sL', (aL, sL') ∈ rL.1 → ∃ aH sH', (aH, sH') ∈ rH.1 ∧ Ra aH aL ∧ Rs sH' sL')

theorem mrelStep_bind_mem_both {σH σL αH αL βH βL : Type}
    {Rs Rs' : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    {fH : αH → HolNonDet σH βH} {fL : αL → NonDet σL βL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs' Ra (mH sH) (mL sL))
    (hf : ∀ aH aL, Ra aH aL → ∀ sH' sL', Rs' sH' sL' → (aH, sH') ∈ (mH sH).1 →
      (aL, sL') ∈ (mL sL).1 →
      MRelStep Rs Rb (fH aH sH') (fL aL sL')) :
    MRelStep Rs Rb (holBind mH fH sH) (NonDet.bind mL fL sL) := by
  obtain ⟨hfm, hm1, hm2⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · simp only [holBind, NonDet.bind, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨⟨aH, sH'⟩, hmem, hfail⟩)
      · exact Or.inl (hfm.mp h)
      · obtain ⟨aL, sL', hmemL, ha, hs'⟩ := hm1 aH sH' hmem
        exact Or.inr ⟨(aL, sL'), hmemL, (hf aH aL ha sH' sL' hs' hmem hmemL).1.mp hfail⟩
    · rintro (h | ⟨⟨aL, sL'⟩, hmem, hfail⟩)
      · exact Or.inl (hfm.mpr h)
      · obtain ⟨aH, sH', hmemH, ha, hs'⟩ := hm2 aL sL' hmem
        exact Or.inr ⟨(aH, sH'), hmemH, (hf aH aL ha sH' sL' hs' hmemH hmem).1.mpr hfail⟩
  · intro bH sH'' hmem
    simp only [holBind, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨⟨aH, sH'⟩, hmem1, hmem2⟩
    obtain ⟨aL, sL', hmem1L, ha, hs'⟩ := hm1 aH sH' hmem1
    obtain ⟨bL, sL'', hmem2L, hb, hs''⟩ := (hf aH aL ha sH' sL' hs' hmem1 hmem1L).2.1 bH sH'' hmem2
    exact ⟨bL, sL'', by simp only [NonDet.bind]; exact ⟨(aL, sL'), hmem1L, hmem2L⟩, hb, hs''⟩
  · intro bL sL'' hmem
    simp only [NonDet.bind] at hmem
    rcases hmem with ⟨⟨aL, sL'⟩, hmem1, hmem2⟩
    obtain ⟨aH, sH', hmem1H, ha, hs'⟩ := hm2 aL sL' hmem1
    obtain ⟨bH, sH'', hmem2H, hb, hs''⟩ := (hf aH aL ha sH' sL' hs' hmem1H hmem1).2.2 bL sL'' hmem2
    exact ⟨bH, sH'', by simp only [holBind]; exact ⟨(aH, sH'), hmem1H, hmem2H⟩, hb, hs''⟩


theorem mrelStep_bind_mem {σH σL αH αL βH βL : Type}
    {Rs Rs' : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    {fH : αH → HolNonDet σH βH} {fL : αL → NonDet σL βL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs' Ra (mH sH) (mL sL))
    (hf : ∀ aH aL, Ra aH aL → ∀ sH' sL', Rs' sH' sL' → (aH, sH') ∈ (mH sH).1 →
      MRelStep Rs Rb (fH aH sH') (fL aL sL')) :
    MRelStep Rs Rb (holBind mH fH sH) (NonDet.bind mL fL sL) :=
  mrelStep_bind_mem_both hm fun aH aL ha tH tL ht hmem _ => hf aH aL ha tH tL ht hmem


theorem nonDet_bind_gets_at {σ α β : Type} (read : σ → α) (next : α → NonDet σ β)
    (state : σ) : NonDet.bind (NonDet.gets read) next state = next (read state) state := by
  apply Prod.ext
  · ext result
    simp [NonDet.bind, NonDet.gets]
  · simp [NonDet.bind, NonDet.gets]


theorem nonDet_bind_singleton_at {σ α β : Type} {first : NonDet σ α}
    (next : α → NonDet σ β) {s s' : σ} {value : α}
    (run : first s = ({(value, s')}, False)) :
    NonDet.bind first next s = next value s' := by
  apply Prod.ext
  · ext result
    simp [NonDet.bind, run]
  · simp [NonDet.bind, run]

theorem hol_bind_singleton_at {σ α β : Type} {first : HolNonDet σ α}
    (next : α → HolNonDet σ β) {s s' : σ} {value : α}
    (run : first s = ({(value, s')}, false)) :
    holBind first next s = next value s' := by
  apply Prod.ext
  · ext result
    simp [holBind, run]
  · simp [holBind, run]

end
theorem holBindE_assoc {σ ε α β γ : Type}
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

theorem mrelStep_bindE_mem_both {σH σL εH εL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {fH : αH → HolNonDet σH (Sum εH βH)} {fL : αL → NonDetE σL εL βL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs (SumExceptRel Re Ra) (mH sH) (ExceptT.run mL sL))
    (hf : ∀ aH aL, Ra aH aL → ∀ s1H s1L, Rs s1H s1L → (Sum.inr aH, s1H) ∈ (mH sH).1 →
      (Except.ok aL, s1L) ∈ (mL.run sL).1 →
      MRelStep Rs (SumExceptRel Re Rb) (fH aH s1H) (ExceptT.run (fL aL) s1L)) :
    MRelStep Rs (SumExceptRel Re Rb)
      (holBindE mH fH sH) (ExceptT.run (mL >>= fL) sL) := by
  change MRelStep Rs (SumExceptRel Re Rb)
    (holBind mH (fun | .inl e => holThrowError e | .inr a => fH a) sH)
    (NonDet.bind (ExceptT.run mL) (ExceptT.bindCont (fun a => ExceptT.run (fL a))) sL)
  refine mrelStep_bind_mem_both hm fun xH xL hx s1H s1L hs1 hmemH hmemL => ?_
  cases xH <;> cases xL <;> simp only [SumExceptRel] at hx
  · exact mrel_return (Ra := SumExceptRel Re Rb) (show SumExceptRel Re Rb (Sum.inl _) (Except.error _) from hx) s1H s1L hs1
  · exact hf _ _ hx s1H s1L hs1 hmemH hmemL

theorem mrelStep_bindE_mem {σH σL εH εL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {fH : αH → HolNonDet σH (Sum εH βH)} {fL : αL → NonDetE σL εL βL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs (SumExceptRel Re Ra) (mH sH) (ExceptT.run mL sL))
    (hf : ∀ aH aL, Ra aH aL → ∀ s1H s1L, Rs s1H s1L → (Sum.inr aH, s1H) ∈ (mH sH).1 →
      MRelStep Rs (SumExceptRel Re Rb) (fH aH s1H) (ExceptT.run (fL aL) s1L)) :
    MRelStep Rs (SumExceptRel Re Rb)
      (holBindE mH fH sH) (ExceptT.run (mL >>= fL) sL) :=
  mrelStep_bindE_mem_both hm fun aH aL ha tH tL ht hmem _ => hf aH aL ha tH tL ht hmem


theorem mrelStep_kbindE_mem {σH σL εH εL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {gH : HolNonDet σH (Sum εH βH)} {gL : NonDetE σL εL βL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs (SumExceptRel Re Ra) (mH sH) (ExceptT.run mL sL))
    (hg : ∀ aH s1H s1L, Rs s1H s1L → (Sum.inr aH, s1H) ∈ (mH sH).1 →
      MRelStep Rs (SumExceptRel Re Rb) (gH s1H) (ExceptT.run gL s1L)) :
    MRelStep Rs (SumExceptRel Re Rb)
      (holBindE mH (holKBind gH) sH) (ExceptT.run (mL >>= fun _ => gL) sL) :=
  mrelStep_bindE_mem hm fun aH _ _ s1H s1L hs1 hmem => hg aH s1H s1L hs1 hmem

theorem mrelStep_liftE {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs Ra (mH sH) (mL sL)) :
    MRelStep Rs (SumExceptRel Re Ra)
      (holLiftE mH sH) (ExceptT.run (NonDetE.liftE mL) sL) := by
  change MRelStep Rs (SumExceptRel Re Ra)
    (holBind mH (fun a => holReturn (Sum.inr a)) sH)
    (NonDet.bind mL (fun a => NonDet.pure (Except.ok a)) sL)
  exact mrelStep_bind_mem hm fun aH aL ha s1H s1L hs1 _ =>
    mrel_return (Ra := SumExceptRel Re Ra) (show SumExceptRel Re Ra (Sum.inr aH) (Except.ok aL) from ha) s1H s1L hs1

theorem mrelStep_handleE_mem {σH σL εH εL εH' εL' αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Re' : εH' → εL' → Prop}
    {Ra : αH → αL → Prop} {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {fH : εH → HolNonDet σH (Sum εH' αH)} {fL : εL → NonDetE σL εL' αL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs (SumExceptRel Re Ra) (mH sH) (mL.run sL))
    (hf : ∀ eH eL, Re eH eL → ∀ tH tL, Rs tH tL →
      (Sum.inl eH, tH) ∈ (mH sH).1 →
      MRelStep Rs (SumExceptRel Re' Ra) (fH eH tH) ((fL eL).run tL)) :
    MRelStep Rs (SumExceptRel Re' Ra) (holHandleE' mH fH sH) ((NonDetE.handleE mL fL).run sL) := by
  unfold holHandleE' NonDetE.handleE ExceptT.mk ExceptT.run
  refine mrelStep_bind_mem hm fun xH xL hx tH tL ht hmem => ?_
  cases xH with
  | inl eH =>
    cases xL with
    | error eL => exact hf eH eL hx tH tL ht hmem
    | ok _ => exact False.elim hx
  | inr aH =>
    cases xL with
    | error _ => exact False.elim hx
    | ok aL =>
      exact mrel_return (Ra := SumExceptRel Re' Ra) (aH := .inr aH) (aL := .ok aL)
        hx tH tL ht

theorem mrelStep_catch_mem {σH σL εH εL αH αL : Type}
    {Rs : σH → σL → Prop} {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet σH (Sum εH αH)} {mL : NonDetE σL εL αL}
    {hH : εH → HolNonDet σH αH} {hL : εL → NonDet σL αL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs (SumExceptRel Re Ra) (mH sH) (mL.run sL))
    (hh : ∀ eH eL, Re eH eL → ∀ s1H s1L, Rs s1H s1L →
      (Sum.inl eH, s1H) ∈ (mH sH).1 → MRelStep Rs Ra (hH eH s1H) (hL eL s1L)) :
    MRelStep Rs Ra (holCatch mH hH sH) (NonDetE.catch mL hL sL) := by
  unfold holCatch NonDetE.catch
  refine mrelStep_bind_mem hm fun aH aL ha s1H s1L hs1 hmem => ?_
  cases aH <;> cases aL <;> simp only [SumExceptRel] at ha
  · exact hh _ _ ha s1H s1L hs1 hmem
  · exact mrel_return ha s1H s1L hs1

end L4vRefX64.Rel
