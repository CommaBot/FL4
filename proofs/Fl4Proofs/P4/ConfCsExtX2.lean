/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1c, CDT child-list operations, part 2**. At `Z = DetExt` the extended operations are
deterministic: `doExtendedOp (...Ext)` rewrites `cdtListInternal` by an explicit function, and that function keeps agreement on a set of
slots containing its arguments and parents. `capSwapExt` and `capInsertExt`. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCsExtX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- The parent slot as seen after the swap of two slots. -/
def swp (a b : CslotPtr) (op : Option CslotPtr) : Option CslotPtr :=
  if op = some a then some b else if op = some b then some a else op

theorem swp_read {P : ObjRef → Prop} {a b : CslotPtr} (ha : P a.1) (hb : P b.1) {op : Option CslotPtr} (h : ∀ p, op = some p → P p.1) :
    ∀ p, swp a b op = some p → P p.1 := by
  intro p hp
  unfold swp at hp
  split_ifs at hp with h1 h2
  · exact (Option.some.inj hp) ▸ hb
  · exact (Option.some.inj hp) ▸ ha
  · exact h p hp

/-- The swap of the two slots' own lists. -/
def swap1 (slot1 slot2 : CslotPtr) (list : CdtList) : CdtList :=
  Function.update (Function.update list slot1 (list slot2)) slot2 (list slot1)

/-- The parents' lists. -/
def swap2 (slot1 slot2 : CslotPtr) (opA opB : Option CslotPtr) (list : CdtList) : CdtList :=
  match opA with
  | none =>
    match opB with
    | none => list
    | some q => Function.update list q (listReplace (list q) slot1 slot2)
  | some p =>
    match opB with
    | none => Function.update list p (listReplace (list p) slot2 slot1)
    | some q =>
      if p = q
      then Function.update list p (listSwap (list p) slot1 slot2)
      else Function.update (Function.update list p (listReplace (list p) slot2 slot1)) q (listReplace (list q) slot1 slot2)

def swapL (slot1 slot2 : CslotPtr) (slot1Op slot2Op : Option CslotPtr) (list : CdtList) : CdtList :=
  swap2 slot1 slot2 (swp slot1 slot2 slot2Op) (swp slot1 slot2 slot1Op) (swap1 slot1 slot2 list)

theorem swap1_agree {P : ObjRef → Prop} {a b : CdtList} (h : Ag P a b) {s1 s2 : CslotPtr} (h1 : P s1.1) (h2 : P s2.1) :
    Ag P (swap1 s1 s2 a) (swap1 s1 s2 b) :=
  (h.upd s1 _ _ (fun _ => h.at h2)).upd s2 _ _ (fun _ => h.at h1)

theorem swap2_agree {P : ObjRef → Prop} {a b : CdtList} (h : Ag P a b) {s1 s2 : CslotPtr} {opA opB : Option CslotPtr}
    (hA : ∀ p, opA = some p → P p.1) (hB : ∀ p, opB = some p → P p.1) : Ag P (swap2 s1 s2 opA opB a) (swap2 s1 s2 opA opB b) := by
  unfold swap2
  cases opA with
  | none =>
    cases opB with
    | none => exact h
    | some q => exact h.upd q _ _ (fun hq => by rw [h.at hq])
  | some p =>
    cases opB with
    | none => exact h.upd p _ _ (fun hp => by rw [h.at hp])
    | some q =>
      by_cases hpq : p = q
      · simp only [if_pos hpq]; exact h.upd p _ _ (fun hp => by rw [h.at hp])
      · simp only [if_neg hpq]
        exact (h.upd p _ _ (fun hp => by rw [h.at (hA p rfl)])).upd q _ _ (fun hq => by rw [h.at (hB q rfl)])

theorem swapL_agree {P : ObjRef → Prop} {a b : CdtList} (h : Ag P a b) {s1 s2 : CslotPtr} (h1 : P s1.1) (h2 : P s2.1)
    {op1 op2 : Option CslotPtr} (hp1 : ∀ p, op1 = some p → P p.1) (hp2 : ∀ p, op2 = some p → P p.1) :
    Ag P (swapL s1 s2 op1 op2 a) (swapL s1 s2 op1 op2 b) :=
  swap2_agree (swap1_agree h h1 h2) (swp_read h1 h2 hp2) (swp_read h1 h2 hp1)

theorem capSwapExt_mem {σ : State DetExt} {s1 s2 : CslotPtr} {op1 op2 : Option CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp (capSwapExt s1 s2 op1 op2) : SMonad DetExt Unit) σ).1) :
    x = ((), cdtLSet σ (swapL s1 s2 op1 op2 σ.exst.cdtListInternal)) := by
  obtain ⟨σ'', h1, ex⟩ := doExtendedOp_run h
  unfold capSwapExt at h1
  obtain ⟨⟨u, st1⟩, hy1, h2⟩ := h1
  have e1 := updateCdtList_run hy1
  have hs1 : st1 = cdtListUpdate (fun _ => _) σ := (Prod.mk.inj e1).2
  subst hs1
  have e2 := updateCdtList_run h2
  have hs2 : σ'' = cdtListUpdate (fun _ => _) _ := (Prod.mk.inj e2).2
  subst hs2
  rw [ex]; unfold swapL swap2 swap1 swp; rfl

/-- The source slot's own list and its parent's, for `capInsertExt`. -/
def ins2 (srcParent : Bool) (src dest : CslotPtr) (srcP : Option CslotPtr) (list : CdtList) : CdtList :=
  match srcP with
  | none => Function.update list src (if srcParent then [dest] ++ list src else list src)
  | some p => Function.update (Function.update list src (if srcParent then [dest] ++ list src else list src))
      p (if srcParent ∧ p ≠ src then list p else if src ≠ dest then listInsertAfter (list p) src dest else dest :: list p)

def insL (srcParent : Bool) (src dest : CslotPtr) (srcP destP : Option CslotPtr) (list : CdtList) : CdtList :=
  ins2 srcParent src dest srcP (mv1 dest destP list)

theorem insL_agree {P : ObjRef → Prop} {a b : CdtList} (h : Ag P a b) {sp : Bool} {src dest : CslotPtr} (hs : P src.1)
    {srcP destP : Option CslotPtr} (hsp : ∀ p, srcP = some p → P p.1) (hdp : ∀ p, destP = some p → P p.1) :
    Ag P (insL sp src dest srcP destP a) (insL sp src dest srcP destP b) := by
  have h1 := mv1_agree h (dest := dest) hdp
  unfold insL ins2
  cases srcP with
  | none => exact h1.upd src _ _ (fun _ => by rw [h1.at hs])
  | some p =>
    have hp := hsp p rfl
    exact (h1.upd src _ _ (fun _ => by rw [h1.at hs])).upd p _ _ (fun _ => by rw [h1.at hp])

theorem capInsertExt_mem {σ : State DetExt} {sp : Bool} {src dest : CslotPtr} {srcP destP : Option CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp (capInsertExt sp src dest srcP destP) : SMonad DetExt Unit) σ).1) :
    x = ((), cdtLSet σ (insL sp src dest srcP destP σ.exst.cdtListInternal)) := by
  obtain ⟨σ'', h1, ex⟩ := doExtendedOp_run h
  unfold capInsertExt at h1
  obtain ⟨⟨u, st1⟩, hy1, h2⟩ := h1
  have e1 := updateCdtList_run hy1
  have hs1 : st1 = cdtListUpdate (fun _ => _) σ := (Prod.mk.inj e1).2
  subst hs1
  have e2 := updateCdtList_run h2
  have hs2 : σ'' = cdtListUpdate (fun _ => _) _ := (Prod.mk.inj e2).2
  subst hs2
  rw [ex]; unfold insL ins2 mv1; cases srcP <;> rfl

end

end Fl4Proofs.P4
