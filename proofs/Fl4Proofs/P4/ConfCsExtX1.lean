/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1c, CDT child-list operations, part 1**. At `Z = DetExt` the extended operations are
deterministic: `doExtendedOp (...Ext)` rewrites `cdtListInternal` by an explicit function, and that function keeps agreement on a set of
slots containing its arguments and parents. `capMoveExt`. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCsFrameX
import Fl4Proofs.P4.AcCsMon

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

theorem doExtendedOp_updateCdtList_mem {σ : State DetExt} {f : CdtList → CdtList} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp (updateCdtList f) : SMonad DetExt Unit) σ).1) : x = ((), cdtLSet σ (f σ.exst.cdtListInternal)) := by
  unfold doExtendedOp at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have e : y = (σ, σ) := hy
  subst e
  obtain ⟨⟨⟨a, es⟩, s2⟩, hz, h2⟩ := bind_mem h1
  obtain ⟨hz1, hz2⟩ := hz
  have hz1' : (a, es) ∈ ((updateCdtList f : NonDet DetState Unit) σ).1 := by
    simpa only [NonDet.mkEf, StateExt.wrapExtOp] using hz1
  unfold updateCdtList setCdtList at hz1'
  obtain ⟨y', hy', h'⟩ := hz1'
  have ey : y' = (cdtList σ, σ) := hy'
  subst ey
  obtain ⟨y2, hy2, h3⟩ := h'
  have e2 : y2 = (σ, σ) := hy2
  subst e2
  have hes : es = cdtListUpdate (fun _ => f (cdtList σ)) σ := (Prod.mk.inj (Set.mem_singleton_iff.mp h3)).2
  have hs2 : s2 = σ := hz2
  subst hs2 hes
  have hx : x = ((), { s2 with exst := (cdtListUpdate (fun _ => f (cdtList s2)) s2).exst }) := h2
  rw [hx]
  rfl

theorem updateCdtList_run {σ : State DetExt} {f : CdtList → CdtList} {x : Unit × State DetExt}
    (h : x ∈ ((updateCdtList f : NonDet DetState Unit) σ).1) : x = ((), cdtListUpdate (fun _ => f (cdtList σ)) σ) := by
  unfold updateCdtList setCdtList at h
  obtain ⟨y', hy', h'⟩ := h
  have ey : y' = (cdtList σ, σ) := hy'
  subst ey
  obtain ⟨y2, hy2, h3⟩ := h'
  have e2 : y2 = (σ, σ) := hy2
  subst e2
  exact Set.mem_singleton_iff.mp h3

/-- Two child-list maps agree on the readable slots. -/
def Ag (P : ObjRef → Prop) (a b : CdtList) : Prop := ∀ x : CslotPtr, P x.1 → a x = b x

theorem Ag.upd {P : ObjRef → Prop} {a b : CdtList} (h : Ag P a b) (y : CslotPtr) (v w : List CslotPtr) (hv : P y.1 → v = w) :
    Ag P (Function.update a y v) (Function.update b y w) := fun x hx => by
  by_cases e : x = y
  · subst e; simp [hv hx]
  · simp [Function.update_of_ne e, h x hx]

theorem Ag.at {P : ObjRef → Prop} {a b : CdtList} (h : Ag P a b) {y : CslotPtr} (hy : P y.1) : a y = b y := h y hy

/-- The destination parent's list loses the destination. -/
def mv1 (dest : CslotPtr) (destP : Option CslotPtr) (list : CdtList) : CdtList :=
  match destP with
  | none => list
  | some p => Function.update list p (listRemove (list p) dest)

/-- The source parent's list has the source replaced by the destination. -/
def mv2 (src dest : CslotPtr) (srcP : Option CslotPtr) (l : CdtList) : CdtList :=
  match srcP with
  | none => l
  | some p => Function.update l p (listReplace (l p) src dest)

/-- `capMoveExt`'s list rewrite. -/
def moveL (src dest : CslotPtr) (srcP destP : Option CslotPtr) (list : CdtList) : CdtList :=
  if src = dest then mv1 dest destP list else
    Function.update (Function.update (mv2 src dest srcP (mv1 dest destP list)) src []) dest
      (mv2 src dest srcP (mv1 dest destP list) src ++ mv2 src dest srcP (mv1 dest destP list) dest)

theorem mv1_agree {P : ObjRef → Prop} {a b : CdtList} (h : Ag P a b) {dest : CslotPtr} {destP : Option CslotPtr}
    (hdp : ∀ p, destP = some p → P p.1) : Ag P (mv1 dest destP a) (mv1 dest destP b) := by
  unfold mv1
  cases destP with
  | none => exact h
  | some q => exact h.upd q _ _ (fun hq => by rw [h.at hq])

theorem mv2_agree {P : ObjRef → Prop} {a b : CdtList} (h : Ag P a b) {src dest : CslotPtr} {srcP : Option CslotPtr}
    (hsp : ∀ p, srcP = some p → P p.1) : Ag P (mv2 src dest srcP a) (mv2 src dest srcP b) := by
  unfold mv2
  cases srcP with
  | none => exact h
  | some q => exact h.upd q _ _ (fun hq => by rw [h.at hq])

theorem moveL_agree {P : ObjRef → Prop} {a b : CdtList} (hab : Ag P a b) {src dest : CslotPtr} (hs : P src.1) (hd : P dest.1)
    {srcP destP : Option CslotPtr} (hsp : ∀ p, srcP = some p → P p.1) (hdp : ∀ p, destP = some p → P p.1) :
    Ag P (moveL src dest srcP destP a) (moveL src dest srcP destP b) := by
  have h1 := mv1_agree hab (dest := dest) hdp
  have h2 := mv2_agree h1 (src := src) (dest := dest) hsp
  unfold moveL
  by_cases e : src = dest
  · rw [if_pos e, if_pos e]; exact h1
  · rw [if_neg e, if_neg e]
    exact (h2.upd src [] [] (fun _ => rfl)).upd dest _ _ (fun _ => by rw [h2.at hs, h2.at hd])

theorem doExtendedOp_run {σ : State DetExt} {eop : NonDet DetState Unit} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp eop : SMonad DetExt Unit) σ).1) : ∃ σ'', ((), σ'') ∈ (eop σ).1 ∧ x = ((), { σ with exst := σ''.exst }) := by
  unfold doExtendedOp at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have e : y = (σ, σ) := hy
  subst e
  obtain ⟨⟨⟨a, es⟩, s2⟩, hz, h2⟩ := bind_mem h1
  obtain ⟨hz1, hz2⟩ := hz
  have hz1' : (a, es) ∈ (eop σ).1 := by simpa only [NonDet.mkEf, StateExt.wrapExtOp] using hz1
  have hs2 : s2 = σ := hz2
  subst hs2
  exact ⟨es, hz1', h2⟩

theorem capMoveExt_mem {σ : State DetExt} {src dest : CslotPtr} {srcP destP : Option CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp (capMoveExt src dest srcP destP) : SMonad DetExt Unit) σ).1) :
    x = ((), cdtLSet σ (moveL src dest srcP destP σ.exst.cdtListInternal)) := by
  obtain ⟨σ'', h1, ex⟩ := doExtendedOp_run h
  unfold capMoveExt at h1
  obtain ⟨⟨u, s1⟩, hy1, h2⟩ := h1
  have e1 := updateCdtList_run hy1
  have hs1 : s1 = cdtListUpdate (fun _ => _) σ := (Prod.mk.inj e1).2
  subst hs1
  by_cases hse : src = dest
  · rw [if_pos hse] at h2
    have : σ'' = _ := (Prod.mk.inj (Set.mem_singleton_iff.mp h2)).2
    subst this
    rw [ex]; unfold moveL; rw [if_pos hse]; rfl
  · rw [if_neg hse] at h2
    obtain ⟨⟨u2, s2⟩, hy2, h3⟩ := h2
    have e2 := updateCdtList_run hy2
    have hs2 : s2 = cdtListUpdate (fun _ => _) _ := (Prod.mk.inj e2).2
    subst hs2
    have e3 := updateCdtList_run h3
    have hs3 : σ'' = cdtListUpdate (fun _ => _) _ := (Prod.mk.inj e3).2
    subst hs3
    rw [ex]; unfold moveL; rw [if_neg hse]; rfl

end

end Fl4Proofs.P4
