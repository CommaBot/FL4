/-
P4 (DESIGN.md §9), confidentiality **C4 at `Z = DetExt`: the CDT child lists** (`cdtListInternal`, compared by `StatesEquivFor.cdtList` on the readable slots).

At `Z = DetExt` the extended operations are deterministic (`wrapExtOp := id`), and `doExtendedOp (updateCdtList f)` rewrites `cdtListInternal` by `f`. `cdtLSet σ l` is the state with the list replaced;
`StatesEquivFor.cdtLSet` keeps the equivalence when the new lists agree on the readable slots. The per-operation lemmas (`emptySlotExt`, `capMoveExt`, `capSwapExt`, `capInsertExt`, `createCapExt`) are in this module.
No premise; no `sorry`.
-/
import Fl4ProofsA64.P4.ConfEquiv
import Fl4ProofsA64.P4.AcCsMon

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-- The state with the CDT child lists replaced. -/
def cdtLSet (σ : State DetExt) (l : CdtList) : State DetExt := { σ with exst := { σ.exst with cdtListInternal := l } }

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

/-- `emptySlotExt`'s list rewrite. -/
def emptyL (slot : CslotPtr) (slotP : Option CslotPtr) (list : CdtList) : CdtList :=
  match slotP with
  | none => Function.update list slot []
  | some p =>
    if p = slot
    then Function.update list p (listRemove (list p) slot)
    else Function.update (Function.update list p (listReplaceList (list p) slot (list slot))) slot []

theorem emptyL_agree {P : ObjRef → Prop} {a b : CdtList} (hab : ∀ x : CslotPtr, P x.1 → a x = b x) {slot : CslotPtr} (hs : P slot.1)
    {slotP : Option CslotPtr} (hp : ∀ p, slotP = some p → P p.1) : ∀ x : CslotPtr, P x.1 → emptyL slot slotP a x = emptyL slot slotP b x := by
  intro x hx
  cases slotP with
  | none => simp only [emptyL, Function.update_apply]; split_ifs <;> simp [hab x hx]
  | some p =>
    have ha := hab p (hp p rfl)
    have hb := hab slot hs
    have hc := hab x hx
    by_cases hps : p = slot
    · simp only [emptyL, if_pos hps, Function.update_apply]
      split_ifs <;> simp only [ha, hb, hc]
    · simp only [emptyL, if_neg hps, Function.update_apply]
      split_ifs <;> simp only [ha, hb, hc]

theorem emptySlotExt_mem {σ : State DetExt} {slot : CslotPtr} {slotP : Option CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp (emptySlotExt slot slotP) : SMonad DetExt Unit) σ).1) : x = ((), cdtLSet σ (emptyL slot slotP σ.exst.cdtListInternal)) :=
  doExtendedOp_updateCdtList_mem (f := emptyL slot slotP) h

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

/-- `createCapExt`'s list rewrite. -/
def createL (untyped dest : CslotPtr) (destP : Option CslotPtr) (list : CdtList) : CdtList :=
  Function.update (mv1 dest destP list) untyped ([dest] ++ mv1 dest destP list untyped)

theorem createL_agree {P : ObjRef → Prop} {a b : CdtList} (hab : Ag P a b) {untyped dest : CslotPtr} (hu : P untyped.1)
    {destP : Option CslotPtr} (hdp : ∀ p, destP = some p → P p.1) : Ag P (createL untyped dest destP a) (createL untyped dest destP b) := by
  have h1 := mv1_agree hab (dest := dest) hdp
  unfold createL
  exact h1.upd untyped _ _ (fun _ => by rw [h1.at hu])

theorem createCapExt_mem {σ : State DetExt} {untyped dest : CslotPtr} {destP : Option CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp (createCapExt untyped dest destP) : SMonad DetExt Unit) σ).1) :
    x = ((), cdtLSet σ (createL untyped dest destP σ.exst.cdtListInternal)) := by
  obtain ⟨σ'', h1, ex⟩ := doExtendedOp_run h
  unfold createCapExt at h1
  obtain ⟨⟨u, s1⟩, hy1, h2⟩ := h1
  have e1 := updateCdtList_run hy1
  have hs1 : s1 = cdtListUpdate (fun _ => _) σ := (Prod.mk.inj e1).2
  subst hs1
  have e2 := updateCdtList_run h2
  have hs2 : σ'' = cdtListUpdate (fun _ => _) _ := (Prod.mk.inj e2).2
  subst hs2
  rw [ex]; unfold createL; rfl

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

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem cdtLSet (h : StatesEquivFor P Q R S s t) (a b : CdtList) (hab : ∀ x : CslotPtr, P x.1 → a x = b x) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.cdtLSet s a) (Fl4ProofsA64.P4.cdtLSet t b) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := fun x hx => hab x hx
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

end

end Fl4ProofsA64.P4
