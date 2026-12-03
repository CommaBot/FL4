/-
P3 (AArch64, delete hooks E4): **the CDT and original-cap fields of the per-step record across the loop's three slot
steps** (the spec's `empty_slot`, `cap_swap_for_delete` and the zombie `set_cap`).

* **`emptySlot_cdtA`** / **`capSwapForDelete_cdtA`**: every outcome's `cdt` and `isOriginalCap`;
* **`CdtProvA`**: the slot names and original flags after come from before or from the step's own slots, with
  `emptySlot_provA` / `capSwapForDelete_provA` / `CdtProvA.of_eq`;
* **`origLive_stepA`**, **`specFree_stepA`**, **`nullOrig_emptyA`**, **`nullOrig_swapA`**, **`nullOrig_zombieA`**: the
  record's `origLive`, `specFree` and `nullOrig` after each step.

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelCapKeepA
import Fl4ProofsA64.P3.CnodeDelZombieA
import Fl4ProofsA64.P3.Stage3A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

/-! ## Computations that keep the CDT and the original flags -/

/-- Every outcome of `f` keeps `cdt` and `isOriginalCap`. -/
def NdCdtA {α : Type} (f : NonDet (State Unit) α) : Prop :=
  ∀ σ r, r ∈ (f σ).1 → r.2.cdt = σ.cdt ∧ r.2.isOriginalCap = σ.isOriginalCap

theorem NdCdtA.bind {α β : Type} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : NdCdtA m)
    (hf : ∀ a, NdCdtA (f a)) : NdCdtA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have h1 := hm σ x hx
  have h2 := hf x.1 x.2 r hr
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem NdCdtA.ro {α : Type} {f : NonDet (State Unit) α} (h : ∀ σ r, r ∈ (f σ).1 → r.2 = σ) : NdCdtA f :=
  fun σ r hr => by rw [h σ r hr]; exact ⟨rfl, rfl⟩

theorem getObject_cdtA (p : ObjRef) : NdCdtA (getObject (Z := Unit) p) :=
  NdCdtA.ro fun _ _ h => (getObject_mem h).1

theorem setObject_cdtA (p : ObjRef) (o : KernelObject) : NdCdtA (setObject (Z := Unit) p o) :=
  fun σ r hr => by
    unfold setObject at hr
    obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
    have e1 := (getObject_mem hx).1
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
    obtain ⟨-, rfl⟩ := hy
    obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
    obtain rfl : z = (x.2, x.2) := hz
    obtain rfl : r = ((), { x.2 with kheap := Function.update x.2.kheap p (some o) }) := hr
    rw [← e1]; exact ⟨rfl, rfl⟩

theorem NdCdtA.fail {α : Type} : NdCdtA (NonDet.fail : NonDet (State Unit) α) :=
  fun _ _ h => absurd h (Set.notMem_empty _)

theorem NdCdtA.pure {α : Type} (a : α) : NdCdtA (Pure.pure a : NonDet (State Unit) α) :=
  NdCdtA.ro fun σ r h => by obtain rfl : r = (a, σ) := h; rfl

theorem setCap_cdtA (c : Cap) (sl : CslotPtr) : NdCdtA (setCap (Z := Unit) c sl) := by
  obtain ⟨oref, cref⟩ := sl
  intro σ r hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, -⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 hr
  subst e1
  have key : ∀ o, r ∈ ((Pure.pure o >>= fun o' => setObject (Z := Unit) oref o') σ1).1 →
      r.2.cdt = σ1.cdt ∧ r.2.isOriginalCap = σ1.isOriginalCap := by
    intro o h
    obtain ⟨y, hy, h⟩ := mem_bindA.1 h
    obtain rfl : y = (o, σ1) := hy
    exact setObject_cdtA oref o σ1 r h
  have kfail : ∀ f : KernelObject → NonDet (State Unit) Unit, r ∈ ((NonDet.fail >>= f) σ1).1 → False := by
    intro f h
    obtain ⟨y, hy, -⟩ := mem_bindA.1 h
    exact absurd hy (Set.notMem_empty _)
  cases obj with
  | cnode sz cn =>
    simp only at hr
    split_ifs at hr
    · exact key _ hr
    · exact (kfail _ hr).elim
  | tcb t =>
    simp only at hr
    split_ifs at hr <;>
      first
      | exact (kfail _ hr).elim
      | exact key _ hr
  | _ =>
    try simp only at hr
    exact (kfail _ hr).elim

theorem doExtendedOp_cdtA (eop : DetExtMonad Unit) : NdCdtA (doExtendedOp (Z := Unit) eop) :=
  fun σ r hr => by
    unfold doExtendedOp at hr
    obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
    obtain rfl : x = (σ, σ) := hx
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
    have e : y.2 = σ := hy.2
    obtain rfl : r = ((), { y.2 with exst := y.1.2.exst }) := hr
    rw [e]; exact ⟨rfl, rfl⟩

/-- `get_cap`'s outcome: the state kept, the cap the slot's spec cap. -/
theorem getCap_outA {σ σ' : State Unit} {sl : CslotPtr} {c : Cap} (hr : (c, σ') ∈ (getCap (Z := Unit) sl σ).1) :
    σ' = σ ∧ specCapAtA σ sl = some c := by
  obtain ⟨oref, cref⟩ := sl
  unfold getCap at hr
  obtain ⟨⟨o, σ1⟩, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, hk⟩ := getObject_mem hx
  dsimp only at e1 hk hr
  subst σ1
  have fin : ∀ (caps : _ → Option Cap) (σ2 : State Unit), σ2 = σ →
      (c, σ') ∈ (NonDet.assertOpt (caps cref) σ2).1 → σ' = σ ∧ caps cref = some c := by
    intro caps σ2 e h
    cases hc : caps cref with
    | none => rw [hc] at h; exact absurd h (Set.notMem_empty _)
    | some d =>
      rw [hc] at h
      have h' : (c, σ') = (d, σ2) := h
      cases h'
      exact ⟨e, rfl⟩
  unfold specCapAtA
  dsimp only
  rw [hk]
  cases o with
  | cnode sz cn =>
    dsimp only at hr ⊢
    obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
    obtain ⟨hw, rfl⟩ := hz
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
    obtain rfl : y = (cn, σ) := hy
    rw [if_pos hw]
    exact fin cn σ rfl hr
  | tcb t =>
    dsimp only at hr ⊢
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
    obtain rfl : y = (tcbCnodeMap t, σ) := hy
    exact fin (tcbCnodeMap t) σ rfl hr
  | _ =>
    dsimp only at hr
    obtain ⟨y, hy, -⟩ := mem_bindA.1 hr
    exact absurd hy (Set.notMem_empty _)

theorem getCap_stateA (sl : CslotPtr) : ∀ σ r, r ∈ (getCap (Z := Unit) sl σ).1 → r.2 = σ :=
  fun _ _ hr => (getCap_outA hr).1

theorem getCap_specAtA {σ σ' : State Unit} {sl : CslotPtr} {c : Cap} (hr : (c, σ') ∈ (getCap (Z := Unit) sl σ).1) :
    specCapAtA σ sl = some c := (getCap_outA hr).2

/-! ## The outcomes -/

/-- **`empty_slot slot NullCap`'s CDT and original flags.** -/
theorem emptySlot_cdtA {σ σ' : State Unit} {sl : CslotPtr}
    (h : ((), σ') ∈ (emptySlot (Z := Unit) sl .nullCap σ).1) :
    (σ'.cdt = σ.cdt ∧ σ'.isOriginalCap = σ.isOriginalCap ∧ (Cap.nullCap, σ) ∈ (getCap (Z := Unit) sl σ).1) ∨
    (σ'.cdt = Function.update (fun p => if σ.cdt p = some sl then σ.cdt sl else σ.cdt p) sl none ∧
      σ'.isOriginalCap = Function.update σ.isOriginalCap sl false) := by
  unfold emptySlot at h
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  have ex : x.2 = σ := by
    have := getCap_stateA sl σ x hx
    exact this
  obtain ⟨c, σ1⟩ := x
  dsimp only at ex h
  subst σ1
  by_cases hc : c = .nullCap
  · rw [if_pos hc] at h
    obtain rfl : σ' = σ := congrArg Prod.snd (show ((), σ') = ((), σ) from h)
    subst hc
    exact Or.inl ⟨rfl, rfl, hx⟩
  rw [if_neg hc] at h
  right
  obtain ⟨a, ha, h⟩ := mem_bindA.1 h
  obtain rfl : a = (σ.cdt sl, σ) := ha
  obtain ⟨b, hb, h⟩ := mem_bindA.1 h
  obtain rfl : b = (σ.cdt, σ) := hb
  obtain ⟨d, hd, h⟩ := mem_bindA.1 h
  obtain rfl : d = (σ.cdt sl, σ) := hd
  obtain ⟨e, he, h⟩ := mem_bindA.1 h
  obtain ⟨g, hg, he⟩ := mem_bindA.1 he
  obtain rfl : g = (σ, σ) := hg
  obtain rfl : e = ((), { σ with cdt := Function.update (fun p => if σ.cdt p = some sl then σ.cdt sl else σ.cdt p) sl none }) := he
  obtain ⟨f, hf, h⟩ := mem_bindA.1 h
  have kf := doExtendedOp_cdtA _ _ _ hf
  obtain ⟨i, hi, h⟩ := mem_bindA.1 h
  unfold setOriginal at hi
  obtain ⟨j, hj, hi⟩ := mem_bindA.1 hi
  obtain rfl : j = (f.2.isOriginalCap, f.2) := hj
  obtain rfl : i = ((), { f.2 with isOriginalCap := Function.update f.2.isOriginalCap sl false }) := hi
  obtain ⟨k, hk, h⟩ := mem_bindA.1 h
  have kk := setCap_cdtA _ _ _ _ hk
  obtain rfl : σ' = k.2 := congrArg Prod.snd (show ((), σ') = ((), k.2) from h)
  refine ⟨kk.1.trans kf.1, kk.2.trans ?_⟩
  show Function.update f.2.isOriginalCap sl false = _
  rw [kf.2]

/-- The CDT after `cap_swap` of `s1` and `s2`: children, then parents, renamed. -/
def swapKidsA (c : Cdt) (s1 s2 : CslotPtr) : Cdt := fun n =>
  if c n = some s1 then some s2 else if c n = some s2 then some s1 else c n

def swapCdtA (c : Cdt) (s1 s2 : CslotPtr) : Cdt :=
  Function.update (Function.update (swapKidsA c s1 s2) s1 (swapKidsA c s1 s2 s2)) s2 (swapKidsA c s1 s2 s1)

/-- **`cap_swap`'s CDT and original flags.** -/
theorem capSwap_cdtA {σ σ' : State Unit} {c1 c2 : Cap} {s1 s2 : CslotPtr}
    (h : ((), σ') ∈ (capSwap (Z := Unit) c1 s1 c2 s2 σ).1) :
    σ'.cdt = swapCdtA σ.cdt s1 s2 ∧
    σ'.isOriginalCap = Function.update (Function.update σ.isOriginalCap s1 (σ.isOriginalCap s2)) s2
      (σ.isOriginalCap s1) := by
  unfold capSwap at h
  obtain ⟨a, ha, h⟩ := mem_bindA.1 h
  have ka := setCap_cdtA _ _ _ _ ha
  obtain ⟨b, hb, h⟩ := mem_bindA.1 h
  have kb := setCap_cdtA _ _ _ _ hb
  have e1 : b.2.cdt = σ.cdt := kb.1.trans ka.1
  have e2 : b.2.isOriginalCap = σ.isOriginalCap := kb.2.trans ka.2
  obtain ⟨c, hc, h⟩ := mem_bindA.1 h
  obtain rfl : c = (b.2.cdt s1, b.2) := hc
  obtain ⟨d, hd, h⟩ := mem_bindA.1 h
  obtain rfl : d = (b.2.cdt s2, b.2) := hd
  obtain ⟨e, he, h⟩ := mem_bindA.1 h
  obtain rfl : e = (b.2.cdt, b.2) := he
  obtain ⟨f, hf, h⟩ := mem_bindA.1 h
  obtain rfl : f = (swapKidsA b.2.cdt s1 s2, b.2) := hf
  obtain ⟨g, hg, h⟩ := mem_bindA.1 h
  obtain ⟨g0, hg0, hg⟩ := mem_bindA.1 hg
  obtain rfl : g0 = (b.2, b.2) := hg0
  obtain rfl : g = ((), { b.2 with cdt := swapCdtA b.2.cdt s1 s2 }) := hg
  obtain ⟨i, hi, h⟩ := mem_bindA.1 h
  have ki := doExtendedOp_cdtA _ _ _ hi
  obtain ⟨j, hj, h⟩ := mem_bindA.1 h
  obtain rfl : j = (i.2.isOriginalCap, i.2) := hj
  obtain ⟨k, hk, h⟩ := mem_bindA.1 h
  unfold setOriginal at hk h
  obtain ⟨k0, hk0, hk⟩ := mem_bindA.1 hk
  obtain rfl : k0 = (i.2.isOriginalCap, i.2) := hk0
  obtain rfl : k = ((), { i.2 with isOriginalCap := Function.update i.2.isOriginalCap s1 (i.2.isOriginalCap s2) }) := hk
  obtain ⟨l0, hl0, h⟩ := mem_bindA.1 h
  obtain rfl : l0 = (Function.update i.2.isOriginalCap s1 (i.2.isOriginalCap s2), { i.2 with isOriginalCap := Function.update i.2.isOriginalCap s1 (i.2.isOriginalCap s2) }) := hl0
  obtain rfl : σ' = { i.2 with isOriginalCap := Function.update (Function.update i.2.isOriginalCap s1 (i.2.isOriginalCap s2)) s2 (i.2.isOriginalCap s1) } :=
    congrArg Prod.snd h
  constructor
  · show i.2.cdt = _
    rw [ki.1]
    show swapCdtA b.2.cdt s1 s2 = _
    rw [e1]
  · show Function.update (Function.update i.2.isOriginalCap s1 (i.2.isOriginalCap s2)) s2 (i.2.isOriginalCap s1) = _
    rw [ki.2]
    show Function.update (Function.update b.2.isOriginalCap s1 (b.2.isOriginalCap s2)) s2 (b.2.isOriginalCap s1) = _
    rw [e2]

/-! ## Provenance -/

/-- The CDT names and original flags after come from before or from the slots `Q`. -/
structure CdtProvA (σ σ' : State Unit) (Q : CslotPtr → Prop) : Prop where
  cdt : ∀ x y, σ'.cdt x = some y →
    (Q x ∨ ∃ y', σ.cdt x = some y') ∧ (Q y ∨ ∃ z, σ.cdt z = some y)
  orig : ∀ x, σ'.isOriginalCap x = true → Q x ∨ σ.isOriginalCap x = true

theorem CdtProvA.of_eq {σ σ' : State Unit} {Q : CslotPtr → Prop} (h1 : σ'.cdt = σ.cdt)
    (h2 : σ'.isOriginalCap = σ.isOriginalCap) : CdtProvA σ σ' Q :=
  ⟨fun x y h => by rw [h1] at h; exact ⟨Or.inr ⟨y, h⟩, Or.inr ⟨x, h⟩⟩,
    fun x h => by rw [h2] at h; exact Or.inr h⟩

theorem emptySlot_provA {σ σ' : State Unit} {sl : CslotPtr}
    (h : ((), σ') ∈ (emptySlot (Z := Unit) sl .nullCap σ).1) : CdtProvA σ σ' (fun _ => False) := by
  rcases emptySlot_cdtA h with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
  · exact CdtProvA.of_eq h1 h2
  refine ⟨fun x y hx => ?_, fun x hx => ?_⟩
  · rw [h1] at hx
    by_cases e : x = sl
    · rw [e, Function.update_self] at hx; cases hx
    rw [Function.update_of_ne e] at hx
    by_cases e2 : σ.cdt x = some sl
    · rw [if_pos e2] at hx
      exact ⟨Or.inr ⟨sl, e2⟩, Or.inr ⟨sl, hx⟩⟩
    · rw [if_neg e2] at hx
      exact ⟨Or.inr ⟨y, hx⟩, Or.inr ⟨x, hx⟩⟩
  · rw [h2] at hx
    by_cases e : x = sl
    · rw [e, Function.update_self] at hx; cases hx
    rw [Function.update_of_ne e] at hx
    exact Or.inr hx

theorem capSwapForDelete_provA {σ σ' : State Unit} {s1 s2 : CslotPtr}
    (h : ((), σ') ∈ (capSwapForDelete (Z := Unit) s1 s2 σ).1) : CdtProvA σ σ' (fun x => x = s1 ∨ x = s2) := by
  unfold capSwapForDelete NonDet.when at h
  by_cases hne : s1 ≠ s2
  swap
  · rw [if_neg hne] at h
    obtain rfl : σ' = σ := congrArg Prod.snd (show ((), σ') = ((), σ) from h)
    exact CdtProvA.of_eq rfl rfl
  rw [if_pos hne] at h
  obtain ⟨x1, hx1, h⟩ := mem_bindA.1 h
  have e1 : x1.2 = σ := getCap_stateA s1 σ x1 hx1
  obtain ⟨x2, hx2, h⟩ := mem_bindA.1 h
  have e2 : x2.2 = σ := (getCap_stateA s2 x1.2 x2 hx2).trans e1
  rw [e2] at h
  obtain ⟨hc, ho⟩ := capSwap_cdtA h
  -- a value of the renamed map is a slot of the step or an old parent
  have val : ∀ n y, swapKidsA σ.cdt s1 s2 n = some y → (∃ y', σ.cdt n = some y') ∧ ((y = s1 ∨ y = s2) ∨ ∃ z, σ.cdt z = some y) := by
    intro n y hn
    unfold swapKidsA at hn
    by_cases a : σ.cdt n = some s1
    · rw [if_pos a] at hn; cases hn; exact ⟨⟨_, a⟩, Or.inl (Or.inr rfl)⟩
    rw [if_neg a] at hn
    by_cases b : σ.cdt n = some s2
    · rw [if_pos b] at hn; cases hn; exact ⟨⟨_, b⟩, Or.inl (Or.inl rfl)⟩
    rw [if_neg b] at hn
    exact ⟨⟨_, hn⟩, Or.inr ⟨n, hn⟩⟩
  refine ⟨fun x y hx => ?_, fun x hx => ?_⟩
  · rw [hc] at hx
    unfold swapCdtA at hx
    by_cases a : x = s2
    · rw [a, Function.update_self] at hx
      exact ⟨Or.inl (Or.inr a), (val _ _ hx).2⟩
    rw [Function.update_of_ne a] at hx
    by_cases b : x = s1
    · rw [b, Function.update_self] at hx
      exact ⟨Or.inl (Or.inl b), (val _ _ hx).2⟩
    rw [Function.update_of_ne b] at hx
    exact ⟨Or.inr (val _ _ hx).1, (val _ _ hx).2⟩
  · by_cases a : x = s2
    · exact Or.inl (Or.inr a)
    by_cases b : x = s1
    · exact Or.inl (Or.inl b)
    rw [ho, Function.update_of_ne a, Function.update_of_ne b] at hx
    exact Or.inr hx

/-! ## The record's fields -/

theorem origLive_stepA {th : TypedHeapA} {σ σ' : State Unit} {Q : CslotPtr → Prop} (P : CdtProvA σ σ' Q)
    (hQ : ∀ x, Q x → AbsSlotA th x) (o : ∀ sl, σ.isOriginalCap sl = true → AbsSlotA th sl) :
    ∀ sl, σ'.isOriginalCap sl = true → AbsSlotA th sl := fun sl h =>
  (P.orig sl h).elim (hQ sl) (o sl)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {th : TypedHeapA} {OS : Set U64} {s s' : S} {σ σ' : State Unit}

/-- A typed slot's object is in the spec heap. -/
theorem absSlot_kheapA {mem : U64 → U64} (hR : StateRelA th mem σ) {sl : CslotPtr} (hs : AbsSlotA th sl) :
    σ.kheap sl.1 ≠ none := by
  obtain ⟨c, hg, -⟩ := hR.getAbsA hs
  intro h
  have := getCap_specAtA hg
  unfold specCapAtA at this
  rw [h] at this
  cases this

theorem specFree_stepA {Q : CslotPtr → Prop} (F : SpecFreeA st OS s σ) (P : CdtProvA σ σ' Q)
    (hR : StateRelA th (L.mem s) σ) (hQ : ∀ x, Q x → AbsSlotA th x) (fr : CapFromA st OS s s')
    (HS : SpecSlotA σ σ') : SpecFreeA st OS s' σ' := by
  refine ⟨SpecFreeA.heapFromA fr HS F, fun x y h p hp => ?_, fun x h p hp => ?_⟩
  · have hp0 := UtFreeA.fromA fr hp
    have slot : ∀ q : CslotPtr, Q q → q.1 ≠ specPtr p := fun q hq e =>
      absSlot_kheapA hR (hQ q hq) (by rw [e]; exact F.heap p hp0)
    obtain ⟨hx, hy⟩ := P.cdt x y h
    refine ⟨?_, ?_⟩
    · rcases hx with hq | ⟨y', e⟩
      · exact slot x hq
      · exact (F.cdt x y' e p hp0).1
    · rcases hy with hq | ⟨z, e⟩
      · exact slot y hq
      · exact (F.cdt z y e p hp0).2
  · have hp0 := UtFreeA.fromA fr hp
    rcases P.orig x h with hq | e
    · exact fun e => absSlot_kheapA hR (hQ x hq) (by rw [e]; exact F.heap p hp0)
    · exact F.orig x e p hp0

/-- A typed slot whose spec cap is null holds `Null`, and conversely. -/
theorem specNull_iffA {mem : U64 → U64} (hR : StateRelA th mem σ) {sl : CslotPtr} (hs : AbsSlotA th sl) :
    specCapAtA σ sl = some .nullCap ↔ capAtA mem (cslotAddrA sl) = .Null := by
  obtain ⟨c, hg, hrel⟩ := hR.getAbsA hs
  rw [getCap_specAtA hg]
  constructor
  · intro h
    by_contra hn
    exact hrel.ne_null hn (Option.some.inj h)
  · intro h
    rw [h] at hrel
    have e := hrel.2
    change absCapA .Null = c at e
    rw [← e]; rfl

/-- A typed spec slot that is original after the step, with a null spec cap, holds `Null`. -/
theorem nullOrig_emptyA {sl : CslotPtr} (hs : AbsSlotA th sl)
    (h : ((), σ') ∈ (emptySlot (Z := Unit) sl .nullCap σ).1)
    (hR : StateRelA th (L.mem s) σ) (hR' : StateRelA th (L.mem s') σ') (hP : PlaceA th (L.ksb s))
    (hsub : ∀ y, IsSlotA th y → y ∈ OS) (hn : capA st s (cslotAddrA sl) ≠ .Null)
    (hcap : ∀ y ∈ OS, y ≠ cslotAddrA sl → capA st s' y = capA st s y)
    (live : ∀ x, σ'.isOriginalCap x = true → AbsSlotA th x)
    (o : ∀ x, specCapAtA σ x = some .nullCap → σ.isOriginalCap x = false) :
    ∀ x, specCapAtA σ' x = some .nullCap → σ'.isOriginalCap x = false := by
  intro x hx
  by_contra ho
  rw [Bool.not_eq_false] at ho
  have ax := live x ho
  rcases emptySlot_cdtA h with ⟨-, -, hg⟩ | ⟨-, h2⟩
  · obtain ⟨c, hg', hrel⟩ := hR.getAbsA hs
    have e : some c = some Cap.nullCap := (getCap_specAtA hg').symm.trans (getCap_specAtA hg)
    exact hrel.ne_null hn (Option.some.inj e)
  have ne : x ≠ sl := fun e => by
    rw [h2, e, Function.update_self] at ho; cases ho
  rw [h2, Function.update_of_ne ne] at ho
  have hxO := hsub _ (ax.isSlot hP)
  have c' : capA st s' (cslotAddrA x) = .Null := (specNull_iffA hR' ax).1 hx
  have ane : cslotAddrA x ≠ cslotAddrA sl := fun e => ne (cslotAddrA_inj hP ax hs e)
  rw [hcap _ hxO ane] at c'
  rw [o x ((specNull_iffA hR ax).2 c')] at ho
  cases ho

theorem nullOrig_zombieA {a : Cap} {sl : CslotPtr} (hs : AbsSlotA th sl)
    (hset : setCap (Z := Unit) a sl σ = ({((), σ')}, False))
    (hR : StateRelA th (L.mem s) σ) (hR' : StateRelA th (L.mem s') σ') (hP : PlaceA th (L.ksb s))
    (hsub : ∀ y, IsSlotA th y → y ∈ OS) (hn : capA st s' (cslotAddrA sl) ≠ .Null)
    (hcap : ∀ y ∈ OS, y ≠ cslotAddrA sl → capA st s' y = capA st s y)
    (live : ∀ x, σ'.isOriginalCap x = true → AbsSlotA th x)
    (o : ∀ x, specCapAtA σ x = some .nullCap → σ.isOriginalCap x = false) :
    ∀ x, specCapAtA σ' x = some .nullCap → σ'.isOriginalCap x = false := by
  intro x hx
  by_contra ho
  rw [Bool.not_eq_false] at ho
  have ax := live x ho
  have h2 := (setCap_cdtA a sl σ ((), σ') (by rw [hset]; rfl)).2
  rw [h2] at ho
  have c' : capA st s' (cslotAddrA x) = .Null := (specNull_iffA hR' ax).1 hx
  have ane : cslotAddrA x ≠ cslotAddrA sl := fun e => hn (e ▸ c')
  rw [hcap _ (hsub _ (ax.isSlot hP)) ane] at c'
  rw [o x ((specNull_iffA hR ax).2 c')] at ho
  cases ho

theorem nullOrig_swapA {s1 s2 : CslotPtr} (h1 : AbsSlotA th s1) (h2 : AbsSlotA th s2) (hne : s1 ≠ s2)
    (h : ((), σ') ∈ (capSwapForDelete (Z := Unit) s1 s2 σ).1)
    (hR : StateRelA th (L.mem s) σ) (hR' : StateRelA th (L.mem s') σ') (hP : PlaceA th (L.ksb s))
    (hsub : ∀ y, IsSlotA th y → y ∈ OS)
    (hcap : ∀ y ∈ OS, capA st s' y = if y = cslotAddrA s1 then capA st s (cslotAddrA s2)
      else if y = cslotAddrA s2 then capA st s (cslotAddrA s1) else capA st s y)
    (live : ∀ x, σ'.isOriginalCap x = true → AbsSlotA th x)
    (o : ∀ x, specCapAtA σ x = some .nullCap → σ.isOriginalCap x = false) :
    ∀ x, specCapAtA σ' x = some .nullCap → σ'.isOriginalCap x = false := by
  intro x hx
  by_contra ho
  rw [Bool.not_eq_false] at ho
  have ax := live x ho
  have eo : σ'.isOriginalCap = Function.update (Function.update σ.isOriginalCap s1 (σ.isOriginalCap s2)) s2
      (σ.isOriginalCap s1) := by
    unfold capSwapForDelete NonDet.when at h
    rw [if_pos hne] at h
    obtain ⟨x1, hx1, h⟩ := mem_bindA.1 h
    have e1 : x1.2 = σ := getCap_stateA s1 σ x1 hx1
    obtain ⟨x2, hx2, h⟩ := mem_bindA.1 h
    have e2 : x2.2 = σ := (getCap_stateA s2 x1.2 x2 hx2).trans e1
    rw [e2] at h
    exact (capSwap_cdtA h).2
  have c' : capA st s' (cslotAddrA x) = .Null := (specNull_iffA hR' ax).1 hx
  rw [hcap _ (hsub _ (ax.isSlot hP))] at c'
  have old : ∀ q, AbsSlotA th q → capA st s (cslotAddrA q) = .Null → σ.isOriginalCap q = false :=
    fun q aq c => o q ((specNull_iffA hR aq).2 c)
  rw [eo] at ho
  by_cases a : x = s2
  · subst a
    have ane : cslotAddrA x ≠ cslotAddrA s1 := fun e => hne (cslotAddrA_inj hP ax h1 e).symm
    rw [if_neg ane, if_pos rfl] at c'
    rw [Function.update_self, old s1 h1 c'] at ho
    cases ho
  rw [Function.update_of_ne a] at ho
  by_cases b : x = s1
  · subst b
    rw [if_pos rfl] at c'
    rw [Function.update_self, old s2 h2 c'] at ho
    cases ho
  rw [Function.update_of_ne b] at ho
  have n1 : cslotAddrA x ≠ cslotAddrA s1 := fun e => b (cslotAddrA_inj hP ax h1 e)
  have n2 : cslotAddrA x ≠ cslotAddrA s2 := fun e => a (cslotAddrA_inj hP ax h2 e)
  rw [if_neg n1, if_neg n2] at c'
  rw [old x ax c'] at ho
  cases ho

end

end

end Fl4ProofsA64.P3
