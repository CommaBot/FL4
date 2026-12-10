/-
P4 (DESIGN.md §9), confidentiality **W11-B2a, AArch64: the Send entry at `Unit` — the relational idle-SC frame calculus** (`ConfEntrySendA`).

`CesAg Q Q' R m`: two runs of `m` from `Q`-related states agree on every result, end `Q'`-related, and every result satisfies `R` (all pairs of
outcomes). It is closed under `pure` / `fail` / `assert` / `bind` / `getsThe` / `gets` / `modify` and lifts to `NonDetE` (`CesAgE`). The relation of the
Send pair is `CesQ st` = `CesSm` (the states differ at the idle SC's heap slot only) and `CesI st` (an invariant of the witness world, `st` the root
thread's state). The final theorem is stated at `Unit`, so no `DetExt` simulation is needed (`doExtendedOp` is the identity at `Unit`).

Named premises: none yet (this module is the calculus and its primitives). New module.
-/
import Fl4ProofsA64.P4.ConfEntryIrqA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Wit Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST.BootWit
open Classical

noncomputable section

/-- `doExtendedOp` at `Unit` is the identity. -/
theorem ces_doExt_unit (eop : DetExtMonad Unit) (s : State Unit) :
    Outs (doExtendedOp eop : NonDet (State Unit) Unit) s {((), s)} := by
  unfold doExtendedOp
  refine Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) ?_
  have hsel : Outs (NonDet.selectF (NonDet.mkEf (StateExt.wrapExtOp eop s)) : NonDet (State Unit) (Unit × State Unit)) s
      {(((), s), s)} := by
    intro x
    show x.1 ∈ ({((), s)} : Set (Unit × State Unit)) ∧ x.2 = s ↔ x ∈ ({(((), s), s)} : Set ((Unit × State Unit) × State Unit))
    obtain ⟨⟨u, t⟩, t'⟩ := x
    simp [Prod.ext_iff]
  refine Outs.bind1 hsel ?_
  intro x
  show x ∈ ({((), {s with exst := s.exst})} : Set (Unit × State Unit)) ↔ x ∈ ({((), s)} : Set (Unit × State Unit))
  rfl

/-! ### The calculus -/

section
variable {σ α β : Type}

/-- Two runs from `Q`-related states agree on results, end `Q'`-related, and the results satisfy `R` (all pairs of outcomes). -/
def CesAg (Q Q' : σ → σ → Prop) (R : α → Prop) (m : NonDet σ α) : Prop :=
  ∀ s t, Q s t → ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ Q' x.2 y.2 ∧ R x.1

theorem CesAg.pure {Q Q' : σ → σ → Prop} {R : α → Prop} (a : α) (hQ : ∀ s t, Q s t → Q' s t) (hR : R a) :
    CesAg Q Q' R (NonDet.pure a) := fun s t h x hx y hy => by
  have hx' : x = (a, s) := hx
  have hy' : y = (a, t) := hy
  subst hx'; subst hy'; exact ⟨rfl, hQ s t h, hR⟩

theorem CesAg.fail {Q Q' : σ → σ → Prop} {R : α → Prop} : CesAg Q Q' R (NonDet.fail : NonDet σ α) :=
  fun _ _ _ _ hx => by cases hx

theorem CesAg.assert {Q Q' : σ → σ → Prop} {R : Unit → Prop} (P : Prop) (hQ : ∀ s t, Q s t → Q' s t) (hR : R ()) :
    CesAg Q Q' R (NonDet.assert P : NonDet σ Unit) := fun s t h x hx y hy => by
  obtain ⟨-, rfl⟩ := hx; obtain ⟨-, rfl⟩ := hy; exact ⟨rfl, hQ s t h, hR⟩

theorem CesAg.bind {Q Q' Q'' : σ → σ → Prop} {R : α → Prop} {R' : β → Prop} {m : NonDet σ α} {f : α → NonDet σ β}
    (hm : CesAg Q Q' R m) (hf : ∀ a, R a → CesAg Q' Q'' R' (f a)) : CesAg Q Q'' R' (NonDet.bind m f) :=
  fun s t h x hx y hy => by
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    obtain ⟨e, h2, hRa⟩ := hm s t h a ha b hb
    rw [← e] at hy
    exact hf a.1 hRa a.2 b.2 h2 x hx y hy

theorem CesAg.assertOpt {Q Q' : σ → σ → Prop} {R : α → Prop} (o : Option α) (hQ : ∀ s t, Q s t → Q' s t)
    (hR : ∀ a, o = some a → R a) : CesAg Q Q' R (NonDet.assertOpt o) := by
  cases o
  · exact CesAg.fail
  · exact CesAg.pure _ hQ (hR _ rfl)

theorem CesAg.gets {Q Q' : σ → σ → Prop} {R : α → Prop} {g : σ → α} (hg : ∀ s t, Q s t → g s = g t)
    (hQ : ∀ s t, Q s t → Q' s t) (hR : ∀ s t, Q s t → R (g s)) : CesAg Q Q' R (NonDet.gets g) :=
  fun s t h x hx y hy => by
    have hx' : x = (g s, s) := hx
    have hy' : y = (g t, t) := hy
    subst hx'; subst hy'; exact ⟨hg s t h, hQ s t h, hR s t h⟩

theorem CesAg.getsThe {Q Q' : σ → σ → Prop} {R : α → Prop} {f : σ → Option α} (hf : ∀ s t, Q s t → f s = f t)
    (hQ : ∀ s t, Q s t → Q' s t) (hR : ∀ s t, Q s t → ∀ a, f s = some a → R a) :
    CesAg Q Q' R (NonDet.getsThe f) := fun s t h x hx y hy => by
  have hx' : x ∈ (NonDet.assertOpt (f s) s).1 := hx
  have hy' : y ∈ (NonDet.assertOpt (f t) t).1 := hy
  rw [← hf s t h] at hy'
  cases hfs : f s with
  | none => rw [hfs] at hx'; cases hx'
  | some a =>
    rw [hfs] at hx' hy'
    have ex : x = (a, s) := hx'
    have ey : y = (a, t) := hy'
    subst ex; subst ey; exact ⟨rfl, hQ s t h, hR s t h a hfs⟩

theorem CesAg.modify {Q Q' : σ → σ → Prop} {R : Unit → Prop} {f : σ → σ} (hf : ∀ s t, Q s t → Q' (f s) (f t)) (hR : R ()) :
    CesAg Q Q' R (NonDet.modify f) := fun s t h x hx y hy => by
  have hx' : x = ((), f s) := hx
  have hy' : y = ((), f t) := hy
  subst hx'; subst hy'; exact ⟨rfl, hf s t h, hR⟩

theorem CesAg.pureI {Q : σ → σ → Prop} {R : α → Prop} (a : α) (hR : R a) : CesAg Q Q R (NonDet.pure a) :=
  CesAg.pure a (fun _ _ h => h) hR

theorem CesAg.assertI {Q : σ → σ → Prop} {R : Unit → Prop} (P : Prop) (hR : R ()) : CesAg Q Q R (NonDet.assert P : NonDet σ Unit) :=
  CesAg.assert P (fun _ _ h => h) hR

theorem CesAg.assertOptI {Q : σ → σ → Prop} {R : α → Prop} (o : Option α) (hR : ∀ a, o = some a → R a) :
    CesAg Q Q R (NonDet.assertOpt o) := CesAg.assertOpt o (fun _ _ h => h) hR

theorem CesAg.bindI {Q : σ → σ → Prop} {R : α → Prop} {R' : β → Prop} {m : NonDet σ α} {f : α → NonDet σ β}
    (hm : CesAg Q Q R m) (hf : ∀ a, R a → CesAg Q Q R' (f a)) : CesAg Q Q R' (NonDet.bind m f) := CesAg.bind hm hf

/-- The exception monad: the run. -/
def CesAgE {ε : Type} (Q Q' : σ → σ → Prop) (R : α → Prop) (m : NonDetE σ ε α) : Prop :=
  CesAg Q Q' (fun r : Except ε α => ∀ a, r = .ok a → R a) (ExceptT.run m)

theorem CesAgE.pure {ε : Type} {Q Q' : σ → σ → Prop} {R : α → Prop} (a : α) (hQ : ∀ s t, Q s t → Q' s t) (hR : R a) :
    CesAgE (ε := ε) Q Q' R (pure a : NonDetE σ ε α) :=
  CesAg.pure _ hQ (fun b hb => by cases hb; exact hR)

theorem CesAgE.throw {ε : Type} {Q Q' : σ → σ → Prop} {R : α → Prop} (e : ε) (hQ : ∀ s t, Q s t → Q' s t) :
    CesAgE Q Q' R (throw e : NonDetE σ ε α) := CesAg.pure _ hQ (fun b hb => by cases hb)

theorem CesAgE.lift {ε : Type} {Q Q' : σ → σ → Prop} {R : α → Prop} {m : NonDet σ α} (hm : CesAg Q Q' R m) :
    CesAgE (ε := ε) Q Q' R (NonDetE.liftE m) :=
  CesAg.bind hm fun _ hR => CesAg.pure _ (fun _ _ h => h) (fun b hb => by cases hb; exact hR)

theorem CesAgE.bind {ε : Type} {Q Q' Q'' : σ → σ → Prop} {R : α → Prop} {R' : β → Prop} {m : NonDetE σ ε α}
    {f : α → NonDetE σ ε β} (hm : CesAgE Q Q' R m) (hQ : ∀ s t, Q' s t → Q'' s t)
    (hf : ∀ a, R a → CesAgE Q' Q'' R' (f a)) :
    CesAgE Q Q'' R' (m >>= f) := by
  unfold CesAgE at *
  rw [ExceptT.run_bind]
  refine CesAg.bind hm fun r hr => ?_
  cases r with
  | ok a => exact hf a (hr a rfl)
  | error e => exact CesAg.pure _ hQ (fun b hb => by cases hb)


theorem CesAg.withR {σ α : Type} {Q Q' : σ → σ → Prop} {R : α → Prop} {m : NonDet σ α} (hm : CesAg Q Q' (fun _ => True) m)
    (hR : ∀ s t, Q s t → ∀ x ∈ (m s).1, R x.1) : CesAg Q Q' R m :=
  fun s t h x hx y hy => by
    obtain ⟨e, h2, -⟩ := hm s t h x hx y hy
    exact ⟨e, h2, hR s t h x hx⟩

theorem CesAgE.mono {σ ε α : Type} {Q Q' : σ → σ → Prop} {R R' : α → Prop} {m : NonDetE σ ε α} (hm : CesAgE Q Q' R m)
    (h : ∀ a, R a → R' a) : CesAgE Q Q' R' m := fun s t hq x hx y hy => by
  obtain ⟨e, h2, h3⟩ := hm s t hq x hx y hy
  exact ⟨e, h2, fun a ha => h a (h3 a ha)⟩

theorem CesAgE.whenE {σ ε : Type} {Q Q' : σ → σ → Prop} {R : Unit → Prop} (c : Prop) [Decidable c] {m : NonDetE σ ε Unit}
    (hQ : ∀ s t, Q s t → Q' s t) (hR : R ()) (hm : CesAgE Q Q' R m) : CesAgE Q Q' R (NonDetE.whenE c m) := by
  unfold NonDetE.whenE; split
  · exact hm
  · exact CesAgE.pure _ hQ hR

end

/-! ### The relation of the Send pair, and the read-only primitives -/

section
variable (IsCn : ObjRef → Prop)

/-- The states differ at the idle SC's heap slot only. -/
def CesSm (s t : State Unit) : Prop := ∃ o, t = {s with kheap := Function.update s.kheap idleScPtr o}

/-- The cap `getCap` reads from an object. -/
def capIn (o : Option KernelObject) (c : CnodeIndex) : Option Cap :=
  match o with
  | some (.cnode sz cn) => if wellFormedCnodeN sz cn then cn c else none
  | some (.tcb t) => tcbCnodeMap t c
  | _ => none

/-- The invariant of the witness world: the idle SC is an SC, the current thread is the root TCB, `IsCn` objects are CNodes and every CNode cap
stored in a CNode or TCB names an `IsCn` object. -/
structure CesI (s : State Unit) : Prop where
  idle : ∃ sc n, s.kheap idleScPtr = some (.schedContext sc n)
  ct : s.curThread = specPtr (bwv RTb)
  isCn : ∀ p, IsCn p → ∃ sz cn, s.kheap p = some (.cnode sz cn)
  valid : ∀ p c x, capIn (s.kheap p) c = some x → ∀ o b g, x = Cap.cnodeCap o b g → IsCn o

/-- The relation of the Send pair. -/
def CesQ (s t : State Unit) : Prop := CesSm s t ∧ CesI IsCn s

/-- A CNode cap names an `IsCn` object. -/
def CesRC (c : Cap) : Prop := ∀ o b g, c = Cap.cnodeCap o b g → IsCn o

variable {IsCn}

theorem CesSm.kh {s t : State Unit} (h : CesSm s t) {p : ObjRef} (hp : p ≠ idleScPtr) : t.kheap p = s.kheap p := by
  obtain ⟨o, rfl⟩ := h; exact Function.update_of_ne hp _ _

theorem CesI.cn_ne {s : State Unit} (h : CesI IsCn s) {p : ObjRef} (hp : IsCn p) : p ≠ idleScPtr := by
  rintro rfl
  obtain ⟨sz, cn, h1⟩ := h.isCn _ hp
  obtain ⟨sc, n, h2⟩ := h.idle
  rw [h1] at h2; simp at h2

theorem ces_getsThe_tcb {p : ObjRef} (hp : ∀ s, CesI IsCn s → p ≠ idleScPtr) {R : Tcb → Prop}
    (hR : ∀ s, CesI IsCn s → ∀ tcb, getTcb p s = some tcb → R tcb) :
    CesAg (CesQ IsCn) (CesQ IsCn) R (NonDet.getsThe (getTcb p) : NonDet (State Unit) Tcb) :=
  CesAg.getsThe (fun s t h => by
      have := h.1.kh (hp s h.2); simp only [getTcb, readObject, this])
    (fun _ _ h => h) (fun s t h a ha => hR s h.2 a ha)

theorem ces_getCap_mem {s : State Unit} {p : ObjRef} {c : CnodeIndex} {x : Cap × State Unit}
    (h : x ∈ ((getCap (p, c) : NonDet (State Unit) Cap) s).1) : capIn (s.kheap p) c = some x.1 := by
  unfold getCap at h
  obtain ⟨y, hy, h⟩ := h
  have hy' : y ∈ (NonDet.assertOpt (s.kheap p) s).1 := hy
  cases hk : s.kheap p with
  | none => rw [hk] at hy'; cases hy'
  | some ko =>
    rw [hk] at hy'
    have ey : y = (ko, s) := hy'
    subst ey
    cases ko with
    | cnode sz cn =>
      obtain ⟨z, hz, h2⟩ := h
      obtain ⟨hwf, ez⟩ := hz
      subst ez
      obtain ⟨z2, hz2, h3⟩ := h2
      have ez2 : z2 = (cn, s) := hz2
      subst ez2
      have h4 : x ∈ (NonDet.assertOpt (cn c) s).1 := h3
      cases hc : cn c with
      | none => rw [hc] at h4; cases h4
      | some a =>
        rw [hc] at h4
        have : x = (a, s) := h4
        subst this
        simp only [capIn, if_pos hwf, hc]
    | tcb t =>
      obtain ⟨z, hz, h2⟩ := h
      have ez : z = (tcbCnodeMap t, s) := hz
      subst ez
      have h3 : x ∈ (NonDet.assertOpt (tcbCnodeMap t c) s).1 := h2
      cases hc : tcbCnodeMap t c with
      | none => rw [hc] at h3; cases h3
      | some a =>
        rw [hc] at h3
        have : x = (a, s) := h3
        subst this
        simp only [capIn, hc]
    | _ => obtain ⟨z, hz, -⟩ := h; cases hz

/-- `getCap` agrees off the idle SC; the cap read names an `IsCn` object if it is a CNode cap. -/
theorem ces_getCap {oref : ObjRef} (hp : ∀ s, CesI IsCn s → oref ≠ idleScPtr) (c : CnodeIndex) :
    CesAg (CesQ IsCn) (CesQ IsCn) (CesRC IsCn) (getCap (oref, c) : NonDet (State Unit) Cap) := by
  refine CesAg.withR ?_ (fun s t h x hx o b g hxg => h.2.valid oref c x.1 (ces_getCap_mem hx) o b g hxg)
  unfold getCap
  refine CesAg.bind (CesAg.getsThe (fun s t h => ?_) (fun _ _ h => h) (fun _ _ _ _ _ => trivial)) fun obj _ => ?_
  · show s.kheap oref = t.kheap oref
    exact (h.1.kh (hp s h.2)).symm
  · cases obj <;> (repeat' first
      | exact CesAg.pureI _ trivial
      | exact CesAg.assertOptI _ (fun _ _ => trivial)
      | exact CesAg.assertI _ trivial
      | exact CesAg.fail
      | refine CesAg.bindI (R := fun _ => True) ?_ ?_
      | intro _ _)

theorem ces_liftE_mem {ε α : Type} {m : NonDet (State Unit) α} {s : State Unit} {x : Except ε α × State Unit}
    (hx : x ∈ ((NonDetE.liftE m : NonDetE (State Unit) ε α).run s).1) : ∃ y ∈ (m s).1, x = (.ok y.1, y.2) := by
  have h : x ∈ ((NonDet.bind m fun a => NonDet.pure (Except.ok a)) s).1 := hx
  obtain ⟨y, hy, hx⟩ := h
  exact ⟨y, hy, hx⟩

/-- **`resolveAddressBits'` agrees off the idle SC, without evaluating it**; the slot it returns is in an `IsCn` object. -/
theorem ces_resolve : ∀ (n : Nat) (p : Cap × CapRef), p.2.length = n → CesRC IsCn p.1 →
    CesAgE (CesQ IsCn) (CesQ IsCn) (fun r : CslotPtr × CapRef => IsCn r.1.1) (resolveAddressBits' p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro ⟨cap, ref⟩ hn hc
  rw [resolveAddressBits']
  cases cap with
  | cnodeCap oref radixBits guard =>
    have hne : IsCn oref := hc oref radixBits guard rfl
    dsimp only
    split
    · exact CesAgE.lift CesAg.fail
    · rename_i h0
      refine CesAgE.bind (R := fun _ => True) (CesAgE.whenE _ (fun _ _ h => h) trivial (CesAgE.throw _ (fun _ _ h => h)))
        (fun _ _ h => h) fun _ _ => ?_
      refine CesAgE.bind (R := fun _ => True) (CesAgE.whenE _ (fun _ _ h => h) trivial (CesAgE.throw _ (fun _ _ h => h)))
        (fun _ _ h => h) fun _ _ => ?_
      refine CesAgE.bind (R := fun _ => True) (CesAgE.pure _ (fun _ _ h => h) trivial) (fun _ _ h => h) fun offset _ => ?_
      split
      · exact CesAgE.pure _ (fun _ _ h => h) hne
      · rename_i hr
        refine CesAgE.bind (R := CesRC IsCn) (CesAgE.lift (ces_getCap (fun s h => h.cn_ne hne) _)) (fun _ _ h => h) fun nextCap hP => ?_
        split
        · refine ih (ref.drop (radixBits + guard.length)).length ?_ (nextCap, _) rfl hP
          have hk : radixBits + guard.length < ref.length := by
            by_contra hh; exact hr (List.drop_eq_nil_of_le (by omega))
          have hn' : ref.length = n := hn
          simp only [List.length_drop]; omega
        · exact CesAgE.pure _ (fun _ _ h => h) hne
  | _ => exact CesAgE.throw _ (fun _ _ h => h)

/-- `lookupSlotForThread` agrees off the idle SC; the slot is in an `IsCn` object. -/
theorem ces_lookupSlotForThread {thread : ObjRef} (hp : ∀ s, CesI IsCn s → thread ≠ idleScPtr) (cptr : CapRef) :
    CesAgE (CesQ IsCn) (CesQ IsCn) (fun r : CslotPtr × CapRef => IsCn r.1.1) (lookupSlotForThread thread cptr) := by
  unfold lookupSlotForThread resolveAddressBits
  refine CesAgE.bind (R := fun tcb : Tcb => CesRC IsCn tcb.tcbCtable)
    (CesAgE.lift (ces_getsThe_tcb hp fun s hs tcb ht => ?_)) (fun _ _ h => h) fun tcb htc => ces_resolve _ _ rfl htc
  intro o b g hg
  have hk : s.kheap thread = some (.tcb tcb) := by
    cases hh : s.kheap thread with
    | none => simp [getTcb, readObject, hh] at ht
    | some ko => cases ko <;> simp_all [getTcb, readObject]
  have hc : tcbCnodeMap tcb (tcbCnodeIndex 0) = some tcb.tcbCtable := by
    simp [tcbCnodeMap]
    rfl
  exact hs.valid thread (tcbCnodeIndex 0) tcb.tcbCtable (by simp only [capIn, hk, hc]) o b g hg

/-- `lookupCapAndSlot` agrees off the idle SC; the cap is `CesRC` and the slot in an `IsCn` object. -/
theorem ces_lookupCapAndSlot {thread : ObjRef} (hp : ∀ s, CesI IsCn s → thread ≠ idleScPtr) (cptr : CapRef) :
    CesAgE (CesQ IsCn) (CesQ IsCn) (fun r : Cap × CslotPtr => CesRC IsCn r.1 ∧ IsCn r.2.1) (lookupCapAndSlot thread cptr) := by
  unfold lookupCapAndSlot
  refine CesAgE.bind (ces_lookupSlotForThread hp cptr) (fun _ _ h => h) fun r hr => ?_
  obtain ⟨slot, cr⟩ := r
  refine CesAgE.bind (R := CesRC IsCn) (CesAgE.lift (ces_getCap (fun s h => h.cn_ne hr) _)) (fun _ _ h => h) fun c hc => ?_
  exact CesAgE.pure _ (fun _ _ h => h) ⟨hc, hr⟩


/-! ### Machine and user primitives, `mapM`, and the front -/

theorem CesAg.selectF {σ α : Type} {Q : σ → σ → Prop} {R : α → Prop} {S : Set α × Prop} (hS : ∀ a ∈ S.1, ∀ b ∈ S.1, a = b)
    (hR : ∀ a ∈ S.1, R a) : CesAg Q Q R (NonDet.selectF S : NonDet σ α) := fun s t h x hx y hy =>
  ⟨hS _ hx.1 _ hy.1, by rw [hx.2, hy.2]; exact h, hR _ hx.1⟩

theorem CesAg.monoR {σ α : Type} {Q Q' : σ → σ → Prop} {R R' : α → Prop} {m : NonDet σ α} (hm : CesAg Q Q' R m)
    (h : ∀ a, R a → R' a) : CesAg Q Q' R' m := fun s t hq x hx y hy => by
  obtain ⟨e, h2, h3⟩ := hm s t hq x hx y hy
  exact ⟨e, h2, h _ h3⟩

theorem CesAg.mapM {σ α β : Type} {Q : σ → σ → Prop} {f : α → NonDet σ β} {R : β → Prop} (hf : ∀ a, CesAg Q Q R (f a)) :
    ∀ l : List α, CesAg Q Q (fun bs : List β => ∀ b ∈ bs, R b) (NonDet.mapM f l)
  | [] => CesAg.pureI _ (by simp)
  | a :: l => CesAg.bindI (hf a) fun b hb => CesAg.bindI (CesAg.mapM hf l) fun bs hbs =>
      CesAg.pureI _ (by intro c hc; rcases List.mem_cons.1 hc with rfl | hc; exacts [hb, hbs c hc])

theorem CesAgE.handleE_throw {σ ε ε' α : Type} {Q : σ → σ → Prop} {R : α → Prop} {m : NonDetE σ ε α} (g : ε → ε')
    (hm : CesAgE Q Q R m) : CesAgE Q Q R (NonDetE.handleE m (NonDetE.throwError ∘ g)) := by
  unfold CesAgE at hm ⊢
  have e : ExceptT.run (NonDetE.handleE m (NonDetE.throwError ∘ g)) = NonDet.bind (ExceptT.run m)
      (fun r => match r with
        | .ok a => NonDet.pure (.ok a)
        | .error e => ExceptT.run (NonDetE.throwError (g e) : NonDetE σ ε' α)) := rfl
  rw [e]
  refine CesAg.bind hm fun r hr => ?_
  cases r with
  | ok a => exact CesAg.pureI _ (fun b hb => by cases hb; exact hr a rfl)
  | error e => exact CesAg.pureI _ (fun b hb => by cases hb)

theorem CesAgE.mapME {σ ε α β : Type} {Q : σ → σ → Prop} {f : α → NonDetE σ ε β} {R : β → Prop} (hf : ∀ a, CesAgE Q Q R (f a)) :
    ∀ l : List α, CesAgE Q Q (fun bs : List β => ∀ b ∈ bs, R b) (NonDetE.mapME f l)
  | [] => CesAgE.pure _ (fun _ _ h => h) (by simp)
  | a :: l => CesAgE.bind (hf a) (fun _ _ h => h) fun b hb => CesAgE.bind (CesAgE.mapME hf l) (fun _ _ h => h) fun bs hbs =>
      CesAgE.pure _ (fun _ _ h => h) (by intro c hc; rcases List.mem_cons.1 hc with rfl | hc; exacts [hb, hbs c hc])

theorem ces_Q_ms {s t : State Unit} (h : CesQ IsCn s t) (ms : MachineState) :
    CesQ IsCn {s with machineState := ms} {t with machineState := ms} :=
  ⟨by obtain ⟨o, rfl⟩ := h.1; exact ⟨o, rfl⟩, ⟨h.2.idle, h.2.ct, h.2.isCn, h.2.valid⟩⟩

theorem ces_doMachineOp {α : Type} {mop : NonDet MachineState α} {R : α → Prop}
    (hdet : ∀ ms, ∀ a ∈ (mop ms).1, ∀ b ∈ (mop ms).1, a = b) (hR : ∀ ms, ∀ a ∈ (mop ms).1, R a.1) :
    CesAg (CesQ IsCn) (CesQ IsCn) R (doMachineOp mop : NonDet (State Unit) α) := by
  unfold doMachineOp
  refine CesAg.bindI (R := fun _ => True) (CesAg.gets (fun s t h => ?_) (fun _ _ h => h) (fun _ _ _ => trivial)) fun ms _ => ?_
  · obtain ⟨o, rfl⟩ := h.1; rfl
  · refine CesAg.bindI (R := fun p : α × MachineState => R p.1) (CesAg.selectF (hdet ms) (hR ms)) fun p hp => ?_
    obtain ⟨r, ms'⟩ := p
    exact CesAg.bindI (R := fun _ => True) (CesAg.modify (fun s t h => ces_Q_ms h ms') trivial) fun _ _ => CesAg.pureI _ hp

theorem ces_loadWordOffs (ptr : ObjRef) (offs : Nat) :
    CesAg (CesQ IsCn) (CesQ IsCn) (fun _ => True) (loadWordOffs ptr offs : NonDet (State Unit) Word) := by
  have hd : Fl4ProofsA64.P3.Det.Det (loadWord (ptr + BitVec.ofNat 64 (offs * wordSize))) := by unfold loadWord; det
  exact ces_doMachineOp (fun ms a ha b hb => hd.det ms a b ha hb) (fun _ _ _ => trivial)

theorem ces_getTcb_kh {Z : Type} [StateExt Z] {s : State Z} {p : ObjRef} {tcb : Tcb} (ht : getTcb p s = some tcb) :
    s.kheap p = some (.tcb tcb) := by
  cases hh : s.kheap p with
  | none => simp [getTcb, readObject, hh] at ht
  | some ko => cases ko <;> simp_all [getTcb, readObject]

theorem ces_outs_asUser_get {Z : Type} [StateExt Z] {s : State Z} {t : ObjRef} {tcb : Tcb} (hk : s.kheap t = some (.tcb tcb))
    (r : Register) : Outs (asUser t (getRegister r) : NonDet (State Z) Word) s {(tcb.tcbArch.tcbContext.userRegs r, s)} := by
  unfold asUser
  have hg : getTcb (Z := Z) t s = some tcb := by simp [getTcb, readObject, hk]
  refine Outs.bind1 (Outs.getsThe' s hg) ?_
  refine Outs.bind1 (Outs.pure' _ _) ?_
  have hsel : Outs (NonDet.selectF (getRegister r (archTcbContextGet tcb.tcbArch)) : NonDet (State Z) (Word × UserContext)) s
      {((tcb.tcbArch.tcbContext.userRegs r, archTcbContextGet tcb.tcbArch), s)} := by
    intro x
    obtain ⟨⟨a, uc'⟩, s'⟩ := x
    show ((a, uc') ∈ (getRegister r (archTcbContextGet tcb.tcbArch)).1 ∧ s' = s) ↔ _
    simp [getRegister, NonDet.gets, Prod.ext_iff, archTcbContextGet]
  refine Outs.bind1 hsel ?_
  refine Outs.bind1 (Outs.pure' _ _) ?_
  refine Outs.bind1 (a := ()) (s' := s) ?_ (Outs.pure' _ _)
  have e : ({tcb with tcbArch := archTcbContextSet (archTcbContextGet tcb.tcbArch) tcb.tcbArch} : Tcb) = tcb := by
    cases tcb; rfl
  rw [e]; exact outs_setObject_same hk

theorem ces_asUser_get {th : ObjRef} (hp : ∀ s, CesI IsCn s → th ≠ idleScPtr) (r : Register) :
    CesAg (CesQ IsCn) (CesQ IsCn) (fun _ => True) (asUser th (getRegister r) : NonDet (State Unit) Word) := by
  intro s t h x hx y hy
  have hp' := hp s h.2
  by_cases hT : ∃ tcb, s.kheap th = some (.tcb tcb)
  · obtain ⟨tcb, hk⟩ := hT
    have hk' : t.kheap th = some (.tcb tcb) := (h.1.kh hp').trans hk
    have ex := (ces_outs_asUser_get hk r x).1 hx
    have ey := (ces_outs_asUser_get hk' r y).1 hy
    rw [Set.mem_singleton_iff] at ex ey
    subst ex; subst ey; exact ⟨rfl, h, trivial⟩
  · exfalso
    unfold asUser at hx
    obtain ⟨a, ha, -⟩ := hx
    have ha' : a ∈ (NonDet.assertOpt (getTcb th s) s).1 := ha
    cases hg : getTcb th s with
    | none => rw [hg] at ha'; cases ha'
    | some tcb => exact hT ⟨tcb, ces_getTcb_kh hg⟩

theorem ces_threadGet {α : Type} {f : Tcb → α} {p : ObjRef} (hp : ∀ s, CesI IsCn s → p ≠ idleScPtr) {R : α → Prop}
    (hR : ∀ tcb, R (f tcb)) : CesAg (CesQ IsCn) (CesQ IsCn) R (threadGet f p : NonDet (State Unit) α) := by
  unfold threadGet
  exact CesAg.bindI (ces_getsThe_tcb hp (R := fun _ => True) fun _ _ _ _ => trivial) fun tcb _ => CesAg.pureI _ (hR tcb)

macro "ces_ag" : tactic => `(tactic| repeat' first
  | exact CesAg.pureI _ trivial
  | exact CesAg.assertOptI _ (fun _ _ => trivial)
  | exact CesAg.assertI _ trivial
  | exact CesAg.fail
  | refine CesAg.bindI (R := fun _ => True) ?_ (fun _ _ => ?_)
  | split)

theorem ces_getMessageInfo {th : ObjRef} (hp : ∀ s, CesI IsCn s → th ≠ idleScPtr) :
    CesAg (CesQ IsCn) (CesQ IsCn) (fun _ => True) (getMessageInfo th : NonDet (State Unit) MessageInfo) := by
  unfold getMessageInfo
  exact CesAg.bindI (ces_asUser_get hp _) fun _ _ => CesAg.pureI _ trivial

theorem ces_lookupIpcBuffer {th : ObjRef} (hp : ∀ s, CesI IsCn s → th ≠ idleScPtr) (b : Bool) :
    CesAg (CesQ IsCn) (CesQ IsCn) (fun _ => True) (lookupIpcBuffer b th : NonDet (State Unit) (Option ObjRef)) := by
  unfold lookupIpcBuffer
  refine CesAg.bindI (R := fun _ => True) (ces_threadGet hp (fun _ => trivial)) fun _ _ => ?_
  refine CesAg.bindI (R := fun sl : CslotPtr => sl = (th, tcbCnodeIndex 2)) (CesAg.pureI _ rfl) fun slot hsl => ?_
  subst hsl
  refine CesAg.bindI (ces_getCap hp _) fun cap _ => ?_
  cases cap <;> ces_ag

theorem ces_mapM_load (p : ObjRef) (l : List Nat) :
    CesAg (CesQ IsCn) (CesQ IsCn) (fun _ => True) (NonDet.mapM (loadWordOffs p) l : NonDet (State Unit) (List Word)) :=
  CesAg.monoR (CesAg.mapM (fun x => ces_loadWordOffs p x) l) (fun _ _ => trivial)

theorem ces_getMrs {th : ObjRef} (hp : ∀ s, CesI IsCn s → th ≠ idleScPtr) (buf : Option ObjRef) (info : MessageInfo) :
    CesAg (CesQ IsCn) (CesQ IsCn) (fun _ => True) (getMrs th buf info : NonDet (State Unit) (List Message)) := by
  unfold getMrs
  refine CesAg.bindI (R := fun _ => True) (ces_threadGet hp (fun _ => trivial)) fun _ _ => ?_
  refine CesAg.bindI (R := fun _ => True) (CesAg.pureI _ trivial) fun _ _ => ?_
  cases buf with
  | none => exact CesAg.bindI (R := fun _ => True) (CesAg.pureI _ trivial) fun _ _ => CesAg.pureI _ trivial
  | some p => exact CesAg.bindI (R := fun _ => True) (ces_mapM_load p _) fun _ _ => CesAg.pureI _ trivial

theorem ces_getExtraCptrs (buf : Option ObjRef) (mi : MessageInfo) :
    CesAg (CesQ IsCn) (CesQ IsCn) (fun _ => True) (getExtraCptrs buf mi : NonDet (State Unit) (List CapRef)) := by
  cases buf with
  | none => exact CesAg.pureI _ trivial
  | some p =>
    unfold getExtraCptrs NonDet.liftM
    exact CesAg.bindI (R := fun _ => True) (ces_mapM_load p _) fun _ _ => CesAg.pureI _ trivial

/-- `lookupExtraCaps` agrees off the idle SC. -/
theorem ces_lookupExtraCaps {th : ObjRef} (hp : ∀ s, CesI IsCn s → th ≠ idleScPtr) (buf : Option Data) (mi : MessageInfo) :
    CesAgE (CesQ IsCn) (CesQ IsCn) (fun _ => True) (lookupExtraCaps th buf mi : NonDetE (State Unit) Fault (List (Cap × CslotPtr))) := by
  unfold lookupExtraCaps
  refine CesAgE.bind (R := fun _ => True) (CesAgE.lift (ces_getExtraCptrs _ _)) (fun _ _ h => h) fun cptrs _ => ?_
  exact CesAgE.mono (CesAgE.mapME (fun cptr => CesAgE.handleE_throw _ (ces_lookupCapAndSlot hp cptr)) cptrs) (fun _ _ => trivial)

end

end

end Fl4ProofsA64.P4
