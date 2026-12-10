/-
P4 (DESIGN.md §9), confidentiality **C5, the scheduling-context-local framework** (shared by Slice B `chargeBudget` and Slice C2 `commitTime`).

A monad `m` is **`ScRel p m R`** when, run on a state holding a scheduling context `sc` (size `n`) at `p`, every outcome is the
state with `p` rewritten to `sc'` (same size) and a result, where `R sc a sc'` relates them, and `R` is deterministic. Such a
monad respects the equivalence whenever `p` is readable (`scRel_rr`): both runs see the same `sc`, so they write the same object
(`write_same`), whatever `p`'s label. Closed under `pure`, `bind`, `when`, `assert`, `whileLoop`; primitives: `getSchedContext`,
`updateSchedContext`. No premise beyond `canRead p`; no hook.
-/
import Fl4ProofsA64.P4.AcCsMon
import Fl4ProofsA64.P4.ConfDonate
import Fl4ProofsA64.P4.ConfFrame

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- `m` acts on the scheduling context at `p` only, by the deterministic relation `R`. -/
structure ScRel {α : Type} (p : ObjRef) (m : SMonad DetExt α) (R : SchedContext → α → SchedContext → Prop) : Prop where
  step : ∀ (σ : State DetExt) sc n, σ.kheap p = some (.schedContext sc n) → ∀ x ∈ (m σ).1,
    ∃ sc', R sc x.1 sc' ∧ x.2 = updK σ p (.schedContext sc' n)
  det : ∀ sc a sc1 b sc2, R sc a sc1 → R sc b sc2 → a = b ∧ sc1 = sc2

theorem updK_self_sc (σ : State DetExt) (p : ObjRef) (sc : SchedContext) (n : Nat) :
    (updK σ p (.schedContext sc n)).kheap p = some (.schedContext sc n) := by simp [updK]

theorem updK_updK_sc (σ : State DetExt) (p : ObjRef) (o o' : KernelObject) : updK (updK σ p o) p o' = updK σ p o' := by
  simp [updK]

/-- **A scheduling-context-local monad on a readable context respects the equivalence**, result included. -/
theorem scRel_rr {α : Type} (aag : PASA L) (l : L) {p : ObjRef} {m : SMonad DetExt α} {R : SchedContext → α → SchedContext → Prop}
    (h : ScRel p m R) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hp : aag.canRead p)
    {sc : SchedContext} {n : Nat} (hs : s.kheap p = some (.schedContext sc n)) {x y : α × State DetExt}
    (hx : x ∈ (m s).1) (hy : y ∈ (m t).1) : x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have ht : t.kheap p = some (.schedContext sc n) := by rw [← kheap_eq_of_obs hI hA (Or.inl hp)]; exact hs
  obtain ⟨a, ha, ex⟩ := h.step s sc n hs x hx
  obtain ⟨b, hb, ey⟩ := h.step t sc n ht y hy
  obtain ⟨e1, e2⟩ := h.det _ _ _ _ _ ha hb
  rw [ex, ey, ← e2]
  exact ⟨e1, hI.write_same p (fun _ h => KernelObject.noConfusion h), hA.write_same p (fun _ h => KernelObject.noConfusion h)⟩

theorem updK_same {σ : State DetExt} {p : ObjRef} {o : KernelObject} (hk : σ.kheap p = some o) : updK σ p o = σ := by
  have : Function.update σ.kheap p (some o) = σ.kheap := by rw [← hk]; exact Function.update_eq_self p σ.kheap
  unfold updK
  rw [this]

theorem ScRel.pure {α : Type} (p : ObjRef) (a : α) :
    ScRel p (NonDet.pure a : SMonad DetExt α) (fun sc b sc' => b = a ∧ sc' = sc) where
  step σ sc n hk x hx := by
    have e : x = (a, σ) := hx
    exact ⟨sc, ⟨by rw [e], rfl⟩, by rw [e]; exact (updK_same hk).symm⟩
  det _ _ _ _ _ h1 h2 := ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

theorem ScRel.bind {α β : Type} {p : ObjRef} {m : SMonad DetExt α} {f : α → SMonad DetExt β} {R : SchedContext → α → SchedContext → Prop}
    {S : α → SchedContext → β → SchedContext → Prop} (hm : ScRel p m R) (hf : ∀ a, ScRel p (f a) (S a)) :
    ScRel p (m >>= f) (fun sc b sc'' => ∃ a sc', R sc a sc' ∧ S a sc' b sc'') where
  step σ sc n hk x hx := by
    obtain ⟨y, hy, hx2⟩ := bind_mem hx
    obtain ⟨sc1, hR, ey⟩ := hm.step σ sc n hk y hy
    have hy2 : y.2 = updK σ p (.schedContext sc1 n) := ey
    rw [hy2] at hx2
    obtain ⟨sc2, hS, ex⟩ := (hf y.1).step _ sc1 n (updK_self_sc σ p sc1 n) x hx2
    exact ⟨sc2, ⟨y.1, sc1, hR, hS⟩, by rw [ex, updK_updK_sc]⟩
  det sc a sc1 b sc2 h1 h2 := by
    obtain ⟨a1, c1, r1, s1⟩ := h1
    obtain ⟨a2, c2, r2, s2⟩ := h2
    obtain ⟨rfl, rfl⟩ := hm.det _ _ _ _ _ r1 r2
    exact (hf a1).det _ _ _ _ _ s1 s2

theorem ScRel.get (p : ObjRef) : ScRel p (getSchedContext p : SMonad DetExt SchedContext) (fun sc b sc' => b = sc ∧ sc' = sc) where
  step σ sc n hk x hx := by
    rw [getSchedContext_eq' hk] at hx
    have e : x = (sc, σ) := Set.mem_singleton_iff.mp hx
    exact ⟨sc, ⟨by rw [e], rfl⟩, by rw [e]; exact (updK_same hk).symm⟩
  det _ _ _ _ _ h1 h2 := ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

theorem ScRel.update (p : ObjRef) (f : SchedContext → SchedContext) :
    ScRel p (updateSchedContext p f : SMonad DetExt Unit) (fun sc _ sc' => sc' = f sc) where
  step σ sc n hk x hx := by
    rw [updateSchedContext_eq f hk] at hx
    have e : x = ((), updK σ p (.schedContext (f sc) n)) := Set.mem_singleton_iff.mp hx
    exact ⟨f sc, rfl, by rw [e]⟩
  det _ _ _ _ _ h1 h2 := ⟨rfl, h1.trans h2.symm⟩

theorem ScRel.assert (p : ObjRef) (P : Prop) :
    ScRel p (NonDet.assert P : SMonad DetExt Unit) (fun sc _ sc' => P ∧ sc' = sc) where
  step σ sc n hk x hx := by
    obtain ⟨hP, e⟩ : P ∧ x = ((), σ) := hx
    exact ⟨sc, ⟨hP, rfl⟩, by rw [e]; exact (updK_same hk).symm⟩
  det _ _ _ _ _ h1 h2 := ⟨rfl, h1.2.trans h2.2.symm⟩

theorem ScRel.when {p : ObjRef} {m : SMonad DetExt Unit} {R : SchedContext → Unit → SchedContext → Prop} (hm : ScRel p m R) (c : Prop)
    [Decidable c] : ScRel p (NonDet.when c m) (fun sc b sc' => (c ∧ R sc b sc') ∨ (¬c ∧ sc' = sc)) where
  step σ sc n hk x hx := by
    by_cases hc : c
    · have hx' : x ∈ (m σ).1 := by unfold NonDet.when at hx; rwa [if_pos hc] at hx
      obtain ⟨sc', h1, h2⟩ := hm.step σ sc n hk x hx'
      exact ⟨sc', Or.inl ⟨hc, h1⟩, h2⟩
    · have hx' : x = ((), σ) := by unfold NonDet.when at hx; rw [if_neg hc] at hx; exact hx
      exact ⟨sc, Or.inr ⟨hc, rfl⟩, by rw [hx']; exact (updK_same hk).symm⟩
  det sc a sc1 b sc2 h1 h2 := by
    rcases h1 with ⟨c1, r1⟩ | ⟨c1, r1⟩ <;> rcases h2 with ⟨c2, r2⟩ | ⟨c2, r2⟩
    · exact hm.det _ _ _ _ _ r1 r2
    · exact absurd c1 c2
    · exact absurd c2 c1
    · exact ⟨rfl, r1.trans r2.symm⟩

/-- The rounds of a `whileLoop` on the context: the pair of the loop's condition (on the context) and one round's relation. -/
inductive ScLoop {α : Type} (C : α → SchedContext → Prop) (S : α → SchedContext → α → SchedContext → Prop) :
    α → SchedContext → α → SchedContext → Prop
  | done {a sc} : ¬C a sc → ScLoop C S a sc a sc
  | step {a sc b sc1 c sc2} : C a sc → S a sc b sc1 → ScLoop C S b sc1 c sc2 → ScLoop C S a sc c sc2

theorem ScLoop.det {α : Type} {C : α → SchedContext → Prop} {S : α → SchedContext → α → SchedContext → Prop}
    (hS : ∀ a sc b sc1 b' sc2, S a sc b sc1 → S a sc b' sc2 → b = b' ∧ sc1 = sc2) {a : α} {sc : SchedContext} {c1 : α} {sc1 : SchedContext}
    (h : ScLoop C S a sc c1 sc1) : ∀ {c2 sc2}, ScLoop C S a sc c2 sc2 → c1 = c2 ∧ sc1 = sc2 := by
  induction h with
  | done hn => intro c2 sc2 h2; cases h2 with
    | done _ => exact ⟨rfl, rfl⟩
    | step hc _ _ => exact absurd hc hn
  | step hc hs _ ih => intro c2 sc2 h2; cases h2 with
    | done hn => exact absurd hc hn
    | step _ hs' h' =>
      obtain ⟨rfl, rfl⟩ := hS _ _ _ _ _ _ hs hs'
      exact ih h'

theorem ScRel.whileLoop {α : Type} {p : ObjRef} {cnd : α → State DetExt → Prop} {B : α → SMonad DetExt α} {S : α → SchedContext → α → SchedContext → Prop}
    (C : α → SchedContext → Prop) (hC : ∀ a (σ : State DetExt) sc n, σ.kheap p = some (.schedContext sc n) → (cnd a σ ↔ C a sc))
    (hB : ∀ a, ScRel p (B a) (fun sc b sc' => S a sc b sc')) (a0 : α) :
    ScRel p (NonDet.whileLoop cnd B a0) (fun sc r sc' => ScLoop C S a0 sc r sc') where
  step σ sc n hk x hx := by
    have key : ∀ r0 s0 x, NonDet.WhileResults cnd B r0 s0 x → ∀ sc n, s0.kheap p = some (.schedContext sc n) →
        ∃ sc', ScLoop C S r0 sc x.1 sc' ∧ x.2 = updK s0 p (.schedContext sc' n) := by
      intro r0 s0 x hw
      induction hw with
      | done hn =>
        intro sc n hk
        exact ⟨sc, .done (fun hc => hn ((hC _ _ sc n hk).2 hc)), (updK_same hk).symm⟩
      | @step r s r' s' x2 hc hb _ ih =>
        intro sc n hk
        obtain ⟨sc1, h1, e1⟩ := (hB r).step s sc n hk (r', s') hb
        have e1' : s' = updK s p (.schedContext sc1 n) := e1
        subst e1'
        obtain ⟨sc2, h2, e2⟩ := ih sc1 n (updK_self_sc s p sc1 n)
        exact ⟨sc2, .step ((hC _ _ sc n hk).1 hc) h1 h2, by rw [e2, updK_updK_sc]⟩
    exact key a0 σ x hx sc n hk
  det sc a sc1 b sc2 h1 h2 :=
    ScLoop.det (C := C) (S := S) (fun a sc b sc1 b' sc2 h h' => (hB a).det sc b sc1 b' sc2 h h') h1 h2

/-- `m` is scheduling-context-local at `p` (some deterministic relation). -/
def ScEx {α : Type} (p : ObjRef) (m : SMonad DetExt α) : Prop := ∃ R, ScRel p m R

theorem ScEx.pure {α : Type} (p : ObjRef) (a : α) : ScEx p (NonDet.pure a : SMonad DetExt α) := ⟨_, ScRel.pure p a⟩
theorem ScEx.get (p : ObjRef) : ScEx p (getSchedContext p : SMonad DetExt SchedContext) := ⟨_, ScRel.get p⟩
theorem ScEx.update (p : ObjRef) (f : SchedContext → SchedContext) : ScEx p (updateSchedContext p f : SMonad DetExt Unit) := ⟨_, ScRel.update p f⟩
theorem ScEx.assert (p : ObjRef) (P : Prop) : ScEx p (NonDet.assert P : SMonad DetExt Unit) := ⟨_, ScRel.assert p P⟩
theorem ScEx.bind {α β : Type} {p : ObjRef} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : ScEx p m) (hf : ∀ a, ScEx p (f a)) :
    ScEx p (m >>= f) := by
  obtain ⟨R, hR⟩ := hm
  choose S hS using hf
  exact ⟨_, hR.bind hS⟩
theorem ScEx.when {p : ObjRef} {m : SMonad DetExt Unit} (hm : ScEx p m) (c : Prop) [Decidable c] : ScEx p (NonDet.when c m) :=
  ⟨_, hm.choose_spec.when c⟩
theorem ScEx.whileLoop {α : Type} {p : ObjRef} {cnd : α → State DetExt → Prop} {B : α → SMonad DetExt α} (C : α → SchedContext → Prop)
    (hC : ∀ a (σ : State DetExt) sc n, σ.kheap p = some (.schedContext sc n) → (cnd a σ ↔ C a sc)) (hB : ∀ a, ScEx p (B a)) (a0 : α) :
    ScEx p (NonDet.whileLoop cnd B a0) := by
  choose S hS using hB
  exact ⟨_, ScRel.whileLoop C hC hS a0⟩

/-- A read of the state that depends only on the context at `p`. -/
theorem ScEx.getsThe {α : Type} {p : ObjRef} {f : State DetExt → Option α} (g : SchedContext → Option α)
    (hf : ∀ (σ : State DetExt) sc n, σ.kheap p = some (.schedContext sc n) → f σ = g sc) : ScEx p (NonDet.getsThe f : SMonad DetExt α) :=
  ⟨fun sc a sc' => g sc = some a ∧ sc' = sc, {
    step := fun σ sc n hk x hx => by
      have h1 : f σ = g sc := hf σ sc n hk
      unfold NonDet.getsThe at hx
      rw [h1] at hx
      cases hg : g sc with
      | none => rw [hg] at hx; simp [NonDet.assertOpt, NonDet.fail] at hx
      | some a =>
        rw [hg] at hx
        have e : x = (a, σ) := hx
        exact ⟨sc, ⟨by rw [e], rfl⟩, by rw [e]; exact (updK_same hk).symm⟩
    det := fun _ _ _ _ _ h1 h2 => by
      obtain ⟨a1, b1⟩ := h1; obtain ⟨a2, b2⟩ := h2
      rw [a1] at a2; exact ⟨Option.some.inj a2, b1.trans b2.symm⟩ }⟩

theorem readRefillHead_eq {σ : State DetExt} {p : ObjRef} {sc : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext sc n)) :
    readRefillHead (Z := DetExt) p σ = if sc.scRefills = [] then none else some (refillHd sc) := by
  unfold readRefillHead
  simp only [Bind.bind, ReaderT.bind, Option.bind]
  have : readSchedContext (Z := DetExt) p σ = some sc := by
    unfold readSchedContext readObject; simp [Bind.bind, ReaderT.bind, Option.bind, hk, Lookup.oreturn]
  rw [this]
  by_cases hr : sc.scRefills = [] <;> simp [hr, Lookup.oreturn, Lookup.oassert, Lookup.ofail]

theorem readRefillTail_eq {σ : State DetExt} {p : ObjRef} {sc : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext sc n)) :
    readRefillTail (Z := DetExt) p σ = if sc.scRefills = [] then none else some (refillTl sc) := by
  unfold readRefillTail
  simp only [Bind.bind, ReaderT.bind, Option.bind]
  have : readSchedContext (Z := DetExt) p σ = some sc := by
    unfold readSchedContext readObject; simp [Bind.bind, ReaderT.bind, Option.bind, hk, Lookup.oreturn]
  rw [this]
  by_cases hr : sc.scRefills = [] <;> simp [hr, Lookup.oreturn, Lookup.oassert, Lookup.ofail]

theorem ScEx.getRefillHead (p : ObjRef) : ScEx p (getRefillHead p : SMonad DetExt Refill) :=
  ScEx.getsThe (fun sc => if sc.scRefills = [] then none else some (refillHd sc)) fun _ _ _ hk => readRefillHead_eq hk

theorem ScEx.getRefillTail (p : ObjRef) : ScEx p (getRefillTail p : SMonad DetExt Refill) :=
  ScEx.getsThe (fun sc => if sc.scRefills = [] then none else some (refillTl sc)) fun _ _ _ hk => readRefillTail_eq hk

theorem ScEx.ite {α : Type} {p : ObjRef} {c : Prop} {d : Decidable c} {m1 m2 : SMonad DetExt α} (h1 : ScEx p m1) (h2 : ScEx p m2) :
    ScEx p (@ite _ c d m1 m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1
  · rw [if_neg hc]; exact h2

/-- Extended below, one lemma at a time. -/
syntax "scx_ext" : tactic

macro "scx" : tactic => `(tactic| repeat (first
  | exact ScEx.pure _ _ | exact ScEx.get _ | exact ScEx.update _ _ | exact ScEx.assert _ _
  | exact ScEx.getRefillHead _ | exact ScEx.getRefillTail _ | scx_ext
  | (refine ScEx.bind ?_ (fun _ => ?_)) | (refine ScEx.when ?_ _) | (refine ScEx.ite ?_ ?_)))

theorem headRefillOverrun_eq {σ : State DetExt} {p : ObjRef} {sc : SchedContext} {n : Nat} (u : Ticks)
    (hk : σ.kheap p = some (.schedContext sc n)) :
    headRefillOverrun (Z := DetExt) p u σ =
      if sc.scRefills = [] then none else some (decide ((refillHd sc).rAmount ≤ u ∧ (refillHd sc).rTime < MAX_RELEASE_TIME)) := by
  unfold headRefillOverrun
  simp only [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq hk]
  by_cases hr : sc.scRefills = [] <;> simp [hr, Lookup.oreturn]

theorem refillHeadInsufficient_eq {σ : State DetExt} {p : ObjRef} {sc : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext sc n)) :
    refillHeadInsufficient (Z := DetExt) p σ = if sc.scRefills = [] then none else some (decide ((refillHd sc).rAmount < MIN_BUDGET)) := by
  unfold refillHeadInsufficient
  simp only [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq hk]
  by_cases hr : sc.scRefills = [] <;> simp [hr, Lookup.oreturn]

theorem scEx_refillPopHead (p : ObjRef) : ScEx p (refillPopHead p : SMonad DetExt Refill) := by
  unfold refillPopHead; scx

theorem scEx_updateRefillHd (p : ObjRef) (f : Refill → Refill) : ScEx p (updateRefillHd p f : SMonad DetExt Unit) := by
  unfold updateRefillHd; scx

theorem scEx_updateRefillTl (p : ObjRef) (f : Refill → Refill) : ScEx p (updateRefillTl p f : SMonad DetExt Unit) := by
  unfold updateRefillTl; scx

theorem scEx_mergeNonoverlappingHeadRefill (p : ObjRef) : ScEx p (mergeNonoverlappingHeadRefill p : SMonad DetExt Unit) := by
  unfold mergeNonoverlappingHeadRefill
  exact (scEx_refillPopHead p).bind fun _ => (scEx_updateRefillHd p _).bind fun _ => scEx_updateRefillHd p _

theorem scEx_headInsufficientLoop (p : ObjRef) : ScEx p (headInsufficientLoop p : SMonad DetExt Unit) := by
  unfold headInsufficientLoop
  refine ScEx.whileLoop (fun _ sc => the (if sc.scRefills = [] then none else some (decide ((refillHd sc).rAmount < MIN_BUDGET))) = true) ?_
    (fun _ => scEx_mergeNonoverlappingHeadRefill p) ()
  intro a σ sc n hk
  rw [refillHeadInsufficient_eq hk]

macro_rules
  | `(tactic| scx_ext) => `(tactic| first
    | exact scEx_updateRefillHd _ _ | exact scEx_updateRefillTl _ _ | exact scEx_refillPopHead _
    | exact scEx_headInsufficientLoop _ | exact scEx_mergeNonoverlappingHeadRefill _)

theorem scEx_scheduleUsed (p : ObjRef) (new : Refill) : ScEx p (scheduleUsed p new : SMonad DetExt Unit) := by
  unfold scheduleUsed refillFull refillAddTail getRefills; scx

macro_rules | `(tactic| scx_ext) => `(tactic| exact scEx_scheduleUsed _ _)

theorem scEx_chargeEntireHeadRefill (p : ObjRef) (u : Ticks) : ScEx p (chargeEntireHeadRefill p u : SMonad DetExt Ticks) := by
  unfold chargeEntireHeadRefill refillSingle refillSize getRefills; scx

macro_rules | `(tactic| scx_ext) => `(tactic| exact scEx_chargeEntireHeadRefill _ _)

theorem scEx_handleOverrun (p : ObjRef) (u : Ticks) : ScEx p (handleOverrun p u : SMonad DetExt Ticks) := by
  unfold handleOverrun
  refine ScEx.whileLoop (fun u sc => the (if sc.scRefills = [] then none else
    some (decide ((refillHd sc).rAmount ≤ u ∧ (refillHd sc).rTime < MAX_RELEASE_TIME))) = true) ?_ (fun a => scEx_chargeEntireHeadRefill p a) u
  intro a σ sc n hk
  rw [headRefillOverrun_eq a hk]

macro_rules | `(tactic| scx_ext) => `(tactic| exact scEx_handleOverrun _ _)

/-- The body of `refillBudgetCheck` after the current context pointer is read. -/
def refillBudgetCheckAt (scPtr : ObjRef) (usage : Ticks) : SMonad DetExt Unit := do
  let robin ← isRoundRobin scPtr
  NonDet.assert (¬robin)
  let usage' ← handleOverrun scPtr usage
  let head ← getRefillHead scPtr
  NonDet.when (usage' > 0 ∧ head.rTime < MAX_RELEASE_TIME) <| do
    let sc ← getSchedContext scPtr
    let used ← pure { rTime := head.rTime + sc.scPeriod, rAmount := usage' : Refill }
    updateRefillHd scPtr fun r => { r with rAmount := head.rAmount - usage' }
    updateRefillHd scPtr fun r => { r with rTime := head.rTime + usage' }
    scheduleUsed scPtr used
  headInsufficientLoop scPtr

theorem refillBudgetCheck_eq (usage : Ticks) :
    (refillBudgetCheck usage : SMonad DetExt Unit) = (NonDet.gets fun s : State DetExt => s.curSc) >>= fun p => refillBudgetCheckAt p usage := rfl

theorem scEx_refillBudgetCheckAt (p : ObjRef) (u : Ticks) : ScEx p (refillBudgetCheckAt p u) := by
  unfold refillBudgetCheckAt isRoundRobin; scx

theorem scEx_refillResetRr (p : ObjRef) : ScEx p (refillResetRr p : SMonad DetExt Unit) := by
  unfold refillResetRr; scx

/-- **A scheduling-context-local monad respects the equivalence** on a readable context that exists. -/
theorem ScEx.rr {α : Type} (aag : PASA L) (l : L) {p : ObjRef} {m : SMonad DetExt α} (h : ScEx p m) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hp : aag.canRead p) (hs : ∃ sc n, s.kheap p = some (.schedContext sc n))
    {x y : α × State DetExt} (hx : x ∈ (m s).1) (hy : y ∈ (m t).1) :
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨sc, n, hk⟩ := hs
  exact scRel_rr aag l hR hI hA hp hk hx hy

/-- **`refillBudgetCheck`** on the current scheduling context, readable: the same result and equivalent states. -/
theorem refillBudgetCheck_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hp : aag.canRead s.curSc) (hs : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n)) (usage : Ticks)
    {x y : Unit × State DetExt} (hx : x ∈ ((refillBudgetCheck usage : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((refillBudgetCheck usage : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  rw [refillBudgetCheck_eq] at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  have ea : a = (s.curSc, s) := ha
  have eb : b = (t.curSc, t) := hb
  subst ea eb
  dsimp only at hx1 hy1
  have hc : t.curSc = s.curSc := (hI.curSc (Or.inl hp)).symm
  rw [hc] at hy1
  have h := ScEx.rr aag l (scEx_refillBudgetCheckAt s.curSc usage) hI hA hp hs hx1 hy1
  exact h.2

/-- **`refillResetRr`** on a readable scheduling context. -/
theorem refillResetRr_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef}
    (hp : aag.canRead p) (hs : ∃ sc n, s.kheap p = some (.schedContext sc n))
    {x y : Unit × State DetExt} (hx : x ∈ ((refillResetRr p : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((refillResetRr p : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  ((scEx_refillResetRr p).rr aag l hI hA hp hs hx hy).2

end
end Fl4ProofsA64.P4
