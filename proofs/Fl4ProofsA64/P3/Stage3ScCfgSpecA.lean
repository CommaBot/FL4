/-
P3 (aarch64, A64-P3 Stage 3, Lift 3d): **the spec walk of FL4's ConfigureFlags** (`invokeFl4SchedControlConfigureFlags`).

From an entry state (action `resume_cur_thread`) every outcome keeps the invariants `LoopInvA` (`SInvXA`, `SIdleA`,
`SActA`) and `SchedValidA`, and changes one heap object: the configured SC (`CfgSpecPostA`: same size, bound TCB,
replies, yield-from and notification; active with a non-empty refill list).

`RefK` does not apply (`scRefillMax` and `consumedTime` change), so the SC-only steps have their own relation
`ScAtA`. FL4's `commit_time` runs when the configured SC is the current one and zeroes `consumedTime`; the post
records it (record edit #8b's zero-consumed fact).

When the configured SC is the invoker's own, `postpone` may put the current thread in the release queue before
`reschedule_required`: `SchedValidA.act` fails in between, so the queue clauses (`SchedQA`) are carried alone and
`chooseNewThread` makes `act` vacuous at the end.

Premises: [P] `hmin` (FL4's minimum budget is the spec's). New module.
-/
import Fl4ProofsA64.P3.ScCfgRunA
import Fl4ProofsA64.P3.Stage3ScYieldSwA
import Fl4ProofsA64.P3.Stage3DelReplyRemoveA
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.Stage3WakeInvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

/-! ## The SC-only relation -/

/-- The SC fields ConfigureFlags' budget steps keep. -/
def ScFixA (y y' : SchedContext) : Prop :=
  y'.scTcb = y.scTcb ∧ y'.scReplies = y.scReplies ∧ y'.scYieldFrom = y.scYieldFrom ∧ y'.scNtfn = y.scNtfn

theorem ScFixA.refl (y : SchedContext) : ScFixA y y := ⟨rfl, rfl, rfl, rfl⟩

theorem ScFixA.trans {x y z : SchedContext} (a : ScFixA x y) (b : ScFixA y z) : ScFixA x z :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

/-- Only the SC at `p` changes (keeping `ScFixA` and its size), and the reprogram flag. -/
structure ScAtA (p : ObjRef) (σ σ' : State Unit) : Prop where
  rest : σ' = { σ with kheap := σ'.kheap, reprogramTimer := σ'.reprogramTimer }
  kh : ∀ q, σ'.kheap q = σ.kheap q ∨ (q = p ∧ ∃ y y' n, σ.kheap q = some (.schedContext y n) ∧
    σ'.kheap q = some (.schedContext y' n) ∧ ScFixA y y')

instance (p : ObjRef) : PreO (ScAtA p) where
  refl σ := ⟨rfl, fun _ => Or.inl rfl⟩
  trans {a b c} h1 h2 := by
    refine ⟨?_, fun q => ?_⟩
    · have x := h1.rest
      have y := h2.rest
      rw [x] at y
      exact y
    · rcases h1.kh q with e1 | ⟨eq, y, y', n, a1, b1, f1⟩
      · rcases h2.kh q with e2 | ⟨eq, z, z', k, a2, b2, f2⟩
        · exact Or.inl (e2.trans e1)
        · exact Or.inr ⟨eq, z, z', k, e1 ▸ a2, b2, f2⟩
      · rcases h2.kh q with e2 | ⟨-, z, z', k, a2, b2, f2⟩
        · exact Or.inr ⟨eq, y, y', n, a1, e2.trans b1, f1⟩
        · rw [b1] at a2
          cases a2
          exact Or.inr ⟨eq, y, z', n, a1, b2, f1.trans f2⟩

theorem ScAtA.ofEq {α : Type} {p : ObjRef} {m : SMonad Unit α} (h : PresR (@Eq (State Unit)) m) :
    PresR (ScAtA p) m := fun s x hx => by
  rw [← h s x hx]
  exact PreO.refl s

theorem ScAtA.upd (p : ObjRef) (f : SchedContext → SchedContext) (h : ∀ y, ScFixA y (f y)) :
    PresR (ScAtA p) (updateSchedContext (Z := Unit) p f) := fun s r hr => by
  obtain ⟨y, n, hk, e⟩ := updateSchedContext_memA p f hr
  rw [e]
  refine ⟨rfl, fun q => ?_⟩
  by_cases eq : q = p
  · subst eq
    exact Or.inr ⟨rfl, y, f y, n, hk, Function.update_self _ _ _, h y⟩
  · exact Or.inl (Function.update_of_ne eq _ _)

/-- The configured SC stays an SC of the same size with the same fixed fields. -/
theorem ScAtA.sc {p : ObjRef} {σ σ' : State Unit} (h : ScAtA p σ σ') {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) :
    ∃ y', σ'.kheap p = some (.schedContext y' n) ∧ ScFixA y y' := by
  rcases h.kh p with e | ⟨-, a, b, k, e1, e2, f⟩
  · exact ⟨y, e.trans hk, .refl y⟩
  · rw [hk] at e1
    cases e1
    exact ⟨b, e2, f⟩

theorem ScAtA.other {p q : ObjRef} {σ σ' : State Unit} (h : ScAtA p σ σ') (hq : q ≠ p) : σ'.kheap q = σ.kheap q :=
  (h.kh q).resolve_right fun a => hq a.1

theorem ScAtA.nonSc {p q : ObjRef} {σ σ' : State Unit} (h : ScAtA p σ σ') {o : KernelObject}
    (hk : σ.kheap q = some o) (ho : ∀ y n, o ≠ .schedContext y n) : σ'.kheap q = some o := by
  rcases h.kh q with e | ⟨-, a, b, k, e1, -⟩
  · exact e.trans hk
  · rw [hk] at e1
    exact absurd (Option.some.inj e1) (ho _ _)

/-! ## The reads -/

theorem getRefills_eqPresA (p : ObjRef) : PresR (@Eq (State Unit)) (getRefills (Z := Unit) p) := by
  unfold getRefills
  refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
  eqpres

theorem getRefillHead_eqPresA (p : ObjRef) : PresR (@Eq (State Unit)) (getRefillHead (Z := Unit) p) := by
  unfold getRefillHead
  eqpres

theorem getRefillTail_eqPresA (p : ObjRef) : PresR (@Eq (State Unit)) (getRefillTail (Z := Unit) p) := by
  unfold getRefillTail
  eqpres

theorem isRoundRobin_eqPresA (p : ObjRef) : PresR (@Eq (State Unit)) (isRoundRobin (Z := Unit) p) := by
  unfold isRoundRobin
  refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
  eqpres

theorem refillSize_eqPresA (p : ObjRef) : PresR (@Eq (State Unit)) (refillSize (Z := Unit) p) := by
  unfold refillSize
  refine PresR.bind (getRefills_eqPresA p) (fun _ => ?_)
  eqpres

theorem refillSingle_eqPresA (p : ObjRef) : PresR (@Eq (State Unit)) (refillSingle (Z := Unit) p) := by
  unfold refillSingle
  refine PresR.bind (refillSize_eqPresA p) (fun _ => ?_)
  eqpres

theorem refillFull_eqPresA (p : ObjRef) : PresR (@Eq (State Unit)) (refillFull (Z := Unit) p) := by
  unfold refillFull
  refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
  eqpres

theorem getScActive_eqPresA (p : ObjRef) : PresR (@Eq (State Unit)) (getScActive (Z := Unit) p) := by
  unfold getScActive
  exact PresR.getsThe _

/-- The structural tactic for `ScAtA p`. -/
local macro "scat" : tactic => `(tactic|
  repeat' (first
    | exact PresR.pure _
    | exact PresR.gets _
    | exact PresR.getsThe _
    | exact PresR.assertOpt _
    | exact PresR.assert _
    | exact PresR.fail
    | exact ScAtA.ofEq (getSchedContext_eqPres _)
    | exact ScAtA.ofEq (getRefills_eqPresA _)
    | exact ScAtA.ofEq (getRefillHead_eqPresA _)
    | exact ScAtA.ofEq (getRefillTail_eqPresA _)
    | exact ScAtA.ofEq (isRoundRobin_eqPresA _)
    | exact ScAtA.ofEq (refillSingle_eqPresA _)
    | exact ScAtA.ofEq (refillFull_eqPresA _)
    | exact ScAtA.ofEq (getScActive_eqPresA _)
    | exact ScAtA.ofEq (getScRefillReady_eqPres _)
    | exact ScAtA.upd _ _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.ite' ?_ ?_
    | refine PresR.whileLoop (fun _ => ?_) _
    | dsimp only
    | split))

/-! ## The refill steps -/

theorem maybeAddEmptyTail_scAtA (p : ObjRef) : PresR (ScAtA p) (maybeAddEmptyTail (Z := Unit) p) := by
  unfold maybeAddEmptyTail refillAddTail
  scat

theorem refillNew_scAtA (p : ObjRef) (n : Nat) (b per : Ticks) :
    PresR (ScAtA p) (refillNew (Z := Unit) p n b per) := by
  unfold refillNew maybeAddEmptyTail refillAddTail setScObjRef
  scat

theorem refillUpdate_scAtA (p : ObjRef) (per b : Ticks) (n : Nat) :
    PresR (ScAtA p) (refillUpdate (Z := Unit) p per b n) := by
  unfold refillUpdate maybeAddEmptyTail refillAddTail updateRefillHd setScObjRef
  scat

theorem chargeEntire_scAtA (p : ObjRef) (u : Ticks) : PresR (ScAtA p) (chargeEntireHeadRefill (Z := Unit) p u) := by
  unfold chargeEntireHeadRefill refillPopHead scheduleUsed updateRefillTl refillAddTail updateRefillHd
  scat

theorem budgetBody_scAtA (p : ObjRef) (limit minimum usage : Ticks) :
    PresR (ScAtA p) (do
      let robin ← isRoundRobin (Z := Unit) p
      Fl4Spec.NonDet.assert (¬robin)
      let usage' ← handleOverrunWith limit p usage
      let head ← getRefillHead p
      Fl4Spec.NonDet.when (usage' > 0 ∧ head.rTime < limit) <| do
        let sc ← getSchedContext p
        let used ← pure { rTime := head.rTime + sc.scPeriod, rAmount := usage' : Refill }
        updateRefillHd p fun r => { r with rAmount := head.rAmount - usage' }
        updateRefillHd p fun r => { r with rTime := head.rTime + usage' }
        scheduleUsed p used
      headInsufficientLoopWith minimum p) := by
  unfold handleOverrunWith headInsufficientLoopWith mergeNonoverlappingHeadRefill chargeEntireHeadRefill
    refillPopHead scheduleUsed updateRefillTl refillAddTail updateRefillHd
  scat

theorem roundRobinBody_scAtA (p : ObjRef) (usage : Ticks) :
    PresR (ScAtA p) (do
      updateRefillHd (Z := Unit) p fun refill => { refill with rAmount := refill.rAmount - usage }
      updateRefillTl p fun refill => { refill with rAmount := refill.rAmount + usage }) := by
  unfold updateRefillTl updateRefillHd
  scat

/-- A computation reading `curSc` first, from a state whose current SC is `p`. -/
theorem atCurScA {α : Type} {p : ObjRef} {f : ObjRef → SMonad Unit α} {σ : State Unit} (hc : σ.curSc = p)
    (h : PresR (ScAtA p) (f p)) {r : α × State Unit}
    (hr : r ∈ ((Fl4Spec.NonDet.gets (fun s : State Unit => s.curSc) >>= f) σ).1) : ScAtA p σ r.2 := by
  rw [nd_gets_bindSc, hc] at hr
  exact h σ r hr

/-- **FL4's `commit_time` on the configured current SC**: SC-only, then `consumedTime := 0`. -/
theorem commitTime_cfgA {p : ObjRef} {σ : State Unit} (hc : σ.curSc = p) {r : Unit × State Unit}
    (hr : r ∈ (fl4CommitTime (Z := Unit) σ).1) :
    ∃ τ, ScAtA p σ τ ∧ r.2 = { τ with consumedTime := 0 } := by
  unfold fl4CommitTime at hr
  rw [nd_gets_bindSc, hc] at hr
  obtain ⟨active, -, hr⟩ := eqPres_mem (getScActive_eqPresA p) hr
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have er : r = ((), { u.2 with consumedTime := 0 }) := hr
  refine ⟨u.2, ?_, by rw [er]⟩
  unfold Fl4Spec.NonDet.when at hu
  split_ifs at hu
  swap
  · have : u = ((), σ) := hu
    rw [this]
    exact PreO.refl _
  rw [nd_gets_bindSc] at hu
  obtain ⟨v, hv, hu⟩ := mem_bindA.1 hu
  have hv' : ScAtA p σ v.2 := by
    split_ifs at hv
    swap
    · have : v = ((), σ) := hv
      rw [this]
      exact PreO.refl _
    obtain ⟨robin, -, hv⟩ := eqPres_mem (isRoundRobin_eqPresA p) hv
    split_ifs at hv
    · unfold refillBudgetCheckRoundRobin at hv
      exact atCurScA hc (roundRobinBody_scAtA p _) hv
    · unfold fl4RefillBudgetCheck refillBudgetCheckWith at hv
      exact atCurScA hc (budgetBody_scAtA p _ _ _) hv
  refine PreO.trans hv' (ScAtA.upd p (fun sc => { sc with scConsumed := sc.scConsumed + σ.consumedTime }) ?_ v.2 u hu)
  exact fun _ => ⟨rfl, rfl, rfl, rfl⟩

/-! ## The refill list after `refill_new` / `refill_update` -/

/-- At `p`: `scRefillMax` kept, a non-empty refill list stays non-empty. -/
def ScGrowA (p : ObjRef) (σ σ' : State Unit) : Prop :=
  ∀ y n, σ.kheap p = some (.schedContext y n) → ∃ y', σ'.kheap p = some (.schedContext y' n) ∧
    y'.scRefillMax = y.scRefillMax ∧ (y.scRefills ≠ [] → y'.scRefills ≠ [])

instance (p : ObjRef) : PreO (ScGrowA p) where
  refl _ y _ h := ⟨y, h, rfl, id⟩
  trans h1 h2 y n h := by
    obtain ⟨y1, k1, e1, r1⟩ := h1 y n h
    obtain ⟨y2, k2, e2, r2⟩ := h2 y1 n k1
    exact ⟨y2, k2, e2.trans e1, r2 ∘ r1⟩

theorem ScGrowA.upd (p : ObjRef) (f : SchedContext → SchedContext)
    (h : ∀ y, (f y).scRefillMax = y.scRefillMax ∧ (y.scRefills ≠ [] → (f y).scRefills ≠ [])) :
    PresR (ScGrowA p) (updateSchedContext (Z := Unit) p f) := fun s r hr y n hk => by
  obtain ⟨z, k, hz, e⟩ := updateSchedContext_memA p f hr
  rw [hk] at hz
  cases hz
  exact ⟨f y, by rw [e]; exact Function.update_self _ _ _, (h y).1, (h y).2⟩

theorem ScGrowA.ofEq {α : Type} {p : ObjRef} {m : SMonad Unit α} (h : PresR (@Eq (State Unit)) m) :
    PresR (ScGrowA p) m := fun s x hx => by
  rw [← h s x hx]
  exact PreO.refl s

theorem maybeAddEmptyTail_growA (p : ObjRef) : PresR (ScGrowA p) (maybeAddEmptyTail (Z := Unit) p) := by
  unfold maybeAddEmptyTail refillAddTail
  refine PresR.bind (ScGrowA.ofEq (isRoundRobin_eqPresA p)) fun _ => PresR.when ?_
  refine PresR.bind (ScGrowA.ofEq (getRefillHead_eqPresA p)) fun _ => ?_
  refine PresR.bind (PresR.pure _) fun _ => ?_
  exact ScGrowA.upd p _ fun y => ⟨rfl, fun _ => by simp [scRefillsUpdate]⟩

/-- At `p`: an SC with `scRefillMax = k` and a non-empty refill list. -/
def ScSetA (p : ObjRef) (k : Nat) (σ : State Unit) : Prop :=
  ∃ y n, σ.kheap p = some (.schedContext y n) ∧ y.scRefillMax = k ∧ y.scRefills ≠ []

theorem ScSetA.grow {p : ObjRef} {k : Nat} {σ σ' : State Unit} (h : ScSetA p k σ) (g : ScGrowA p σ σ') :
    ScSetA p k σ' := by
  obtain ⟨y, n, hk, e, r⟩ := h
  obtain ⟨y', hk', e', r'⟩ := g y n hk
  exact ⟨y', n, hk', e'.trans e, r' r⟩

theorem refillNew_setA {p : ObjRef} {k : Nat} {b per : Ticks} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (refillNew (Z := Unit) p k b per σ).1) : ScSetA p k r.2 := by
  unfold refillNew setScObjRef at hr
  rw [nd_gets_bindSc] at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  obtain ⟨y1, n1, h1, e1⟩ := updateSchedContext_memA p _ ha
  obtain ⟨b', hb, hr⟩ := mem_bindA.1 hr
  obtain ⟨y2, n2, h2, e2⟩ := updateSchedContext_memA p _ hb
  obtain ⟨c, hc, hr⟩ := mem_bindA.1 hr
  obtain ⟨y3, n3, h3, e3⟩ := updateSchedContext_memA p _ hc
  obtain ⟨d, hd, hr⟩ := mem_bindA.1 hr
  have ed : d = (({ rTime := σ.curTime, rAmount := b } : Refill), c.2) := hd
  subst ed
  obtain ⟨f, hf, hr⟩ := mem_bindA.1 hr
  obtain ⟨y4, n4, h4, e4⟩ := updateSchedContext_memA p _ hf
  have m3 : y4.scRefillMax = k := by
    rw [e3] at h4
    simp only [Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at h4
    rw [← h4.1]
    rfl
  have S : ScSetA p k f.2 := by
    exact ⟨scRefillsUpdate (fun _ => [({ rTime := σ.curTime, rAmount := b } : Refill)]) y4, n4,
      by rw [e4]; exact Function.update_self _ _ _, m3, List.cons_ne_nil _ _⟩
  exact S.grow (maybeAddEmptyTail_growA p _ _ hr)

theorem refillUpdate_setA {p : ObjRef} {k : Nat} {b per : Ticks} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (refillUpdate (Z := Unit) p per b k σ).1) : ScSetA p k r.2 := by
  unfold refillUpdate setScObjRef at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  obtain ⟨y1, n1, h1, e1⟩ := updateSchedContext_memA p _ ha
  obtain ⟨b', hb, hr⟩ := mem_bindA.1 hr
  obtain ⟨y2, n2, h2, e2⟩ := updateSchedContext_memA p _ hb
  have m2 : y2.scRefills ≠ [] := by
    rw [e1] at h2
    simp only [Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at h2
    rw [← h2.1]
    simp [scRefillsUpdate]
  have S : ScSetA p k b'.2 := by
    exact ⟨scRefillMaxUpdate (fun _ => k) y2, n2, by rw [e2]; exact Function.update_self _ _ _, rfl, m2⟩
  refine S.grow ?_
  refine (show PresR (ScGrowA p) _ from ?_) _ _ hr
  unfold updateRefillHd maybeAddEmptyTail refillAddTail
  have upd : ∀ f : SchedContext → SchedContext,
      (∀ y, (f y).scRefillMax = y.scRefillMax ∧ (y.scRefills ≠ [] → (f y).scRefills ≠ [])) →
      PresR (ScGrowA p) (updateSchedContext (Z := Unit) p f) := ScGrowA.upd p
  repeat' (first
    | exact PresR.pure _
    | exact PresR.gets _
    | exact ScGrowA.ofEq (getScRefillReady_eqPres _)
    | exact ScGrowA.ofEq (getRefillHead_eqPresA _)
    | exact ScGrowA.ofEq (isRoundRobin_eqPresA _)
    | exact upd _ (fun _ => ⟨rfl, id⟩)
    | exact upd _ (fun _ => ⟨rfl, fun _ => List.cons_ne_nil _ _⟩)
    | exact upd _ (fun _ => ⟨rfl, fun _ => List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩)
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.ite' ?_ ?_
    | dsimp only
    | split)

/-! ## The invariants across the SC-only steps -/

/-- **`LoopInvA` across `ScAtA`** (`RefK` does not apply: `scRefillMax` changes), given the final SC's refill
list, an SC that is not the idle SC, and not the current SC while time is consumed (`curScReady`). -/
theorem LoopInvA.scAtA {p : ObjRef} {σ σ' : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n)
    (R : ScAtA p σ σ') (hr : ∀ y k, σ'.kheap p = some (.schedContext y k) → scActive y = true → y.scRefills ≠ [])
    (hcp : σ.consumedTime ≠ 0 → σ.curSc ≠ p) (hpi : p ≠ idleScPtr) :
    LoopInvA σ' m n := by
  have e := R.rest
  have hcons : σ'.consumedTime = σ.consumedTime := by rw [e]
  have htime : σ'.curTime = σ.curTime := by rw [e]
  have hcur : σ'.curThread = σ.curThread := by rw [e]
  have hidle : σ'.idleThread = σ.idleThread := by rw [e]
  have hcsc : σ'.curSc = σ.curSc := by rw [e]
  have hrq : σ'.readyQueues = σ.readyQueues := by rw [e]
  have hrls : σ'.releaseQueue = σ.releaseQueue := by rw [e]
  have hact : σ'.schedulerAction = σ.schedulerAction := by rw [e]
  have hnode : σ'.interruptIrqNode = σ.interruptIrqNode := by rw [e]
  have tcbF : ∀ q x, σ.kheap q = some (.tcb x) → σ'.kheap q = some (.tcb x) := fun q x hq =>
    R.nonSc hq (fun _ _ e => by cases e)
  have tcbB : ∀ q x, σ'.kheap q = some (.tcb x) → σ.kheap q = some (.tcb x) := fun q x hq => by
    rcases R.kh q with e | ⟨-, a, b, k, -, e2, -⟩
    · exact e ▸ hq
    · rw [hq] at e2; cases e2
  have scF : ∀ q y k, σ.kheap q = some (.schedContext y k) →
      ∃ y', σ'.kheap q = some (.schedContext y' k) ∧ ScFixA y y' := fun q y k hq => by
    by_cases eq : q = p
    · rw [eq] at hq ⊢; exact R.sc hq
    · exact ⟨y, (R.other eq).trans hq, .refl y⟩
  have scB : ∀ q y' k, σ'.kheap q = some (.schedContext y' k) →
      ∃ y, σ.kheap q = some (.schedContext y k) ∧ ScFixA y y' := fun q y' k hq => by
    rcases R.kh q with e | ⟨-, a, b, j, e1, e2, f⟩
    · exact ⟨y', e ▸ hq, .refl _⟩
    · rw [hq] at e2; cases e2; exact ⟨a, e1, f⟩
  have other : ∀ q o, σ'.kheap q = some o → (∀ y n, o ≠ .schedContext y n) → σ.kheap q = some o := fun q o hq ho => by
    rcases R.kh q with e | ⟨-, a, b, j, -, e2, -⟩
    · exact e ▸ hq
    · rw [hq] at e2; exact absurd (Option.some.inj e2) (ho _ _)
  have hct : ∀ k q, capTableAt k q σ' ↔ capTableAt k q σ := fun k q => by
    unfold capTableAt
    rcases R.kh q with e | ⟨-, a, b, j, e1, e2, -⟩
    · rw [e]
    · rw [e1, e2]; simp
  have capB : ∀ q o' b c, σ'.kheap q = some o' → capOf o' b = some c →
      ∃ o, σ.kheap q = some o ∧ capOf o b = some c := fun q o' b c hq hc =>
    ⟨o', other q o' hq (fun _ _ e => by rw [e] at hc; cases hc), hc⟩
  have specCap : ∀ sl, specCapAtA σ' sl = specCapAtA σ sl := fun sl => by
    unfold specCapAtA
    rcases R.kh sl.1 with e | ⟨-, a, b, j, e1, e2, -⟩
    · rw [e]
    · rw [e1, e2]
  have S := h.sinv
  refine
    { sinv :=
        { mc := S.mc
          view := by unfold McView; rw [hidle]; exact S.view
          curTcb := by
            obtain ⟨x, hx⟩ := S.curTcb
            exact ⟨x, by rw [hcur]; exact tcbF _ _ hx⟩
          idleTcb := by
            obtain ⟨x, hx, hs⟩ := S.idleTcb
            exact ⟨x, by rw [hidle]; exact tcbF _ _ hx, hs⟩
          onlyIdle := fun t x hx hs => S.onlyIdle t x (tcbB _ _ hx) hs
          idleSc := by
            obtain ⟨x, y, k, h1, h2, h3, h4⟩ := S.idleSc
            obtain ⟨y', h3', ey⟩ := scF _ _ _ h3
            exact ⟨x, y', k, by rw [hidle]; exact tcbF _ _ h1, h2, h3', by rw [hidle]; exact ey.1.trans h4⟩
          curSc := by
            obtain ⟨y, k, hy⟩ := S.curSc
            obtain ⟨y', h', -⟩ := scF _ _ _ hy
            exact ⟨y', k, by rw [hcsc]; exact h'⟩
          ctQ := fun ha d q => by rw [hcur, hrq]; exact S.ctQ (hact.symm.trans ha) d q
          idleQ := fun d q => by rw [hrq]; exact S.idleQ d q
          rq := fun d q t ht => by
            rw [hrq] at ht
            obtain ⟨x, hx, hr⟩ := S.rq d q t ht
            exact ⟨x, tcbF _ _ hx, hr⟩
          rls := fun t ht => by
            rw [hrls] at ht
            obtain ⟨x, hx⟩ := S.rls t ht
            exact ⟨x, tcbF _ _ hx⟩
          rpos := fun q y' k hq ha => by
            by_cases eq : q = p
            · rw [eq] at hq; exact hr y' k hq ha
            · exact S.rpos q y' k ((R.other eq).symm.trans hq) ha
          irqN := by
            obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := S.irqN
            refine ⟨⟨⟨?_, fun irq hi => ?_⟩, fun irq hi k hk' => ?_⟩, fun irq hi o b c ho hc => ?_,
              fun q o b c ho hc => ?_⟩
            · rw [hnode]; exact hinj
            · rw [hnode]; exact (hct _ _).2 (hcn irq hi)
            · rw [hnode] at hk'; exact hdom irq hi k ((hct _ _).1 hk')
            · rw [hnode] at ho
              obtain ⟨o0, h0, c0⟩ := capB _ _ _ _ ho hc
              exact hsl irq hi o0 b c h0 c0
            · obtain ⟨o0, h0, c0⟩ := capB _ _ _ _ ho hc
              rw [hnode]; exact href q o0 b c h0 c0
          zc := ZeroConsA.back S.zc (fun t ht => by rw [hrls] at ht; exact ht) hcons hcsc
            (fun t x' h0 => ⟨x', tcbB _ _ h0, rfl⟩)
          rlsRun := RlsRunA.back S.rlsRun (fun t ht => by rw [hrls] at ht; exact ht)
            (fun t x hx _ => ⟨x, tcbF _ _ hx, id⟩)
          curScReady := fun hc0 y k hy a => by
            rw [hcons] at hc0
            rw [hcsc, R.other (hcp hc0)] at hy
            rw [htime]
            exact S.curScReady hc0 y k hy a
          faultSt := fun t x h0 f => S.faultSt t x (tcbB _ _ h0) f }
      sidle :=
        { f3 := fun c hc => by
            obtain ⟨x, hx, hs⟩ := h.sidle.f3 c hc
            exact ⟨x, tcbF _ _ hx, hs⟩
          f4 := fun y' k hy => by
            obtain ⟨y, hy0, e⟩ := scB _ _ _ hy
            exact e.2.1.trans (h.sidle.f4 y k hy0)
          f5 := fun q y' k hy ht => by
            obtain ⟨y, hy0, e⟩ := scB _ _ _ hy
            exact h.sidle.f5 q y k hy0 (by rw [← hidle, ← e.1]; exact ht)
          f6 := h.sidle.f6.of_eq specCap
          f7 := fun y k hy => by
            rw [R.other (Ne.symm hpi)] at hy
            rw [htime]
            exact h.sidle.f7 y k hy
          idleSlot := fun c hc => by
            obtain ⟨x, hx, -⟩ := h.sidle.f3 c hc
            have h0 := h.sidle.idleSlot c hc
            unfold vtCapA at h0 ⊢
            rw [tcbF _ _ hx]
            rw [hx] at h0
            exact h0
          idleBound := fun c hc => by
            obtain ⟨x, hx, -⟩ := h.sidle.f3 c hc
            have h0 := h.sidle.idleBound c hc
            unfold vcpuOfA at h0 ⊢
            rw [tcbF _ _ hx]
            rw [hx] at h0
            exact h0 }
      sact :=
        { f1 := fun u eu => by rw [hcur, hidle]; exact h.sact.f1 u (hact.symm.trans eu)
          f2 := by
            obtain ⟨x, hx, hs⟩ := h.sact.f2
            exact ⟨x, by rw [hcur]; exact tcbF _ _ hx, hs⟩ } }

/-- **`SchedValidA` across `ScAtA`** ending with an active SC at `p`. -/
theorem SchedValidA.scAtA {p : ObjRef} {σ σ' : State Unit} (h : SchedValidA σ) (R : ScAtA p σ σ')
    (ha : ∀ y k, σ.kheap p = some (.schedContext y k) → ScActiveAtA σ' p) : SchedValidA σ' := by
  have e := R.rest
  have hcur : σ'.curThread = σ.curThread := by rw [e]
  have hidle : σ'.idleThread = σ.idleThread := by rw [e]
  have hrq : σ'.readyQueues = σ.readyQueues := by rw [e]
  have hrls : σ'.releaseQueue = σ.releaseQueue := by rw [e]
  have hact : σ'.schedulerAction = σ.schedulerAction := by rw [e]
  have act : ∀ q, ScActiveAtA σ q → ScActiveAtA σ' q := fun q ⟨y, k, hy, a⟩ => by
    by_cases eq : q = p
    · rw [eq] at hy ⊢; exact ha y k hy
    · exact ⟨y, k, (R.other eq).trans hy, a⟩
  have tcbF : ∀ q x, σ.kheap q = some (.tcb x) → σ'.kheap q = some (.tcb x) := fun q x hq =>
    R.nonSc hq (fun _ _ e => by cases e)
  have T : ∀ t, ActTcbA σ t → ActTcbA σ' t := fun t ⟨x, sc, h1, h2, h3⟩ => ⟨x, sc, tcbF _ _ h1, h2, act _ h3⟩
  refine ⟨fun d q t ht => ?_, fun ha1 ha2 => ?_, fun t x sc hx hb hs => ?_, fun t ht => ?_⟩
  · rw [hrq] at ht
    obtain ⟨a, b⟩ := h.rq d q t ht
    exact ⟨T t a, by rw [hrls]; exact b⟩
  · rw [hact] at ha1
    rw [hcur, hidle] at ha2
    obtain ⟨a, b⟩ := h.act ha1 ha2
    rw [hcur, hrls]
    exact ⟨T _ a, b⟩
  · have hx0 : σ.kheap t = some (.tcb x) := by
      rcases R.kh t with e | ⟨-, a, b, j, -, e2, -⟩
      · exact e ▸ hx
      · rw [hx] at e2; cases e2
    exact act _ (h.blk t x sc hx0 hb hs)
  · rw [hrls] at ht
    exact T t (h.rls t ht)

/-! ## The queue steps -/

/-- Only the queues and the reprogram flag change; the ready queues shrink. -/
structure QShrinkA (σ σ' : State Unit) : Prop where
  rest : σ' = { σ with readyQueues := σ'.readyQueues, releaseQueue := σ'.releaseQueue,
                       reprogramTimer := σ'.reprogramTimer }
  rq : ∀ d p y, y ∈ σ'.readyQueues d p → y ∈ σ.readyQueues d p

theorem QShrinkA.trans {a b c : State Unit} (h1 : QShrinkA a b) (h2 : QShrinkA b c) : QShrinkA a c := by
  refine ⟨?_, fun d p y h => h1.rq d p y (h2.rq d p y h)⟩
  have x := h1.rest
  have y := h2.rest
  rw [x] at y
  exact y

theorem releaseRemove_shrinkA (t : ObjRef) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (tcbReleaseRemove (Z := Unit) t σ).1) : QShrinkA σ r.2 := by
  unfold tcbReleaseRemove at hr
  rw [nd_gets_bindSc] at hr
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have h1 : u.2 = { σ with reprogramTimer := u.2.reprogramTimer } := by
    unfold Fl4Spec.NonDet.when at hu
    split_ifs at hu
    · have : u = ((), { σ with reprogramTimer := true }) := hu
      rw [this]
    · have : u = ((), σ) := hu
      rw [this]
  obtain ⟨q', hq', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (tcbSchedDequeue t σ.releaseQueue, u.2) := hq'
  subst eq'
  have er : r = ((), { u.2 with releaseQueue := tcbSchedDequeue t σ.releaseQueue }) := hr
  rw [er, h1]
  exact ⟨rfl, fun _ _ _ h => h⟩

/-- `tcb_sched_action` on a TCB rewrites its own queue. -/
theorem schedAct_memA (f : ObjRef → List ObjRef → List ObjRef) {t : ObjRef} {σ : State Unit} {x : Tcb}
    (hx : σ.kheap t = some (.tcb x)) {r : Unit × State Unit}
    (hr : r ∈ (tcbSchedAction (Z := Unit) f t σ).1) :
    r.2 = { σ with readyQueues := (fun d q => if d = x.tcbDomain ∧ q = x.tcbPriority then (f t (σ.readyQueues x.tcbDomain x.tcbPriority)) else (σ.readyQueues d q)) } := by
  unfold tcbSchedAction at hr
  rw [nd_bind_oneSc (threadGet_eqSc _ hx), nd_bind_oneSc (threadGet_eqSc _ hx)] at hr
  have hq : getTcbQueue (Z := Unit) x.tcbDomain x.tcbPriority σ =
      ({(σ.readyQueues x.tcbDomain x.tcbPriority, σ)}, False) := by
    unfold getTcbQueue
    rw [nd_gets_bindSc]
    rfl
  rw [nd_bind_oneSc hq] at hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  have ey : y = (f t (σ.readyQueues x.tcbDomain x.tcbPriority), σ) := hy
  subst ey
  unfold setTcbQueue at hr
  have er : r = ((), { σ with readyQueues := (fun d q => if d = x.tcbDomain ∧ q = x.tcbPriority then (f t (σ.readyQueues x.tcbDomain x.tcbPriority)) else (σ.readyQueues d q)) }) := hr
  rw [er]

theorem dequeue_shrinkA {t : ObjRef} {σ : State Unit} {x : Tcb} (hx : σ.kheap t = some (.tcb x))
    {r : Unit × State Unit} (hr : r ∈ (tcbSchedAction (Z := Unit) tcbSchedDequeue t σ).1) : QShrinkA σ r.2 := by
  rw [schedAct_memA _ hx hr]
  refine ⟨rfl, fun d p y h => ?_⟩
  by_cases e : d = x.tcbDomain ∧ p = x.tcbPriority
  · simp only [if_pos e] at h
    rw [e.1, e.2]
    exact (List.mem_filter.1 h).1
  · simpa only [if_neg e] using h

theorem rqDomPrio_shrinkA {σ σ' : State Unit} (h : RqDomPrio σ) (q : QShrinkA σ σ') : RqDomPrio σ' :=
  fun f d p x hx hm => by
    have hk : σ'.kheap = σ.kheap := by rw [q.rest]
    exact h f d p x (hk ▸ hx) (q.rq d p f hm)

/-- **`SchedValidA`'s queue clauses** (all but `act`). -/
structure SchedQA (σ : State Unit) : Prop where
  rq : ∀ d p t, t ∈ σ.readyQueues d p → ActTcbA σ t ∧ t ∉ σ.releaseQueue
  blk : ∀ t x sc, σ.kheap t = some (.tcb x) → BlockedTsA x.tcbState = true → x.tcbSchedContext = some sc →
    ScActiveAtA σ sc
  rls : ∀ t ∈ σ.releaseQueue, ActTcbA σ t

theorem SchedValidA.toQA {σ : State Unit} (h : SchedValidA σ) : SchedQA σ := ⟨h.rq, h.blk, h.rls⟩

/-- **`postpone`** of a thread-bound SC: the thread leaves its ready queue and may enter the release queue. -/
theorem postpone_memA {p t : ObjRef} {σ : State Unit} {y : SchedContext} {n : Nat} {x : Tcb}
    (hk : σ.kheap p = some (.schedContext y n)) (ht : y.scTcb = some t) (hx : σ.kheap t = some (.tcb x))
    (D : RqDomPrio σ) {r : Unit × State Unit} (hr : r ∈ (postpone (Z := Unit) p σ).1) :
    r.2 = { σ with readyQueues := r.2.readyQueues, releaseQueue := r.2.releaseQueue,
                   reprogramTimer := r.2.reprogramTimer } ∧
      (∀ d q u, u ∈ r.2.readyQueues d q → u ∈ σ.readyQueues d q ∧ u ≠ t) ∧
      (∀ u ∈ r.2.releaseQueue, u = t ∨ u ∈ σ.releaseQueue) := by
  unfold postpone at hr
  have hgp : getScObjRef (Z := Unit) SchedContext.scTcb p σ = ({(y.scTcb, σ)}, False) := by
    unfold getScObjRef
    rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk)]
    rfl
  rw [nd_bind_oneSc hgp, ht,
    nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl)] at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have ea := schedAct_memA _ hx ha
  obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
  have er : r = ((), { b.2 with reprogramTimer := true }) := hr
  unfold tcbReleaseEnqueue at hb
  rw [nd_gets_bindSc] at hb
  obtain ⟨c, hc, hb⟩ := mem_bindA.1 hb
  unfold readyTimesAppend at hc
  obtain ⟨hs, hm⟩ := orderedInsert_spec _ _ _ _ hc
  obtain ⟨d, hd, hb⟩ := mem_bindA.1 hb
  have ed : d = ((), { c.2 with releaseQueue := c.1 }) := hd
  have eb : b.2 = { d.2 with reprogramTimer := b.2.reprogramTimer } := by
    unfold Fl4Spec.NonDet.when at hb
    split_ifs at hb
    · have : b = ((), { d.2 with reprogramTimer := true }) := hb
      rw [this]
    · have : b = ((), d.2) := hb
      rw [this]
  have eall : r.2 = { a.2 with releaseQueue := c.1, reprogramTimer := true } := by
    rw [er]
    show ({ b.2 with reprogramTimer := true } : State Unit) = _
    rw [eb, ed, hs]
  have erq : r.2.readyQueues = a.2.readyQueues := by rw [eall]
  have erl : r.2.releaseQueue = c.1 := by rw [eall]
  refine ⟨by rw [eall, ea], fun d' q u hu => ?_, fun u hu => ?_⟩
  · rw [erq, ea] at hu
    simp only at hu
    split at hu
    · rename_i e
      obtain ⟨m1, m2⟩ := List.mem_filter.1 hu
      refine ⟨by rw [e.1, e.2]; exact m1, fun h => ?_⟩
      simp only [decide_eq_true_eq] at m2
      exact m2 h.symm
    · rename_i e
      refine ⟨hu, fun h => e ?_⟩
      exact D t d' q x hx (h ▸ hu)
  · rw [erl] at hu
    rcases hm u hu with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have : a.2.releaseQueue = σ.releaseQueue := by rw [ea]
      exact this ▸ h

/-- **`sched_context_resume`** on a thread-bound SC: nothing, or `postpone` of the schedulable thread. -/
theorem resume_memA {p t : ObjRef} {σ : State Unit} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (ht : y.scTcb = some t)
    {r : Unit × State Unit} (hr : r ∈ (schedContextResume (Z := Unit) p σ).1) :
    r.2 = σ ∨ (schedulable t σ = true ∧ r ∈ (postpone (Z := Unit) p σ).1) := by
  unfold schedContextResume at hr
  rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk), ht,
    nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl),
    nd_gets_bindSc] at hr
  unfold Fl4Spec.NonDet.when at hr
  split_ifs at hr with hs
  swap
  · have : r = ((), σ) := hr
    exact Or.inl (by rw [this])
  obtain ⟨ts, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨ready, -, hr⟩ := eqPres_mem (getScRefillReady_eqPres p) hr
  obtain ⟨suff, -, hr⟩ := eqPres_mem (getScRefillSufficient_eqPres p 0) hr
  split_ifs at hr
  swap
  · have : r = ((), σ) := hr
    exact Or.inl (by rw [this])
  obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨q, -, hr⟩ := eqPres_mem (by unfold getTcbQueue; eqpres : PresR (@Eq (State Unit))
    (getTcbQueue (Z := Unit) d pr)) hr
  obtain ⟨-, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  exact Or.inr ⟨hs, hr⟩

/-- **The resume tail of ConfigureFlags** (resume, then reschedule or switch) for a bound SC. -/
theorem cfgResume_walkA {p t : ObjRef} {σ : State Unit} {m : McState} {n : Nat} {y : SchedContext} {k : Nat}
    {x : Tcb} (L : LoopInvA σ m n) (V : SchedValidA σ) (D : RqDomPrio σ) (ha : σ.schedulerAction = .resumeCurThread)
    (hk : σ.kheap p = some (.schedContext y k)) (hy : y.scTcb = some t) (hx : σ.kheap t = some (.tcb x))
    (hxp : x.tcbSchedContext = some p) (hact : scActive y = true) (hz : σ.consumedTime ≠ 0 → p ≠ σ.curSc)
    {r : Unit × State Unit}
    (hr : r ∈ ((do
      schedContextResume (Z := Unit) p
      let tcbPtr ← Fl4Spec.NonDet.assertOpt (some t)
      let st ← getThreadState tcbPtr
      let ct ← Fl4Spec.NonDet.gets fun s : State Unit => s.curThread
      if tcbPtr = ct then rescheduleRequired
      else Fl4Spec.NonDet.when (runnable st) <| possibleSwitchTo tcbPtr) σ).1) :
    LoopInvA r.2 m n ∧ SchedValidA r.2 ∧ r.2.kheap = σ.kheap ∧ r.2.consumedTime = σ.consumedTime ∧
      r.2.curSc = σ.curSc ∧ DomKeepA σ r.2 := by
  obtain ⟨a, haR, hr⟩ := mem_bindA.1 hr
  have R := schedContextResume_stepZA p L (fun hne hp => absurd hp (hz hne))
    (fun y' k' t' hk' ht' x' hx' => by
      rw [hk] at hk'
      cases hk'
      rw [hy] at ht'
      cases ht'
      rw [hx] at hx'
      cases hx'
      exact hxp) haR
  have S : a.2.kheap = σ.kheap ∧ a.2.consumedTime = σ.consumedTime ∧ a.2.schedulerAction = .resumeCurThread ∧
      SchedQA a.2 ∧ (t ≠ σ.curThread → SchedValidA a.2) ∧ DomKeepA σ a.2 := by
    rcases resume_memA hk hy haR with e | ⟨hs, hp⟩
    · rw [e]; exact ⟨rfl, rfl, ha, V.toQA, fun _ => V, DomKeepA.refl σ⟩
    obtain ⟨eq, hq, hl⟩ := postpone_memA hk hy hx D hp
    have ek : a.2.kheap = σ.kheap := by rw [eq]
    have ec : a.2.consumedTime = σ.consumedTime := by rw [eq]
    have ea : a.2.schedulerAction = σ.schedulerAction := by rw [eq]
    have ect : a.2.curThread = σ.curThread := by rw [eq]
    have ei : a.2.idleThread = σ.idleThread := by rw [eq]
    have A : ∀ q, ScActiveAtA σ q → ScActiveAtA a.2 q := fun q ⟨z, j, h, c⟩ => ⟨z, j, by rw [ek]; exact h, c⟩
    have Q : SchedQA a.2 := by
      refine ⟨fun d q u hu => ?_, fun u z sc hz hb hs' => ?_, fun u hu => ?_⟩
      · obtain ⟨m1, ne⟩ := hq d q u hu
        obtain ⟨c1, c2⟩ := V.rq d q u m1
        exact ⟨ActTcbA.ofKh ek c1, fun h => (hl u h).elim ne c2⟩
      · rw [ek] at hz
        exact A _ (V.blk u z sc hz hb hs')
      · rcases hl u hu with e | h
        · rw [e]; exact ActTcbA.ofKh ek (schedulable_actA hs).1
        · exact ActTcbA.ofKh ek (V.rls u h)
    refine ⟨ek, ec, ea.trans ha, Q, fun ne => ⟨Q.rq, fun h1 h2 => ?_, Q.blk, Q.rls⟩,
      ⟨by rw [eq], by rw [eq], by rw [eq], by rw [eq]⟩⟩
    rw [ea] at h1
    rw [ect, ei] at h2
    obtain ⟨c1, c2⟩ := V.act h1 h2
    rw [ect]
    exact ⟨ActTcbA.ofKh ek c1, fun h => (hl _ h).elim (fun e => ne e.symm) c2⟩
  obtain ⟨ek, ec, eact, Q, V', D1⟩ := S
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) a.2 = ({(t, a.2)}, False)
    from rfl)] at hr
  have hx' : a.2.kheap t = some (.tcb x) := by rw [ek]; exact hx
  unfold getThreadState at hr
  rw [nd_bind_oneSc (threadGet_eqSc _ hx'), nd_gets_bindSc, R.cur] at hr
  split_ifs at hr with hc
  · obtain ⟨q, e⟩ := rescheduleRequired_memA hr
    have eq := q.1
    have ek2 : r.2.kheap = a.2.kheap := by rw [eq]
    have el : r.2.releaseQueue = a.2.releaseQueue := by rw [eq]
    have noP : ∀ d p' u, u ∈ r.2.readyQueues d p' → u ∈ a.2.readyQueues d p' := fun d p' u hu =>
      (q.2 d p' u hu).resolve_right fun h => by cases eact.symm.trans h.1
    have A : ∀ q', ScActiveAtA a.2 q' → ScActiveAtA r.2 q' := fun q' ⟨z, j, h, c⟩ =>
      ⟨z, j, by rw [ek2]; exact h, c⟩
    refine ⟨R.inv.reschedule hr, ⟨fun d p' u hu => ?_, fun h => ?_, fun u z sc hz hb hs => ?_, fun u hu => ?_⟩,
      ek2.trans ek, (show r.2.consumedTime = a.2.consumedTime by rw [eq]).trans ec,
      (show r.2.curSc = a.2.curSc by rw [eq]).trans R.csc,
      D1.trans ⟨by rw [eq], by rw [eq], by rw [eq], by rw [eq]⟩⟩
    · obtain ⟨c1, c2⟩ := Q.rq d p' u (noP d p' u hu)
      exact ⟨ActTcbA.ofKh ek2 c1, by rw [el]; exact c2⟩
    · rw [e] at h; cases h
    · rw [ek2] at hz
      exact A _ (Q.blk u z sc hz hb hs)
    · rw [el] at hu
      exact ActTcbA.ofKh ek2 (Q.rls u hu)
  · have V2 := V' hc
    unfold Fl4Spec.NonDet.when at hr
    split_ifs at hr with hrun
    swap
    · have : r = ((), a.2) := hr
      rw [this]; exact ⟨R.inv, V2, ek, ec, R.csc, D1⟩
    have tI : ∀ c < n, m.idleThreadOf c ≠ t := fun c hcn e => by
      obtain ⟨z, hz, hs⟩ := R.inv.sidle.f3 c hcn
      rw [e, hx'] at hz
      cases hz
      rw [hs] at hrun
      cases hrun
    have ti : t ≠ a.2.idleThread := fun e => by
      obtain ⟨z, hz, hs⟩ := R.inv.sinv.idleTcb
      rw [← e, hx'] at hz
      cases hz
      rw [hs] at hrun
      cases hrun
    have ho : EnqOkA a.2 m n t := ⟨by rw [R.cur]; exact hc, tI, x, hx', hrun⟩
    obtain ⟨L2, ek2⟩ := R.inv.possibleSwitch ho ti hr
    obtain ⟨qq, -⟩ := possibleSwitchTo_memA t hr
    have ec2 : r.2.consumedTime = a.2.consumedTime := by rw [qq.1]
    have cs2 : r.2.curSc = a.2.curSc := by rw [qq.1]
    have act : ActTcbA a.2 t := ⟨x, p, hx', hxp, y, k, by rw [ek]; exact hk, hact⟩
    have F := possibleSwitchTo_fia t a.2 ⟨Sched.SchedValidA.toFIA V2, act⟩ _ hr
    exact ⟨L2, F.1.toA F.2, ek2.trans ek, ec2.trans ec, cs2.trans R.csc,
      D1.trans ⟨by rw [qq.1], by rw [qq.1], by rw [qq.1], by rw [qq.1]⟩⟩

/-! ## The walk -/

/-- **What ConfigureFlags leaves**: one heap object changed, the configured SC; `consumedTime` zeroed when
`commit_time` ran (a bound current SC). -/
structure CfgSpecPostA (p : ObjRef) (x : SchedContext) (n : Nat) (σ τ : State Unit) : Prop where
  other : ∀ q, q ≠ p → τ.kheap q = σ.kheap q
  sc : ∃ y, τ.kheap p = some (.schedContext y n) ∧ ScFixA x y ∧ scActive y = true ∧ y.scRefills ≠ []
  consumed : τ.consumedTime = if x.scTcb ≠ none ∧ σ.curSc = p then 0 else σ.consumedTime
  /-- The domain schedule is kept. -/
  dom : DomKeepA σ τ

/-- The parameter selection (`refill_new` / `refill_update`) of ConfigureFlags, with its continuation `K`. -/
theorem cfgSelect_walkA {p : ObjRef} {owner : Option ObjRef} {mr : Nat} {budget period : Ticks} {σ : State Unit}
    (ht : ∀ t, owner = some t → ∃ z, σ.kheap t = some (.tcb z)) (hmr : 0 < mr) {β : Type} (K : SMonad Unit β)
    {r : β × State Unit}
    (hr : r ∈ ((if period = budget
      then refillNew (Z := Unit) p MIN_REFILLS budget 0 >>= fun _ => K
      else getScActive p >>= fun active =>
        if active ∧ owner ≠ none
        then Fl4Spec.NonDet.assertOpt owner >>= fun tcbPtr => getThreadState tcbPtr >>= fun st =>
          if runnable st
          then refillUpdate p period budget mr >>= fun _ => K
          else refillNew p mr budget period >>= fun _ => K
        else refillNew p mr budget period >>= fun _ => K) σ).1) :
    ∃ τ, (ScAtA p σ τ ∧ ∃ k, 0 < k ∧ ScSetA p k τ) ∧ r ∈ (K τ).1 := by
  have new : ∀ (k : Nat) (b per : Ticks), 0 < k → r ∈ ((refillNew (Z := Unit) p k b per >>= fun _ => K) σ).1 →
      ∃ τ, (ScAtA p σ τ ∧ ∃ k, 0 < k ∧ ScSetA p k τ) ∧ r ∈ (K τ).1 := fun k b per h0 h => by
    obtain ⟨a, ha, h⟩ := mem_bindA.1 h
    exact ⟨a.2, ⟨refillNew_scAtA p k b per σ a ha, k, h0, refillNew_setA ha⟩, h⟩
  split_ifs at hr with e
  · exact new _ _ _ (by decide) hr
  obtain ⟨active, -, hr⟩ := eqPres_mem (getScActive_eqPresA p) hr
  split_ifs at hr with h
  swap
  · exact new _ _ _ hmr hr
  obtain ⟨t, he⟩ := Option.ne_none_iff_exists'.1 h.2
  obtain ⟨z, hz⟩ := ht t he
  rw [he, nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl)] at hr
  unfold getThreadState at hr
  rw [nd_bind_oneSc (threadGet_eqSc _ hz)] at hr
  split_ifs at hr
  · obtain ⟨a, ha, h⟩ := mem_bindA.1 hr
    exact ⟨a.2, ⟨refillUpdate_scAtA p _ _ _ σ a ha, mr, hmr, refillUpdate_setA ha⟩, h⟩
  · exact new _ _ _ hmr hr

theorem LoopInvA.consumedA {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {c : Ticks}
    (hc : c = 0 ∨ c = σ.consumedTime) : LoopInvA { σ with consumedTime := c } m n := by
  rcases hc with rfl | rfl
  · have S := h.sinv
    exact
      { sinv :=
          { mc := S.mc, view := S.view, curTcb := S.curTcb, idleTcb := S.idleTcb, onlyIdle := S.onlyIdle,
            idleSc := S.idleSc, curSc := S.curSc, ctQ := S.ctQ, idleQ := S.idleQ, rq := S.rq, rls := S.rls,
            rpos := S.rpos
            irqN := by
              obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := S.irqN
              exact ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩
            zc := fun _ _ _ _ _ => rfl
            rlsRun := S.rlsRun
            curScReady := fun h0 => absurd rfl h0
            faultSt := S.faultSt }
        sidle := { f3 := h.sidle.f3, f4 := h.sidle.f4, f5 := h.sidle.f5, f6 := h.sidle.f6.of_eq fun _ => rfl,
                   f7 := h.sidle.f7, idleSlot := h.sidle.idleSlot, idleBound := h.sidle.idleBound }
        sact := { f1 := h.sact.f1, f2 := h.sact.f2 } }
  · exact h

theorem SchedValidA.consumedA {σ : State Unit} (h : SchedValidA σ) (c : Ticks) :
    SchedValidA { σ with consumedTime := c } := { h with }

/-- **Phase 1** (unqueue the bound thread, bill the current SC): a queue-only step, then `consumedTime := c` and an
SC-only step at `p`. -/
theorem cfgPrep_walkA {p : ObjRef} {x : SchedContext} {n0 : Nat} {σ : State Unit} {m : McState} {n : Nat}
    (L : LoopInvA σ m n) (V : SchedValidA σ)
    (hk : σ.kheap p = some (.schedContext x n0)) (ht : ∀ t, x.scTcb = some t → ∃ z, σ.kheap t = some (.tcb z))
    {r : Unit × State Unit}
    (hr : r ∈ ((Fl4Spec.NonDet.when (x.scTcb ≠ none) <| do
      let tcbPtr ← Fl4Spec.NonDet.assertOpt x.scTcb
      tcbReleaseRemove (Z := Unit) tcbPtr
      tcbSchedAction tcbSchedDequeue tcbPtr
      let curSc ← Fl4Spec.NonDet.gets fun s : State Unit => s.curSc
      Fl4Spec.NonDet.when (curSc = p) fl4CommitTime) σ).1) :
    ∃ b, QShrinkA σ b ∧ LoopInvA b m n ∧ SchedValidA b ∧
      ScAtA p { b with consumedTime := if x.scTcb ≠ none ∧ σ.curSc = p then 0 else σ.consumedTime } r.2 := by
  have keep : ∀ b : State Unit, QShrinkA σ b →
      { b with consumedTime := σ.consumedTime } = b := fun b Q => by
    have h : b.consumedTime = σ.consumedTime := by rw [Q.rest]
    rw [← h]
  have Q0 : QShrinkA σ σ := ⟨rfl, fun _ _ _ h => h⟩
  unfold Fl4Spec.NonDet.when at hr
  split_ifs at hr with hb
  swap
  · have e : r = ((), σ) := hr
    refine ⟨σ, Q0, L, V, ?_⟩
    rw [if_neg (fun h => hb h.1), e]
    exact PreO.refl _
  obtain ⟨t, he⟩ := Option.ne_none_iff_exists'.1 hb
  obtain ⟨z, hz⟩ := ht t he
  rw [he, nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False)
    from rfl)] at hr
  obtain ⟨a, haR, hr⟩ := mem_bindA.1 hr
  have Ra := tcbReleaseRemove_stepA t L haR
  have Qa := releaseRemove_shrinkA t haR
  have Va := HT.tcbReleaseRemove t (fun _ => True) (fun _ _ h => h) (fun _ _ h => h) σ
    ⟨Sched.SchedValidA.toFIA V, trivial⟩ _ haR
  have hza : a.2.kheap t = some (.tcb z) := by rw [Qa.rest]; exact hz
  obtain ⟨b, hbR, hr⟩ := mem_bindA.1 hr
  have Rb := tcbSchedDeq_stepA t Ra.inv hbR
  have Qb := dequeue_shrinkA hza hbR
  have Vb := HT.deq t (fun _ => True) (fun _ _ h => h) a.2 ⟨Va.1, trivial⟩ _ hbR
  have Q := Qa.trans Qb
  have ec : b.2.curSc = σ.curSc := by rw [Q.rest]
  have Vb' : SchedValidA b.2 := Vb.1.1.toA Vb.1.2
  refine ⟨b.2, Q, Rb.inv, Vb', ?_⟩
  rw [nd_gets_bindSc, ec] at hr
  split_ifs at hr with hc
  swap
  · have e : r = ((), b.2) := hr
    rw [if_neg (fun h => hc h.2), keep _ Q, e]
    exact PreO.refl _
  obtain ⟨τ, S, e⟩ := commitTime_cfgA (ec.trans hc) hr
  rw [if_pos ⟨hb, hc⟩, e]
  refine ⟨?_, S.kh⟩
  have h := S.rest
  show ({ τ with consumedTime := 0 } : State Unit) = _
  rw [h]

/-- **The spec walk of FL4's ConfigureFlags** from an entry state. -/
theorem cfg_spec_walkA (hmin : fl4MinBudget = MIN_BUDGET) {p : ObjRef} {x : SchedContext} {n0 mr : Nat}
    {budget period : Ticks} {badge flag : Word} {σ : State Unit} {m : McState} {n : Nat} (L : LoopInvA σ m n)
    (V : SchedValidA σ) (D : RqDomPrio σ) (ha : σ.schedulerAction = .resumeCurThread)
    (hk : σ.kheap p = some (.schedContext x n0)) (hmr : 0 < mr)
    (ht : ∀ t, x.scTcb = some t → ∃ z, σ.kheap t = some (.tcb z) ∧ z.tcbSchedContext = some p)
    (hcb : σ.curSc = p → x.scTcb ≠ none) (hpi : p ≠ idleScPtr)
    {r : Unit × State Unit}
    (hr : r ∈ (invokeFl4SchedControlConfigureFlags (Z := Unit)
      (.invokeSchedControlConfigureFlags p budget period mr badge flag) σ).1) :
    LoopInvA r.2 m n ∧ SchedValidA r.2 ∧ CfgSpecPostA p x n0 σ r.2 := by
  have ht' : ∀ t, x.scTcb = some t → ∃ z, σ.kheap t = some (.tcb z) := fun t h =>
    let ⟨z, hz, _⟩ := ht t h
    ⟨z, hz⟩
  unfold invokeFl4SchedControlConfigureFlags at hr
  dsimp only at hr
  rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk)] at hr
  obtain ⟨u1, h1, hr⟩ := mem_bindA.1 hr
  obtain ⟨b, Q, Lb, Vb, S1⟩ := cfgPrep_walkA L V hk ht' h1
  obtain ⟨c, hcdef⟩ : ∃ c, c = if x.scTcb ≠ none ∧ σ.curSc = p then 0 else σ.consumedTime := ⟨_, rfl⟩
  rw [← hcdef] at S1
  have hbc : b.consumedTime = σ.consumedTime := by rw [Q.rest]
  have hbs : b.curSc = σ.curSc := by rw [Q.rest]
  have Lc := Lb.consumedA (c := c) (by
    rw [hcdef, hbc]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl)
  -- with time consumed, the configured SC is not the current one
  have hzc : c ≠ 0 → σ.curSc ≠ p := fun h0 e => h0 (by rw [hcdef, if_pos ⟨hcb e, e⟩])
  have Vc := SchedValidA.consumedA Vb c
  have hkb : b.kheap = σ.kheap := by rw [Q.rest]
  have hkc : ({ b with consumedTime := c } : State Unit).kheap p = some (.schedContext x n0) := by
    show b.kheap p = _
    rw [hkb]; exact hk
  obtain ⟨y1, hy1, F1⟩ := S1.sc hkc
  have htu : ∀ t, x.scTcb = some t → ∃ z, u1.2.kheap t = some (.tcb z) := fun t h => by
    obtain ⟨z, hz⟩ := ht' t h
    exact ⟨z, S1.nonSc (show b.kheap t = _ by rw [hkb]; exact hz) (fun _ _ e => by cases e)⟩
  obtain ⟨τ2, h2, hr⟩ := cfgSelect_walkA (owner := x.scTcb) (mr := mr) (budget := budget) (period := period)
    htu hmr _ hr
  obtain ⟨S2, k, hk0, y2, n2, hy2, hmax, hne⟩ := h2
  have S12 : ScAtA p { b with consumedTime := c } τ2 := PreO.trans S1 S2
  obtain ⟨y2', hy2', F2⟩ := S12.sc hkc
  rw [hy2] at hy2'
  cases hy2'
  have act2 : scActive y2 = true := by
    unfold scActive activeSc
    rw [hmax]
    exact decide_eq_true hk0
  have L2 : LoopInvA τ2 m n := Lc.scAtA S12 (fun y j hy _ => by
    rw [hy2] at hy
    cases hy
    exact hne) (fun h0 => by show b.curSc ≠ p; rw [hbs]; exact hzc h0) hpi
  have V2 : SchedValidA τ2 := SchedValidA.scAtA Vc S12 fun _ _ _ => ⟨y2, n0, hy2, act2⟩
  have e2 := S12.rest
  have a2 : τ2.schedulerAction = .resumeCurThread := by
    rw [e2]; show b.schedulerAction = _; rw [Q.rest]; exact ha
  have c2 : τ2.consumedTime = c := by rw [e2]
  have cs2 : τ2.curSc = σ.curSc := by rw [e2]; exact hbs
  have d2 : DomKeepA σ τ2 :=
    ⟨by rw [e2]; show b.domainIndex = _; rw [Q.rest], by rw [e2]; show b.domainStartIndex = _; rw [Q.rest],
      by rw [e2]; show b.domainList = _; rw [Q.rest], by rw [e2]; show b.archState.armUsGlobalVspace = _; rw [Q.rest]⟩
  have D2 : RqDomPrio τ2 := fun f d q z hz hm => by
    have erq : τ2.readyQueues = b.readyQueues := by rw [e2]
    have hz0 : b.kheap f = some (.tcb z) := by
      rcases S12.kh f with e | ⟨-, a1, a2', j, -, e3, -⟩
      · exact (show τ2.kheap f = b.kheap f from e) ▸ hz
      · rw [hz] at e3; cases e3
    exact (rqDomPrio_shrinkA D Q) f d q z hz0 (erq ▸ hm)
  have o2 : ∀ q, q ≠ p → τ2.kheap q = σ.kheap q := fun q hq => by
    rw [S12.other hq]
    show b.kheap q = _
    rw [hkb]
  -- phase 3: resume
  obtain ⟨u3, h3, hr⟩ := mem_bindA.1 hr
  have P3 : LoopInvA u3.2 m n ∧ SchedValidA u3.2 ∧ u3.2.kheap = τ2.kheap ∧ u3.2.consumedTime = c ∧
      u3.2.curSc = σ.curSc ∧ DomKeepA σ u3.2 := by
    unfold Fl4Spec.NonDet.when at h3
    split_ifs at h3 with hb
    swap
    · have e : u3 = ((), τ2) := h3
      rw [e]; exact ⟨L2, V2, rfl, c2, cs2, d2⟩
    obtain ⟨t, he⟩ := Option.ne_none_iff_exists'.1 hb
    obtain ⟨z, hz, hzp⟩ := ht t he
    have hz2 : τ2.kheap t = some (.tcb z) := by
      rw [o2 t (fun h => by rw [h, hk] at hz; cases hz)]; exact hz
    rw [fl4SchedContextResume_eq_l4v hmin, he] at h3
    obtain ⟨l, v, ek, ec, ecs, ed⟩ := cfgResume_walkA (t := t) L2 V2 D2 a2 hy2 (F2.1.trans he) hz2 hzp act2
      (fun h0 e => hzc (by rw [← c2]; exact h0) (by rw [← cs2]; exact e.symm)) h3
    exact ⟨l, v, ek, ec.trans c2, ecs.trans cs2, d2.trans ed⟩
  obtain ⟨L3, V3, k3, c3, cs3, d3⟩ := P3
  -- phase 4: badge and sporadic flag
  have hy3 : u3.2.kheap p = some (.schedContext y2 n0) := by rw [k3]; exact hy2
  have S4 : PresR (ScAtA p) (do
      setScObjRef (Z := Unit) scBadgeUpdate p badge
      setScObjRef scSporadicUpdate p (testBit flag scSporadicFlag)) :=
    PresR.bind (ScAtA.upd p _ fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ => ScAtA.upd p _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have G4 : PresR (ScGrowA p) (do
      setScObjRef (Z := Unit) scBadgeUpdate p badge
      setScObjRef scSporadicUpdate p (testBit flag scSporadicFlag)) :=
    PresR.bind (ScGrowA.upd p _ fun _ => ⟨rfl, id⟩) fun _ => ScGrowA.upd p _ fun _ => ⟨rfl, id⟩
  have s4 := S4 u3.2 r hr
  obtain ⟨y4, hy4, m4, ne4⟩ := G4 u3.2 r hr y2 n0 hy3
  have act4 : scActive y4 = true := by unfold scActive at act2 ⊢; rw [m4]; exact act2
  refine ⟨L3.scAtA s4 (fun y j hy _ => ?_) (fun h0 => by rw [cs3]; exact hzc (by rw [← c3]; exact h0)) hpi,
    SchedValidA.scAtA V3 s4 fun _ _ _ => ⟨y4, n0, hy4, act4⟩, ?_, ?_, ?_, ?_⟩
  · rw [hy4] at hy
    cases hy
    exact ne4 hne
  · intro q hq
    rw [s4.other hq, k3, o2 q hq]
  · obtain ⟨y4', hy4', F4⟩ := s4.sc hy3
    rw [hy4] at hy4'
    cases hy4'
    exact ⟨y4, hy4, F2.trans F4, act4, ne4 hne⟩
  · have : r.2.consumedTime = u3.2.consumedTime := by rw [s4.rest]
    rw [this, c3, hcdef]
  · exact d3.trans ⟨by rw [s4.rest], by rw [s4.rest], by rw [s4.rest], by rw [s4.rest]⟩

end

end Fl4ProofsA64.P3
