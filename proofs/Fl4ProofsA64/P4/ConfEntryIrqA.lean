/-
P4 (DESIGN.md §9), confidentiality **W10-S3a, AArch64: the interrupt entry at the pair** (`ConfEntryWitA`).

**Transport (`Nt`).** A program `m : ∀ Z, SMonad Z α` that never touches the extension runs at `DetExt` exactly as at `Unit` with the
extension carried along: `Nt mU mD` says the outcomes of `mD s` are the outcomes of `mU (trunc s)` with `s.exst` re-attached (`withExt`).
`Nt` is closed under `pure`, `bind`, `gets`, `modify`, `assert`, `fail`, `ite` and `whileLoop`, and holds of the state accessors by `rfl`;
so `DetEmb` of such an entry is immediate, and the `DetExt` two-run relation `hEV` is the `Unit` one on the outcomes.

Named premises: none yet. New module.
-/
import Fl4ProofsA64.P4.ConfEntryWitA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Wit Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST.BootWit
open Classical

noncomputable section

/-- Re-attach the extension `e` to a `Unit` state. -/
def withExt (e : DetExt) (τ : State Unit) : State DetExt := State.mk τ.toAbstractState e

theorem trunc_withExt (e : DetExt) (τ : State Unit) : trunc (withExt e τ) = τ := by cases τ; rfl

theorem withExt_trunc (s : State DetExt) : withExt s.exst (trunc s) = s := by cases s; rfl

/-- **`mD` is `mU` with the extension carried along.** -/
def Nt {α : Type} (mU : NonDet (State Unit) α) (mD : NonDet (State DetExt) α) : Prop :=
  ∀ (s : State DetExt) y, y ∈ (mD s).1 ↔ ∃ x ∈ (mU (trunc s)).1, y = (x.1, withExt s.exst x.2)

theorem Nt.pure {α : Type} (a : α) : Nt (NonDet.pure a : NonDet (State Unit) α) (NonDet.pure a) := by
  intro s y
  constructor
  · intro h; exact ⟨(a, trunc s), rfl, by rw [Set.mem_singleton_iff.1 h, withExt_trunc]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_singleton_iff.1 hx, withExt_trunc]; exact rfl

theorem Nt.bind {α β : Type} {mU : NonDet (State Unit) α} {mD : NonDet (State DetExt) α}
    {fU : α → NonDet (State Unit) β} {fD : α → NonDet (State DetExt) β} (hm : Nt mU mD) (hf : ∀ a, Nt (fU a) (fD a)) :
    Nt (NonDet.bind mU fU) (NonDet.bind mD fD) := by
  intro s y
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨x', hx', rfl⟩ := (hm s x).1 hx
    obtain ⟨z, hz, rfl⟩ := (hf x'.1 _ y).1 hy
    exact ⟨z, ⟨x', hx', by rw [trunc_withExt] at hz; exact hz⟩, rfl⟩
  · rintro ⟨z, ⟨x', hx', hz⟩, rfl⟩
    exact ⟨(x'.1, withExt s.exst x'.2), (hm s _).2 ⟨x', hx', rfl⟩, (hf x'.1 _ _).2 ⟨z, by rw [trunc_withExt]; exact hz, rfl⟩⟩

theorem Nt.gets {α : Type} {fU : State Unit → α} {fD : State DetExt → α} (h : ∀ s, fD s = fU (trunc s)) :
    Nt (NonDet.gets fU) (NonDet.gets fD) := by
  intro s y
  constructor
  · intro hy; exact ⟨(fU (trunc s), trunc s), rfl, by rw [Set.mem_singleton_iff.1 hy, h, withExt_trunc]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_singleton_iff.1 hx, withExt_trunc]; exact congrArg (fun a => (a, s)) (h s).symm

theorem Nt.modify {fU : State Unit → State Unit} {fD : State DetExt → State DetExt}
    (h : ∀ s, fD s = withExt s.exst (fU (trunc s))) : Nt (NonDet.modify fU) (NonDet.modify fD) := by
  intro s y
  constructor
  · intro hy; exact ⟨((), fU (trunc s)), rfl, by rw [Set.mem_singleton_iff.1 hy, h]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_singleton_iff.1 hx]; exact congrArg (fun a => ((), a)) (h s).symm

theorem Nt.assert (P : Prop) : Nt (NonDet.assert P : NonDet (State Unit) Unit) (NonDet.assert P) := by
  intro s y
  constructor
  · rintro ⟨hP, rfl⟩; exact ⟨((), trunc s), ⟨hP, rfl⟩, by rw [withExt_trunc]⟩
  · rintro ⟨x, ⟨hP, rfl⟩, rfl⟩; exact ⟨hP, by rw [withExt_trunc]⟩

theorem Nt.fail {α : Type} : Nt (NonDet.fail : NonDet (State Unit) α) NonDet.fail := by
  intro s y; constructor
  · intro h; exact h.elim
  · rintro ⟨x, hx, -⟩; exact hx.elim

theorem Nt.ite {α : Type} (c : Prop) [Decidable c] {aU bU : NonDet (State Unit) α} {aD bD : NonDet (State DetExt) α}
    (ha : Nt aU aD) (hb : Nt bU bD) : Nt (if c then aU else bU) (if c then aD else bD) := by
  by_cases h : c <;> simp [h, ha, hb]

/-! ### Exact outcome sets (`Z`-generic)

The finish of the interrupt entry is deterministic up to the machine's `setDeadline`: `Outs m s S` says the outcomes of `m` from `s` are
exactly `S`. Proved once for any extension `Z`, it gives the `Unit` and the `DetExt` runs together. -/

section
variable {Z : Type} [StateExt Z]

/-- The outcomes of `m` from `s` are exactly `S`. -/
def Outs {α : Type} (m : NonDet (State Z) α) (s : State Z) (S : Set (α × State Z)) : Prop := ∀ x, x ∈ (m s).1 ↔ x ∈ S

theorem Outs.pure' {α : Type} (a : α) (s : State Z) : Outs (NonDet.pure a) s {(a, s)} := fun _ => Iff.rfl

theorem Outs.gets' {α : Type} (f : State Z → α) (s : State Z) : Outs (NonDet.gets f) s {(f s, s)} := fun _ => Iff.rfl

theorem Outs.modify' (f : State Z → State Z) (s : State Z) : Outs (NonDet.modify f) s {((), f s)} := fun _ => Iff.rfl

/-- A deterministic first step. -/
theorem Outs.bind1 {α β : Type} {m : NonDet (State Z) α} {f : α → NonDet (State Z) β} {s s' : State Z} {a : α}
    {S : Set (β × State Z)} (hm : Outs m s {(a, s')}) (hf : Outs (f a) s' S) : Outs (NonDet.bind m f) s S := by
  intro y
  constructor
  · rintro ⟨x, hx, hy⟩
    have := (hm x).1 hx
    obtain rfl := Set.mem_singleton_iff.1 this
    exact (hf y).1 hy
  · intro hy
    exact ⟨(a, s'), (hm _).2 rfl, (hf y).2 hy⟩

theorem Outs.modify_id (g : State Z → State Z) {s : State Z} (h : g s = s) : Outs (NonDet.modify g) s {((), s)} :=
  fun x => by
    show x ∈ ({((), g s)} : Set (Unit × State Z)) ↔ x ∈ ({((), s)} : Set (Unit × State Z))
    rw [h]

theorem Outs.when_false {c : Prop} [Decidable c] (hc : ¬ c) {m : NonDet (State Z) Unit} (s : State Z) :
    Outs (NonDet.when c m) s {((), s)} := by
  unfold NonDet.when; rw [if_neg hc]; exact Outs.pure' _ _

theorem Outs.getsThe' {α : Type} {f : State Z → Option α} {a : α} (s : State Z) (h : f s = some a) :
    Outs (NonDet.getsThe f) s {(a, s)} := by
  intro x; unfold NonDet.getsThe; rw [h]; exact Iff.rfl

end

section
variable {Z : Type} [StateExt Z] {sl : U64}

/-- **The facts about the state the finish starts from** (the pair's post-body states). -/
structure FinPre (sl : U64) (s : State Z) : Prop where
  ct : s.curThread = specPtr (bwv RTb)
  cs : s.curSc = specPtr (bwv SCb)
  rq : s.releaseQueue = []
  act : s.schedulerAction = .resumeCurThread
  rt : s.reprogramTimer = true
  cons : s.consumedTime = 0
  tcb : s.kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA WitMsg.copy))
  sc : s.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0)
  nb : ∀ t tc, s.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none

theorem eq_act' (s : State Z) (h : s.schedulerAction = .resumeCurThread) : {s with schedulerAction := .resumeCurThread} = s := by
  rw [← h]

theorem eq_rt' (s : State Z) (h : s.reprogramTimer = true) : {s with reprogramTimer := true} = s := by
  rw [← h]

/-- TCB timers fire nothing: no thread has a bound notification, and the reprogram flag is already set. -/
theorem outs_fl4Awaken {s : State Z} (h : FinPre sl s) : Outs fl4Awaken s {((), s)} := by
  intro x
  show fl4TimerFires s x.2 ↔ x = ((), s)
  constructor
  · intro hf
    have key : ∀ t, fl4TimerFires s t → t = s := by
      intro t ht
      induction ht with
      | refl => rfl
      | tail _ hstep ih =>
        subst ih
        obtain ⟨σ1, h1, rfl⟩ := hstep
        rcases h1 with rfl | ⟨t, tc, n, b, hk, hb, -⟩
        · exact eq_rt' _ h.rt
        · rw [h.nb t tc hk] at hb; cases hb
    obtain ⟨a, y⟩ := x
    exact Prod.ext rfl (key y hf)
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem outs_awaken {s : State Z} (h : FinPre sl s) : Outs (awaken : SMonad Z Unit) s {((), s)} := by
  intro x
  have e : readReleaseQNonEmptyAndReady s = some false := by
    unfold readReleaseQNonEmptyAndReady
    simp [Bind.bind, ReaderT.bind, Lookup.asks, Lookup.oreturn, h.rq]
  have hc : ¬ (the (readReleaseQNonEmptyAndReady s) = true) := by
    rw [e]; simp [the]
  show NonDet.WhileResults _ _ () s x ↔ x = ((), s)
  constructor
  · intro hw
    cases hw with
    | done _ => rfl
    | step hc' _ _ => exact absurd hc' hc
  · rintro rfl; exact NonDet.WhileResults.done hc

theorem outs_checkDomainTime {s : State Z} (hnd : numDomains = 1) :
    Outs (checkDomainTime : SMonad Z Unit) s {((), s)} := by
  unfold checkDomainTime
  refine Outs.bind1 (Outs.gets' _ _) (Outs.when_false ?_ _)
  simp [isCurDomainExpired, hnd]

theorem outs_fl4SelectThread {s : State Z} (h : FinPre sl s) (limit : Nat) :
    Outs (fl4SelectThread limit : SMonad Z Unit) s {((), s)} := by
  unfold fl4SelectThread
  have e1 : Outs (fl4SelectAction limit : SMonad Z Unit) s {((), s)} := by
    unfold fl4SelectAction
    exact Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) (Outs.when_false (by simp [h.act]) _)
  exact Outs.bind1 e1 (Outs.modify_id _ (eq_act' s h.act))

theorem Outs.bind' {α β : Type} {m : NonDet (State Z) α} {f : α → NonDet (State Z) β} {s : State Z} {S : Set (α × State Z)}
    {T : α → State Z → Set (β × State Z)} (hm : Outs m s S) (hf : ∀ a s', (a, s') ∈ S → Outs (f a) s' (T a s')) :
    Outs (NonDet.bind m f) s {y | ∃ a s', (a, s') ∈ S ∧ y ∈ T a s'} := by
  intro y
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x.1, x.2, (hm x).1 hx, (hf _ _ ((hm x).1 hx) y).1 hy⟩
  · rintro ⟨a, s', hS, hy⟩
    exact ⟨(a, s'), (hm _).2 hS, (hf a s' hS y).2 hy⟩

/-- A machine operation embedded in the kernel state: its outcomes are the machine's, the rest of the state kept. -/
theorem Outs.doMachineOp' {α : Type} (mop : NonDet MachineState α) (s : State Z) :
    Outs (doMachineOp mop) s {y | ∃ ms', (y.1, ms') ∈ (mop s.machineState).1 ∧ y.2 = {s with machineState := ms'}} := by
  unfold doMachineOp
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.machineState) s) ?_
  intro y
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨⟨r, ms'⟩, s'⟩ := x
    obtain ⟨hm, hs'⟩ := hx
    rw [hs'] at hy
    have hy' : y = (r, {s with machineState := ms'}) := by
      obtain ⟨z, hz, hy2⟩ := hy
      have hz' : z = ((), {s with machineState := ms'}) := Set.mem_singleton_iff.1 hz
      subst hz'
      exact Set.mem_singleton_iff.1 hy2
    exact ⟨ms', by rw [hy']; exact hm, by rw [hy']⟩
  · rintro ⟨ms', hm, hy⟩
    refine ⟨((y.1, ms'), s), ⟨hm, rfl⟩, ?_⟩
    refine ⟨((), {s with machineState := ms'}), rfl, ?_⟩
    exact Set.mem_singleton_iff.2 (Prod.ext rfl hy)

theorem Outs.congr' {α : Type} {m : NonDet (State Z) α} {s : State Z} {S S' : Set (α × State Z)} (h : Outs m s S) (e : S = S') :
    Outs m s S' := e ▸ h

theorem Outs.assert_true {P : Prop} (hP : P) (s : State Z) : Outs (NonDet.assert P : NonDet (State Z) Unit) s {((), s)} := by
  intro x
  constructor
  · rintro ⟨-, rfl⟩; rfl
  · intro hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨hP, rfl⟩

theorem outs_setObject_same {s : State Z} {p : ObjRef} {o : KernelObject} (h : s.kheap p = some o) :
    Outs (setObject p o : SMonad Z Unit) s {((), s)} := by
  unfold setObject
  refine Outs.bind1 (m := getObject p) (a := o) (s' := s) (Outs.getsThe' s h) ?_
  refine Outs.bind1 (Outs.assert_true rfl s) ?_
  refine Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) ?_
  intro x
  show x ∈ ({((), {s with kheap := Function.update s.kheap p (some o)})} : Set (Unit × State Z)) ↔ _
  rw [Function.update_eq_self_iff.2 h.symm]

theorem outs_updateSchedContext_id {s : State Z} {p : ObjRef} {sc : SchedContext} {n : Nat}
    (h : s.kheap p = some (.schedContext sc n)) (f : SchedContext → SchedContext) (hf : f sc = sc) :
    Outs (updateSchedContext p f : SMonad Z Unit) s {((), s)} := by
  unfold updateSchedContext
  refine Outs.bind1 (m := getObject p) (a := .schedContext sc n) (s' := s) (Outs.getsThe' s h) ?_
  show Outs (setObject p (.schedContext (f sc) n)) s _
  rw [hf]
  exact outs_setObject_same h

theorem Outs.getsThe_eq {α : Type} {f : State Z → Option α} {a : α} (s : State Z) (h : f s = some a) :
    Outs (NonDet.getsThe f) s {(a, s)} := Outs.getsThe' s h

/-- The commit of the current context's time is the identity when no time was consumed. -/
theorem outs_commitTime {s : State Z} (h : FinPre sl s) : Outs (fl4CommitTime : SMonad Z Unit) s {((), s)} := by
  unfold fl4CommitTime
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curSc) s) ?_
  have hsc : readScActive s.curSc s = some (scActive (rootScA wNow sl)) := by
    rw [h.cs]; simp [readScActive, readSchedContext, readObject, h.sc, Bind.bind, ReaderT.bind, Lookup.oreturn]
  refine Outs.bind1 (m := getScActive s.curSc) (a := scActive (rootScA wNow sl)) (s' := s) (Outs.getsThe_eq s hsc) ?_
  have hw : Outs (NonDet.when (scActive (rootScA wNow sl) = true ∧ s.curSc ≠ idleScPtr) (do
      let consumed ← NonDet.gets fun s : State Z => s.consumedTime
      NonDet.when (0 < consumed) (do
        let robin ← isRoundRobin s.curSc
        if robin then refillBudgetCheckRoundRobin consumed else fl4RefillBudgetCheck consumed)
      updateSchedContext s.curSc fun sc => { sc with scConsumed := sc.scConsumed + consumed })) s {((), s)} := by
    by_cases hc : scActive (rootScA wNow sl) = true ∧ s.curSc ≠ idleScPtr
    · unfold NonDet.when; rw [if_pos hc]
      refine Outs.bind1 (Outs.gets' (fun s : State Z => s.consumedTime) s) ?_
      refine Outs.bind1 (Outs.when_false (by simp [h.cons]) s) ?_
      exact outs_updateSchedContext_id (h.cs ▸ h.sc) _ (by simp [h.cons])
    · exact Outs.when_false hc s
  refine Outs.bind1 hw ?_
  exact Outs.modify_id _ (by rw [← h.cons])

theorem outs_tcbSc {s : State Z} (h : FinPre sl s) :
    Outs (getTcbObjRef Tcb.tcbSchedContext s.curThread : SMonad Z (Option ObjRef)) s {(some (specPtr (bwv SCb)), s)} := by
  unfold getTcbObjRef threadGet
  have hg : getTcb (Z := Z) s.curThread s = some (witTcbA WitMsg.copy) := by
    simp [getTcb, readObject, h.ct, h.tcb]
  refine Outs.bind1 (m := NonDet.getsThe (getTcb s.curThread)) (a := witTcbA WitMsg.copy) (s' := s) (Outs.getsThe' s hg) ?_
  exact Outs.pure' _ _

theorem outs_fl4SwitchSchedContext {s : State Z} (h : FinPre sl s) :
    Outs (fl4SwitchSchedContext : SMonad Z Unit) s {((), s)} := by
  unfold fl4SwitchSchedContext
  refine Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) ?_
  refine Outs.bind1 (m := (getTcbObjRef Tcb.tcbSchedContext s.curThread >>= NonDet.assertOpt : SMonad Z ObjRef))
    (a := specPtr (bwv SCb)) (s' := s) ?_ ?_
  · exact Outs.bind1 (outs_tcbSc h) (Outs.pure' _ _)
  · refine Outs.bind1 (Outs.when_false (by simp [h.cs]) s) ?_
    refine Outs.bind1 (Outs.gets' (fun r : State Z => r.reprogramTimer) s) ?_
    have hrt : Outs (NonDet.when (s.reprogramTimer = true) (fl4CommitTime : SMonad Z Unit)) s {((), s)} := by
      unfold NonDet.when; rw [if_pos h.rt]; exact outs_commitTime h
    refine Outs.bind1 hrt ?_
    exact Outs.modify_id _ (by rw [← h.cs])

/-- The deadline FL4 programs after a switch to the root context (no domain schedule, empty release queue). -/
def finDl (timer : State Z → Fl4TimerView) (sl : U64) (s : State Z) : Time :=
  fl4Deadline s.curTime (refillHd (rootScA wNow sl)).rAmount none none (fl4UsToTicks 1) (timer s).earliest

/-- Whether the programmed deadline is kept. -/
def finKeep (timer : State Z → Fl4TimerView) (sl : U64) (s : State Z) : Prop :=
  fl4KeepsDeadline s.curTime (timer s).armed (finDl timer sl s) (decide (s.curThread = s.idleThread))

/-- The outcomes of `fl4SetNextInterrupt`: nothing, or the machine's `setDeadline` (which only changes the machine state). -/
def SnOut (timer : State Z → Fl4TimerView) (sl : U64) (s : State Z) : Set (Unit × State Z) :=
  {y | (finKeep timer sl s ∧ y = ((), s)) ∨
    (¬ finKeep timer sl s ∧ ∃ ms', ((), ms') ∈ (setDeadline (finDl timer sl s) s.machineState).1 ∧
      y = ((), {s with machineState := ms'}))}

theorem outs_fl4SetNextInterrupt {s : State Z} (h : FinPre sl s) (hnd : numDomains = 1) (timer : State Z → Fl4TimerView) :
    Outs (fl4SetNextInterrupt timer : SMonad Z Unit) s (SnOut timer sl s) := by
  unfold fl4SetNextInterrupt
  refine Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) ?_
  refine Outs.bind1 (m := (getTcbObjRef Tcb.tcbSchedContext s.curThread >>= NonDet.assertOpt : SMonad Z ObjRef))
    (a := specPtr (bwv SCb)) (s' := s) (Outs.bind1 (outs_tcbSc h) (Outs.pure' _ _)) ?_
  have hh : readRefillHead (Z := Z) (specPtr (bwv SCb)) s = some (refillHd (rootScA wNow sl)) := by
    simp [readRefillHead, readSchedContext, readObject, h.sc, Lookup.oassert, Lookup.oreturn, Bind.bind, ReaderT.bind, rootScA]
  refine Outs.bind1 (m := getRefillHead (specPtr (bwv SCb))) (a := refillHd (rootScA wNow sl)) (s' := s)
    (Outs.getsThe_eq s hh) ?_
  have hr : Outs (fl4ReleaseDeadline s.releaseQueue : SMonad Z (Option Time)) s {(none, s)} := by
    rw [h.rq]; exact Outs.pure' _ _
  refine Outs.bind1 hr ?_
  have hd : (if numDomains > 1 then some s.domainTime else none : Option Time) = none := by simp [hnd]
  simp only [hd]
  by_cases hK : finKeep timer sl s
  · refine Outs.congr' (S := {((), s)}) ?_ ?_
    · have hK' := hK
      unfold finKeep finDl at hK'
      rw [if_pos hK']; exact Outs.pure' _ _
    · ext y; simp [SnOut, hK]
  · refine Outs.congr' (S := {y | ∃ ms', ((), ms') ∈ (setDeadline (finDl timer sl s) s.machineState).1 ∧
        y = ((), {s with machineState := ms'})}) ?_ ?_
    · have hK' := hK
      unfold finKeep finDl at hK'
      rw [if_neg hK']
      show Outs (doMachineOp (setDeadline (finDl timer sl s))) s _
      intro y
      rw [(Outs.doMachineOp' _ s) y]
      constructor
      · rintro ⟨ms', hm, hy⟩; exact ⟨ms', hm, Prod.ext rfl hy⟩
      · rintro ⟨ms', hm, hy⟩; exact ⟨ms', hm, congrArg Prod.snd hy⟩
    · ext y; simp [SnOut, hK]

/-- The outcomes of the finish: `SnOut`'s states with the reprogram flag cleared. -/
def FinOut (timer : State Z → Fl4TimerView) (sl : U64) (s : State Z) : Set (Unit × State Z) :=
  {y | ∃ x ∈ SnOut timer sl s, y = ((), {x.2 with reprogramTimer := false})}

theorem outs_fl4ScAndTimer {s : State Z} (h : FinPre sl s) (hnd : numDomains = 1) (timer : State Z → Fl4TimerView) :
    Outs (fl4ScAndTimer timer : SMonad Z Unit) s (FinOut timer sl s) := by
  unfold fl4ScAndTimer
  refine Outs.bind1 (outs_fl4SwitchSchedContext h) ?_
  refine Outs.bind1 (Outs.gets' (fun r : State Z => r.reprogramTimer) s) ?_
  unfold NonDet.when; rw [if_pos h.rt]
  have := Outs.bind' (outs_fl4SetNextInterrupt h hnd timer) (f := fun _ => NonDet.modify fun r : State Z => {r with reprogramTimer := false})
    (T := fun _ s' => {((), {s' with reprogramTimer := false})}) (fun a s' _ => Outs.modify' _ s')
  refine Outs.congr' this ?_
  ext y; constructor
  · rintro ⟨a, s', hS, hy⟩
    exact ⟨(a, s'), hS, Set.mem_singleton_iff.1 hy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, x.2, hx, rfl⟩

theorem outs_finishAfter {s : State Z} (hct : s.curThread = specPtr (bwv RTb))
    (htcb : s.kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA WitMsg.copy))) :
    Outs (fl4FinishAfterSchedule : SMonad Z Unit) s {((), s)} := by
  have hg : ∀ {α : Type} (f : Tcb → α), Outs (threadGet f s.curThread : SMonad Z α) s {(f (witTcbA WitMsg.copy), s)} := by
    intro α f
    unfold threadGet
    have hg : getTcb (Z := Z) s.curThread s = some (witTcbA WitMsg.copy) := by simp [getTcb, readObject, hct, htcb]
    exact Outs.bind1 (m := NonDet.getsThe (getTcb s.curThread)) (a := witTcbA WitMsg.copy) (s' := s) (Outs.getsThe' s hg)
      (Outs.pure' _ _)
  have hact : Outs (fl4ActivateThread : SMonad Z Unit) s {((), s)} := by
    unfold fl4ActivateThread
    refine Outs.bind1 (Outs.gets' (fun r : State Z => r.curThread) s) ?_
    refine Outs.bind1 (m := getTcbObjRef Tcb.tcbYieldTo s.curThread) (a := (witTcbA WitMsg.copy).tcbYieldTo) (s' := s)
      (hg _) ?_
    refine Outs.bind1 (Outs.when_false (by simp [witTcbA, rootTcbA, defaultTcb]) s) ?_
    unfold fl4ActivateState
    refine Outs.bind1 (m := getThreadState s.curThread) (a := (witTcbA WitMsg.copy).tcbState) (s' := s) (hg _) ?_
    exact Outs.pure' _ _
  unfold fl4FinishAfterSchedule
  refine Outs.bind1 hact ?_
  refine Outs.bind1 (Outs.gets' (fun r : State Z => r.curThread) s) ?_
  unfold fl4VcpuCheck
  refine Outs.bind1 (m := getThreadState s.curThread) (a := (witTcbA WitMsg.copy).tcbState) (s' := s) (hg _) ?_
  exact Outs.when_false (by simp [witTcbA, rootTcbA]) s

/-- **The finish of the interrupt entry**: its outcomes are exactly `FinOut`. -/
theorem outs_fl4Finish {s : State Z} (h : FinPre sl s) (hnd : numDomains = 1) (limit : Nat) (timer : State Z → Fl4TimerView) :
    Outs (fl4Finish limit timer : SMonad Z Unit) s (FinOut timer sl s) := by
  unfold fl4Finish fl4Schedule
  have hs : Outs (fl4Awaken >>= fun _ => awaken >>= fun _ => checkDomainTime >>= fun _ => fl4SelectThread limit >>= fun _ =>
      fl4ScAndTimer timer : SMonad Z Unit) s (FinOut timer sl s) :=
    Outs.bind1 (outs_fl4Awaken h) (Outs.bind1 (outs_awaken h) (Outs.bind1 (outs_checkDomainTime hnd)
      (Outs.bind1 (outs_fl4SelectThread h limit) (outs_fl4ScAndTimer h hnd timer))))
  have := Outs.bind' hs (f := fun _ => fl4FinishAfterSchedule) (T := fun _ s' => {((), s')}) (fun a s' hS => by
    obtain ⟨x, hx, hy⟩ := hS
    have hy' : s' = {x.2 with reprogramTimer := false} := (Prod.mk.inj hy).2
    subst hy'
    have hc : x.2.curThread = specPtr (bwv RTb) ∧ x.2.kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA WitMsg.copy)) := by
      rcases hx with ⟨-, rfl⟩ | ⟨-, ms', -, rfl⟩ <;> exact ⟨h.ct, h.tcb⟩
    exact outs_finishAfter hc.1 hc.2)
  refine Outs.congr' this ?_
  ext y; constructor
  · rintro ⟨a, s', ⟨x, hx, hxs⟩, hy⟩
    have e1 : s' = {x.2 with reprogramTimer := false} := (Prod.mk.inj hxs).2
    have e2 : y = ((), s') := Set.mem_singleton_iff.1 hy
    exact ⟨x, hx, by rw [e2, e1]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(), {x.2 with reprogramTimer := false}, ⟨x, hx, rfl⟩, rfl⟩

end

end

end Fl4ProofsA64.P4
