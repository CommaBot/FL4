/-
P4 (DESIGN.md §9), confidentiality **W10-S3a, AArch64: the interrupt entry at the pair** (`ConfEntryIrqA`, over `ConfEntryWitA`).

**Transport (`Nt`).** A program `m : ∀ Z, SMonad Z α` that never touches the extension runs at `DetExt` exactly as at `Unit` with the
extension carried along: `Nt mU mD` says the outcomes of `mD s` are the outcomes of `mU (trunc s)` with `s.exst` re-attached (`withExt`).
`Nt` is closed under `pure`, `bind`, `gets`, `modify`, `assert`, `fail`, `ite` and `whileLoop`, and holds of the state accessors by `rfl`;
so `DetEmb` of such an entry is immediate, and the `DetExt` two-run relation `hEV` is the `Unit` one on the outcomes.

Named premises (`witPair_closed`): [P] `OpaqueWA`, plus the P3 witness's IRQ-oracle fact `hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val`,
two `WClock` facts (`ha`, `ha'`), `hsl`, and `hr`. No [J] or [W]. New module.
-/
import Fl4ProofsA64.P4.ConfEntryWitA
import Fl4ProofsA64.P4.ConfSchedSc

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Wit Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST.BootWit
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
structure FinPreI (sl : U64) (s : State Z) : Prop where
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
theorem outs_fl4Awaken {s : State Z} (h : FinPreI sl s) : Outs fl4Awaken s {((), s)} := by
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

theorem outs_awaken {s : State Z} (h : FinPreI sl s) : Outs (awaken : SMonad Z Unit) s {((), s)} := by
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

theorem outs_fl4SelectThread {s : State Z} (h : FinPreI sl s) (limit : Nat) :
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
theorem outs_commitTime {s : State Z} (h : FinPreI sl s) : Outs (fl4CommitTime : SMonad Z Unit) s {((), s)} := by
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

theorem outs_tcbSc {s : State Z} (h : FinPreI sl s) :
    Outs (getTcbObjRef Tcb.tcbSchedContext s.curThread : SMonad Z (Option ObjRef)) s {(some (specPtr (bwv SCb)), s)} := by
  unfold getTcbObjRef threadGet
  have hg : getTcb (Z := Z) s.curThread s = some (witTcbA WitMsg.copy) := by
    simp [getTcb, readObject, h.ct, h.tcb]
  refine Outs.bind1 (m := NonDet.getsThe (getTcb s.curThread)) (a := witTcbA WitMsg.copy) (s' := s) (Outs.getsThe' s hg) ?_
  exact Outs.pure' _ _

theorem outs_fl4SwitchSchedContext {s : State Z} (h : FinPreI sl s) :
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

theorem outs_fl4SetNextInterrupt {s : State Z} (h : FinPreI sl s) (hnd : numDomains = 1) (timer : State Z → Fl4TimerView) :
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

theorem outs_fl4ScAndTimer {s : State Z} (h : FinPreI sl s) (hnd : numDomains = 1) (timer : State Z → Fl4TimerView) :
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
theorem outs_fl4Finish {s : State Z} (h : FinPreI sl s) (hnd : numDomains = 1) (limit : Nat) (timer : State Z → Fl4TimerView) :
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

/-! ### The entry body -/

def rawTick (ms : MachineState) : Ticks := fl4RawCounterOracle (ms.timeState + 1)

def rawMs (ms : MachineState) : MachineState := {ms with timeState := ms.timeState + 1, lastMachineTime := rawTick ms}

/-- The state after the timestamp. -/
def tsS (s : State Z) : State Z := fl4TimestampState (rawTick s.machineState) {s with machineState := rawMs s.machineState}

theorem outs_fl4UpdateTimestamp (s : State Z) : Outs (fl4UpdateTimestamp : SMonad Z Unit) s {((), tsS s)} := by
  unfold fl4UpdateTimestamp
  have h1 : Outs (doMachineOp fl4ReadRawCounter : SMonad Z Ticks) s
      {(rawTick s.machineState, {s with machineState := rawMs s.machineState})} := by
    refine Outs.congr' (Outs.doMachineOp' fl4ReadRawCounter s) ?_
    ext y; constructor
    · rintro ⟨ms', hm, hy⟩
      have hm' : (y.1, ms') = (rawTick s.machineState, rawMs s.machineState) := hm
      obtain ⟨e1, e2⟩ := Prod.mk.inj hm'
      exact Prod.ext e1 (by rw [hy, e2])
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      exact ⟨rawMs s.machineState, by rw [hy]; rfl, by rw [hy]⟩
  exact Outs.bind1 h1 (Outs.modify' _ _)

theorem outs_fl4CheckBudget {s : State Z} (hcs : s.curSc = specPtr (bwv SCb))
    (hsc : s.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0)) (hcons : s.consumedTime = 0)
    (hsuf : fl4RefillSufficient 0 (refillHd (rootScA wNow sl)) = true) (hnd : numDomains = 1) :
    Outs (fl4CheckBudget : SMonad Z Bool) s {(true, s)} := by
  unfold fl4CheckBudget
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curSc) s) ?_
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.consumedTime) s) ?_
  have hf : (do let head ← readRefillHead (Z := Z) s.curSc; Lookup.oreturn (fl4RefillSufficient s.consumedTime head)) s = some true := by
    have hne : (rootScA wNow sl).scRefills ≠ [] := by simp [rootScA]
    rw [hcs, hcons]
    simp [readRefillHead, readSchedContext, readObject, hsc, Lookup.oassert, Lookup.oreturn, Bind.bind, ReaderT.bind, hne] <;> first | exact hsuf | simpa using hsuf
  refine Outs.bind1 (m := fl4GetScRefillSufficient s.curSc s.consumedTime) (a := true) (s' := s) (Outs.getsThe' s hf) ?_
  rw [if_pos rfl]
  refine Outs.bind1 (Outs.gets' isCurDomainExpired s) ?_
  have : isCurDomainExpired s = false := by simp [isCurDomainExpired, hnd]
  rw [this]
  exact Outs.pure' _ _

theorem outs_ack (i : Irq) (s : State Z) : Outs (doMachineOp (ackInterrupt i) : SMonad Z Unit) s {((), s)} := by
  refine Outs.congr' (Outs.doMachineOp' (ackInterrupt i) s) ?_
  ext y; constructor
  · rintro ⟨ms', hm, hy⟩
    have hm' : ((y.1, ms')) = ((), s.machineState) := hm
    obtain ⟨e1, e2⟩ := Prod.mk.inj hm'
    rw [Set.mem_singleton_iff]
    exact Prod.ext e1 (by rw [hy, e2])
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    exact ⟨s.machineState, by rw [hy]; rfl, by rw [hy]⟩

/-- **The accepted reserved interrupt**: the oracle's line, unmasked, in the reserved state: only the machine counts the read. -/
theorem outs_maybeHandle {s : State Z} {i : Irq} (hor : irqOracle (s.machineState.irqState + 1) = i)
    (hm : s.machineState.irqMasks i = false) (hst : s.interruptStates i = .irqReserved) (hmax : ¬ i > maxIRQ)
    (h1 : i ≠ irqVGICMaintenance) (h2 : irqVppiEventIndex i = none) :
    Outs (fl4MaybeHandleInterrupt false : SMonad Z Unit) s {((), {s with machineState := irqBumpA s.machineState})} := by
  unfold fl4MaybeHandleInterrupt
  have hg : Outs (doMachineOp (getActiveIRQ false) : SMonad Z (Option Irq)) s
      {(some i, {s with machineState := irqBumpA s.machineState})} := by
    refine Outs.congr' (Outs.doMachineOp' (getActiveIRQ false) s) ?_
    ext y; constructor
    · rintro ⟨ms', hm', hy⟩
      rw [getActiveIRQ_eqA s.machineState i hor hm] at hm'
      have hm'' : (y.1, ms') = (some i, irqBumpA s.machineState) := hm'
      obtain ⟨e1, e2⟩ := Prod.mk.inj hm''
      rw [Set.mem_singleton_iff]
      exact Prod.ext e1 (by rw [hy, e2])
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      refine ⟨irqBumpA s.machineState, ?_, by rw [hy]⟩
      rw [getActiveIRQ_eqA s.machineState i hor hm, hy]; rfl
  refine Outs.bind1 hg ?_
  show Outs (fl4HandleInterrupt i) _ _
  unfold fl4HandleInterrupt
  rw [if_neg hmax]
  have hrs : Outs (handleReservedIrq i : SMonad Z Unit) {s with machineState := irqBumpA s.machineState}
      {((), {s with machineState := irqBumpA s.machineState})} := by
    unfold handleReservedIrq
    refine Outs.bind1 (Outs.when_false h1 _) ?_
    exact Outs.when_false (by simp [h2]) _
  refine Outs.bind1 (Outs.gets' _ _) ?_
  simp only [hst]
  show Outs (handleReservedIrq i >>= fun _ => doMachineOp (ackInterrupt i) : SMonad Z Unit) _ _
  exact Outs.bind1 hrs (outs_ack _ _)


/-- The state after the entry body: the timestamp and the accepted interrupt's read of the interrupt controller. -/
def bodyS (s : State Z) : State Z := {tsS s with machineState := irqBumpA (tsS s).machineState}

theorem fl4CallKernel_interruptZ (limit : Nat) (timer : State Z → Fl4TimerView) :
    fl4CallKernel (Z := Z) limit timer false .interrupt =
      (fl4AcceptedIrqBody (fl4MaybeHandleInterrupt (Z := Z) false) >>= fun _ => fl4Finish limit timer) := by
  funext σ
  unfold fl4CallKernel fl4HandleEvent withoutPreemption fl4AcceptedIrqBody fl4Finish
  simp only [NonDetE.handleE, NonDetE.liftE, ExceptT.run_mk, ExceptT.run_lift]
  have bb : ∀ {α β : Type} (m : NonDet (State Z) α) (f : α → NonDet (State Z) β),
      NonDet.bind m f = (m >>= f) := fun _ _ => rfl
  have mm : ∀ {α β : Type} (f : α → β) (m : NonDet (State Z) α),
      (f <$> m) = (m >>= fun a => pure (f a)) := fun _ _ => rfl
  simp only [bb, mm]
  rw [nd_bind_assocSc, nd_bind_assocSc]
  have pp : ∀ {α : Type} (a : α), (NonDet.pure a : NonDet (State Z) α) = pure a := fun _ => rfl
  simp only [pp, nd_pure_bindA]

section
variable {uw : U64 → U64}

theorem tsS_facts {m : U64} {s : State Z} (hW : s.toAbstractState = (witISA m sl uw).toAbstractState) :
    (tsS s).curSc = specPtr (bwv SCb) ∧ (tsS s).kheap = (witISA m sl uw).kheap ∧ (tsS s).consumedTime = 0 ∧
    (tsS s).machineState.irqState = (witISA m sl uw).machineState.irqState ∧
    (tsS s).machineState.irqMasks = (witISA m sl uw).machineState.irqMasks ∧
    (tsS s).interruptStates = (witISA m sl uw).interruptStates := by
  have e : ∀ {α : Type} (f : AbstractState → α), f s.toAbstractState = f (witISA m sl uw).toAbstractState :=
    fun f => congrArg f hW
  refine ⟨(e AbstractState.curSc).trans rfl, e AbstractState.kheap, ?_, (e fun a => a.machineState.irqState).trans rfl,
    (e fun a => a.machineState.irqMasks).trans rfl, e AbstractState.interruptStates⟩
  have h1 := e AbstractState.consumedTime
  have h2 := e AbstractState.curTime
  have h3 := e AbstractState.machineState
  show s.consumedTime + (rawTick s.machineState - s.curTime) = 0
  rw [h1, h2, h3]
  have hr : rawTick (witISA m sl uw).machineState = wNow.bv := rfl
  show (0 : Ticks) + (rawTick (witISA m sl uw).machineState - wNow.bv) = 0
  rw [hr]; simp

theorem finPre_body {m : U64} {s : State Z} (hW : s.toAbstractState = (witISA m sl uw).toAbstractState) :
    FinPreI sl (bodyS s) := by
  have e : ∀ {α : Type} (f : AbstractState → α), f s.toAbstractState = f (witISA m sl uw).toAbstractState :=
    fun f => congrArg f hW
  have hk : s.kheap = (witISA m sl uw).kheap := e AbstractState.kheap
  obtain ⟨-, -, hc, -⟩ := tsS_facts (sl := sl) hW
  refine ⟨(e AbstractState.curThread).trans rfl, (e AbstractState.curSc).trans rfl, (e AbstractState.releaseQueue).trans rfl,
    (e AbstractState.schedulerAction).trans rfl, (e AbstractState.reprogramTimer).trans rfl, hc, ?_, ?_, ?_⟩
  · show s.kheap _ = _
    rw [hk]
    show Function.update _ _ _ _ = _
    rw [Function.update_self]
  · show s.kheap _ = _
    rw [hk]
    show Function.update _ _ _ _ = _
    rw [Function.update_of_ne sc_ne_rt]
    exact w1KA_sc
  · intro t tc ht
    have ht' : (witISA m sl uw).kheap t = some (.tcb tc) := hk ▸ ht
    rcases witI_kind ht' with ⟨-, -, t', ht1, e1⟩ | ⟨-, e1⟩ | ⟨-, e1⟩ | ⟨-, e1⟩ | ⟨-, -, e1 | e1 | e1 | ⟨-, e1⟩ | e1⟩
    · cases e1; rcases ht1 with rfl | rfl <;> rfl
    · cases e1
    · cases e1; rfl
    all_goals cases e1

/-- **The outcomes of the interrupt entry at the pair's states**, for any extension. -/
theorem outs_irqEntry {m : U64} {s : State Z} (hW : s.toAbstractState = (witISA m sl uw).toAbstractState)
    (hmin : fl4MinBudget = MIN_BUDGET) (hsl : MIN_BUDGET ≤ sl.bv) (hnd : numDomains = 1)
    (hMax : kernelConfig.maxIRQ = 5375) (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) (limit : Nat) (timer : State Z → Fl4TimerView) :
    Outs (fl4CallKernel (Z := Z) limit timer false .interrupt) s (FinOut timer sl (bodyS s)) := by
  rw [fl4CallKernel_interruptZ]
  obtain ⟨hcs, hkh, hcons, hirq, hmask, hint⟩ := tsS_facts (sl := sl) hW
  have hsc : (tsS s).kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) := by
    rw [hkh]
    show Function.update _ _ _ _ = _
    rw [Function.update_of_ne sc_ne_rt]
    exact w1KA_sc
  have hsuf : fl4RefillSufficient 0 (refillHd (rootScA wNow sl)) = true := by
    simp [fl4RefillSufficient, refillCapacity, refillHd, rootScA, hmin, hsl, Fl4SpecA64.the]
  have hbody : Outs (fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false) : SMonad Z Unit) s {((), bodyS s)} := by
    unfold fl4AcceptedIrqBody
    refine Outs.bind1 (outs_fl4UpdateTimestamp s) ?_
    refine Outs.bind1 (outs_fl4CheckBudget (s := tsS s) hcs hsc hcons hsuf hnd) ?_
    refine outs_maybeHandle (s := tsS s) (i := BitVec.ofNat 13 wIrq.val) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hirq]; exact hL _
    · rw [hmask]
      simp [witISA, irqUnmaskedMsA] <;> exact Function.update_self ..
    · rw [hint]
      show irqStOfA (Fl4ProofsA64.P1.W7.R.ST.BootWit.irqW (BitVec.ofNat 13 wIrq.val).toNat) = .irqReserved
      first | decide | simp [irqStOfA, Fl4ProofsA64.P1.W7.R.ST.BootWit.irqW, wIrq]
    · unfold maxIRQ; rw [hMax]
      first | decide | simp [BitVec.lt_def, wIrq]
    · intro h
      have h5 := congrArg BitVec.toNat h
      simp [wIrq, irqVGICMaintenance, irqLen, irqBits] at h5
    · simp only [irqVppiEventIndex, irqVTimerEvent, wIrq]
      refine if_neg ?_
      intro h
      have h5 := congrArg BitVec.toNat h
      simp [irqLen, irqBits] at h5
  exact Outs.bind1 hbody (outs_fl4Finish (finPre_body hW) hnd limit timer)

end


/-! ### The two-run relation of the entry (`DetExt`) -/

section
variable {L : Type}

/-- A state that differs only in `machineStateRest` and `reprogramTimer` (neither compared). -/
abbrev MrVar (s : State DetExt) (r : MachineStateRest) (b : Bool) : State DetExt :=
  {s with machineState := {s.machineState with machineStateRest := r}, reprogramTimer := b}

theorem StatesEquivFor.of_mr (P : ObjRef → Prop) (Q : Irq → Prop) (R : Asid → Prop) (S : Domain → Prop) (s : State DetExt)
    (r : MachineStateRest) (b : Bool) : StatesEquivFor P Q R S s (MrVar s r b) where
  kheap := fun _ _ => rfl
  machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  cdt := fun _ _ => rfl
  cdtList := fun _ _ => rfl
  isOriginal := fun _ _ => rfl
  irqStates := fun _ _ => rfl
  irqNode := fun _ _ => rfl
  readyQueues := fun _ _ => rfl
  asids := fun a _ _ => EquivAsid.refl a s
  hyp := fun _ _ => ⟨rfl, rfl, rfl⟩
  fpu := fun _ _ => rfl
  releaseQueue := rfl

theorem ReadsEquiv.of_mr (aag : PASA L) (s : State DetExt) (r : MachineStateRest) (b : Bool) : ReadsEquiv aag s (MrVar s r b) where
  states := fun _ _ => StatesEquivFor.of_mr _ _ _ _ s r b
  curThread := rfl
  curDomain := rfl
  schedulerAction := rfl
  irqState := rfl
  curTime := rfl
  consumedTime := rfl
  domainTime := rfl
  domSched := rfl
  curSc := fun _ => rfl
  workUnits := rfl
  timeState := rfl
  lastMachineTime := rfl
  irqMasks := rfl
  releaseQueue := rfl

theorem AffectsEquiv.of_mr (aag : PASA L) (l : L) (s : State DetExt) (r : MachineStateRest) (b : Bool) :
    AffectsEquiv aag l s (MrVar s r b) := fun _ => StatesEquivFor.of_mr _ _ _ _ s r b

theorem StatesEquivFor.body {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) : StatesEquivFor P Q R S (bodyS s) (bodyS t) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem ReadsEquiv.body {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) : ReadsEquiv aag (bodyS s) (bodyS t) where
  states := fun d hd => StatesEquivFor.body (h.states d hd)
  curThread := h.curThread
  curDomain := h.curDomain
  schedulerAction := h.schedulerAction
  irqState := by show s.machineState.irqState + 1 = t.machineState.irqState + 1; rw [h.irqState]
  curTime := by show rawTick s.machineState = rawTick t.machineState; unfold rawTick; rw [h.timeState]
  consumedTime := by
    simp only [bodyS, tsS, fl4TimestampState, rawMs, rawTick, h.timeState, h.consumedTime, h.curTime]
  domainTime := by
    simp only [bodyS, tsS, fl4TimestampState, rawMs, rawTick]
    simp only [h.domainTime, h.curTime, h.timeState]
    all_goals first | rfl | congr
  domSched := h.domSched
  curSc := fun hc => h.curSc hc
  workUnits := h.workUnits
  timeState := by show s.machineState.timeState + 1 = t.machineState.timeState + 1; rw [h.timeState]
  lastMachineTime := by show rawTick s.machineState = rawTick t.machineState; unfold rawTick; rw [h.timeState]
  irqMasks := h.irqMasks
  releaseQueue := h.releaseQueue

theorem AffectsEquiv.body {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) :
    AffectsEquiv aag l (bodyS s) (bodyS t) := fun hc => StatesEquivFor.body (h hc)

/-- The finish's outcomes differ from the body state only in `machineStateRest` and `reprogramTimer`. -/
theorem finOut_mr {timer : State DetExt → Fl4TimerView} {b : State DetExt} {y : Unit × State DetExt}
    (hy : y ∈ FinOut timer sl b) : ∃ r, y.2 = MrVar b r false := by
  obtain ⟨x, hx, rfl⟩ := hy
  rcases hx with ⟨-, rfl⟩ | ⟨-, ms', hms, rfl⟩
  · exact ⟨b.machineState.machineStateRest, rfl⟩
  · obtain ⟨r, hr⟩ := mrl_out (f := ignoreFailure (setDeadlineImpl (finDl timer sl b))) (x := ((), ms')) hms
    exact ⟨r, by rw [show ms' = _ from hr]⟩

end


/-! ### `DetEmb`, `hEV` and the closed theorem -/

section
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)
variable {L : Type} {r mt mt' : U64} {uw : U64 → U64} {a a' : WA}

/-- **`d₁` / `d₂` discharged**: every `Unit` outcome of the interrupt entry at `witISA` is the truncation of a `DetExt` outcome from
`emb` of it (the two exact outcome sets of `outs_irqEntry` agree). -/
theorem detEmb_irq (O : OpaqueWA) (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) :
    DetEmb (wiOpU r mt sl uw a) (wiOpD r mt sl uw a) (witISA mt sl uw) (fun _ => True) := by
  intro τ hτ _
  have eU := outs_irqEntry (Z := Unit) (s := witISA mt sl uw) (m := mt) (uw := uw) rfl O.hag hsl O.nd O.maxIRQ hL kLimitA
    (wiView r mt sl uw a)
  have eD := outs_irqEntry (Z := DetExt) (s := emb (witISA mt sl uw)) (m := mt) (uw := uw) rfl O.hag hsl O.nd O.maxIRQ hL kLimitA
    (fun s => wiView r mt sl uw a (trunc s))
  obtain ⟨x, hx, hxe⟩ := (eU ((), τ)).1 hτ
  have hτe : τ = {x.2 with reprogramTimer := false} := (Prod.mk.inj hxe).2
  rcases hx with ⟨hk, hx⟩ | ⟨hk, ms', hms, hx⟩
  · refine ⟨{bodyS (emb (witISA mt sl uw)) with reprogramTimer := false},
      (eD _).2 ⟨((), bodyS (emb (witISA mt sl uw))), Or.inl ⟨hk, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl
  · refine ⟨{(({bodyS (emb (witISA mt sl uw)) with machineState := ms'}) : State DetExt) with reprogramTimer := false},
      (eD _).2 ⟨((), {bodyS (emb (witISA mt sl uw)) with machineState := ms'}), Or.inr ⟨hk, ms', hms, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl

/-- **`hEV` discharged**: any two `DetExt` outcomes of the entry from the embedded pair are `ReadsEquiv` and `AffectsEquiv`. -/
theorem hEV_irq (aag : PASA L) (l : L) (O : OpaqueWA) (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hRE : ReadsEquiv aag (witISA mt sl uw) (witISA mt' sl uw)) (hAE : AffectsEquiv aag l (witISA mt sl uw) (witISA mt' sl uw)) :
    ∀ x ∈ (wiOpD r mt sl uw a (emb (witISA mt sl uw))).1, ∀ y ∈ (wiOpD r mt' sl uw a' (emb (witISA mt' sl uw))).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  have eD₁ := outs_irqEntry (Z := DetExt) (s := emb (witISA mt sl uw)) (m := mt) (uw := uw) rfl O.hag hsl O.nd O.maxIRQ hL kLimitA
    (fun s => wiView r mt sl uw a (trunc s))
  have eD₂ := outs_irqEntry (Z := DetExt) (s := emb (witISA mt' sl uw)) (m := mt') (uw := uw) rfl O.hag hsl O.nd O.maxIRQ hL kLimitA
    (fun s => wiView r mt' sl uw a' (trunc s))
  obtain ⟨r₁, h₁⟩ := finOut_mr ((eD₁ x).1 hx)
  obtain ⟨r₂, h₂⟩ := finOut_mr ((eD₂ y).1 hy)
  have hb : ReadsEquiv aag (bodyS (emb (witISA mt sl uw))) (bodyS (emb (witISA mt' sl uw))) := hRE.emb.body
  have ha : AffectsEquiv aag l (bodyS (emb (witISA mt sl uw))) (bodyS (emb (witISA mt' sl uw))) := hAE.emb.body
  rw [h₁, h₂]
  exact ⟨(ReadsEquiv.of_mr aag _ r₁ false).symm.trans (hb.trans (ReadsEquiv.of_mr aag _ r₂ false)),
    (AffectsEquiv.of_mr aag l _ r₁ false).symm.trans (ha.trans (AffectsEquiv.of_mr aag l _ r₂ false))⟩

/-- **The first closed AArch64 Rust-level two-run non-interference theorem** (the interrupt entry): `witPair_conf` at the three-label policy
`aagW` and label `mid` with `d₁`, `d₂` (`detEmb_irq`) and `hEV` (`hEV_irq`) discharged. The only named premise is `OpaqueWA` [P] (and the
oracle / clock facts `hL`, `ha`, `ha'`, `hsl`, `hr` of the P3 witness). -/
theorem witPair_closed {sl : U64} (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) (O : OpaqueWA)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (h : mt ≠ mt') (a a' : WA)
    (ha : WClock a (witISA mt sl uw).machineState) (ha' : WClock a' (witISA mt' sl uw).machineState) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witISA mt sl uw) ∧ PasRefined aagW (witISA mt' sl uw) ∧
      ReadsEquiv aagW (witISA mt sl uw) (witISA mt' sl uw) ∧ AffectsEquiv aagW Lb3.mid (witISA mt sl uw) (witISA mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false))) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false))) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ (wiOpU r mt sl uw a (witISA mt sl uw)).1 ∧ ((), τ₂) ∈ (wiOpU r mt' sl uw a' (witISA mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ :=
  witPair_conf aagW Lb3.mid (aagW_refined _) (aagW_refined _) aagW_reads aagW_affects hL O hsl hr h a a' ha ha'
    (detEmb_irq O hL hsl) (detEmb_irq O hL hsl) (hEV_irq aagW Lb3.mid O hL hsl aagW_reads aagW_affects)

end

end

end

end Fl4ProofsA64.P4
