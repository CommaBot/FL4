/-
P3 (aarch64, A64-P3 Stage 3, Plan B step 1): **what a kernel-entry body leaves for `syscall.finish`**, beside the
Stage-3 record `JStage3A` (frozen once, Architect 04:21Z).

`BodyOKA σ m` is a spec-side bundle at the body's end state. The exit side (`syscall.finish`: timer pass, schedule,
activation, next entry record) needs these facts and `JStage3A` does not hold them. `BodyExitA` is the part carried
across `timer::fire` (kernel-entry Plan A's structure, same name and fields; `BodyOKA` extends it):

| field | needed by |
|---|---|
| `validTime` | the next entry's `validTime` |
| `budget` | `OutgoingChargeA` (`tail.charge`), the next entry's `offOK` / `offReady` on the no-switch path |
| `ctAct` | activation without a switch (`ScheduleFinishInputsA.activation`), the next entry's `sact` |
| `sw` | `fire_recA` (`SwA` at the body state), `FireRecA` |
| `scNotIdle` | `OutgoingChargeA`'s `NotIdleScA` of the outgoing SC |
| `owner` | `OutgoingChargeA`'s owner outside the release queue |

`SwA` is not derivable from `JStage3A`: its only fact on a pending switch target is `SchedSRN.actOn` (a TCB of this
core); `actIdle` is a field of the entry record `JStage3EntryA` only.

* `BodyOKA.ofEntry`: from the syscall-entry record, across a spec step that keeps the clock, the current thread and SC,
  the consumed time, the release queue and the current SC's refills / bound / thread, keeps the scheduler action or
  leaves `chooseNewThread`, and when resuming leaves the current thread running or restarting.
* `BodyOKA.ofKeep`: `ofEntry` across `Restart` of the current thread and a `BodyKeepA` step.
* `curW_keptA`: two records whose spec states have the same current thread have the same `CUR_THREAD` word.
* `BodyOKA.charge`: with the record, the conclusion of `OutgoingChargeA` at the body state.

Named premises: none (the fields are [J] facts each body proves).
-/
import Fl4ProofsA64.P3.Stage3SyscallA
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3SchedSelectA
import Fl4ProofsA64.P3.ScActivateA
import Fl4ProofsA64.P3.ScTimeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-- [J] **What `timer::fire` and the exit read** at a body's end (module docstring). -/
structure BodyExitA (σ : State Unit) : Prop where
  /-- (G-A) The current time is bounded by the last counter observation. -/
  validTime : ValidMachineTimeA σ
  /-- (G-A) A current SC that is the idle SC or active has its head ready before and after the consumed time,
  while there is consumed time or no switch is pending (a budget charge resets the time and leaves a switch pending,
  with the charged SC's head possibly in the future). -/
  budget : ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → (σ.curSc = idleScPtr ∨ scActive y = true) →
    σ.consumedTime ≠ 0 ∨ σ.schedulerAction = .resumeCurThread → OffReadyA σ ∧ OffOKA σ
  /-- (G-C) With no switch pending, the current thread's state is one activation accepts. -/
  ctAct : σ.schedulerAction = .resumeCurThread → ∀ x, σ.kheap σ.curThread = some (.tcb x) →
    ActivateStateOKA x.tcbState

/-- [J] **The body-end facts** (module docstring). -/
structure BodyOKA (σ : State Unit) (m : McState) : Prop extends BodyExitA σ where
  /-- A pending switch target is `schedulable`. -/
  sw : SwA σ
  /-- A non-idle current SC is no core's idle SC. -/
  scNotIdle : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc
  /-- When the current SC is to be charged, the thread bound to it is outside the release queue. -/
  owner : ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → scActive y = true → σ.curSc ≠ idleScPtr →
    σ.consumedTime ≠ 0 → ∀ o, y.scTcb = some o → o ∉ σ.releaseQueue

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}

/-- **The body-end facts from the syscall-entry record**, across a spec step that keeps what they read, the
scheduler action kept or left at `chooseNewThread` (module docstring). -/
theorem BodyOKA.ofEntry (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hact : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread) (htime : σ'.curTime = σ.curTime)
    (hlast : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hthr : σ'.curThread = σ.curThread) (hsc : σ'.curSc = σ.curSc) (hcon : σ'.consumedTime = σ.consumedTime)
    (hrel : σ'.releaseQueue = σ.releaseQueue)
    (hobj : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) → ∃ y, σ.kheap σ.curSc = some (.schedContext y k) ∧
      y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ y'.scTcb = y.scTcb)
    (hrun : σ'.schedulerAction = .resumeCurThread → ∀ x, σ'.kheap σ.curThread = some (.tcb x) →
      x.tcbState = .running ∨ x.tcbState = .restart) :
    BodyOKA σ' m := by
  have hd : ∀ y' y : SchedContext, y'.scRefills = y.scRefills → refillHd y' = refillHd y := fun y' y e => by
    unfold refillHd; rw [e]
  have ha : ∀ y' y : SchedContext, y'.scRefillMax = y.scRefillMax → scActive y' = scActive y := fun y' y e => by
    unfold scActive; rw [e]
  refine ⟨⟨?_, fun y' k hk _ _ => ?_, fun h x hx => ?_⟩, fun t e => ?_, fun h => ?_, fun y' k hk _ _ _ o ho => ?_⟩
  · have := J.validTime
    unfold ValidMachineTimeA at this ⊢
    rw [htime, hlast]; exact this
  · rw [hsc] at hk
    obtain ⟨y, hy, e1, e2, -⟩ := hobj y' k hk
    constructor
    · intro z j hz
      rw [hsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      exact J.offReady y k hy
    · intro hpos z j hz hactive
      rw [hsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      rw [hcon] at hpos
      refine J.offOK hpos y k hy fun h => ?_
      rw [← ha _ _ e2]; exact hactive (hsc ▸ h)
  · rcases hrun h x (hthr ▸ hx) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases hact with h | h
    · rw [h, J.act] at e; cases e
    · rw [h] at e; cases e
  · rw [hsc] at h ⊢; exact J.curScNotIdle h
  · rw [hsc] at hk
    obtain ⟨y, hy, -, -, e3⟩ := hobj y' k hk
    obtain ⟨x, hx, hxs, -⟩ := J.curInv.tcb
    obtain ⟨z, j, hz, hzt⟩ := J.sr.inv.back _ x _ hx hxs
    rw [hy] at hz
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
    rw [e3, hzt] at ho
    rw [hrel, ← Option.some.inj ho]
    exact J.curInv.notRel


/-- **The body-end facts with `SwA` given and a release queue that may grow elsewhere** (Integration round 2):
`ofEntry`'s proof with the pending-switch field from `SwA σ'` and the owner field from the current thread being outside
the release queue (a `sched_context_resume` of another thread may enqueue that one). -/
theorem BodyOKA.ofEntryHT (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hsw : SwA σ') (htime : σ'.curTime = σ.curTime)
    (hlast : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hthr : σ'.curThread = σ.curThread) (hsc : σ'.curSc = σ.curSc) (hcon : σ'.consumedTime = σ.consumedTime)
    (hrel : σ.curThread ∉ σ'.releaseQueue)
    (hobj : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) → ∃ y, σ.kheap σ.curSc = some (.schedContext y k) ∧
      y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ y'.scTcb = y.scTcb)
    (hrun : σ'.schedulerAction = .resumeCurThread → ∀ x, σ'.kheap σ.curThread = some (.tcb x) →
      x.tcbState = .running ∨ x.tcbState = .restart) :
    BodyOKA σ' m := by
  have hd : ∀ y' y : SchedContext, y'.scRefills = y.scRefills → refillHd y' = refillHd y := fun y' y e => by
    unfold refillHd; rw [e]
  have ha : ∀ y' y : SchedContext, y'.scRefillMax = y.scRefillMax → scActive y' = scActive y := fun y' y e => by
    unfold scActive; rw [e]
  refine ⟨⟨?_, fun y' k hk _ _ => ?_, fun h x hx => ?_⟩, hsw, fun h => ?_, fun y' k hk _ _ _ o ho => ?_⟩
  · have := J.validTime
    unfold ValidMachineTimeA at this ⊢
    rw [htime, hlast]; exact this
  · rw [hsc] at hk
    obtain ⟨y, hy, e1, e2, -⟩ := hobj y' k hk
    constructor
    · intro z j hz
      rw [hsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      exact J.offReady y k hy
    · intro hpos z j hz hactive
      rw [hsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      rw [hcon] at hpos
      refine J.offOK hpos y k hy fun h => ?_
      rw [← ha _ _ e2]; exact hactive (hsc ▸ h)
  · rcases hrun h x (hthr ▸ hx) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [hsc] at h ⊢; exact J.curScNotIdle h
  · rw [hsc] at hk
    obtain ⟨y, hy, -, -, e3⟩ := hobj y' k hk
    obtain ⟨x, hx, hxs, -⟩ := J.curInv.tcb
    obtain ⟨z, j, hz, hzt⟩ := J.sr.inv.back _ x _ hx hxs
    rw [hy] at hz
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
    rw [e3, hzt] at ho
    rw [← Option.some.inj ho]
    exact hrel


/-- **The body-end facts across `Restart` and a keeping step** (module docstring). -/
theorem BodyOKA.ofKeep (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    (K : BodyKeepA (stUpdA σ σ.curThread x .restart) σ') : BodyOKA σ' m := by
  refine BodyOKA.ofEntry J (Or.inl K.act) K.time K.last K.cur K.csc K.cons K.rel (fun y' k h => ?_)
    (fun _ y h => ?_)
  · have h1 := K.sc _ _ _ h
    have ne : σ.curSc ≠ σ.curThread := fun e => by
      rw [e] at h1; simp [stUpdA, setObjA] at h1
    simp only [stUpdA, setObjA, Function.update_of_ne ne] at h1
    exact ⟨y', h1, rfl, rfl, rfl⟩
  · obtain ⟨z, hz, e⟩ := K.tcb _ _ h
    simp only [stUpdA, setObjA, Function.update_self] at hz
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
    exact Or.inr e

/-- **The body-end facts after `Restart` alone.** -/
theorem BodyOKA.ofRestart (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {τ : State Unit}
    (h : τ = stUpdA σ σ.curThread x .restart) : BodyOKA τ m ∧ τ.curThread = σ.curThread := by
  subst h
  exact ⟨BodyOKA.ofKeep J hk (BodyKeepA.refl _), rfl⟩

/-- **The `CUR_THREAD` word from the spec current thread** (module docstring). -/
theorem curW_keptA {Z' : XSetsA} {H' : Heap} {OS' U' Ac' Pp' Tb' : Set U64} {Lv' : U64 → Nat} {ia' ie' : Nat}
    {N' E' Rp' : Set U64} {Bf' : Set (U64 × Fl4SpecA64.Word)} {stack' : U64 → List U64} {κ' : U64 → U64} {n' : Nat}
    {AR' : A → HwRootA → Prop} {J5' J7' : JSlotA S} {s' : S} {a' : A} {m' : McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (J' : JStage3A st AR' Z' H' OS' U' Ac' Pp' Tb' Lv' ia' ie' N' E' Rp' Bf' stack' κ' n' J5' J7' s' a' σ' m')
    (h : σ'.curThread = σ.curThread) : L.curW s' = L.curW s := by
  have e := J.sr.sch.curThread
  have e' := J'.sr.sch.curThread
  rw [h, e] at e'
  exact (specPtr_inj e').symm

/-- **`OutgoingChargeA`'s conclusion at the body state**, from the record and the body-end facts. -/
theorem BodyOKA.charge (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (B : BodyOKA σ m) {y : SchedContext} {k : Nat} (hk : σ.kheap σ.curSc = some (.schedContext y k))
    (hact : scActive y = true) (hni : σ.curSc ≠ idleScPtr) (hcon : σ.consumedTime ≠ 0) :
    OffOKA σ ∧ OffReadyA σ ∧ NotIdleScA m σ.curSc ∧
      ∃ owner, (y.scTcb = none ∨ y.scTcb = some owner) ∧ owner ∉ σ.releaseQueue := by
  have o := B.budget y k hk (Or.inr hact) (Or.inl hcon)
  refine ⟨o.2, o.1, B.scNotIdle hni, ?_⟩
  cases h : y.scTcb with
  | some t => exact ⟨t, Or.inr rfl, B.owner y k hk hact hni hcon t h⟩
  | none =>
    refine ⟨σ.idleThread, Or.inl rfl, fun hm => ?_⟩
    obtain ⟨x, hx, hr⟩ := J.sr.run.2 _ hm
    obtain ⟨z, hz, hs⟩ := J.sinv.idleTcb
    rw [hz] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    rw [hs] at hr
    cases hr

end

end

end Fl4ProofsA64.P3.Sched
