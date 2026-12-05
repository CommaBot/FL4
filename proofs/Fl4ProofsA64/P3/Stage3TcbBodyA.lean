/-
P3 (aarch64, A64-P3 Lift 3b): **shape lemmas for `BodyOKA` after a TCB arm** (`P3/Stage3BodyOKA`).

Every lift-3 TCB / SchedContext arm ends with the Plan B `DispPostA`, which needs `Sched.BodyOKA σ' m` at the arm's
spec state. The arms replace one or two heap objects of the post-`Restart` state; the lemmas here give `BodyKeepA`
for the object replacements that keep every TCB state and every SC (`ofTcbUpd`, `ofKh`), and `BodyOKA` from the
entry record across `Restart` and such a step (`BodyOKA.ofRestartKh`).

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyOKA
import Fl4ProofsA64.P3.ScRelA
import Fl4ProofsA64.P3.DelSinvLoopA
import Fl4ProofsA64.P3.ScNtfnLinkA
import Fl4ProofsA64.P3.Stage3LiftBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-- `IdleRdyA` across an SC replaced by one with the same refills. -/
theorem IdleRdyA.updScA {σ : State Unit} {p : ObjRef} {x y : SchedContext} {k : Nat}
    (hs : σ.kheap p = some (.schedContext x k)) (h : y.scRefills = x.scRefills) (hr : IdleRdyA σ) :
    IdleRdyA (updKSc σ p (.schedContext y k)) := fun y2 n g => by
  change (refillHd y2).rTime ≤ σ.curTime
  by_cases e : idleScPtr = p
  · have g' : (updKSc σ p (.schedContext y k)).kheap idleScPtr = some (.schedContext y2 n) := g
    rw [e] at g'
    simp only [updKSc_kheap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at g'
    obtain ⟨h1, -⟩ := g'
    have h0 := hr x k (by rw [e]; exact hs)
    have : refillHd y2 = refillHd x := by rw [← h1]; unfold refillHd; rw [h]
    rw [this]; exact h0
  · have g' : (updKSc σ p (.schedContext y k)).kheap idleScPtr = some (.schedContext y2 n) := g
    simp only [updKSc_kheap, Function.update_of_ne e] at g'
    exact hr y2 n g'

/-- `IdleRdyA` across a replacement by a non-SC object. -/
theorem IdleRdyA.updOtherA {σ : State Unit} {p : ObjRef} {o : KernelObject}
    (ho : ∀ y k, o ≠ .schedContext y k) (hr : IdleRdyA σ) : IdleRdyA (updKSc σ p o) := fun y2 n g => by
  change (refillHd y2).rTime ≤ σ.curTime
  by_cases e : idleScPtr = p
  · have g' : (updKSc σ p o).kheap idleScPtr = some (.schedContext y2 n) := g
    rw [e] at g'
    simp only [updKSc_kheap, Function.update_self, Option.some.injEq] at g'
    exact (ho y2 n g').elim
  · have g' : (updKSc σ p o).kheap idleScPtr = some (.schedContext y2 n) := g
    simp only [updKSc_kheap, Function.update_of_ne e] at g'
    exact hr y2 n g'

/-- A TCB replaced by one with the same state. -/
theorem BodyKeepA.ofTcbUpd {σ : State Unit} {p : ObjRef} {y y' : Tcb} (hy : σ.kheap p = some (.tcb y))
    (hs : y'.tcbState = y.tcbState) : BodyKeepA σ (updKSc σ p (.tcb y')) where
  act := rfl
  time := rfl
  last := rfl
  cur := rfl
  csc := rfl
  cons := rfl
  rel := rfl
  sc := fun q z k h => by
    by_cases e : q = p
    · subst e; simp [updKSc] at h
    · simpa [updKSc, Function.update_of_ne e] using h
  tcb := fun q x' h => by
    by_cases e : q = p
    · subst e
      simp only [updKSc, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨y, hy, hs⟩
    · exact ⟨x', by simpa [updKSc, Function.update_of_ne e] using h, rfl⟩

/-- A step that keeps the scalar fields and changes the heap only by TCBs with the same state and objects that are
neither TCBs nor SCs (both before and after). -/
theorem BodyKeepA.ofKh {σ σ' : State Unit} (act : σ'.schedulerAction = σ.schedulerAction)
    (time : σ'.curTime = σ.curTime) (last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (cur : σ'.curThread = σ.curThread) (csc : σ'.curSc = σ.curSc) (cons : σ'.consumedTime = σ.consumedTime)
    (rel : σ'.releaseQueue = σ.releaseQueue)
    (kh : ∀ q, σ'.kheap q = σ.kheap q ∨
      (∃ x x', σ.kheap q = some (.tcb x) ∧ σ'.kheap q = some (.tcb x') ∧ x'.tcbState = x.tcbState) ∨
      (∀ o, σ'.kheap q = some o → (∀ y k, o ≠ .schedContext y k) ∧ ∀ x, o ≠ .tcb x)) :
    BodyKeepA σ σ' where
  act := act
  time := time
  last := last
  cur := cur
  csc := csc
  cons := cons
  rel := rel
  sc := fun q y k h => by
    rcases kh q with e | ⟨x, x', -, e2, -⟩ | f
    · rw [← e]; exact h
    · rw [h] at e2; cases e2
    · exact absurd rfl ((f _ h).1 y k)
  tcb := fun q x' h => by
    rcases kh q with e | ⟨x, x2, e1, e2, f⟩ | f
    · exact ⟨x', by rw [← e]; exact h, rfl⟩
    · rw [h] at e2; cases e2; exact ⟨x, e1, f⟩
    · exact absurd rfl ((f _ h).2 x')

/-- A notification and a TCB replaced; the TCB keeps its state. -/
theorem BodyKeepA.ofNtfnTcb {σ : State Unit} {p t : ObjRef} {x x' : Notification} {y y' : Tcb}
    (hp : σ.kheap p = some (.notification x)) (hy : σ.kheap t = some (.tcb y)) (hs : y'.tcbState = y.tcbState) :
    BodyKeepA σ (updKSc (updKSc σ p (.notification x')) t (.tcb y')) := by
  have hpt : p ≠ t := fun e => by subst e; rw [hp] at hy; cases hy
  refine BodyKeepA.ofKh rfl rfl rfl rfl rfl rfl rfl (fun q => ?_)
  by_cases e1 : q = t
  · subst e1
    exact Or.inr (Or.inl ⟨y, y', hy, by simp [updKSc], hs⟩)
  · by_cases e2 : q = p
    · subst e2
      refine Or.inr (Or.inr fun o ho => ?_)
      simp only [updKSc, Function.update_of_ne hpt, Function.update_self, Option.some.injEq] at ho
      subst ho
      exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    · exact Or.inl (by simp [updKSc, Function.update_of_ne e1, Function.update_of_ne e2])

/-- **What a dispatch arm leaves at its end state** (`DispPostA`): the body-end facts and the unchanged current thread. -/
def BodyEndA (σ σ' : State Unit) (m : McState) : Prop := BodyOKA σ' m ∧ σ'.curThread = σ.curThread

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}

/-- `BodyEndA` across `Restart` of the caller and a `BodyKeepA` step. -/
theorem BodyEndA.ofKeep (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    (K : BodyKeepA (stUpdA σ σ.curThread x .restart) σ') : BodyEndA σ σ' m :=
  ⟨BodyOKA.ofKeep J hk K, K.cur⟩

/-- `BodyEndA` across `Restart` of the caller and one TCB replaced by one with the same state. -/
theorem BodyEndA.ofTcbUpd (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {p : ObjRef} {y y' : Tcb}
    (hy : (stUpdA σ σ.curThread x .restart).kheap p = some (.tcb y)) (hs : y'.tcbState = y.tcbState) :
    BodyEndA σ (updKSc (stUpdA σ σ.curThread x .restart) p (.tcb y')) m :=
  BodyEndA.ofKeep J hk (BodyKeepA.ofTcbUpd hy hs)

/-- `BodyEndA` across `Restart` and one notification and one TCB replaced (the TCB keeps its state). -/
theorem BodyEndA.ofNtfnTcb (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {p t : ObjRef} {nx nx' : Notification} {y y' : Tcb}
    (hp : (stUpdA σ σ.curThread x .restart).kheap p = some (.notification nx))
    (hy : (stUpdA σ σ.curThread x .restart).kheap t = some (.tcb y)) (hs : y'.tcbState = y.tcbState) :
    BodyEndA σ (updKSc (updKSc (stUpdA σ σ.curThread x .restart) p (.notification nx')) t (.tcb y')) m :=
  BodyEndA.ofKeep J hk (BodyKeepA.ofNtfnTcb hp hy hs)

/-- `BodyEndA` across `Restart` and one TCB replaced by one with the same state, with the scheduler action then
`chooseNewThread` (a `reschedule_required` of the current thread). -/
theorem BodyEndA.ofTcbUpdChoose (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {p : ObjRef} {y y' : Tcb}
    (hy : (stUpdA σ σ.curThread x .restart).kheap p = some (.tcb y)) :
    BodyEndA σ { updKSc (stUpdA σ σ.curThread x .restart) p (.tcb y') with schedulerAction := .chooseNewThread } m := by
  refine ⟨BodyOKA.ofEntry J (Or.inr rfl) rfl rfl rfl rfl rfl rfl (fun y2 k h => ?_) (fun e => by cases e), rfl⟩
  have ne1 : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e, hk] at h0; cases h0
  have e1 : (stUpdA σ σ.curThread x .restart).kheap σ.curSc = σ.kheap σ.curSc := by
    simp [stUpdA, setObjA, Function.update_of_ne ne1]
  have nep : p ≠ σ.curSc := fun e => by
    subst e
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e1, h0] at hy; cases hy
  simp only [updKSc, Function.update_of_ne nep.symm] at h
  exact ⟨y2, by rw [← e1]; exact h, rfl, rfl, rfl⟩

/-- `BodyEndA` across `Restart` and a step that replaces one TCB by one with the same state in the heap, sets the
scheduler action to `chooseNewThread` and keeps the clock, the current thread and SC, the consumed time and the
release queue (a re-queue and `reschedule_required`). -/
theorem BodyEndA.ofChoose (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {p : ObjRef} {y y' : Tcb}
    (hy : (stUpdA σ σ.curThread x .restart).kheap p = some (.tcb y))
    (hkh : σ'.kheap = Function.update (stUpdA σ σ.curThread x .restart).kheap p (some (.tcb y')))
    (hact : σ'.schedulerAction = .chooseNewThread) (htime : σ'.curTime = σ.curTime)
    (hlast : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hcur : σ'.curThread = σ.curThread) (hcsc : σ'.curSc = σ.curSc) (hcons : σ'.consumedTime = σ.consumedTime)
    (hrel : σ'.releaseQueue = σ.releaseQueue) : BodyEndA σ σ' m := by
  refine ⟨BodyOKA.ofEntry J (Or.inr hact) htime hlast hcur hcsc hcons hrel (fun y2 k h => ?_)
    (fun e => by rw [hact] at e; cases e), hcur⟩
  have ne1 : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e, hk] at h0; cases h0
  have e1 : (stUpdA σ σ.curThread x .restart).kheap σ.curSc = σ.kheap σ.curSc := by
    simp [stUpdA, setObjA, Function.update_of_ne ne1]
  have nep : p ≠ σ.curSc := fun e => by
    subst e
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e1, h0] at hy; cases hy
  rw [hkh, Function.update_of_ne nep.symm] at h
  exact ⟨y2, by rw [← e1]; exact h, rfl, rfl, rfl⟩

/-- **`BodyEndA` for any action** (Integration round 2): the pending action kept, `chooseNewThread`, or
`switchThread t` with `SwA` all enter as `SwA σ'` (which `hrun` completes for the no-switch case). The caller is
`Restart`ed, the clock, the current thread and SC and the consumed time are kept, the current thread stays outside
the release queue (another thread's `sched_context_resume` may enqueue itself), and the current SC keeps its refills,
bound and thread. -/
theorem BodyEndA.ofRestartSw (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hsw : SwA σ') (htime : σ'.curTime = σ.curTime)
    (hlast : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hcur : σ'.curThread = σ.curThread) (hcsc : σ'.curSc = σ.curSc) (hcons : σ'.consumedTime = σ.consumedTime)
    (hrel : σ.curThread ∉ σ'.releaseQueue)
    (hobj : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) →
      ∃ y, (stUpdA σ σ.curThread x .restart).kheap σ.curSc = some (.schedContext y k) ∧
        y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ y'.scTcb = y.scTcb)
    (hrun : σ'.schedulerAction = .resumeCurThread → ∀ x', σ'.kheap σ.curThread = some (.tcb x') →
      x'.tcbState = .running ∨ x'.tcbState = .restart) : BodyEndA σ σ' m := by
  have ne1 : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e, hk] at h0; cases h0
  have e1 : (stUpdA σ σ.curThread x .restart).kheap σ.curSc = σ.kheap σ.curSc := by
    simp [stUpdA, setObjA, Function.update_of_ne ne1]
  exact ⟨BodyOKA.ofEntryHT J hsw htime hlast hcur hcsc hcons hrel (fun y' k h => by
    obtain ⟨y, hy, h1, h2, h3⟩ := hobj y' k h
    exact ⟨y, by rw [← e1]; exact hy, h1, h2, h3⟩) hrun, hcur⟩

/-- `BodyEndA` across `Restart` and the SC–notification link step (`scNtfnLinkStA`: the SC keeps its refills, the
notification is no SC and no TCB). -/
theorem BodyEndA.ofScNtfn (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {p q : ObjRef} {xs : SchedContext} {ns : Nat}
    {xn : Notification} {b : Bool}
    (hp : (stUpdA σ σ.curThread x .restart).kheap p = some (.schedContext xs ns))
    (hq : (stUpdA σ σ.curThread x .restart).kheap q = some (.notification xn)) :
    BodyEndA σ (scNtfnLinkStA (stUpdA σ σ.curThread x .restart) p q xs ns xn b) m := by
  have hct : (stUpdA σ σ.curThread x .restart).kheap σ.curThread = some (.tcb { x with tcbState := .restart }) := by
    simp [stUpdA, setObjA]
  have hpq : p ≠ q := fun e => by rw [e, hq] at hp; cases hp
  have hpc : p ≠ σ.curThread := fun e => by rw [e, hct] at hp; cases hp
  have hqc : q ≠ σ.curThread := fun e => by rw [e, hct] at hq; cases hq
  have ne1 : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e, hk] at h0; cases h0
  have e1 : (stUpdA σ σ.curThread x .restart).kheap σ.curSc = σ.kheap σ.curSc := by
    simp [stUpdA, setObjA, Function.update_of_ne ne1]
  refine ⟨BodyOKA.ofEntry J (Or.inl rfl) rfl rfl rfl rfl rfl rfl (fun y2 k h => ?_) (fun _ x' hx' => ?_), rfl⟩
  · by_cases e : σ.curSc = p
    · rw [e] at h
      have h' := h
      simp only [scNtfnLinkStA, updKSc_kheap, Function.update_self, Option.some.injEq,
        KernelObject.schedContext.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      refine ⟨xs, ?_, rfl, rfl, rfl⟩
      have hp' : (stUpdA σ σ.curThread x .restart).kheap p = σ.kheap p := by
        simp [stUpdA, setObjA, Function.update_of_ne hpc]
      rw [e, ← hp']; exact hp
    · by_cases e2 : σ.curSc = q
      · rw [e2] at h
        have h' := h
        simp only [scNtfnLinkStA, updKSc_kheap, Function.update_of_ne (Ne.symm hpq), Function.update_self] at h'
        cases h'
      · simp only [scNtfnLinkStA, updKSc_kheap, Function.update_of_ne e, Function.update_of_ne e2] at h
        exact ⟨y2, by rw [← e1]; exact h, rfl, rfl, rfl⟩
  · simp only [scNtfnLinkStA, updKSc_kheap, Function.update_of_ne hpc.symm, Function.update_of_ne hqc.symm] at hx'
    rw [hct] at hx'
    cases hx'
    exact Or.inr rfl

/-- `BodyEndA` across `Restart`, a step that changes only the ready queues (`σq`), an SC consumed-time update, and the
caller's one-word reply (`ReplyShapeA`: its context replaced and its state `Running`). -/
theorem BodyEndA.ofConsumedReply (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {σq σu σ3 : State Unit} {p : ObjRef} {y : SchedContext}
    {k : Nat} {v : Word} {x1 : Tcb}
    (eqσ : σq = { stUpdA σ σ.curThread x .restart with readyQueues := σq.readyQueues })
    (hy : σq.kheap p = some (.schedContext y k))
    (hσu : σu = updKSc σq p (.schedContext { y with scConsumed := v } k))
    (hS : ReplyShapeA σu σ3 x1) : BodyEndA σ σ3 m := by
  have cT : σq.curTime = σ.curTime := congrArg (fun z => z.curTime) eqσ
  have cL : σq.machineState.lastMachineTime = σ.machineState.lastMachineTime :=
    congrArg (fun z => z.machineState.lastMachineTime) eqσ
  have cC : σq.curThread = σ.curThread := congrArg (fun z => z.curThread) eqσ
  have cS : σq.curSc = σ.curSc := congrArg (fun z => z.curSc) eqσ
  have cK : σq.consumedTime = σ.consumedTime := congrArg (fun z => z.consumedTime) eqσ
  have cR : σq.releaseQueue = σ.releaseQueue := congrArg (fun z => z.releaseQueue) eqσ
  have cA : σq.schedulerAction = σ.schedulerAction := congrArg (fun z => z.schedulerAction) eqσ
  have cH : σq.kheap = (stUpdA σ σ.curThread x .restart).kheap := congrArg (fun z => z.kheap) eqσ
  obtain ⟨uc, e3⟩ := hS
  have hcu : σu.curThread = σ.curThread := by rw [hσu]; exact cC
  have hku : ∀ q, σu.kheap q = Function.update σq.kheap p (some (.schedContext { y with scConsumed := v } k)) q :=
    fun q => by rw [hσu]; rfl
  have k3 : ∀ q, σ3.kheap q = Function.update σu.kheap σ.curThread (some (.tcb (replyTcbA x1 uc))) q := fun q => by
    rw [e3]; show Function.update σu.kheap σu.curThread _ q = _; rw [hcu]
  have a3 : σ3.schedulerAction = σ.schedulerAction := by
    rw [e3]; show σu.schedulerAction = _; rw [hσu]; exact cA
  have t3 : σ3.curTime = σ.curTime := by rw [e3]; show σu.curTime = _; rw [hσu]; exact cT
  have l3 : σ3.machineState.lastMachineTime = σ.machineState.lastMachineTime := by
    rw [e3]; show σu.machineState.lastMachineTime = _; rw [hσu]; exact cL
  have c3 : σ3.curThread = σ.curThread := by rw [e3]; exact hcu
  have s3 : σ3.curSc = σ.curSc := by rw [e3]; show σu.curSc = _; rw [hσu]; exact cS
  have n3 : σ3.consumedTime = σ.consumedTime := by rw [e3]; show σu.consumedTime = _; rw [hσu]; exact cK
  have r3 : σ3.releaseQueue = σ.releaseQueue := by rw [e3]; show σu.releaseQueue = _; rw [hσu]; exact cR
  have ne1 : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e, hk] at h0; cases h0
  have e1 : (stUpdA σ σ.curThread x .restart).kheap σ.curSc = σ.kheap σ.curSc := by
    simp [stUpdA, setObjA, Function.update_of_ne ne1]
  have hct : (stUpdA σ σ.curThread x .restart).kheap σ.curThread = some (.tcb { x with tcbState := .restart }) := by
    simp [stUpdA, setObjA]
  have hpc : p ≠ σ.curThread := fun e => by
    rw [e, cH, hct] at hy; cases hy
  have e2 : (stUpdA σ σ.curThread x .restart).kheap p = σ.kheap p := by
    simp [stUpdA, setObjA, Function.update_of_ne hpc]
  refine ⟨BodyOKA.ofEntry J (Or.inl a3) t3 l3 c3 s3 n3 r3 (fun y2 k2 h => ?_) (fun _ x' hx' => ?_), c3⟩
  · rw [k3, Function.update_of_ne ne1, hku] at h
    by_cases e : σ.curSc = p
    · rw [e, Function.update_self] at h
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h2
      refine ⟨y, ?_, by rw [← h1], by rw [← h1], by rw [← h1]⟩
      rw [e, ← e2, ← cH]; exact hy
    · rw [Function.update_of_ne e, cH, e1] at h
      exact ⟨y2, h, rfl, rfl, rfl⟩
  · rw [k3, Function.update_self] at hx'
    cases hx'
    exact Or.inl rfl

/-- `BodyEndA` across `Restart`, one TCB replaced by one with the same state, and the caller's one-word reply. -/
theorem BodyEndA.ofTcbReply (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {σu σ3 : State Unit} {p : ObjRef} {y y' : Tcb} {x1 : Tcb}
    (hy : (stUpdA σ σ.curThread x .restart).kheap p = some (.tcb y))
    (hσu : σu = updKSc (stUpdA σ σ.curThread x .restart) p (.tcb y'))
    (hS : ReplyShapeA σu σ3 x1) : BodyEndA σ σ3 m := by
  obtain ⟨uc, e3⟩ := hS
  have hcu : σu.curThread = σ.curThread := by rw [hσu]; rfl
  have hku : ∀ q, σu.kheap q = Function.update (stUpdA σ σ.curThread x .restart).kheap p (some (.tcb y')) q :=
    fun q => by rw [hσu]; rfl
  have k3 : ∀ q, σ3.kheap q = Function.update σu.kheap σ.curThread (some (.tcb (replyTcbA x1 uc))) q := fun q => by
    rw [e3]; show Function.update σu.kheap σu.curThread _ q = _; rw [hcu]
  have a3 : σ3.schedulerAction = σ.schedulerAction := by rw [e3, hσu]; rfl
  have t3 : σ3.curTime = σ.curTime := by rw [e3, hσu]; rfl
  have l3 : σ3.machineState.lastMachineTime = σ.machineState.lastMachineTime := by rw [e3, hσu]; rfl
  have c3 : σ3.curThread = σ.curThread := by rw [e3, hσu]; rfl
  have s3 : σ3.curSc = σ.curSc := by rw [e3, hσu]; rfl
  have n3 : σ3.consumedTime = σ.consumedTime := by rw [e3, hσu]; rfl
  have r3 : σ3.releaseQueue = σ.releaseQueue := by rw [e3, hσu]; rfl
  have ne1 : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e, hk] at h0; cases h0
  have e1 : (stUpdA σ σ.curThread x .restart).kheap σ.curSc = σ.kheap σ.curSc := by
    simp [stUpdA, setObjA, Function.update_of_ne ne1]
  have nep : p ≠ σ.curSc := fun e => by
    subst e
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e1, h0] at hy; cases hy
  refine ⟨BodyOKA.ofEntry J (Or.inl a3) t3 l3 c3 s3 n3 r3 (fun y2 k2 h => ?_) (fun _ x' hx' => ?_), c3⟩
  · rw [k3, Function.update_of_ne ne1, hku, Function.update_of_ne nep.symm] at h
    exact ⟨y2, by rw [← e1]; exact h, rfl, rfl, rfl⟩
  · rw [k3, Function.update_self] at hx'
    cases hx'
    exact Or.inl rfl

end

end

end Fl4ProofsA64.P3.Sched
