/-
P4 (DESIGN.md §9), AArch64 confidentiality **W15-S3: the finish from a state whose root TCB has any register file** (`ConfEntryFinTcbA`).

`ConfEntryIrqA`'s `FinPreI` pins the root TCB to exactly `witTcbA WitMsg.copy`; a syscall that replies to its caller (`Call`) rewrites the caller's registers.
`FinPreT sl A s` is `FinPreI` with the TCB `tcbRW A = {witTcbA copy with tcbArch := A}`, and `outT_fl4Finish` is `outs_fl4Finish` for it (the proofs of
`ConfEntryIrqA` §finish, unchanged apart from the TCB: `fl4Finish` reads only the TCB's scheduling context, yield-to and state). `ConfEntryIrqA` stays unchanged.
Named premises: none. New module.
-/
import Fl4ProofsA64.P4.ConfEntryIrqA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Wit Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST.BootWit
open Classical

noncomputable section

/-- The root TCB of the witness with the register file `A`. -/
def tcbRW (A : ArchTcb) : Tcb := {witTcbA WitMsg.copy with tcbArch := A}

section
variable {Z : Type} [StateExt Z] {sl : U64} {A : ArchTcb}

/-- `FinPreI` with the root TCB `tcbRW A`. -/
structure FinPreT (sl : U64) (A : ArchTcb) (s : State Z) : Prop where
  ct : s.curThread = specPtr (bwv RTb)
  cs : s.curSc = specPtr (bwv SCb)
  rq : s.releaseQueue = []
  act : s.schedulerAction = .resumeCurThread
  rt : s.reprogramTimer = true
  cons : s.consumedTime = 0
  tcb : s.kheap (specPtr (bwv RTb)) = some (.tcb (tcbRW A))
  sc : s.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0)
  nb : ∀ t tc, s.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none

theorem outT_fl4Awaken {s : State Z} (h : FinPreT sl A s) : Outs fl4Awaken s {((), s)} := by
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

theorem outT_awaken {s : State Z} (h : FinPreT sl A s) : Outs (awaken : SMonad Z Unit) s {((), s)} := by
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

theorem outT_fl4SelectThread {s : State Z} (h : FinPreT sl A s) (limit : Nat) :
    Outs (fl4SelectThread limit : SMonad Z Unit) s {((), s)} := by
  unfold fl4SelectThread
  have e1 : Outs (fl4SelectAction limit : SMonad Z Unit) s {((), s)} := by
    unfold fl4SelectAction
    exact Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) (Outs.when_false (by simp [h.act]) _)
  exact Outs.bind1 e1 (Outs.modify_id _ (eq_act' s h.act))

theorem outT_commitTime {s : State Z} (h : FinPreT sl A s) : Outs (fl4CommitTime : SMonad Z Unit) s {((), s)} := by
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

theorem outT_tcbSc {s : State Z} (h : FinPreT sl A s) :
    Outs (getTcbObjRef Tcb.tcbSchedContext s.curThread : SMonad Z (Option ObjRef)) s {(some (specPtr (bwv SCb)), s)} := by
  unfold getTcbObjRef threadGet
  have hg : getTcb (Z := Z) s.curThread s = some (tcbRW A) := by
    simp [getTcb, readObject, h.ct, h.tcb]
  refine Outs.bind1 (m := NonDet.getsThe (getTcb s.curThread)) (a := tcbRW A) (s' := s) (Outs.getsThe' s hg) ?_
  exact Outs.pure' _ _

theorem outT_fl4SwitchSchedContext {s : State Z} (h : FinPreT sl A s) :
    Outs (fl4SwitchSchedContext : SMonad Z Unit) s {((), s)} := by
  unfold fl4SwitchSchedContext
  refine Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) ?_
  refine Outs.bind1 (m := (getTcbObjRef Tcb.tcbSchedContext s.curThread >>= NonDet.assertOpt : SMonad Z ObjRef))
    (a := specPtr (bwv SCb)) (s' := s) ?_ ?_
  · exact Outs.bind1 (outT_tcbSc h) (Outs.pure' _ _)
  · refine Outs.bind1 (Outs.when_false (by simp [h.cs]) s) ?_
    refine Outs.bind1 (Outs.gets' (fun r : State Z => r.reprogramTimer) s) ?_
    have hrt : Outs (NonDet.when (s.reprogramTimer = true) (fl4CommitTime : SMonad Z Unit)) s {((), s)} := by
      unfold NonDet.when; rw [if_pos h.rt]; exact outT_commitTime h
    refine Outs.bind1 hrt ?_
    exact Outs.modify_id _ (by rw [← h.cs])

theorem outT_fl4SetNextInterrupt {s : State Z} (h : FinPreT sl A s) (hnd : numDomains = 1) (timer : State Z → Fl4TimerView) :
    Outs (fl4SetNextInterrupt timer : SMonad Z Unit) s (SnOut timer sl s) := by
  unfold fl4SetNextInterrupt
  refine Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) ?_
  refine Outs.bind1 (m := (getTcbObjRef Tcb.tcbSchedContext s.curThread >>= NonDet.assertOpt : SMonad Z ObjRef))
    (a := specPtr (bwv SCb)) (s' := s) (Outs.bind1 (outT_tcbSc h) (Outs.pure' _ _)) ?_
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

theorem outT_fl4ScAndTimer {s : State Z} (h : FinPreT sl A s) (hnd : numDomains = 1) (timer : State Z → Fl4TimerView) :
    Outs (fl4ScAndTimer timer : SMonad Z Unit) s (FinOut timer sl s) := by
  unfold fl4ScAndTimer
  refine Outs.bind1 (outT_fl4SwitchSchedContext h) ?_
  refine Outs.bind1 (Outs.gets' (fun r : State Z => r.reprogramTimer) s) ?_
  unfold NonDet.when; rw [if_pos h.rt]
  have := Outs.bind' (outT_fl4SetNextInterrupt h hnd timer) (f := fun _ => NonDet.modify fun r : State Z => {r with reprogramTimer := false})
    (T := fun _ s' => {((), {s' with reprogramTimer := false})}) (fun a s' _ => Outs.modify' _ s')
  refine Outs.congr' this ?_
  ext y; constructor
  · rintro ⟨a, s', hS, hy⟩
    exact ⟨(a, s'), hS, Set.mem_singleton_iff.1 hy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, x.2, hx, rfl⟩

theorem outT_finishAfter {s : State Z} (hct : s.curThread = specPtr (bwv RTb))
    (htcb : s.kheap (specPtr (bwv RTb)) = some (.tcb (tcbRW A))) :
    Outs (fl4FinishAfterSchedule : SMonad Z Unit) s {((), s)} := by
  have hg : ∀ {α : Type} (f : Tcb → α), Outs (threadGet f s.curThread : SMonad Z α) s {(f (tcbRW A), s)} := by
    intro α f
    unfold threadGet
    have hg : getTcb (Z := Z) s.curThread s = some (tcbRW A) := by simp [getTcb, readObject, hct, htcb]
    exact Outs.bind1 (m := NonDet.getsThe (getTcb s.curThread)) (a := tcbRW A) (s' := s) (Outs.getsThe' s hg)
      (Outs.pure' _ _)
  have hact : Outs (fl4ActivateThread : SMonad Z Unit) s {((), s)} := by
    unfold fl4ActivateThread
    refine Outs.bind1 (Outs.gets' (fun r : State Z => r.curThread) s) ?_
    refine Outs.bind1 (m := getTcbObjRef Tcb.tcbYieldTo s.curThread) (a := (tcbRW A).tcbYieldTo) (s' := s)
      (hg _) ?_
    refine Outs.bind1 (Outs.when_false (by simp [tcbRW, witTcbA, rootTcbA, defaultTcb]) s) ?_
    unfold fl4ActivateState
    refine Outs.bind1 (m := getThreadState s.curThread) (a := (tcbRW A).tcbState) (s' := s) (hg _) ?_
    exact Outs.pure' _ _
  unfold fl4FinishAfterSchedule
  refine Outs.bind1 hact ?_
  refine Outs.bind1 (Outs.gets' (fun r : State Z => r.curThread) s) ?_
  unfold fl4VcpuCheck
  refine Outs.bind1 (m := getThreadState s.curThread) (a := (tcbRW A).tcbState) (s' := s) (hg _) ?_
  exact Outs.when_false (by simp [tcbRW, witTcbA, rootTcbA]) s

theorem outT_fl4Finish {s : State Z} (h : FinPreT sl A s) (hnd : numDomains = 1) (limit : Nat) (timer : State Z → Fl4TimerView) :
    Outs (fl4Finish limit timer : SMonad Z Unit) s (FinOut timer sl s) := by
  unfold fl4Finish fl4Schedule
  have hs : Outs (fl4Awaken >>= fun _ => awaken >>= fun _ => checkDomainTime >>= fun _ => fl4SelectThread limit >>= fun _ =>
      fl4ScAndTimer timer : SMonad Z Unit) s (FinOut timer sl s) :=
    Outs.bind1 (outT_fl4Awaken h) (Outs.bind1 (outT_awaken h) (Outs.bind1 (outs_checkDomainTime hnd)
      (Outs.bind1 (outT_fl4SelectThread h limit) (outT_fl4ScAndTimer h hnd timer))))
  have := Outs.bind' hs (f := fun _ => fl4FinishAfterSchedule) (T := fun _ s' => {((), s')}) (fun a s' hS => by
    obtain ⟨x, hx, hy⟩ := hS
    have hy' : s' = {x.2 with reprogramTimer := false} := (Prod.mk.inj hy).2
    subst hy'
    have hc : x.2.curThread = specPtr (bwv RTb) ∧ x.2.kheap (specPtr (bwv RTb)) = some (.tcb (tcbRW A)) := by
      rcases hx with ⟨-, rfl⟩ | ⟨-, ms', -, rfl⟩ <;> exact ⟨h.ct, h.tcb⟩
    exact outT_finishAfter hc.1 hc.2)
  refine Outs.congr' this ?_
  ext y; constructor
  · rintro ⟨a, s', ⟨x, hx, hxs⟩, hy⟩
    have e1 : s' = {x.2 with reprogramTimer := false} := (Prod.mk.inj hxs).2
    have e2 : y = ((), s') := Set.mem_singleton_iff.1 hy
    exact ⟨x, hx, by rw [e2, e1]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(), {x.2 with reprogramTimer := false}, ⟨x, hx, rfl⟩, rfl⟩

/-! ### The entry body -/
end

end

end Fl4ProofsA64.P4
