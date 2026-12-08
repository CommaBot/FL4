/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `restart`** (`invokeTcb`'s `resume`, l4v `restart_reads_respects`).

`restart t` reads the thread's state and its scheduling context `scOpt`; when the thread is neither runnable nor idle it runs `cancelIpc t`
(E2's `cancelIpc_reads_respects`), sets the state `restart`, runs the refill test, `schedContextResume` on the context and
`testPossibleSwitchTo t`. The rest after `cancelIpc` (`RestRest`) is one outcome per case of the thread's context:
* no context: the thread is not schedulable, the result is `blockStep … .restart` (`setThreadState_unsched_eq`);
* a context `scp` bound to the thread: the thread is schedulable iff the context is active and the thread is not in the release queue (both the
  same in two related runs: the context is readable, `PasRefined.canRead_sc`, the thread is). Then the state is the restarted TCB and
  `possibleSwitchTo` (`swStep`), else `blockStep`.

**Scope premises (all in `RestPre`)**: [S] `NoSwitch` (C5 removes it); [S] the context is not sporadic (`ConfRefill`, deferred, removes it);
[S] `RefillOk`: the head refill is ready and sufficient, so `schedContextResume` does nothing (otherwise it postpones the thread to the release queue);
[P] the context's `scTcb` is the thread, its refill list is not empty, and the context is readable (derivable from `PasRefined`, `PasRefined.canRead_sc`);
[P] `hkeep` of `restart_reads_respects`: `cancelIpc` keeps the thread's TCB, its context and the context's object (`CancelKeepA`).
No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfTcbBaseD
import Fl4ProofsA64.P4.ConfInvTcbSusp
import Fl4ProofsA64.P4.ConfSendDonate
import Fl4ProofsA64.P4.ConfSendPartner
import Fl4ProofsA64.P4.ConfReplyXfer
import Fl4ProofsA64.P3.ScSpecA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The rest of `restart` after `cancelIpc`. -/
def RestRest (scOpt : Option ObjRef) (t : ObjRef) : SMonad DetExt Unit := do
  setThreadState t .restart
  ifSporadicCurScTestRefillUnblockCheck scOpt
  NonDet.maybeM schedContextResume scOpt
  testPossibleSwitchTo t

theorem restart_eq (t : ObjRef) : (restart t : SMonad DetExt Unit) =
    (getThreadState t >>= fun st => getTcbObjRef Tcb.tcbSchedContext t >>= fun scOpt =>
      NonDet.when (¬runnable st ∧ ¬idle st) (cancelIpc t >>= fun _ => RestRest scOpt t)) := rfl

theorem sched_none {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (h : x.tcbSchedContext = none) :
    ¬ schedulable t σ = true := by
  simp [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4SpecA64.tcbOf, hk, h]

theorem sched_some {σ : State DetExt} {t scp : ObjRef} {x : Tcb} {c : SchedContext} {n : Nat} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbSchedContext = some scp) (hsc : σ.kheap scp = some (.schedContext c n)) (hr : runnable x.tcbState = true) :
    schedulable t σ = true ↔ (scActive c = true ∧ t ∉ σ.releaseQueue) := by
  simp [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4SpecA64.tcbOf, Fl4SpecA64.scOf, hk, hs, hsc, hr]

theorem stsAct_sched {σ : State DetExt} {t : ObjRef} {x : Tcb} {ts : ThreadState}
    (hs : schedulable t (updK σ t (.tcb { x with tcbState := ts })) = true) :
    stsAct (updK σ t (.tcb { x with tcbState := ts })) t = updK σ t (.tcb { x with tcbState := ts }) := by
  unfold stsAct
  rw [if_neg]
  intro c; exact c.2.2 hs

theorem stsAct_nsched {σ : State DetExt} {t : ObjRef} {x : Tcb} {ts : ThreadState}
    (hs : ¬ schedulable t (updK σ t (.tcb { x with tcbState := ts })) = true) :
    stsAct (updK σ t (.tcb { x with tcbState := ts })) t = blockStep σ t x ts := by
  unfold stsAct blockStep
  by_cases c : t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread
  · rw [if_pos c]; exact if_pos ⟨c.1, c.2, hs⟩
  · rw [if_neg c]; exact if_neg fun d => c ⟨d.1, d.2.1⟩

theorem restRest_none {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (h : x.tcbSchedContext = none) :
    RestRest none t σ = ({((), blockStep σ t x .restart)}, False) := by
  have kb : (blockStep σ t x .restart).kheap t = some (.tcb { x with tcbState := .restart }) := by
    rw [blockStep_kheap]; simp
  unfold RestRest
  rw [nd_bind_one (setThreadState_unsched_eq hk (Or.inr h)), ifSporadic_none_pure, nd_pure_bind']
  simp only [NonDet.maybeM]
  erw [nd_pure_bind']
  unfold testPossibleSwitchTo
  rw [nd_gets_bind]
  unfold NonDet.when
  rw [if_neg (sched_none kb h)]
  exact np _

theorem restRest_some {σ : State DetExt} {t scp : ObjRef} {x : Tcb} {c : SchedContext} {n : Nat} (hk : σ.kheap t = some (.tcb x))
    (hxs : x.tcbSchedContext = some scp) (hsc : σ.kheap scp = some (.schedContext c n)) (hspor : c.scSporadic = false)
    (hct : c.scTcb = some t) (hne : c.scRefills ≠ []) (hq : NoSwitch σ)
    (hr1 : refillReady σ.curTime (refillHd c) = true) (hr2 : refillSufficient 0 (refillHd c) = true) :
    RestRest (some scp) t σ = ({((), if scActive c = true ∧ t ∉ σ.releaseQueue then
      swStep (updK σ t (.tcb { x with tcbState := .restart })) t { x with tcbState := .restart }
      else blockStep σ t x .restart)}, False) := by
  have hne' : scp ≠ t := fun h => by rw [h, hk] at hsc; exact KernelObject.noConfusion (Option.some.inj hsc)
  have k2 : (updK σ t (.tcb { x with tcbState := .restart })).kheap t = some (.tcb { x with tcbState := .restart }) := by simp [updK]
  have s2 : (updK σ t (.tcb { x with tcbState := .restart })).kheap scp = some (.schedContext c n) := by
    simp [updK, Function.update_of_ne hne', hsc]
  have kb : (blockStep σ t x .restart).kheap t = some (.tcb { x with tcbState := .restart }) := by
    rw [blockStep_kheap]; simp
  have sb : (blockStep σ t x .restart).kheap scp = some (.schedContext c n) := by
    rw [blockStep_kheap, Function.update_of_ne hne']; exact hsc
  have hrs : ¬(runnable ThreadState.restart = true ∧ scActive c = true ∧
      ¬(refillReady σ.curTime (refillHd c) = true ∧ refillSufficient 0 (refillHd c) = true)) := fun h => h.2.2 ⟨hr1, hr2⟩
  by_cases hS : scActive c = true ∧ t ∉ σ.releaseQueue
  · have hsch : schedulable t (updK σ t (.tcb { x with tcbState := .restart })) = true :=
      (sched_some k2 hxs s2 rfl).2 hS
    rw [if_pos hS]
    unfold RestRest
    rw [nd_bind_one (setThreadState_eq _ hk), stsAct_sched hsch, nd_bind_one (ifSporadic_nop s2 hspor)]
    simp only [NonDet.maybeM]
    have hres : schedContextResume (Z := DetExt) scp (updK σ t (.tcb { x with tcbState := .restart })) =
        ({((), updK σ t (.tcb { x with tcbState := .restart }))}, False) := by
      unfold schedContextResume
      rw [nd_bind_one (getSchedContext_eq' s2)]
      rw [nd_bind_one (show NonDet.assertOpt c.scTcb (updK σ t (.tcb { x with tcbState := .restart })) =
        ({(t, updK σ t (.tcb { x with tcbState := .restart }))}, False) by rw [hct]; rfl)]
      rw [nd_gets_bind]
      unfold NonDet.when
      rw [if_pos hsch, nd_bind_one (threadGet_eq _ k2), nd_bind_one (Fl4ProofsA64.P3.Sched.getScRefillReady_eqA s2 hne),
        nd_bind_one (Fl4ProofsA64.P3.Sched.getScRefillSufficient_eqA s2 hne 0)]
      split
      · rename_i h; exact (hrs h).elim
      · exact np _
    rw [nd_bind_one hres]
    unfold testPossibleSwitchTo
    rw [nd_gets_bind]
    unfold NonDet.when
    rw [if_pos hsch]
    exact possibleSwitchTo_eq k2 hq
  · have hsch : ¬ schedulable t (updK σ t (.tcb { x with tcbState := .restart })) = true :=
      fun h => hS ((sched_some k2 hxs s2 rfl).1 h)
    have hschb : ¬ schedulable t (blockStep σ t x .restart) = true := by
      intro h
      apply hS
      have e : (blockStep σ t x .restart).releaseQueue = σ.releaseQueue := by unfold blockStep; split_ifs <;> rfl
      rw [← e]; exact (sched_some kb hxs sb rfl).1 h
    rw [if_neg hS]
    unfold RestRest
    rw [nd_bind_one (setThreadState_eq _ hk), stsAct_nsched hsch, nd_bind_one (ifSporadic_nop sb hspor)]
    simp only [NonDet.maybeM]
    have hres : schedContextResume (Z := DetExt) scp (blockStep σ t x .restart) =
        ({((), blockStep σ t x .restart)}, False) := by
      unfold schedContextResume
      rw [nd_bind_one (getSchedContext_eq' sb)]
      rw [nd_bind_one (show NonDet.assertOpt c.scTcb (blockStep σ t x .restart) =
        ({(t, blockStep σ t x .restart)}, False) by rw [hct]; rfl)]
      rw [nd_gets_bind]
      unfold NonDet.when
      rw [if_neg hschb]
      exact np _
    rw [nd_bind_one hres]
    unfold testPossibleSwitchTo
    rw [nd_gets_bind]
    unfold NonDet.when
    rw [if_neg hschb]
    exact np _

/-! ### `reads_respects` -/

/-- The state after `cancelIpc`: the thread's TCB with its context `scOpt` and, for a context, the facts of the scope premises. -/
def RestPre (aag : PASA L) (t : ObjRef) (scOpt : Option ObjRef) (σ : State DetExt) : Prop :=
  ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = scOpt ∧
    (scOpt = none ∨ ∃ scp c n, scOpt = some scp ∧ σ.kheap scp = some (.schedContext c n) ∧ c.scSporadic = false ∧
      c.scTcb = some t ∧ c.scRefills ≠ [] ∧ aag.canRead scp ∧ NoSwitch σ ∧ refillReady σ.curTime (refillHd c) = true ∧
      refillSufficient 0 (refillHd c) = true)

theorem restRest_reads_respects (aag : PASA L) (l : L) (t : ObjRef) (scOpt : Option ObjRef) (hsub : aag.canRead t) :
    ReadsRespects aag l (RestPre aag t scOpt) (RestRest scOpt t) := by
  intro s s' hI hA ⟨x, hk, hxs, hp⟩ ⟨x', hk', hxs', hp'⟩ a ha a' ha'
  obtain rfl := tcb_same hI hA hsub hk hk'
  rcases hp with hp | ⟨scp, c, n, he, hsc, hspor, hct, hne, hcr, hq, hr1, hr2⟩ <;>
    rcases hp' with hp' | ⟨scp', c', n', he', hsc', hspor', hct', hne', hcr', hq', hr1', hr2'⟩
  · subst hp
    rw [restRest_none hk hxs] at ha
    rw [restRest_none hk' hxs] at ha'
    obtain rfl := Set.mem_singleton_iff.mp ha
    obtain rfl := Set.mem_singleton_iff.mp ha'
    have b := blockStep_same hI hA t x .restart
    exact ⟨rfl, b.1, b.2⟩
  · exact absurd (hp.symm.trans he') (by simp)
  · exact absurd (hp'.symm.trans he) (by simp)
  · subst he
    obtain rfl : scp = scp' := Option.some.inj he'
    have e0 := kheap_eq_of_obs hI hA (Or.inl hcr : aag.canRead scp ∨ aag.canAffect l scp)
    rw [hsc, hsc'] at e0
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    rw [restRest_some hk hxs hsc hspor hct hne hq hr1 hr2] at ha
    rw [restRest_some hk' hxs hsc' hspor' hct' hne' hq' hr1' hr2'] at ha'
    obtain rfl := Set.mem_singleton_iff.mp ha
    obtain rfl := Set.mem_singleton_iff.mp ha'
    have hm := releaseQueue_mem_equiv hI hsub
    by_cases hS : scActive c = true ∧ t ∉ s.releaseQueue
    · have hS' : scActive c = true ∧ t ∉ s'.releaseQueue := ⟨hS.1, fun m => hS.2 (hm.2 m)⟩
      rw [if_pos hS, if_pos hS']
      have w := write2_equiv hI hA t (NonArch.tcb { x with tcbState := .restart }) (NonArch.tcb { x with tcbState := .restart })
        (fun _ => rfl)
      have k2 : ∀ σ : State DetExt, (updK σ t (.tcb { x with tcbState := .restart })).kheap t =
          some (.tcb { x with tcbState := .restart }) := fun σ => by simp [updK]
      have b := swStep_equiv w.1 w.2 hsub (k2 s) (k2 s')
      exact ⟨rfl, b.1, b.2⟩
    · have hS' : ¬(scActive c = true ∧ t ∉ s'.releaseQueue) := fun h => hS ⟨h.1, fun m => h.2 (hm.1 m)⟩
      rw [if_neg hS, if_neg hS']
      have b := blockStep_same hI hA t x .restart
      exact ⟨rfl, b.1, b.2⟩

/-- **`reads_respects` of `restart`.** The precondition: the thread is there and, when it is neither runnable nor idle, `CancelPre`.
`hkeep` [P]: after `cancelIpc` the thread's TCB, its context and the context's object are as `RestPre` says (`CancelKeepA`); this carries the
scope premises [S] `NoSwitch`, non-sporadic, `RefillOk` and the [P] facts on the context. -/
theorem restart_reads_respects (aag : PASA L) (l : L) (t : ObjRef) (hsub : aag.canRead t)
    (hkeep : ∀ s x, s.kheap t = some (.tcb x) → (¬runnable x.tcbState = true ∧ ¬idle x.tcbState) → CancelPre aag t s →
      ∀ r ∈ ((cancelIpc t : SMonad DetExt Unit) s).1, RestPre aag t x.tcbSchedContext r.2) :
    ReadsRespects aag l (fun s => ∃ x, s.kheap t = some (.tcb x) ∧ ((¬runnable x.tcbState = true ∧ ¬idle x.tcbState) → CancelPre aag t s))
      (restart t : SMonad DetExt Unit) := by
  intro s s' hI hA ⟨x, hk, hc⟩ ⟨x', hk', hc'⟩ a ha a' ha'
  obtain rfl := tcb_same hI hA hsub hk hk'
  rw [restart_eq] at ha ha'
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (getTcbObjRef_eq hk)] at ha
  rw [nd_bind_one (getThreadState_eq hk'), nd_bind_one (getTcbObjRef_eq hk')] at ha'
  unfold NonDet.when at ha ha'
  by_cases hcnd : ¬runnable x.tcbState = true ∧ ¬idle x.tcbState
  · rw [if_pos hcnd] at ha ha'
    have h := ReadsRespects.seq (cancelIpc_reads_respects aag l t hsub) (restRest_reads_respects aag l t x.tcbSchedContext hsub)
    exact h s s' hI hA ⟨hc hcnd, hkeep s x hk hcnd (hc hcnd)⟩ ⟨hc' hcnd, hkeep s' x hk' hcnd (hc' hcnd)⟩ a ha a' ha'
  · rw [if_neg hcnd] at ha ha'
    rw [np] at ha ha'
    obtain rfl := Set.mem_singleton_iff.mp ha
    obtain rfl := Set.mem_singleton_iff.mp ha'
    exact ⟨rfl, hI, hA⟩

end

end Fl4ProofsA64.P4
