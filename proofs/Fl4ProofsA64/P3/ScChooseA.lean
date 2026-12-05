import Fl4ProofsA64.P3.ScSchedWordsA

/-! The local selector composes the already-frozen root observations
with ready-queue changes and the current-thread cursor. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

set_option maxHeartbeats 70000

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable {A : Type} {ar : machine.Arch A}

/-- Root installation, ready dequeue, and local current-thread write in
their concrete execution order. The outgoing SC remains current. -/
theorem switch_to_thread_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} {AR : A → HwRootA → Prop}
    (H : YieldQueueRelA (st := st) Z m κ s σ)
    (J : JAtZAX (L := L) AR Z s a σ m) (P : ArchSwFA st ar) (V : VsRootOKA σ) (T : ArchTieA (L := L) Z s σ)
    {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s) :
    sched.switch_to_thread st ar s a t ⦃ r => ∃ τ Q,
      fl4SwitchToThread (Z := Unit) (specPtr t) σ = ({((), τ)}, False) ∧
      P.rootWrites a r.2 (L.cpu s).val (threadRootWritesA σ (specPtr t)) ∧
      YieldQueueRelA (st := st)
        {Z with Q := Q, curOf := Function.update Z.curOf m.curCore (specPtr t)} m κ r.1 τ ∧
      MFrA (st := st) Z m s r.1 σ τ ⦄ := by
  unfold sched.switch_to_thread
  refine WP.spec_bind (P.execThread s a (L.cpu s).val σ t Z m AR J rfl ht V T.Y0 T.K (T.R t ht) T.c0) ?_
  rintro ⟨s0, a1⟩ ⟨same, roots⟩
  change s0 = s at same
  subst s0
  simp only [uncurry_apply_pair]
  refine WP.spec_bind (yieldDequeueA H ht hon) ?_
  rintro s1 ⟨σ1, Q, he, _, _, H1, F1⟩
  have local1 := yieldAffKeepA H.sched H1.sched ht ht hon
  refine WP.spec_bind (sched.set_cur_thread.spec s1 t) ?_
  rintro s2 rfl
  rw [WP.spec_ok]
  obtain ⟨H2, F2⟩ := setCurrentThreadWriteA H1 ht local1
  refine ⟨{σ1 with curThread := specPtr t}, Q, ?_, roots, H2, F1.trans F2 rfl rfl⟩
  unfold fl4SwitchToThread
  rw [nd_bind_oneSc he]
  rfl

/-- Idle selection writes the global root and installs the local idle TCB. -/
theorem switch_to_idle_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} {AR : A → HwRootA → Prop}
    (H : YieldQueueRelA (st := st) Z m κ s σ)
    (J : JAtZAX (L := L) AR Z s a σ m) (P : ArchSwFA st ar) (V : IdleVtA σ) (T : ArchTieA (L := L) Z s σ)
    (ht : L.idleW s ∈ Z.T) (hon : L.mem s (affA (L.idleW s)) = L.cpu s) :
    sched.switch_to_idle_thread st ar s a ⦃ r =>
      P.rootWrites a r.2 (L.cpu s).val (kernelRootWritesA σ) ∧
      YieldQueueRelA (st := st) {Z with curOf := Function.update Z.curOf m.curCore σ.idleThread}
        m κ r.1 {σ with curThread := σ.idleThread} ∧
      MFrA (st := st) Z m s r.1 σ {σ with curThread := σ.idleThread} ⦄ := by
  refine WP.spec_mono (switch_to_idle_thread_wordsA J P V T) ?_
  rintro ⟨s', a'⟩ ⟨trace, write⟩
  change s' = _ at write
  subst s'
  have idle : σ.idleThread = specPtr (L.idleW s) := H.sched.sch.idle
  have state := congrArg (fun t => {σ with curThread := t}) idle
  have cursors := congrArg (fun t => {Z with curOf := Function.update Z.curOf m.curCore t}) idle
  rw [state, cursors]
  exact ⟨trace, setCurrentThreadWriteA H ht hon⟩

/-- Equivalent idle and highest-priority choices, including their
selected-thread cursor and ordered architecture writes. -/
theorem choose_thread_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} {AR : A → HwRootA → Prop}
    (H : YieldQueueRelA (st := st) Z m κ s σ)
    (J : JAtZAX (L := L) AR Z s a σ m) (P : ArchSwFA st ar) (V : VsRootOKA σ) (I : IdleVtA σ) (T : ArchTieA (L := L) Z s σ)
    (ht : L.idleW s ∈ Z.T) (hon : L.mem s (affA (L.idleW s)) = L.cpu s) :
    sched.choose_thread st ar s a ⦃ r => ∃ τ Q,
      fl4ChooseThread (Z := Unit) σ = ({((), τ)}, False) ∧
      P.rootWrites a r.2 (L.cpu s).val
        (if ∀ p, σ.readyQueues σ.curDomain p = [] then kernelRootWritesA σ else threadRootWritesA σ τ.curThread) ∧
      YieldQueueRelA (st := st)
        {Z with Q := Q, curOf := Function.update Z.curOf m.curCore τ.curThread} m κ r.1 τ ∧
      MFrA (st := st) Z m s r.1 σ τ ⦄ := by
  classical
  refine choose_thread_casesA H.sched.toSchedSRN _ ?_ ?_
  · intro empty
    refine WP.spec_mono (switch_to_idle_refinesA H J P I T ht hon) ?_
    rintro r ⟨trace, rel, frame⟩
    refine ⟨_, Z.Q, ?_, ?_, rel, frame⟩
    · unfold fl4ChooseThread
      rw [nd_bind_oneSc (show NonDet.get σ = ({(σ, σ)}, False) from rfl), if_pos empty]
      rfl
    · simpa only [if_pos empty] using trace
  · intro t ht hon' ne selected
    refine WP.spec_mono (switch_to_thread_refinesA H J P V T ht hon') ?_
    rintro r ⟨τ, Q, abs, trace, rel, frame⟩
    have cur : τ.curThread = specPtr t := by
      have := rel.sched.sch.cur
      change Function.update Z.curOf m.curCore (specPtr t) m.curCore = τ.curThread at this
      rw [Function.update_self] at this
      exact this.symm
    refine ⟨τ, Q, ?_, ?_, ?_, frame⟩
    · unfold fl4ChooseThread
      rw [nd_bind_oneSc (show NonDet.get σ = ({(σ, σ)}, False) from rfl), if_neg ne, ← selected]
      exact abs
    · simpa only [if_neg ne, cur] using trace
    · rw [cur]
      exact rel

end

end Fl4ProofsA64.P3.Sched
