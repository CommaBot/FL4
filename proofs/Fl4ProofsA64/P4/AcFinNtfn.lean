/-
P4 (DESIGN.md §9), S2f, AArch64: **notification unbinding and `cancelAllSignals`** (l4v `unbind_notification_respects`,
`unbind_maybe_notification_respects`, `cancel_all_signals_respects`).

Facts read about the state: the back-link of a notification's bound TCB, and that the threads of its waiting queue are
blocked on it. Both are the conjuncts of `AcInvQcapA.ntfnCap` (`P4/AcInvQA`), taken here as hypotheses on the
current state so that the recursion can carry them in its loop invariant.

`FinSched` lists the scheduler calls `cancelAllSignals` makes (`possibleSwitchTo`, `rescheduleRequired`, the refill
unblock check). They are S1's charge frames (`IsFC`, `P4/AcSched*` on `par/p4-s1-irq`, not yet on this base): the
instance is supplied after the rebase. It is an interface of this line, not a premise of any entry theorem.
-/
import Fl4ProofsA64.P4.AcFinObj
import Fl4ProofsA64.P4.AcUtIVE

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The scheduler calls of finalisation: they keep `Integrity`, `PasRefined`, every TCB's state and every object that
is not a scheduling context. -/
def SchedLeaf (aag : PASA L) (m : SMonad Z Unit) : Prop :=
  ∀ σ, PasRefined aag σ → ∀ x ∈ (m σ).1, Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧
    tcbStates x.2 = tcbStates σ ∧
      ∀ p ko, (∀ sc n, ko ≠ .schedContext sc n) → (x.2.kheap p = some ko ↔ σ.kheap p = some ko)

structure FinSched (Z : Type) [StateExt Z] (aag : PASA L) : Prop where
  switch : ∀ t, SchedLeaf (Z := Z) aag (possibleSwitchTo t)
  resched : SchedLeaf (Z := Z) aag rescheduleRequired
  unblock : ∀ o, SchedLeaf (Z := Z) aag (ifSporadicCurScAssertRefillUnblockCheck o)

/-- The threads of `n`'s waiting queue are blocked on `n`. -/
def NtfnQueueOk (σ : State Z) (n : ObjRef) : Prop :=
  ∀ y q, σ.kheap n = some (.notification y) → y.ntfnObj = .waitingNtfn q →
    ∀ u ∈ q, tcbStates σ u = some (.blockedOnNotification n)

/-- `n`'s bound TCB is bound to `n`. -/
def NtfnBoundOk (σ : State Z) (n : ObjRef) : Prop :=
  ∀ y t, σ.kheap n = some (.notification y) → y.ntfnBoundTcb = some t →
    ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbBoundNotification = some n

/-- A write of a notification the subject may `reset`. -/
theorem ntfnWrite_fin {σ : State Z} {n : ObjRef} {old new : Notification} (hp : PasRefined aag σ)
    (hold : σ.kheap n = some (.notification old)) (hsc : new.ntfnSc = old.ntfnSc ∨ new.ntfnSc = none)
    (ha : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy) :
    Integrity aag σ (updHeap σ n (.notification new)) ∧ PasRefined aag (updHeap σ n (.notification new)) := by
  refine ⟨Integrity.of_finObj hold (by simp) (by simp) (fun _ => rfl) (Relation.ReflTransGen.single ?_),
    hp.of_shrink hold hsc⟩
  exact .ntfn old new .reset aag.subject (by simp) rfl ha

/-- Clearing the bound notification of a TCB, when the TCB is the subject's or the subject may `reset` the
notification. -/
theorem tcbUnbindWrite_fin {σ : State Z} {t n : ObjRef} {x : Tcb} (hp : PasRefined aag σ)
    (hold : σ.kheap t = some (.tcb x)) (hb : x.tcbBoundNotification = some n)
    (ha : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy) :
    Integrity aag σ (updHeap σ t (.tcb { x with tcbBoundNotification := none })) ∧
      PasRefined aag (updHeap σ t (.tcb { x with tcbBoundNotification := none })) := by
  refine ⟨Integrity.of_finObj hold (by simp) (by simp) (fun _ => rfl) (Relation.ReflTransGen.single ?_),
    hp.of_shrink hold ⟨rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩⟩
  exact .tcbUnbind x n hb ⟨aag.subject, rfl, ha⟩

theorem doUnbindNotification_fin {σ : State Z} {n t : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hb : ∃ tc, σ.kheap t = some (.tcb tc) ∧ tc.tcbBoundNotification = some n)
    (ha : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy)
    (h : x ∈ ((doUnbindNotification n t : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold doUnbindNotification setNtfnObjRef updateSkObjRef setTcbObjRef at h
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨⟨nt, s0⟩, hg, h1'⟩ := bind_mem h1
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es h1'
  subst es
  obtain ⟨old, hk', e1⟩ := setNotification_mem h1'
  have : old = nt := by rw [hk] at hk'; simpa using hk'.symm
  subst this
  cases e1
  obtain ⟨I1, P1⟩ := ntfnWrite_fin (new := ntfnBoundTcbUpdate (fun _ => none) old) hp hk (Or.inl rfl) ha
  obtain ⟨tc, htc, hbn⟩ := hb
  have hne : t ≠ n := by
    rintro rfl
    rw [htc] at hk
    simp at hk
  have htc1 : (updHeap s0 n (.notification (ntfnBoundTcbUpdate (fun _ => none) old))).kheap t = some (.tcb tc) := by
    simpa [updHeap, Function.update_of_ne hne] using htc
  obtain ⟨tc', htc', e2⟩ := threadSet_memF h2
  have : tc' = tc := by rw [htc1] at htc'; simpa using htc'.symm
  subst this
  subst e2
  obtain ⟨I2, P2⟩ := tcbUnbindWrite_fin P1 htc1 hbn ha
  exact ⟨Integrity.trans I1 I2, P2⟩

/-- **`unbindNotification`** of a thread of the subject. -/
theorem unbindNotification_fin {σ : State Z} {t : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (h : x ∈ ((unbindNotification t : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold unbindNotification getTcbObjRef at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  obtain ⟨tc, htc, e⟩ := threadGet_memF hy
  subst e
  dsimp only at h1
  cases hb : tc.tcbBoundNotification with
  | none =>
    rw [hb] at h1
    have e : x = ((), σ) := h1
    subst e
    exact ⟨Integrity.refl _ _, hp⟩
  | some n =>
    rw [hb] at h1
    have ha : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy := by
      have := hp.objs _ _ _ (.bound t n .reset ⟨tc, by simp [tcbOf, htc], hb⟩ (Or.inr (Or.inl rfl)))
      rwa [hown] at this
    exact doUnbindNotification_fin hp ⟨tc, htc, hb⟩ ha h1

/-- **`unbindMaybeNotification`** of a notification the subject may `reset`. -/
theorem unbindMaybeNotification_fin {σ : State Z} {n : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (ha : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy) (hb : NtfnBoundOk σ n)
    (h : x ∈ ((unbindMaybeNotification n : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold unbindMaybeNotification getNtfnObjRef getSkObjRef at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  obtain ⟨⟨nt, s0⟩, hg, hy'⟩ := bind_mem hy
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es hy'
  subst es
  have e := pure_mem hy'
  subst e
  dsimp only at h1
  cases hbt : nt.ntfnBoundTcb with
  | none =>
    rw [hbt] at h1
    have e : x = ((), s0) := h1
    subst e
    exact ⟨Integrity.refl _ _, hp⟩
  | some t =>
    rw [hbt] at h1
    exact doUnbindNotification_fin hp (hb nt t hk hbt) ha h1

theorem when_mem {c : Prop} [Decidable c] {m : SMonad Z Unit} {σ : State Z} {x : Unit × State Z}
    (h : x ∈ ((NonDet.when c m : SMonad Z Unit) σ).1) : x ∈ (m σ).1 ∨ x = ((), σ) := by
  unfold NonDet.when at h
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

/-- One waiter of `cancelAllSignals`: dequeued and restarted. -/
theorem restartNtfnWaiter_fin (hS : FinSched Z aag) {σ : State Z} {t n : ObjRef} {x : Unit × State Z}
    (hp : PasRefined aag σ) (ha : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy) (hq : NtfnQueueOk σ n)
    (h : x ∈ ((removeAndRestartNtfnQueuedThread t n : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ NtfnQueueOk x.2 n := by
  unfold removeAndRestartNtfnQueuedThread at h
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem h
  -- dequeue
  unfold tcbNtfnDequeue at h1
  obtain ⟨⟨nt, s0⟩, hg, d1⟩ := bind_mem h1
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es d1
  subst es
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨hmem, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at hmem d5
  obtain ⟨old, hk', e1⟩ := setNotification_mem d5
  cases e1
  obtain ⟨q, hobj, htq⟩ : ∃ q, nt.ntfnObj = .waitingNtfn q ∧ t ∈ q := by
    have hmem' : t ∈ nt.ntfnObj.ntfnQueue := hmem
    cases e : nt.ntfnObj with
    | waitingNtfn q => rw [e] at hmem'; exact ⟨q, rfl, hmem'⟩
    | idleNtfn => rw [e] at hmem'; simp [Ntfn.ntfnQueue] at hmem'
    | activeNtfn b => rw [e] at hmem'; simp [Ntfn.ntfnQueue] at hmem'
  have hqof : ntfnQueueOf nt = q := by
    show nt.ntfnObj.ntfnQueue = q
    rw [hobj]; rfl
  have hts : tcbStates s0 t = some (.blockedOnNotification n) := hq nt q hk hobj t htq
  set nt' := ntfnObjUpdate (fun _ => match removeAll t (ntfnQueueOf nt) with
    | [] => Ntfn.idleNtfn
    | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf nt))) nt with hnt'
  obtain ⟨I1, P1⟩ := ntfnWrite_fin (new := nt') hp hk (Or.inl (by rw [hnt']; rfl)) ha
  -- the waiters left after the dequeue
  have hrest : ∀ q', nt'.ntfnObj = .waitingNtfn q' → ∀ u ∈ q', u ∈ q ∧ u ≠ t := by
    intro q' h' u hu
    have h'' : (match removeAll t (ntfnQueueOf nt) with
        | [] => Ntfn.idleNtfn
        | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf nt))) = .waitingNtfn q' := h'
    have : q' = removeAll t q := by
      rw [hqof] at h''
      split at h''
      · cases h''
      · exact (Ntfn.waitingNtfn.inj h'').symm
    subst this
    unfold removeAll at hu
    rw [List.mem_filter] at hu
    exact ⟨hu.1, fun e => by simp [e] at hu⟩
  -- set the thread state
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  unfold setThreadState at h3
  obtain ⟨⟨u3, s3⟩, h5, h6⟩ := bind_mem h3
  obtain ⟨tc, htc, e5⟩ := threadSet_memF h5
  cases e5
  have hne : t ≠ n := by
    rintro rfl
    unfold tcbStates tcbOf at hts
    rw [hk] at hts
    simp at hts
  have htc0 : s0.kheap t = some (.tcb tc) := by simpa [updHeap, Function.update_of_ne hne] using htc
  have hst : tc.tcbState = .blockedOnNotification n := by
    simpa [tcbStates, tcbOf, htc0] using hts
  have I2 : Integrity aag (updHeap s0 n (.notification nt'))
      (updHeap (updHeap s0 n (.notification nt')) t (.tcb { tc with tcbState := .restart })) := by
    refine Integrity.of_finObj htc (by simp) (by simp) (fun _ => rfl) (Relation.ReflTransGen.single ?_)
    exact .tcbRestart tc n (Or.inl ⟨by rw [hst]; rfl, aag.subject, rfl, ha⟩)
  have P2 := P1.of_shrink htc (new := .tcb { tc with tcbState := .restart })
    ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, fun _ h => by simp [tcbStToAuth] at h, fun _ _ _ h => by simp at h⟩
  have Q2 : NtfnQueueOk (updHeap (updHeap s0 n (.notification nt')) t (.tcb { tc with tcbState := .restart })) n := by
    intro y q' hy hq' u hu
    have hy' : y = nt' := by
      simpa [updHeap, Function.update_of_ne hne.symm] using hy.symm
    subst hy'
    obtain ⟨huq, hut⟩ := hrest q' hq' u hu
    have hold := hq nt q hk hobj u huq
    have hun : u ≠ n := by
      rintro rfl
      unfold tcbStates tcbOf at hold
      rw [hk] at hold
      simp at hold
    unfold tcbStates at hold ⊢
    rwa [tcbOf_updHeap_ne _ _ hut, tcbOf_updHeap_ne _ _ hun]
  have F : ∀ (m : SMonad Z Unit), SchedLeaf aag m → ∀ (s s' : State Z) (u : Unit), PasRefined aag s →
      NtfnQueueOk s n → (u, s') ∈ (m s).1 → Integrity aag s s' ∧ PasRefined aag s' ∧ NtfnQueueOk s' n := by
    intro m hm s s' u hps hqs hmm
    obtain ⟨I, P, T, N⟩ := hm s hps _ hmm
    dsimp only at I P T N
    refine ⟨I, P, fun y q' hy hq' w hw => ?_⟩
    rw [T]
    exact hqs y q' ((N n _ (by simp)).1 hy) hq' w hw
  -- setThreadStateAct only writes the scheduler action
  have A : Integrity aag (updHeap (updHeap s0 n (.notification nt')) t (.tcb { tc with tcbState := .restart })) s2 ∧
      PasRefined aag s2 ∧ NtfnQueueOk s2 n := by
    have fr : Frame (updHeap (updHeap s0 n (.notification nt')) t (.tcb { tc with tcbState := .restart })) s2 ∧
        s2.kheap = (updHeap (updHeap s0 n (.notification nt')) t (.tcb { tc with tcbState := .restart })).kheap := by
      unfold setThreadStateAct at h6
      obtain ⟨z1, hz1, g1⟩ := bind_mem h6
      have e1 := (show z1 = (_, _) from hz1)
      subst e1
      obtain ⟨z2, hz2, g2⟩ := bind_mem g1
      have e2 := (show z2 = (_, _) from hz2)
      subst e2
      obtain ⟨z3, hz3, g3⟩ := bind_mem g2
      have e3 := (show z3 = (_, _) from hz3)
      subst e3
      rcases when_mem g3 with g | g
      · unfold setSchedulerAction at g
        have e : (u2, s2) = ((), _) := g
        cases e
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩, rfl⟩
      · cases g
        exact ⟨Frame.refl _, rfl⟩
    refine ⟨Integrity.of_frame fr.1, ?_, ?_⟩
    · exact PasRefined.of_same P2 fr.1.kheap fr.1.cdt fr.1.irqNode (by rw [fr.1.arch])
    · intro y q' hy hq' w hw
      rw [fr.2] at hy
      have := Q2 y q' hy hq' w hw
      unfold tcbStates tcbOf at this ⊢
      rwa [fr.2]
  obtain ⟨I3, P3, Q3⟩ := A
  obtain ⟨y6, hy6, h7⟩ := bind_mem h4
  obtain ⟨tc2, -, e6⟩ := threadGet_memF (show y6 ∈ ((threadGet Tcb.tcbSchedContext t : SMonad Z (Option ObjRef)) s2).1
    from hy6)
  subst e6
  obtain ⟨⟨u8, s8⟩, h8, h9⟩ := bind_mem h7
  obtain ⟨I4, P4, Q4⟩ := F _ (hS.unblock _) _ _ _ P3 Q3 h8
  obtain ⟨I5, P5, Q5⟩ := F _ (hS.switch t) _ x.2 x.1 P4 Q4 h9
  exact ⟨Integrity.trans I1 (Integrity.trans I2 (Integrity.trans I3 (Integrity.trans I4 I5))), P5, Q5⟩

/-- **`cancelAllSignals`** of a notification the subject may `reset`. -/
theorem cancelAllSignals_fin (hS : FinSched Z aag) {σ : State Z} {n : ObjRef} {x : Unit × State Z}
    (hp : PasRefined aag σ) (ha : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy) (hq : NtfnQueueOk σ n)
    (h : x ∈ ((cancelAllSignals n : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold cancelAllSignals at h
  obtain ⟨⟨nt, s0⟩, hg, h1⟩ := bind_mem h
  obtain ⟨-, es⟩ := getNotification_mem hg
  dsimp only at es h1
  subst es
  have loop : ∀ (l : List ObjRef) (s : State Z) (y : Unit × State Z), PasRefined aag s → NtfnQueueOk s n →
      y ∈ ((NonDet.mapMx (fun t => removeAndRestartNtfnQueuedThread t n) l : SMonad Z Unit) s).1 →
      Integrity aag s y.2 ∧ PasRefined aag y.2 := by
    intro l
    induction l with
    | nil =>
      intro s y hps _ hy
      have e : y = ((), s) := hy
      subst e
      exact ⟨Integrity.refl _ _, hps⟩
    | cons a rest ih =>
      intro s y hps hqs hy
      obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem (show y ∈ ((removeAndRestartNtfnQueuedThread a n >>= fun _ =>
        NonDet.mapMx (fun t => removeAndRestartNtfnQueuedThread t n) rest : SMonad Z Unit) s).1 from hy)
      obtain ⟨I1, P1, Q1⟩ := restartNtfnWaiter_fin hS hps ha hqs h1
      obtain ⟨I2, P2⟩ := ih s1 y P1 Q1 h2
      exact ⟨Integrity.trans I1 I2, P2⟩
  have idle : x = ((), s0) → Integrity aag s0 x.2 ∧ PasRefined aag x.2 := by
    rintro rfl; exact ⟨Integrity.refl _ _, hp⟩
  cases e : nt.ntfnObj with
  | waitingNtfn q =>
    rw [e] at h1
    obtain ⟨⟨u, s1⟩, h2, h3⟩ := bind_mem h1
    obtain ⟨I1, P1⟩ := loop _ _ _ hp hq h2
    obtain ⟨I2, P2, -, -⟩ := hS.resched _ P1 x h3
    exact ⟨Integrity.trans I1 I2, P2⟩
  | idleNtfn => rw [e] at h1; exact idle h1
  | activeNtfn b => rw [e] at h1; exact idle h1

end

end Fl4ProofsA64.P4
