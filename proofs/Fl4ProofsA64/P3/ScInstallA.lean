import Fl4ProofsA64.P3.ScSchedChargeA

/-! The two scheduling-context switch branches. The outgoing SC is
charged before installing the selected TCB's SC. The phase inputs are
the [J] selected and outgoing SC views and the [P] tick agreement. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem noContextStepA (σ : State Unit) :
    (NonDet.pure () : SMonad Unit Unit) σ = ({((), σ)}, False) := rfl

private theorem runIncomingUnblockA {σ τ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n))
    (step : (NonDet.when (¬x.scSporadic) (refillUnblockCheck p)) σ = ({((), τ)}, False)) :
    ifConstantBandwidthRefillUnblockCheck (Z := Unit) (some p) σ = ({((), τ)}, False) := by
  unfold ifConstantBandwidthRefillUnblockCheck ifCondRefillUnblockCheck
  simp only [NonDet.maybeM]
  rw [nd_bind_oneSc (getSchedContext_eqA hk), nd_gets_bindSc, nd_pure_bindSc]
  cases h : x.scSporadic <;> simpa [NonDet.when, h] using step

/-- Refresh the incoming constant-bandwidth SC after requesting a timer
interrupt. The [J] active and release facts apply to this selected SC. -/
theorem schedule_refresh_incomingA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    {c : U64} (hc : c ∈ Z.C) {x : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m c) = some (.schedContext x n))
    (live : ¬x.scSporadic → scActive x = true ∧
      ∀ t ∈ σ.releaseQueue, ∀ y, σ.kheap t = some (.tcb y) → y.tcbSchedContext ≠ some (scNameA m c)) :
    (do
      let s1 ← sched.set_reprogram st s
      let cb ← sporadic.sc_constant_bandwidth st s1 c
      if cb then sporadic.unblock_check st s1 c else ok s1) ⦃ s' =>
        ∃ τ, ((NonDet.modify fun r : State Unit => {r with reprogramTimer := true}) >>= fun _ =>
          ifConstantBandwidthRefillUnblockCheck (some (scNameA m c))) σ = ({((), τ)}, False) ∧
          YieldQueueRelA (st := st) Z m κ s' τ ∧ MFrA (st := st) Z m s s' σ τ ⦄ := by
  refine WP.spec_bind (sched.set_reprogram.spec s) ?_
  rintro s1 rfl
  let τ := {σ with reprogramTimer := true}
  let s1 := L.wr s (L.nodeA s layout.node.REPROGRAM) 1#u64
  have out := writeSchedulerTimerA H (o := layout.node.REPROGRAM) (Or.inl rfl) 1#u64
  have yes : (1#u64 : U64) ≠ 0#u64 := by decide
  simp only [if_pos rfl, decide_eq_true yes] at out
  have R : YieldQueueRelA (st := st) Z m κ s1 τ := out.1
  have frame : MFrA (st := st) Z m s s1 σ τ := out.2
  have shk : τ.kheap (scNameA m c) = some (.schedContext x n) := hk
  obtain ⟨x', n', e, field⟩ := R.sched.scr.sc c hc
  rw [shk] at e; cases e
  have head :
      (NonDet.modify fun r : State Unit => {r with reprogramTimer := true}) σ = ({((), τ)}, False) := rfl
  unfold sporadic.sc_constant_bandwidth obj.Sc.sporadic
  simp only [lift, bind_ok, L.read_eq, layout.sc.SPORADIC, scWA]
  by_cases bw : ¬ x.scSporadic
  · have isZero : L.mem s1 (scWA c 64#u64) = 0#u64 := by
      by_contra nz
      exact bw (field.sporadic.trans (decide_eq_true nz))
    change (if decide (L.mem s1 (scWA c 64#u64) = 0#u64) then _ else _) ⦃ _ ⦄
    simp only [isZero, decide_true, ↓reduceIte]
    obtain ⟨active, nonrelease⟩ := live bw
    refine WP.spec_mono (scheduler_unblock_refinesA R hc shk active nonrelease) ?_
    rintro s' ⟨ρ, abs, related, fm⟩
    refine ⟨ρ, ?_, related, frame.trans fm rfl rfl⟩
    rw [nd_bind_oneSc head]
    exact runIncomingUnblockA shk (by rw [NonDet.when, if_pos bw]; exact abs)
  · have nz : L.mem s1 (scWA c 64#u64) ≠ 0#u64 := by
      intro isZero
      apply bw
      rw [field.sporadic, isZero]
      decide
    change (if decide (L.mem s1 (scWA c 64#u64) = 0#u64) then _ else _) ⦃ _ ⦄
    simp only [decide_eq_false nz, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨τ, ?_, R, frame⟩
    rw [nd_bind_oneSc head]
    exact runIncomingUnblockA shk (by rw [NonDet.when, if_neg bw]; rfl)

/-- [J] The outgoing-SC offset and owner at the actual charging
boundary, asked only when the current SC is charged (active, not the
idle SC, with consumed time): an arm that unbinds or deactivates the
current SC owes nothing. Selection may have changed the current TCB. -/
def OutgoingChargeA (m : McState) (σ : State Unit) : Prop :=
  ∀ x n, σ.kheap σ.curSc = some (.schedContext x n) →
    scActive x = true → σ.curSc ≠ idleScPtr → σ.consumedTime ≠ 0 →
    OffOKA σ ∧ OffReadyA σ ∧ NotIdleScA m σ.curSc ∧
    ∃ owner, (x.scTcb = none ∨ x.scTcb = some owner) ∧ owner ∉ σ.releaseQueue

private theorem schedule_outgoingA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    (a : A) (charge : σ.reprogramTimer = true → OutgoingChargeA m σ)
    (agree : fl4MinBudget = MIN_BUDGET) (ticks : ScCfgTimeAgreeA ar a) :
    (do
      let cpu ← st.cur_cpu s
      let prog ← obj.node_get st s cpu layout.node.REPROGRAM
      if prog != 0#u64 then sched.commit_time st ar s a else ok s) ⦃ s' =>
      ∃ τ, (NonDet.when σ.reprogramTimer (fl4CommitTime (Z := Unit))) σ = ({((), τ)}, False) ∧
        YieldQueueRelA (st := st) Z m κ s' τ ∧ MFrA (st := st) Z m s s' σ τ ⦄ := by
  rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _), bind_ok]
  have read : (L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) != 0#u64) = σ.reprogramTimer := by
    rw [H.sched.rest.repr]
    generalize L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = w
    apply Bool.eq_iff_iff.2
    exact bne_iff_ne.trans (Iff.of_eq decide_eq_true_eq).symm
  rw [read]
  by_cases prog : σ.reprogramTimer = true
  · rw [if_pos prog]
    obtain ⟨x, n, hk, _⟩ := H.sched.scr.sc (L.cscW s) H.sched.cscC
    rw [← H.sched.toSchedSRN.currentScA] at hk
    by_cases quiet : scActive x = false ∨ σ.curSc = idleScPtr ∨ σ.consumedTime = 0
    · refine WP.spec_mono (commit_time_quietA H a hk quiet) ?_
      rintro s' ⟨τ, he, H1, F⟩
      exact ⟨τ, by rw [NonDet.when, if_pos prog]; exact he, H1, F⟩
    · have active : scActive x = true := by
        cases h : scActive x
        · exact (quiet (Or.inl h)).elim
        · rfl
      have notIdle : σ.curSc ≠ idleScPtr := fun h => quiet (Or.inr (Or.inl h))
      have used : σ.consumedTime ≠ 0 := fun h => quiet (Or.inr (Or.inr h))
      obtain ⟨O, R, ordinary, t, own, nonrelease⟩ := charge prog x n hk active notIdle used
      refine WP.spec_mono (commit_time_activeA H hk active ordinary own nonrelease O R agree ticks) ?_
      rintro s' ⟨τ, he, H1, F⟩
      exact ⟨τ, by rw [NonDet.when, if_pos prog]; exact he, H1, F⟩
  · rw [if_neg prog, WP.spec_ok]
    exact ⟨σ, by rw [NonDet.when, if_neg prog]; rfl, H, MFrA.refl _ _ _ _⟩

private theorem installGetScA {σ : State Unit} {x : Tcb} {p : ObjRef}
    (hk : σ.kheap σ.curThread = some (.tcb x)) (link : x.tcbSchedContext = some p) :
    (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext σ.curThread >>= NonDet.assertOpt) σ = ({(p, σ)}, False) := by
  unfold getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), link]
  rfl

/-- The abstract state that is ready for the outgoing SC charge. -/
def scheduleIncomingStepA (σ : State Unit) (target : ObjRef) : SMonad Unit Unit :=
  NonDet.when (target ≠ σ.curSc) (do
    NonDet.modify fun r : State Unit => {r with reprogramTimer := true}
    ifConstantBandwidthRefillUnblockCheck (some target))

/-- Both SC branches refine the full context switch. The selected link
supplies the incoming SC. The outgoing billing predicates are required
only at the reached reprogram branch. -/
theorem switch_sched_context_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A}
    (H : YieldQueueRelA (st := st) Z m κ s σ)
    {t : Tcb} (ht : σ.kheap σ.curThread = some (.tcb t))
    {c : U64} (hc : c ∈ Z.C) (word : L.mem s (scA (L.curW s)) = c)
    (link : t.tcbSchedContext = some (scNameA m c))
    (incoming : ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) → ¬x.scSporadic →
      scActive x = true ∧
      ∀ t ∈ σ.releaseQueue, ∀ y, σ.kheap t = some (.tcb y) → y.tcbSchedContext ≠ some (scNameA m c))
    (outgoing : ∀ s1 σ1, YieldQueueRelA (st := st) Z m κ s1 σ1 → MFrA (st := st) Z m s s1 σ σ1 →
      scheduleIncomingStepA σ (scNameA m c) σ = ({((), σ1)}, False) →
      σ1.reprogramTimer = true → OutgoingChargeA m σ1)
    (agree : fl4MinBudget = MIN_BUDGET) (ticks : ScCfgTimeAgreeA ar a) :
    sched.switch_sched_context st ar s a ⦃ r => ∃ τ,
      fl4SwitchSchedContext (Z := Unit) σ = ({((), τ)}, False) ∧ r.2 = a ∧
      YieldQueueRelA (st := st) {Z with curScOf := Function.update Z.curScOf m.curCore (scNameA m c)}
        m κ r.1 τ ∧ MFrA (st := st) Z m s r.1 σ τ ⦄ := by
  let p := scNameA m c
  let refresh := scheduleIncomingStepA σ p
  have same : L.cscW s = c ↔ p = σ.curSc := by
    rw [H.sched.toSchedSRN.currentScA]
    exact ⟨fun h => congrArg (scNameA m) h.symm, fun h => H.sched.scp.inj _ H.sched.cscC _ hc h.symm⟩
  unfold LawfulStore.curW at word
  unfold sched.switch_sched_context
  rw [eq_of_spec_fd (sched.cur_thread.spec s), bind_ok, eq_of_spec_fd (obj.Tcb.sc.spec s _),
    bind_ok, word, eq_of_spec_fd (sched.cur_sc.spec s), bind_ok, sc_ne_eqA, bind_ok]
  have prep : (if decide (L.cscW s ≠ c) then
        (do
          let s1 ← sched.set_reprogram st s
          let cb ← sporadic.sc_constant_bandwidth st s1 c
          if cb then sporadic.unblock_check st s1 c else ok s1)
        else ok s) ⦃ s1 => ∃ σ1, refresh σ = ({((), σ1)}, False) ∧
        YieldQueueRelA (st := st) Z m κ s1 σ1 ∧ MFrA (st := st) Z m s s1 σ σ1 ⦄ := by
    by_cases h : L.cscW s = c
    · simp only [decide_eq_false (not_not.2 h), Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨σ, by dsimp only [refresh, scheduleIncomingStepA]; rw [NonDet.when, if_neg (not_not.2 (same.1 h))]; rfl, H, MFrA.refl _ _ _ _⟩
    · simp only [decide_eq_true h, ↓reduceIte]
      obtain ⟨x, n, hk, _⟩ := H.sched.scr.sc c hc
      refine WP.spec_mono (schedule_refresh_incomingA H hc hk (incoming x n hk)) ?_
      rintro s1 ⟨σ1, e, rel, frame⟩
      exact ⟨σ1, by dsimp only [refresh, scheduleIncomingStepA]; rw [NonDet.when, if_pos (mt same.2 h)]; exact e, rel, frame⟩
  refine WP.spec_bind prep ?_
  rintro s1 ⟨σ1, hr, H1, F1⟩
  rw [← cfgResultAssocA, ← cfgResultAssocA]
  have account := schedule_outgoingA H1 a (outgoing s1 σ1 H1 F1 hr) agree ticks
  rw [← cfgResultAssocA] at account
  refine WP.spec_bind account ?_
  rintro s2 ⟨σ2, hb, H2, F2⟩
  rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_set.spec s2 _ _ _), bind_ok, WP.spec_ok]
  have write := setCurrentScWriteA H2 hc
  refine ⟨{σ2 with curSc := p}, ?_, rfl, write.1, (F1.trans F2 rfl rfl).trans write.2 rfl rfl⟩
  dsimp only [refresh, scheduleIncomingStepA, p] at hr
  unfold fl4SwitchSchedContext
  rw [nd_bind_oneSc (show NonDet.get σ = ({(σ, σ)}, False) from rfl),
    nd_bind_oneSc (installGetScA ht link), nd_bind_oneSc hr, nd_gets_bindSc, nd_bind_oneSc hb]
  rfl

end

end Fl4ProofsA64.P3.Sched
