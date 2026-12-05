/-
P3 (AArch64): runnable caller transitions and the immediate YieldTo return.
-/
import Fl4ProofsA64.P3.ScYieldCompleteA
import Fl4ProofsA64.P3.ScYieldQueueA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

noncomputable section
local notation "wa" => core.num.U64.wrapping_add

theorem yieldSetStateSpecA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (ts : ThreadState) :
    setThreadState (Z := Unit) p ts σ =
      ({((), stsActA (updKSc σ p (.tcb {x with tcbState := ts})) p)}, False) := by
  unfold setThreadState
  rw [nd_bind_oneSc (threadSet_eqSc _ hk)]
  unfold setThreadStateAct
  repeat rw [nd_gets_bindSc]
  unfold stsActA NonDet.when
  split <;> rfl

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

theorem yieldRunnableA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) {ct : U64} (ht : ct ∈ Z.T)
    {x : Tcb} (hk : σ.kheap (specPtr ct) = some (.tcb x)) (hr : runnable x.tcbState = true)
    {ts : ThreadState} (hn : runnable ts = true) {v : U64} (hv : v.val = tsCodeA ts) :
    sched.set_thread_state st s ct v ⦃ s' => ∃ σ',
      setThreadState (Z := Unit) (specPtr ct) ts σ = ({((), σ')}, False) ∧
      YieldQueueRelA (st := st) Z m κ s' σ' ∧
      σ'.kheap = (updKSc σ (specPtr ct) (.tcb {x with tcbState := ts})).kheap ∧
      σ'.curThread = σ.curThread ∧ σ'.releaseQueue = σ.releaseQueue ∧ SSzA σ σ' ∧
      WritesIn st s s' (fun b => SWrA (st := st) Z s b ∨ b = stA ct) ⦄ := by
  refine WP.spec_mono (sc_set_runnable_stateA H.sched H.states ht hk hr hn hv) ?_
  rintro s' ⟨σ', he, H', S', hheap, w⟩
  have eq : σ' = stsActA (updKSc σ (specPtr ct) (.tcb {x with tcbState := ts})) (specPtr ct) :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (he.symm.trans (yieldSetStateSpecA hk ts))))).2
  have keep {t K : U64} (h : t ∈ Z.T) (hK : K = 3440#u64 ∨ K = 3472#u64) :
      L.mem s' (wa t K) = L.mem s (wa t K) := by
    have ha : Aligned (wa t K) := by
      rcases hK with rfl | rfl <;> exact field_aligned (H.sched.core.tcbs t h) (by decide) (by decide)
    refine w.mem_eq ha ?_
    rintro (hm | hm)
    · exact yieldTcbNotMWrA H.sched.toSchedSRN h (Or.inr hK) (Or.inr hm)
    · rw [stA_eq] at hm
      rcases hK with rfl | rfl <;>
        exact field_ne (H.sched.core.tcbs t h) (H.sched.core.tcbs ct ht) (by decide) (by decide) (fun _ => by decide) hm
  have keepF {t : U64} (h : t ∈ Z.T) : L.mem s' (flagsA t) = L.mem s (flagsA t) := by
    refine w.mem_eq (field_aligned (H.sched.core.tcbs t h) (K := 3456#u64) (by decide) (by decide)) ?_
    rintro (hm | hm)
    · exact yieldFlagsNotMWrA H.sched.toSchedSRN h (Or.inr hm)
    · rw [stA_eq] at hm
      exact field_ne (H.sched.core.tcbs t h) (H.sched.core.tcbs ct ht) (K1 := 3456#u64) (by decide) (by decide)
        (fun _ => by decide) hm
  have tview : ∀ t ∈ Z.T, ∀ z, σ.kheap (specPtr t) = some (.tcb z) →
      ∃ z', σ'.kheap (specPtr t) = some (.tcb z') ∧ z'.tcbMcpriority = z.tcbMcpriority ∧ z'.tcbYieldTo = z.tcbYieldTo ∧
        z'.tcbFlags = z.tcbFlags := by
    intro t ht' z hz
    by_cases e : t = ct
    · subst t
      rw [hk] at hz
      cases hz
      exact ⟨{x with tcbState := ts}, by rw [hheap, updKSc_same], rfl, rfl, rfl⟩
    · exact ⟨z, by rwa [hheap, updKSc_kheap, Function.update_of_ne (fun h => e (specPtr_inj h))], rfl, rfl, rfl⟩
  obtain ⟨M', Y'⟩ := yieldFrameA H.mcp H.links (fun t ht' => ⟨keep ht' (Or.inl rfl), keepF ht'⟩)
    (fun t ht' => keep ht' (Or.inr rfl)) tview (fun c hc => by
      obtain ⟨y, n, k, -⟩ := H.sched.scr.sc c hc
      have hn : scNameA m c ≠ specPtr ct := fun e => by rw [e, hk] at k; cases k
      exact ⟨y, n, y, k, by rwa [hheap, updKSc_kheap, Function.update_of_ne hn], rfl⟩)
  refine ⟨σ', he, ⟨H', S', M', Y'⟩, hheap, ?_, ?_, ?_, w⟩
  · rw [eq]
    unfold stsActA
    split <;> rfl
  · rw [eq]
    unfold stsActA
    split <;> rfl
  · intro p y n hy
    rw [hheap, updKSc_kheap] at hy
    by_cases e : p = specPtr ct
    · rw [e, Function.update_self] at hy
      cases hy
    · exact ⟨y, by rwa [Function.update_of_ne e] at hy⟩

/-- The SC update and the optional one-word reply agree with the abstract
invocation result and the caller's user context. -/
theorem yieldReturnA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A) {sc ct : U64}
    (hc : sc ∈ Z.C) (hct : ct ∈ Z.T) {x : Tcb} (hx : σ.kheap (specPtr ct) = some (.tcb x))
    (hr : runnable x.tcbState = true) (call : Bool)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    (do
      let s1 ← schedcontext.set_consumed st ar s a sc ct call
      sched.set_thread_state st s1 ct sched.TS_RUNNING) ⦃ s' =>
      ∃ tm σ1 σ', returnConsumed (Z := Unit) (scNameA m sc) σ = ({(wordsFromTime tm, σ1)}, False) ∧
        (do NonDet.when (call = true) (replyFromKernel (specPtr ct) (0, wordsFromTime tm))
            setThreadState (specPtr ct) .running) σ1 = ({((), σ')}, False) ∧
        YieldQueueRelA (st := st) Z m κ s' σ' ∧ SSzA σ σ' ∧
        WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ b = stA ct ∨ (call = true ∧ ScConsumedRegsA ct b))
    ⦄ := by
  let p := scNameA m sc
  let q := specPtr ct
  obtain ⟨y, n, hk, -⟩ := H.sched.scr.sc sc hc
  obtain ⟨time, y', hf, he⟩ := yieldConsumed_viewA hk
  let σ1 := updKSc σ p (.schedContext y' n)
  have e1 : returnConsumed (Z := Unit) p σ = ({(wordsFromTime time, σ1)}, False) := by
    unfold returnConsumed
    rw [nd_bind_oneSc he]
    rfl
  refine WP.spec_bind (sc_consumed_msg_frameA H.sched H.states a hc hct call hmax htu) ?_
  rintro s1 ⟨tm, σc, hc', H1, S1, sz1, k1, w1⟩
  change returnConsumed (Z := Unit) p σ = _ at hc'
  rw [e1] at hc'
  have eσ : σc = σ1 :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hc'))).2.symm
  subst σc
  have w1' : WritesIn st s s1 (fun b => MWrA (st := st) Z m σ s b ∨ ScConsumedRegsA ct b) :=
    w1.mono fun _ h => h.elim Or.inl (fun h => Or.inr h.2)
  obtain ⟨M1, Y1⟩ := yieldFrameA H.mcp H.links
    (fun t ht => ⟨yieldWordKeepA H.sched.toSchedSRN hct w1' ht (Or.inr (Or.inl rfl)),
      yieldFlagsKeepA H.sched.toSchedSRN hct w1' ht⟩)
    (fun t ht => yieldWordKeepA H.sched.toSchedSRN hct w1' ht (Or.inr (Or.inr rfl)))
    (fun t _ x hx => ⟨x, k1 t x hx, rfl, rfl, rfl⟩) (fun c hd => by
      by_cases e : c = sc
      · subst c
        exact ⟨y, n, y', hk, updKSc_same _ _ _, hf _ (Or.inl rfl)⟩
      · obtain ⟨v, k, hv, -⟩ := H.sched.scr.sc c hd
        have hn := fun h => e (H.sched.scp.inj c hd sc hc h)
        refine ⟨v, k, v, hv, ?_, rfl⟩
        change (updKSc σ p (.schedContext y' n)).kheap (scNameA m c) = _
        rwa [updKSc_kheap, Function.update_of_ne hn])
  have hq1 := k1 ct x hx
  let z := yieldRegA (yieldRegA (yieldRegA x badge_register 0) .x2 (ucast 64 time)) msg_info_register
    (messageInfoToData ⟨natToLen 1, 0, 0, 0⟩)
  have hreply : ∃ σ2 x',
      NonDet.when (call = true) (replyFromKernel (Z := Unit) q (0, wordsFromTime time)) σ1 = ({((), σ2)}, False) ∧
      YieldQueueRelA (st := st) Z m κ s1 σ2 ∧ σ2.kheap q = some (.tcb x') ∧ runnable x'.tcbState = true ∧ SSzA σ1 σ2 := by
    cases call
    · exact ⟨σ1, x, rfl, ⟨H1, S1, M1, Y1⟩, hq1, hr, SSzA.refl σ1⟩
    · let σ2 := updKSc σ1 q (.tcb z)
      have hz : σ2.kheap q = some (.tcb z) := updKSc_same _ _ _
      have hstep := yieldTcbStepA (z := z) hq1 rfl rfl rfl rfl rfl
      have H2 : SchedSRA st Z m κ s1 σ2 :=
        H1.stable (WritesIn.refl _ (fun _ => False)) (fun _ h => h.elim) hstep.1 hstep.2
      have tview : ∀ t ∈ Z.T, ∀ v, σ1.kheap (specPtr t) = some (.tcb v) →
          ∃ v', σ2.kheap (specPtr t) = some (.tcb v') ∧ v'.tcbState = v.tcbState ∧
            v'.tcbMcpriority = v.tcbMcpriority ∧ v'.tcbYieldTo = v.tcbYieldTo ∧ v'.tcbFlags = v.tcbFlags := by
        intro t ht v hv
        by_cases eq : t = ct
        · subst t; rw [hq1] at hv; cases hv
          exact ⟨z, hz, rfl, rfl, rfl, rfl⟩
        · have ne : specPtr t ≠ q := fun e => eq (specPtr_inj e)
          refine ⟨v, ?_, rfl, rfl, rfl, rfl⟩
          change (updKSc σ1 q (.tcb z)).kheap (specPtr t) = _
          rwa [updKSc_kheap, Function.update_of_ne ne]
      obtain ⟨M2, Y2⟩ := yieldFrameA M1 Y1 (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)
        (fun t ht v hv => by
          obtain ⟨v', hv', _, hmp, hyt, hfl⟩ := tview t ht v hv; exact ⟨v', hv', hmp, hyt, hfl⟩)
        (fun c hd => by
          obtain ⟨v, k, hv, -⟩ := H1.scr.sc c hd
          exact ⟨v, k, v, hv, (hstep.1.sc _ _ _ hv).trans hv, rfl⟩)
      have S2 : StEqA Z.T (L.mem s1) σ2 := by
        intro t ht v hv
        obtain ⟨u, hu, -⟩ := H1.sch.tcb t ht
        obtain ⟨u', hu', hs, -⟩ := tview t ht u hu
        rw [hv] at hu'
        cases hu'
        rw [hs]
        exact S1 t ht u hu
      refine ⟨σ2, z, ?_, ⟨H2, S2, M2, Y2⟩, hz, hr, ?_⟩
      · exact yield_reply_wordA hq1 _
      · intro p y n hp
        exact ⟨y, (hstep.1.scBack p y n hp).trans hp⟩
  obtain ⟨σ2, x', hrp, H2, hx', hr', sz2⟩ := hreply
  have hv : sched.TS_RUNNING.val = tsCodeA .running := by rw [ts_vals.1]; rfl
  refine WP.spec_mono (yieldRunnableA H2 hct hx' hr' rfl hv) ?_
  rintro s2 ⟨σ', hrun, H', -, -, -, sz3, w2⟩
  refine ⟨time, σ1, σ', e1, ?_, H', (sz1.trans sz2).trans sz3, ?_⟩
  · rw [nd_bind_oneSc hrp]
    exact hrun
  · refine (w1.trans w2).mono fun b h => ?_
    rcases h with (h | h) | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr (swr_ksb rfl w1.1 h))
    · exact Or.inr (Or.inl h)

end

end

end Fl4ProofsA64.P3.Sched
