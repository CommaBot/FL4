/-
P3 (AArch64): waking a reply receiver whose SC may not be released.

seL4 MCS `doReplyTransfer` sets the receiver Running (or Restart) before it tests
`refill_ready ∧ refill_sufficient`; the late branch (postpone or timeout) runs exactly when
the receiver's SC is not released. Between the wake and the SC tail l4v keeps
`released_ipc_queues` at every TCB but the receiver (`released_ipc_queues_except`,
`valid_sched_except_blocked`): here `SchedSRB … (specPtr t)` (`ScPostA`'s `RdExA`).

* `SchedSRA.stableExA`: `SchedSRA.stableR`'s body with `RdExA` after instead of `RdA`.
* `setStateStepExA`: writing a runnable state to a non-runnable TCB is an `SStepA` step
  keeping the queues runnable and `RdExA` at that TCB.
* **`set_thread_state_exA`**: FL4 `set_thread_state t v` of a non-runnable TCB that is not
  the current thread refines `setThreadState t ts` (`ts` runnable) into `SchedSRB … t`,
  one outcome, the spec state `updKSc σ t …`, the STATE word the only write.

No named premise.
-/
import Fl4ProofsA64.P3.ScSetStateA
import Fl4ProofsA64.P3.ScPostA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `SchedSRA.stableR` with `RdA` after relaxed at one TCB `p`. -/
theorem SchedSRA.stableExA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ a, W a → ¬ SReadA st Z m s σ a)
    (hS : SStepA σ σ') (hrun : RunQA σ') {p : Fl4SpecA64.ObjRef} (hrd : RdExA σ' p) :
    SchedSRB st Z m κ s' σ' p := by
  have keep : ∀ a, Aligned a → SReadA st Z m s σ a → L.mem s' a = L.mem s a :=
    fun a ha hr => hw.mem_eq ha (fun h => hW a h hr)
  have hT := H.core.tcbs
  have tK : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64 ∨ K = 3592#u64 ∨
      K = 3480#u64 ∨ K = 3488#u64) → L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK
    refine keep _ ?_ (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, K, hK, rfl⟩))))
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact field_aligned (hT t ht) (by simp) (by simp)
  have nK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) :=
    fun c hc o ho h8 => keep _ (nodeAt_aligned (H.core.nodes c hc) ho h8) (Or.inl ⟨c, hc, o, ho, rfl⟩)
  have hkb := H.ksb_al
  have hf := H.ksFit
  have gK : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K) := by
    intro K hK
    have hK' : K.val = 8 ∨ K.val = 16 := by rcases hK with rfl | rfl <;> simp
    have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; unfold ksSizeA at hf; omega
    refine keep _ (by unfold Aligned; rw [hv]; omega) ?_
    rcases hK with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree hw.1 (fun y hy => ⟨tK y hy 3480#u64 (by simp), tK y hy 3488#u64 (by simp)⟩)
      (fun c hc o h1 h2 _ => nK c hc o h1 h2) (fun y hy => tK y hy 3592#u64 (by simp))
      (fun y hy => tK y hy 3520#u64 (by simp)) (fun y hy => tK y hy 3448#u64 (by simp))
  have hkc : ∀ c ∈ Z.C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c) := fun c hc => by
    obtain ⟨x, n, hk, -⟩ := H.scr.sc c hc
    exact hS.sc _ x n hk
  exact ⟨H.toSchedSRN.rebuildQueues (Q' := Z.Q) hw.1 hw.2.1 (fun c hc o h1 h2 _ => nK c hc o (by omega) h2) gK
    (fun t ht K hK => tK t ht K (by rcases hK with h | h | h | h <;> simp [h]))
    (fun a ha hf => keep a ha (Or.inr (Or.inr (Or.inr (Or.inr hf)))))
    hkc
    (fun _ _ x hx => hS.tcb _ x hx) hS.fix
    (by
      rw [hS.act, nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION])]
      exact H.sch.act)
    (fun u hu => H.actOn u (by rw [← hS.act]; exact hu)) (H.inv.step hS)
    hcore (fun p hp => by rw [hS.rq]; exact H.rest.rq p hp) (fun d p hd => by rw [hS.rq]; exact H.rest.rqDom d p hd)
    hS.rel hrun, hrd⟩

end

section Spec
open Fl4SpecA64

/-- Writing a runnable state to a non-runnable TCB: an `SStepA` step, the queues stay
runnable and `released_ipc_queues` holds at every other TCB. -/
theorem setStateStepExA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) {ts : ThreadState} (hn : runnable ts = true)
    (hrun : RunQA σ) (hrd : RdA σ) :
    SStepA σ (updKSc σ p (.tcb { x with tcbState := ts })) ∧
      RunQA (updKSc σ p (.tcb { x with tcbState := ts })) ∧
      RdExA (updKSc σ p (.tcb { x with tcbState := ts })) p := by
  let σ' := updKSc σ p (.tcb { x with tcbState := ts })
  have hh : σ'.kheap p = some (.tcb { x with tcbState := ts }) := by simp [σ', updKSc]
  have far : ∀ q, q ≠ p → σ'.kheap q = σ.kheap q := fun q hq => by simp [σ', updKSc, hq]
  have hS : SStepA σ σ' := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      fun q y n hq => far q (fun e => by rw [e, hk] at hq; cases hq),
      fun q y hq => ?_, fun q y n hq => (far q (fun e => by rw [e, hh] at hq; cases hq)).symm,
      fun q y hq => ?_, fun q y hq => ?_⟩
    · by_cases e : q = p
      · subst q
        rw [hk] at hq
        cases hq
        exact ⟨_, hh, rfl, rfl, rfl⟩
      · exact ⟨y, (far _ e).trans hq, rfl, rfl, rfl⟩
    · by_cases e : q = p
      · exact ⟨x, e.symm ▸ hk⟩
      · exact ⟨y, (far _ e).symm.trans hq⟩
    · have hq' := far q (fun e => by rw [e, hh] at hq; cases hq)
      exact ⟨y, hq'.symm.trans hq, rfl⟩
  have k : ∀ u, (∃ y, σ.kheap u = some (.tcb y) ∧ runnable y.tcbState = true) →
      ∃ y, σ'.kheap u = some (.tcb y) ∧ runnable y.tcbState = true := by
    rintro u ⟨y, hy, hr⟩
    by_cases e : u = p
    · subst u
      exact ⟨_, hh, hn⟩
    · exact ⟨y, (far _ e).trans hy, hr⟩
  refine ⟨hS, ⟨fun d q u hu => k u (hrun.1 d q u hu), fun u hu => k u (hrun.2 u hu)⟩, ?_⟩
  intro u y hu hy hc
  have hy0 : σ.kheap u = some (.tcb y) := (far _ hu).symm.trans hy
  exact (hrd u y hy0 hc).step hS hy0

theorem setThreadState_stsActExA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (ts : ThreadState) :
    setThreadState (Z := Unit) p ts σ =
      ({((), stsActA (updKSc σ p (.tcb { x with tcbState := ts })) p)}, False) := by
  unfold setThreadState
  rw [nd_bind_oneSc (threadSet_eqSc _ hk)]
  unfold setThreadStateAct
  repeat rw [nd_gets_bindSc]
  unfold stsActA Fl4Spec.NonDet.when
  split
  · rfl
  · rfl

end Spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
open Fl4SpecA64

private theorem stateOffExA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) : ¬ SReadA st Z m s σ (stA t) := by
  have htA := H.core.tcbs t ht
  have hfit := htA.fits
  have hst : (stA t).val = t.val + 3328 := by
    rw [stA_eq, wa_valm]
    have hk : (3328#u64 : U64).val = 3328 := by simp
    omega
  have hk := H.tcb_ks ht
  have hks : ∀ b : U64, (L.ksb s).val ≤ b.val → b.val < (L.ksb s).val + ksSizeA → b ≠ stA t := by
    intro b hb hb' e
    rw [e, hst] at hb hb'
    omega
  have glob : ∀ k : U64, k.val < 223488 → core.num.U64.wrapping_add (L.ksb s) k ≠ stA t := by
    intro k ho
    have hfit := H.ksFit
    unfold ksSizeA at hfit
    have hv : (core.num.U64.wrapping_add (L.ksb s) k).val = (L.ksb s).val + k.val := by
      rw [wa_valm]
      omega
    exact hks _ (by rw [hv]; omega) (by unfold ksSizeA; rw [hv]; omega)
  intro hr
  rcases hr with ⟨c, hc, o, ho, e⟩ | e | e | ⟨u, hu, k, hK, e⟩ | hf
  · obtain ⟨n, -, hn, hcs⟩ := H.csN
    have hc' := (hcs _).1 hc
    have hv := nodeAt_valSc H.ksFit (show c.val < 128 by omega) ho
    exact hks _ (by rw [hv]; omega) (by unfold ksSizeA; rw [hv]; omega) e.symm
  · exact glob _ (by simp) e.symm
  · exact glob _ (by simp) e.symm
  · rw [stA_eq] at e
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact field_ne htA (H.core.tcbs u hu) (by simp) (by simp) (fun _ => by simp) e
  · have hn := H.scp.th_out hf ((H.thT t).2 ht)
    simp only [ObjKindA.size] at hn
    omega

/-- `SchedSRA.set_action` for `SchedSRB` (the action word is outside `RdExA`). -/
theorem SchedSRB.set_actionExA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    {p : Fl4SpecA64.ObjRef} (H : SchedSRB st Z m κ s σ p) (w : U64) {a : Fl4SpecA64.SchedulerAction} (ha : a = actOfA w)
    (hon : ∀ u, a = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s) :
    SchedSRB st Z m κ (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w)
      { σ with schedulerAction := a } p := by
  obtain ⟨n, -, hn, hcs⟩ := H.csN
  have hcl : ∀ c ∈ Z.Cs, c.val < 128 := fun c hc => by have := (hcs c).1 hc; omega
  have hf := H.ksFit
  have hkb := H.ksb_al
  have hcpu0 := hcl _ H.sch.cpuCs
  have hsa : layout.node.SCHED_ACTION = 16#u64 := by unfold layout.node.SCHED_ACTION; rfl
  have hAv : (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION).val =
      (L.ksb s).val + 223488 + (L.cpu s).val * 4288 + 16 := by
    rw [nodeAt_valSc (o := layout.node.SCHED_ACTION) hf hcpu0 (by rw [hsa]; simp), hsa]; simp
  have hA : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by unfold Aligned; rw [hAv]; omega
  have keep : ∀ b, Aligned b → b.val ≠ (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION).val →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) b = L.mem s b :=
    fun b hb hne => L.mem_wr_ne hA hb (fun e => hne e.symm)
  have nodeK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 16 →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) := by
    intro c hc o ho h8 h16
    have hv := nodeAt_valSc (s := s) hf (hcl c hc) ho
    refine keep _ (by unfold Aligned; rw [hv]; omega) ?_
    rw [hv, hAv]; omega
  have inT : ∀ t ∈ Z.T, ∀ b : U64, Aligned b → t.val ≤ b.val → b.val < t.val + 4096 →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) b = L.mem s b := by
    intro t ht b hb h1 h2
    have := H.tcb_ks ht
    refine keep _ hb ?_
    rw [hAv]; unfold ksSizeA at this; omega
  have hT := H.core.tcbs
  have tcbK : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK h8
    have hfit := (hT t ht).fits
    have hal := (hT t ht).align
    have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; omega
    exact inT t ht _ (by unfold Aligned; rw [hv]; omega) (by omega) (by omega)
  have ksbK : ∀ K : U64, K.val < 223488 → K.val % 8 = 0 →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K) := by
    intro K hK h8
    have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; unfold ksSizeA at hf; omega
    refine keep _ (by unfold Aligned; rw [hv]; omega) ?_
    rw [hv, hAv]; omega
  have hcore : SchedCoreA st Z.T Z.Cs (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) Z.Q Z.R :=
    H.core.agree (L.ksb_wr _ _ _)
      (fun y hy => ⟨inT y hy _ (nextA_aligned (hT y hy) _) (nextA_inside (hT y hy) _).1
          (by have := (nextA_inside (hT y hy) .Sched).2; omega),
        inT y hy _ (prevA_aligned (hT y hy) _) (prevA_inside (hT y hy) _).1
          (by have := (prevA_inside (hT y hy) .Sched).2; omega)⟩)
      (fun c hc o h1 h2 h3 => nodeK c hc o h1 h2 (by omega))
      (fun y hy => tcbK y hy 3592#u64 (by simp) (by simp))
      (fun y hy => tcbK y hy 3520#u64 (by simp) (by simp))
      (fun y hy => tcbK y hy 3448#u64 (by simp) (by simp))
  have hsc : ∀ b, Aligned b → ScFootA Z.C m σ b →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) b = L.mem s b := by
    intro b hb hfb
    refine keep b hb ?_
    have h1 := H.scp.ks_out hfb
    unfold ksSizeA at h1; rw [hAv]; omega
  exact ⟨H.toSchedSRN.rebuildQueues (Q' := Z.Q) (L.ksb_wr _ _ _) (L.cpu_wr _ _ _)
    (fun c hc o h1 h2 h3 => nodeK c hc o (by omega) h2 h3)
    (fun K hK => by rcases hK with rfl | rfl <;> exact ksbK _ (by simp) (by simp))
    (fun t ht K hK => by rcases hK with rfl | rfl | rfl | rfl <;> exact tcbK t ht _ (by simp) (by simp))
    hsc (fun _ _ => rfl)
    (SchedSRA.tcb_keep rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by show a = _; rw [L.mem_wr_same hA]; exact ha) hon (ScInvA.of_kheap H.inv rfl rfl) hcore
    (fun p hp => H.rest.rq p hp) H.rest.rqDom rfl ⟨H.run.1, H.run.2⟩,
    fun u x hu hx hc => H.rdEx u x hu hx hc⟩

/-- **Waking a non-current, non-runnable TCB into `SchedSRB`** (module docstring). -/
theorem set_thread_state_exA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) {t : U64} (ht : t ∈ Z.T)
    (hcur : t ≠ L.curW s) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    {ts : ThreadState} (hn : runnable ts = true) {v : U64} (hv : v.val = tsCodeA ts) :
    sched.set_thread_state st s t v ⦃ s' => ∃ σ',
      setThreadState (Z := Unit) (specPtr t) ts σ = ({((), σ')}, False) ∧
      σ' = updKSc σ (specPtr t) (.tcb { x with tcbState := ts }) ∧
      SchedSRB st Z m κ s' σ' (specPtr t) ∧ StEqA Z.T (L.mem s') σ' ∧
      WritesIn st s s' (· = stA t) ⦄ := by
  let σ1 := updKSc σ (specPtr t) (.tcb { x with tcbState := ts })
  have hal : Aligned (stA t) := by
    rw [stA_eq]
    exact field_aligned (H.core.tcbs t ht) (by simp) (by simp)
  have hread := stateOffExA H.toSchedSRN ht
  have w1 : WritesIn st s (L.wr s (stA t) v) (· = stA t) := writesIn_wr hal
  obtain ⟨hS, hrun, hrd⟩ := setStateStepExA hk hn H.run H.rd
  have H1 : SchedSRB st Z m κ (L.wr s (stA t) v) σ1 (specPtr t) :=
    H.stableExA w1 (fun _ e => e ▸ hread) hS hrun hrd
  have ht1 : StEqA Z.T (L.mem (L.wr s (stA t) v)) σ1 := by
    intro u hu y hy
    by_cases e : u = t
    · subst u
      change (updKSc σ (specPtr t) (.tcb { x with tcbState := ts })).kheap (specPtr t) = some (.tcb y) at hy
      rw [updKSc_kheap, Function.update_self] at hy
      cases hy
      rw [L.mem_wr_same hal]
      exact hv
    · have hne : specPtr u ≠ specPtr t := fun eq => e (specPtr_inj eq)
      have hy0 : σ.kheap (specPtr u) = some (.tcb y) := by
        change (updKSc σ (specPtr t) (.tcb { x with tcbState := ts })).kheap (specPtr u) = some (.tcb y) at hy
        rwa [updKSc_kheap, Function.update_of_ne hne] at hy
      have hne' : stA u ≠ stA t := by
        rw [stA_eq, stA_eq]
        exact field_ne (H.core.tcbs u hu) (H.core.tcbs t ht) (by simp) (by simp) (fun e' => absurd e' e)
      have ha : Aligned (stA u) := by
        rw [stA_eq]
        exact field_aligned (H.core.tcbs u hu) (by simp) (by simp)
      rw [w1.mem_eq ha hne']
      exact hst u hu y hy0
  have hcurT : σ1.curThread = specPtr (L.curW (L.wr s (stA t) v)) := H1.sch.curThread
  have hcw : L.curW (L.wr s (stA t) v) = L.curW s :=
    specPtr_inj (hcurT.symm.trans H.sch.curThread)
  have hspec : setThreadState (Z := Unit) (specPtr t) ts σ = ({((), σ1)}, False) := by
    rw [setThreadState_stsActExA hk]
    rw [stsActA_eq_self (by
      intro h
      apply hcur
      exact specPtr_inj (h.1.trans H.sch.curThread))]
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s t v) ?_
  intro s₂ hs₂
  rw [hs₂]
  unfold sched.schedule_tcb
  refine WP.spec_bind (sched.cur_thread.spec _) ?_
  rintro t1 rfl
  refine WP.spec_bind (obj.Tcb.eq.spec _ _) ?_
  rintro b rfl
  have e1 : t ≠ L.mem (L.wr s (stA t) v) (L.nodeAt (L.wr s (stA t) v) (L.cpu (L.wr s (stA t) v))
      layout.node.CUR_THREAD) := by
    intro h
    apply hcur
    rw [← hcw]
    exact h
  rw [show decide (t = L.mem (L.wr s (stA t) v) (L.nodeAt (L.wr s (stA t) v) (L.cpu (L.wr s (stA t) v))
      layout.node.CUR_THREAD)) = false from decide_eq_false e1]
  simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  exact ⟨σ1, hspec, rfl, H1, ht1, w1⟩

/-- `schedule_tcb_refinesA` for `SchedSRB`. -/
theorem schedule_tcb_exA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    {p : ObjRef} (H : SchedSRB st Z m κ s σ p) (t : U64) (hst : StEqA Z.T (L.mem s) σ) :
    sched.schedule_tcb st s t ⦃ s' => WritesIn st s s' (· = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ∧
      SchedSRB st Z m κ s' (stsActA σ (specPtr t)) p ⦄ := by
  have hcur : σ.curThread = specPtr (L.curW s) := H.sch.curThread
  have hres0 : sched.ACTION_RESUME_CURRENT = 0#u64 := by unfold sched.ACTION_RESUME_CURRENT; rfl
  unfold sched.schedule_tcb
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  rintro t1 rfl
  refine WP.spec_bind (obj.Tcb.eq.spec _ _) ?_
  rintro b rfl
  by_cases e1 : t = L.curW s
  · subst e1
    simp only [show decide (L.curW s = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)) = true from
      decide_eq_true rfl, ↓reduceIte]
    refine WP.spec_bind (sched.action.spec s) ?_
    rintro i rfl
    by_cases e2 : L.actionW s = sched.ACTION_RESUME_CURRENT
    · have hres : σ.schedulerAction = .resumeCurThread := by
        rw [H.sch.act, e2, hres0]; simp [actOfA]
      simp only [e2, ↓reduceIte]
      rw [is_schedulable_eqA, bind_ok, schedulable_eqA H.toSchedSRN H.curT (H.relOn H.curT H.curOn) hst]
      by_cases e3 : Fl4SpecA64.schedulable (specPtr (L.curW s)) σ = true
      · simp only [e3, ↓reduceIte, WP.spec_ok]
        refine ⟨WritesIn.refl _ _, ?_⟩
        rw [stsActA_eq_self (by intro h; exact h.2.2 e3)]; exact H
      · simp only [e3, Bool.false_eq_true, ↓reduceIte]
        refine WP.spec_mono (sched.set_action.spec s _) ?_
        rintro s' rfl
        have e4 : stsActA σ (specPtr (L.curW s)) = { σ with schedulerAction := .chooseNewThread } := by
          unfold stsActA
          rw [if_pos ⟨hcur.symm, hres, e3⟩]
        rw [e4]
        refine ⟨writesIn_wr (s := s) (v := sched.ACTION_CHOOSE_NEW) ?_, H.set_actionExA _ ?_ fun u h => by cases h⟩
        · obtain ⟨n, -, hn, hcs⟩ := H.csN
          have hc := (hcs _).1 H.sch.cpuCs
          unfold Aligned
          have hsa : layout.node.SCHED_ACTION = 16#u64 := by unfold layout.node.SCHED_ACTION; rfl
          rw [nodeAt_valSc (o := layout.node.SCHED_ACTION) H.ksFit (by omega) (by rw [hsa]; simp)]
          have hkb : (L.ksb s).val % 8 = 0 := by
            have h0 : (0#u64 : U64).val < 5376 := by simp
            have h1 := H.place.align _ _ (H.place.irq 0#u64 h0)
            rw [irqSlotA_val H.ksFit h0, show ObjKindA.size (.cnode 0) = 32 from rfl,
              show (0#u64 : U64).val = 0 from rfl] at h1
            omega
          simp [layout.node.SCHED_ACTION]; omega
        · rw [show sched.ACTION_CHOOSE_NEW = 1#u64 by unfold sched.ACTION_CHOOSE_NEW; rfl]; simp [actOfA]
    · simp only [e2, ↓reduceIte, WP.spec_ok]
      refine ⟨WritesIn.refl _ _, ?_⟩
      have hnr : σ.schedulerAction ≠ .resumeCurThread := by
        intro h; rw [H.sch.act] at h
        apply e2; rw [hres0]
        unfold actOfA at h
        by_cases w0 : L.actionW s = 0#u64
        · exact w0
        · rw [if_neg w0] at h; split_ifs at h
      rw [stsActA_eq_self (by intro h; exact hnr h.2.1)]; exact H
  · rw [show decide (t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)) = false from decide_eq_false e1]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨WritesIn.refl _ _, ?_⟩
    rw [stsActA_eq_self (by intro h; exact e1 (specPtr_inj (h.1.trans hcur)))]; exact H

private theorem stsActA_kheapExA (σ : State Unit) (p : ObjRef) : (stsActA σ p).kheap = σ.kheap := by
  unfold stsActA
  split <;> rfl

/-- **Waking a non-runnable TCB into `SchedSRB`**, the current thread or not: the
scheduler-action update of `setThreadState` is `stsActA`. -/
theorem set_thread_state_exAnyA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) {t : U64} (ht : t ∈ Z.T)
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    {ts : ThreadState} (hn : runnable ts = true) {v : U64} (hv : v.val = tsCodeA ts) :
    sched.set_thread_state st s t v ⦃ s' => ∃ σ',
      setThreadState (Z := Unit) (specPtr t) ts σ = ({((), σ')}, False) ∧
      σ'.kheap = (updKSc σ (specPtr t) (.tcb { x with tcbState := ts })).kheap ∧
      SchedSRB st Z m κ s' σ' (specPtr t) ∧ StEqA Z.T (L.mem s') σ' ∧
      WritesIn st s s' (fun b => b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  let σ1 := updKSc σ (specPtr t) (.tcb { x with tcbState := ts })
  have hal : Aligned (stA t) := by
    rw [stA_eq]
    exact field_aligned (H.core.tcbs t ht) (by simp) (by simp)
  have hread := stateOffExA H.toSchedSRN ht
  have w1 : WritesIn st s (L.wr s (stA t) v) (· = stA t) := writesIn_wr hal
  obtain ⟨hS, hrun, hrd⟩ := setStateStepExA hk hn H.run H.rd
  have H1 : SchedSRB st Z m κ (L.wr s (stA t) v) σ1 (specPtr t) :=
    H.stableExA w1 (fun _ e => e ▸ hread) hS hrun hrd
  have ht1 : StEqA Z.T (L.mem (L.wr s (stA t) v)) σ1 := by
    intro u hu y hy
    by_cases e : u = t
    · subst u
      change (updKSc σ (specPtr t) (.tcb { x with tcbState := ts })).kheap (specPtr t) = some (.tcb y) at hy
      rw [updKSc_kheap, Function.update_self] at hy
      cases hy
      rw [L.mem_wr_same hal]
      exact hv
    · have hne : specPtr u ≠ specPtr t := fun eq => e (specPtr_inj eq)
      have hy0 : σ.kheap (specPtr u) = some (.tcb y) := by
        change (updKSc σ (specPtr t) (.tcb { x with tcbState := ts })).kheap (specPtr u) = some (.tcb y) at hy
        rwa [updKSc_kheap, Function.update_of_ne hne] at hy
      have hne' : stA u ≠ stA t := by
        rw [stA_eq, stA_eq]
        exact field_ne (H.core.tcbs u hu) (H.core.tcbs t ht) (by simp) (by simp) (fun e' => absurd e' e)
      have ha : Aligned (stA u) := by
        rw [stA_eq]
        exact field_aligned (H.core.tcbs u hu) (by simp) (by simp)
      rw [w1.mem_eq ha hne']
      exact hst u hu y hy0
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s t v) ?_
  intro s₂ hs₂
  rw [hs₂]
  refine WP.spec_mono (schedule_tcb_exA H1 t ht1) ?_
  rintro s' ⟨w2, H2⟩
  refine ⟨stsActA σ1 (specPtr t), setThreadState_stsActExA hk ts, stsActA_kheapExA _ _, H2, ?_, ?_⟩
  · intro u hu y hy
    rw [stsActA_kheapExA] at hy
    have al : Aligned (stA u) := by
      rw [stA_eq]
      exact field_aligned (H.core.tcbs u hu) (by simp) (by simp)
    have hr1 := stateOffExA H1.toSchedSRN hu
    have hne : stA u ≠ L.nodeAt (L.wr s (stA t) v) (L.cpu (L.wr s (stA t) v)) layout.node.SCHED_ACTION := by
      intro e
      exact hr1 (Or.inl ⟨_, H1.sch.cpuCs, _, by simp [layout.node.SCHED_ACTION], e⟩)
    rw [w2.mem_eq al hne]
    exact ht1 u hu y hy
  · refine (w1.trans w2).mono fun b h => h.elim Or.inl (fun e => Or.inr ?_)
    rw [e, nodeAt_of_ksb w1.1, w1.2.1]

end

end

end Fl4ProofsA64.P3.Sched
