/-
P3 (aarch64, A64-P3 Stage 3, scbind): **the spec side of SchedContext Bind of a TCB** (`schedContextBindTcb`).

* `schedContextResume_tailSA`: l4v's `sched_context_resume` keeps every non-SC object and every SC's replies (the twin
  of `fl4SchedContextResume_tailSA`).
* `ScRYKeepA`: every SC kept with its replies and its yielder.
* **`bindTcb_specA`**: across `schedContextBindTcb p t` of an unbound thread `t` (not idle, not current) to an unbound
  SC `p` (not `idle_sc_ptr`, not the current SC): `LoopInvA`, no pending switch, `SchedValidA` (a blocked `t` needs
  `p` active: the decoder's `sc_released` check) and `ScRYKeepA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbResumeSpecA
import Fl4ProofsA64.P3.Stage3WakeInvA
import Fl4ProofsA64.P3.ScBindUnblockA
import Fl4ProofsA64.P3.Stage3SchedValidStepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp

noncomputable section

theorem schedContextResume_tailSA (p : ObjRef) : PresR TailSA (schedContextResume (Z := Unit) p) := by
  unfold schedContextResume
  refine PresR.bind (eq_tailSA (getSchedContext_eqPres p)) (fun _ => ?_)
  refine PresR.bind (eq_tailSA (PresR.assertOpt _)) (fun t => ?_)
  refine PresR.bind (PresR.gets _) (fun _ => PresR.when ?_)
  refine PresR.bind (eq_tailSA (threadGet_eqPres _ t)) (fun _ => ?_)
  refine PresR.bind (eq_tailSA (getScRefillReady_eqPres p)) (fun _ => ?_)
  refine PresR.bind (eq_tailSA (getScRefillSufficient_eqPres p 0)) (fun _ => PresR.when ?_)
  refine PresR.bind (eq_tailSA (threadGet_eqPres _ t)) (fun d => ?_)
  refine PresR.bind (eq_tailSA (threadGet_eqPres _ t)) (fun q => ?_)
  refine PresR.bind (eq_tailSA (by unfold getTcbQueue; eqpres)) (fun _ => ?_)
  exact PresR.bind (eq_tailSA (PresR.assert _)) (fun _ => postpone_tailSA p)

/-- Every SC is kept, with its replies and its yielder. -/
def ScRYKeepA (σ σ' : State Unit) : Prop :=
  ∀ q y k, σ.kheap q = some (.schedContext y k) → ∃ y', σ'.kheap q = some (.schedContext y' k) ∧
    y'.scReplies = y.scReplies ∧ y'.scYieldFrom = y.scYieldFrom

theorem ScRYKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : ScRYKeepA σ1 σ2) (h2 : ScRYKeepA σ2 σ3) : ScRYKeepA σ1 σ3 :=
  fun q y k h => by
    obtain ⟨y1, e1, r1, f1⟩ := h1 q y k h
    obtain ⟨y2, e2, r2, f2⟩ := h2 q y1 k e1
    exact ⟨y2, e2, r2.trans r1, f2.trans f1⟩

theorem ScRYKeepA.of_kheap {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : ScRYKeepA σ σ' :=
  fun _ y _ e => ⟨y, by rw [h]; exact e, rfl, rfl⟩

theorem bind_inClass_blocked'A {x : Tcb}
    (hr : runnable x.tcbState = false) (hc : inClassRSc x.tcbState x.tcbFault) :
    ipcQueuedThreadState x.tcbState = true := by
  rcases hc with h | ⟨u, h⟩ | ⟨e, d, h, -⟩ | ⟨e, r, d, h⟩
  · rw [h] at hr; cases hr
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]; rfl

theorem blockedTs_ipcQueuedA {ts : ThreadState} (h : BlockedTsA ts = true) : ipcQueuedThreadState ts = true := by
  cases ts <;> simp_all [BlockedTsA, ipcQueuedThreadState]

set_option maxHeartbeats 4000000 in
/-- **The spec invariants across `schedContextBindTcb`** (module docstring). -/
theorem bindTcb_specA {σ σ' : State Unit} {m : McState} {n : Nat} {p t : ObjRef} {x : Tcb} {y : SchedContext}
    {k : Nat} (h : LoopInvA σ m n) (ns : NoSwA σ) (V : SchedValidA σ) (D : RqDomPrio σ)
    (hk : σ.kheap t = some (.tcb x)) (hp : σ.kheap p = some (.schedContext y k))
    (hx : x.tcbSchedContext = none) (hy : y.scTcb = none) (hpi : p ≠ idleScPtr)
    (hti : t ≠ σ.idleThread) (htc : t ≠ σ.curThread) (hidles : ∀ c < n, m.idleThreadOf c ≠ t)
    (hpc : p ≠ σ.curSc) (hact : BlockedTsA x.tcbState = true → scActive y = true)
    (hr : ((), σ') ∈ (schedContextBindTcb (Z := Unit) p t σ).1) :
    LoopInvA σ' m n ∧ NoSwA σ' ∧ SchedValidA σ' ∧ ScRYKeepA σ σ' ∧
      ∀ q z, q ≠ t → σ.kheap q = some (.tcb z) → σ'.kheap q = some (.tcb z) := by
  have hpt : p ≠ t := fun e => by rw [e, hk] at hp; cases hp
  have hnr : t ∉ σ.releaseQueue := fun hm => by
    obtain ⟨x', sc, e, es, -⟩ := V.rls t hm
    rw [hk] at e; cases e; rw [hx] at es; cases es
  have hnq : ∀ d q, t ∉ σ.readyQueues d q := fun d q hm => by
    obtain ⟨⟨x', sc, e, es, -⟩, -⟩ := V.rq d q t hm
    rw [hk] at e; cases e; rw [hx] at es; cases es
  unfold schedContextBindTcb at hr
  obtain ⟨⟨⟨⟩, σ1⟩, h1, hr⟩ := mem_bindA.1 hr
  obtain ⟨⟨⟨⟩, σ2⟩, h2, hr⟩ := mem_bindA.1 hr
  obtain ⟨⟨⟨⟩, σ3⟩, h3, hr⟩ := mem_bindA.1 hr
  obtain ⟨⟨⟨⟩, σ4⟩, h4, hr⟩ := mem_bindA.1 hr
  -- the two link writes
  unfold setTcbObjRef at h1
  obtain ⟨z, hz, e1⟩ := threadSet_memA _ _ h1
  simp only at e1
  rw [hk] at hz
  cases hz
  have R1 : RStepA m n σ σ1 := by
    rw [e1]; exact RStepA.tcbSc h hk hti (some p) (fun _ hm => absurd hm hnr)
  have hp1 : σ1.kheap p = some (.schedContext y k) := by
    rw [e1]
    show Function.update σ.kheap t _ p = _
    rw [Function.update_of_ne hpt]; exact hp
  have ht1 : σ1.kheap t = some (.tcb { x with tcbSchedContext := some p }) := by
    rw [e1]; exact Function.update_self _ _ _
  have k1 : ∀ q, q ≠ t → σ1.kheap q = σ.kheap q := fun q hq => by
    rw [e1]; exact Function.update_of_ne hq _ _
  unfold setScObjRef at h2
  obtain ⟨y0, j, hy0, e2⟩ := updateSchedContext_memA _ _ h2
  simp only at e2
  have ey := hy0.symm.trans hp1
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at ey
  obtain ⟨e0, ej⟩ := ey
  subst e0
  subst ej
  have R2 : RStepA m n σ1 σ2 := by
    rw [e2]
    exact RStepA.updSc R1.inv hy0 hpi (y := scTcbUpdate (fun _ => some t) y0) rfl rfl rfl
      (Or.inr fun e => hti ((Option.some.inj e).trans R1.idle))
  have hp2 : σ2.kheap p = some (.schedContext (scTcbUpdate (fun _ => some t) y0) j) := by
    rw [e2]; exact Function.update_self _ _ _
  have ht2 : σ2.kheap t = some (.tcb { x with tcbSchedContext := some p }) := by
    rw [e2]
    show Function.update σ1.kheap p _ t = _
    rw [Function.update_of_ne hpt.symm]; exact ht1
  have k2 : ∀ q, q ≠ p → q ≠ t → σ2.kheap q = σ.kheap q := fun q h1 h2 => by
    rw [e2]
    show Function.update σ1.kheap p _ q = _
    rw [Function.update_of_ne h1]; exact k1 q h2
  have fq : σ2.readyQueues = σ.readyQueues := by rw [e2, e1]
  have fr : σ2.releaseQueue = σ.releaseQueue := by rw [e2, e1]
  have fa : σ2.schedulerAction = σ.schedulerAction := by rw [e2, e1]
  have fc : σ2.curThread = σ.curThread := by rw [e2, e1]
  have fi : σ2.idleThread = σ.idleThread := by rw [e2, e1]
  -- the sporadic unblock
  have I2 := R2.inv
  have R3 : RefK σ2 σ3 := ifCondRefillUnblockCheck_refK _ _ _ _ _ h3
  have T3 : TailSA σ2 σ3 := ifCondRefillUnblockCheck_tailSA _ _ _ _ _ h3
  have I3 := I2.refK R3
  have Y3 : ScRYKeepA σ2 σ3 := by
    have h3' := h3
    rw [bind_unblock_guardA hp2] at h3'
    split_ifs at h3' with hc
    · rcases unblock_resultA hp2 (I2.sinv.rpos _ _ _ hp2 hc.2.1) h3' with e | ⟨w, e, -, -, hw, -, -⟩
      · rw [e]; exact ScRYKeepA.of_kheap rfl
      · rw [e]
        intro q v j hv
        by_cases eq : q = p
        · subst eq
          rw [hp2] at hv
          cases hv
          refine ⟨w, by simp [updKSc], ?_, ?_⟩ <;> rw [hw]
        · exact ⟨v, by simp only [updKSc]; rw [Function.update_of_ne eq]; exact hv, rfl, rfl⟩
    · have e : σ3 = σ2 := congrArg Prod.snd (show ((), σ3) = ((), σ2) from h3')
      rw [e]; exact ScRYKeepA.of_kheap rfl
  have cs3 : σ3.curSc = σ.curSc := by rw [R3.1]; exact R2.csc.trans R1.csc
  have cur3 : σ3.curThread = σ.curThread := by rw [R3.1]; exact R2.cur.trans R1.cur
  have link3 : ∀ w j t', σ3.kheap p = some (.schedContext w j) → w.scTcb = some t' →
      t' = t ∧ ∀ x', σ3.kheap t' = some (.tcb x') → x'.tcbSchedContext = some p := by
    intro w j t' hw ht'
    obtain ⟨w', hw', E⟩ := (R3.2.1 p).scF hp2
    rw [hw] at hw'
    cases hw'
    rw [E.1] at ht'
    have et : t' = t := (Option.some.inj ht').symm
    subst et
    refine ⟨rfl, fun x' hx' => ?_⟩
    obtain ⟨x2, hx2, E2⟩ := (R3.2.1 t').tcbF ht2
    rw [hx'] at hx2
    cases hx2
    exact E2.2.1
  -- resume
  have R4 : RStepA m n σ3 σ4 := schedContextResume_stepZA p I3 (fun _ e => absurd (e.trans cs3) hpc)
    (fun w j t' hw ht' x' hx' => (link3 w j t' hw ht').2 x' hx') h4
  have T4 : TailSA σ3 σ4 := schedContextResume_tailSA p σ3 _ h4
  have Y4 : ScRYKeepA σ3 σ4 := fun q w j hw => by
    obtain ⟨w1, e1, r1, -, -⟩ := T4.sc q w j hw
    obtain ⟨w2, e2, f2, -, -⟩ := R4.sc q w j hw
    rw [e1] at e2
    cases e2
    exact ⟨w1, e1, r1, f2⟩
  -- `SchedValidA` before the resume
  have act2 : ∀ q, ScActiveAtA σ q → ScActiveAtA σ2 q := fun q ⟨w, j, e, a⟩ => by
    by_cases eq : q = p
    · subst eq; rw [hp] at e; cases e; exact ⟨_, j, hp2, a⟩
    · have eq2 : q ≠ t := fun e' => by rw [e', hk] at e; cases e
      exact ⟨w, j, by rw [k2 q eq eq2]; exact e, a⟩
  have actT : ∀ u, u ≠ t → ActTcbA σ u → ActTcbA σ2 u := fun u hu ⟨x', sc, e, es, a⟩ => by
    have hup : u ≠ p := fun e' => by rw [e', hp] at e; cases e
    exact ⟨x', sc, by rw [k2 u hup hu]; exact e, es, act2 sc a⟩
  have V2 : SchedValidA σ2 := by
    refine ⟨fun d q u hm => ?_, fun a1 a2 => ?_, fun u x' sc e bl es => ?_, fun u hm => ?_⟩
    · rw [fq] at hm
      obtain ⟨A, nr⟩ := V.rq d q u hm
      rw [fr]
      exact ⟨actT u (fun e => hnq d q (e ▸ hm)) A, nr⟩
    · rw [fa] at a1
      rw [fc, fi] at a2
      obtain ⟨A, nr⟩ := V.act a1 a2
      rw [fc, fr]
      exact ⟨actT _ (fun e => htc e.symm) A, nr⟩
    · by_cases eu : u = t
      · subst eu
        rw [ht2] at e
        cases e
        cases es
        exact ⟨_, j, hp2, hact bl⟩
      · have hup : u ≠ p := fun e' => by rw [e', hp2] at e; cases e
        rw [k2 u hup eu] at e
        exact act2 sc (V.blk u x' sc e bl es)
    · rw [fr] at hm
      exact actT u (fun e => hnr (e ▸ hm)) (V.rls u hm)
  have D2 : RqDomPrio σ2 := fun f d q w hw hm => by
    rw [fq] at hm
    have hf : f ≠ t := fun e => hnq d q (e ▸ hm)
    have hfp : f ≠ p := fun e => by rw [e, hp2] at hw; cases hw
    rw [k2 f hfp hf] at hw
    exact D f d q w hw hm
  have V3 := V2.refKA R3
  have D3 : RqDomPrio σ3 := fun f d q w hw hm => by
    rw [show σ3.readyQueues = σ2.readyQueues by rw [R3.1]] at hm
    obtain ⟨v, hv, -⟩ := (R3.2.1 f).tcbB hw
    have e := T3.obj f _ hv (fun _ _ c => by cases c)
    rw [hw] at e; cases e
    exact D2 f d q w hv hm
  have F4 : FIA σ4 := (schedContextResume_fia p (fun _ => True) (fun _ _ _ _ h => h) σ3
    ⟨Sched.SchedValidA.toFIA V3, D3, trivial, fun w j t' hw ht' => Or.inl (by
      rw [cur3, (link3 w j t' hw ht').1]; exact fun e => htc e.symm)⟩ ((), σ4) h4).1
  have N4 : NoSwA σ4 := R4.ns (R3.noSwA (R2.ns (R1.ns ns)))
  have Y34 : ScRYKeepA σ σ4 := by
    refine ScRYKeepA.trans ?_ (Y3.trans Y4)
    intro q w j hw
    by_cases eq : q = p
    · subst eq; rw [hp] at hw; cases hw; exact ⟨_, hp2, rfl, rfl⟩
    · have eq2 : q ≠ t := fun e' => by rw [e', hk] at hw; cases hw
      exact ⟨w, by rw [k2 q eq eq2]; exact hw, rfl, rfl⟩
  have O4 : ∀ q z, q ≠ t → σ.kheap q = some (.tcb z) → σ4.kheap q = some (.tcb z) := fun q z hq hz => by
    have hqp : q ≠ p := fun e => by rw [e, hp] at hz; cases hz
    have z2 : σ2.kheap q = some (.tcb z) := by rw [k2 q hqp hq]; exact hz
    exact T4.obj q _ (T3.obj q _ z2 (fun _ _ c => by cases c)) (fun _ _ c => by cases c)
  -- the ready-queue tail
  obtain ⟨b, hb, hr⟩ := eqPres_mem (PresR.gets _) hr
  have eb : b = schedulable t σ4 := congrArg Prod.fst (show (b, σ4) = (schedulable t σ4, σ4) from hb)
  unfold NonDet.when at hr
  split_ifs at hr with hsch
  · obtain ⟨⟨⟨⟩, σ5⟩, h5, h6⟩ := mem_bindA.1 hr
    obtain ⟨Q5, a5⟩ := tcbSchedAction_enq_memA t h5
    have hs4 : schedulable t σ4 = true := by rw [← eb]; exact hsch
    obtain ⟨A4, N4r, x4, hx4, hrun4⟩ := schedulable_actA hs4
    have c4 : σ4.curThread = σ.curThread := R4.cur.trans cur3
    have I5 := R4.inv.queueE Q5 (fun u e => by
        subst e
        exact ⟨by rw [c4]; exact htc, hidles, x4, hx4, hrun4⟩)
      (fun u e => Or.inl (by rw [a5] at e; exact e)) (fun e => by rw [a5] at e; exact e)
    have I6 := I5.reschedule h6
    obtain ⟨Q6, a6⟩ := rescheduleRequired_memA h6
    have F5 := (Sched.HT.enq t (fun _ => True) (fun _ _ h => h)) σ4 ⟨F4, trivial, A4, N4r⟩ ((), σ5) h5
    have F6 := (resched_fia (fun _ => True) (fun _ _ h => h) (fun _ _ h => h)) σ5 ⟨F5.1, trivial⟩ ((), σ') h6
    have kh : σ'.kheap = σ4.kheap := by
      have e6 := Q6.1
      have e5 := Q5.1
      simp only at e6 e5
      rw [e6, e5]
    have N6 : NoSwA σ' := fun u e => by
      simp only at a6
      rw [a6] at e
      cases e
    exact ⟨I6, N6, F6.1.toValid, Y34.trans (ScRYKeepA.of_kheap kh),
      fun q z hq hz => (congrFun kh q).trans (O4 q z hq hz)⟩
  · have e : ((), σ') = ((), σ4) := hr
    cases e
    exact ⟨R4.inv, N4, F4.toValid, Y34, O4⟩

end

end Fl4ProofsA64.P3
