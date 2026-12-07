/-
P4 (DESIGN.md §9), S2c, AArch64 (row c4, `YieldTo`): **`schedContextYieldTo` keeps `Integrity` and `PasRefined`**.

`schedContextYieldTo sc` = (the completion of a pending yield: `completeYieldTo`) ; `schedContextResume sc` ; the
`yieldBlock` (the bound thread, the current thread's priority, the scheduler queues, and for a lower-priority bound thread
the yield links `tcbYieldTo` of the current thread and `scYieldFrom` of the context) ; `returnConsumed`.

* `yieldBlock` is `IV` from `PasRefined ∧ objAbs curThread = subject`: the only authority it needs is that the **current
  thread** (whose `tcbYieldTo` field is written) is the subject's; the other writes are the subject's context
  (`scYieldFrom`, link-preserving) and scheduler-queue edits (`mayEditReadyQueues`).
* The completion of a pending yield writes the registers of the thread that yielded (`replyFromKernel`, S3's IPC reply
  write) and the context it yielded to: that block and the fact that `schedContextResume` leaves `curThread` alone are
  taken as the **hooks** `YieldPre` and `hrescur` **[J-pending, S3b]**, as S2c's `hSusp` / `hFlush`: S3b proves
  `replyFromKernel` for an owned thread and the `cur_thread` lemmas (l4v `*_cur_thread[wp]`) together.
Authority: the context is the subject's; the current thread is the subject's (S1's entry fact `[J]`).
-/
import Fl4ProofsA64.P4.AcScInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The block of `schedContextYieldTo` after the resume (the `returnNow` computation of the spec). -/
def yieldBlock (sc : ObjRef) : SMonad Z Bool := do
  let scTcbOpt ← getScObjRef SchedContext.scTcb sc
  let tcbPtr ← NonDet.assertOpt scTcbOpt
  let schedulable ← NonDet.gets (schedulable tcbPtr)
  if schedulable then do
    let ctPtr ← NonDet.gets fun s : State Z => s.curThread
    let prios ← threadGet Tcb.tcbPriority tcbPtr
    let ctPrios ← threadGet Tcb.tcbPriority ctPtr
    if prios < ctPrios
    then do
      tcbSchedAction tcbSchedDequeue tcbPtr
      tcbSchedAction tcbSchedEnqueue tcbPtr
      pure true
    else do
      setTcbObjRef tcbYieldToUpdate ctPtr (some sc)
      setScObjRef scYieldFromUpdate sc (some ctPtr)
      tcbSchedAction tcbSchedDequeue tcbPtr
      tcbSchedAction tcbSchedEnqueue ctPtr
      tcbSchedAction tcbSchedEnqueue tcbPtr
      rescheduleRequired
      pure false
  else pure true

/-- The completion of a pending yield of a context `sc` of the state `σ`: keeps `Integrity`, `PasRefined` and `curThread`
(`o` is the context's own `scYieldFrom`; discharged by `yieldPre_of_links` from `Links`). -/
def YieldPre (aag : PASA L) (sc : ObjRef) (σ : State Z) : Prop :=
  ∀ (s0 : SchedContext) (n0 : Nat), σ.kheap sc = some (.schedContext s0 n0) → ∀ (y : Unit × State Z),
    y ∈ ((NonDet.when (s0.scYieldFrom ≠ none) (do
        completeYieldTo (the s0.scYieldFrom)
        let o' ← getScObjRef SchedContext.scYieldFrom sc
        NonDet.assert (o' = none)) : SMonad Z Unit) σ).1 →
    Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ y.2.curThread = σ.curThread

theorem ro_keep {α : Type} {m : SMonad Z α} {P : State Z → Prop} (h : ∀ s y, y ∈ (m s).1 → y.2 = s) :
    IV aag P m (fun _ s => P s) := fun σ hs y hy => by
  rw [h σ y hy]; exact ⟨Integrity.refl _ _, hs⟩

theorem TcbPolEq.yieldTo (x : Tcb) (v : Option ObjRef) : TcbPolEq x (tcbYieldToUpdate (fun _ => v) x) := by
  constructor <;> rfl

/-- A subject-owned scheduling context given a yield link to a thread of the subject (S0 delta 5: the `scYieldFrom` edge is
reflexive). -/
theorem PIV.updateSc_yieldSet {p ct : ObjRef} (hown : aag.objAbs p = aag.subject) (hct : aag.objAbs ct = aag.subject)
    {f : SchedContext → SchedContext} (hf : ∀ s, (f s).scTcb = s.scTcb) (hr : ∀ s, (f s).scReplies = s.scReplies)
    (hy : ∀ s, (f s).scYieldFrom = s.scYieldFrom ∨ (f s).scYieldFrom = some ct) :
    PIV aag (updateSchedContext p f : SMonad Z Unit) := by
  intro σ hs y hy'
  obtain ⟨s, n, hk, rfl⟩ := updateSchedContext_mem hy'
  refine ⟨Integrity.of_scUpd σ p s _ n hk (IntegrityAtomic.lrefl _ _ (by rw [hown]; rfl)),
    hs.of_scLink hk (fun t h => Or.inl (by rw [← hf s]; exact h)) (fun r h => Or.inl (by rw [hr s] at h; exact h))
      (fun t h => ?_)⟩
  rcases hy s with e | e
  · exact Or.inl (e ▸ h)
  · rw [e] at h
    have : ct = t := Option.some.inj h
    subst this
    rw [hown, hct]
    exact Or.inr (hs.wf.2.1 _)

/-- **`yieldBlock` keeps `Integrity` and `PasRefined`** from a state whose current thread is the subject's. -/
theorem yieldBlock_iv (hmq : aag.mayEditReadyQueues) {sc : ObjRef} (hown : aag.objAbs sc = aag.subject) :
    IV aag (fun s => PasRefined aag s ∧ aag.objAbs s.curThread = aag.subject) (yieldBlock sc : SMonad Z Bool)
      (fun _ s => PasRefined aag s) := by
  unfold yieldBlock
  refine IV.bind (Q' := fun _ s => PasRefined aag s ∧ aag.objAbs s.curThread = aag.subject)
    (ro_keep fun s y hy => by obtain ⟨s0, n, hk, e⟩ := getScObjRef_memC hy; rw [e]) fun o => ?_
  refine IV.bind (Q' := fun _ s => PasRefined aag s ∧ aag.objAbs s.curThread = aag.subject)
    (ro_keep fun s y hy => (assertOpt_mem hy).2) fun tp => ?_
  refine IV.bind (Q' := fun _ s => PasRefined aag s ∧ aag.objAbs s.curThread = aag.subject)
    (ro_keep fun s y hy => by have e : y = (schedulable tp s, s) := hy; rw [e]) fun sched => ?_
  refine IV.ite _ (fun _ => ?_) fun _ => IV.pure _ fun s hs => hs.1
  refine IV.bind (Q' := fun ct s => PasRefined aag s ∧ aag.objAbs ct = aag.subject)
    (IV.gets _ fun s hs => hs) fun ct => ?_
  refine IV.bind (Q' := fun _ s => PasRefined aag s ∧ aag.objAbs ct = aag.subject)
    (ro_keep fun s y hy => by obtain ⟨x, _, e⟩ := threadGet_memT hy; rw [e]) fun p1 => ?_
  refine IV.bind (Q' := fun _ s => PasRefined aag s ∧ aag.objAbs ct = aag.subject)
    (ro_keep fun s y hy => by obtain ⟨x, _, e⟩ := threadGet_memT hy; rw [e]) fun p2 => ?_
  refine IV.ite _ (fun _ => ?_) fun _ => ?_
  · refine IV.bind (Q' := fun _ s => PasRefined aag s)
      (IV.conseq (tcbSchedAction_piv hmq _ _) (fun s hs => hs.1) fun _ _ h => h) fun _ => ?_
    refine IV.bind (Q' := fun _ s => PasRefined aag s)
      (IV.conseq (tcbSchedAction_piv hmq _ _) (fun s hs => hs) fun _ _ h => h) fun _ => ?_
    exact IV.pure _ fun s hs => hs
  · refine IV.bind (Q' := fun _ s => PasRefined aag s ∧ aag.objAbs ct = aag.subject)
      (fun σ hs y hy => by
        have r := PIV.threadSet (f := tcbYieldToUpdate fun _ => some sc) hs.2
          (fun x => TcbPolEq.yieldTo x _) σ hs.1 y hy
        exact ⟨r.1, r.2, hs.2⟩) fun _ => ?_
    refine IV.bind (Q' := fun _ s => PasRefined aag s)
      (fun σ hs y hy => PIV.updateSc_yieldSet (f := scYieldFromUpdate fun _ => some ct) hown hs.2 (fun s => rfl) (fun s => rfl)
        (fun s => Or.inr rfl) σ hs.1 y hy) fun _ => ?_
    refine IV.bind (Q' := fun _ s => PasRefined aag s) (tcbSchedAction_piv hmq _ _) fun _ => ?_
    refine IV.bind (Q' := fun _ s => PasRefined aag s) (tcbSchedAction_piv hmq _ _) fun _ => ?_
    refine IV.bind (Q' := fun _ s => PasRefined aag s) (tcbSchedAction_piv hmq _ _) fun _ => ?_
    refine IV.bind (Q' := fun _ s => PasRefined aag s) (rescheduleRequired_piv hmq) fun _ => ?_
    exact IV.pure _ fun s hs => hs

/-- **`schedContextYieldTo` keeps `Integrity` and `PasRefined`**, given the two hooks (module docstring). -/
theorem schedContextYieldTo_step (hmq : aag.mayEditReadyQueues) {σ : State Z} {sc : ObjRef} {y : List Data × State Z}
    (hp : PasRefined aag σ) (hown : aag.objAbs sc = aag.subject) (hcur : aag.objAbs σ.curThread = aag.subject)
    (hpre : YieldPre aag sc σ)
    (hrescur : ∀ σ' (y : Unit × State Z), y ∈ ((schedContextResume sc : SMonad Z Unit) σ').1 →
      y.2.curThread = σ'.curThread)
    (h : y ∈ ((schedContextYieldTo sc : SMonad Z (List Data)) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold schedContextYieldTo at h
  obtain ⟨⟨o, σ1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨s0, n0, hk0, e1⟩ := getScObjRef_memC hy1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨⟨u2, σ2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨I2, P2, C2⟩ := hpre s0 n0 hk0 _ hy2
  obtain ⟨⟨u3, σ3⟩, hy3, h3⟩ := bind_mem h2
  have I3 := chainIP ⟨I2, P2⟩ (piv_run (schedContextResume_piv hmq _) P2 hy3)
  have C3 := hrescur _ _ hy3
  obtain ⟨⟨rn, σ4⟩, hy4, h4⟩ := bind_mem h3
  simp only at C2 C3
  have I4 := yieldBlock_iv hmq hown σ3 ⟨I3.2, by rw [C3, C2]; exact hcur⟩ _ hy4
  have I34 := chainIP I3 I4
  by_cases hr : rn = true
  · rw [if_pos hr] at h4
    exact chainIP I34 (returnConsumed_step I34.2 hown h4)
  · rw [if_neg hr] at h4
    have e := pure_mem h4
    subst e
    exact I34

/-- **`invokeSchedContext` keeps `Integrity` and `PasRefined`** (all arms; the yield hooks only for the yield arm). -/
theorem invokeSchedContext_full (hmq : aag.mayEditReadyQueues) {σ : State Z} {iv : SchedContextInvocation}
    {y : List Data × State Z} (hp : PasRefined aag σ) (ha : ScInvAuth aag σ iv) (hcur : aag.objAbs σ.curThread = aag.subject)
    (hpre : ∀ sc, iv = .invokeSchedContextYieldTo sc → YieldPre aag sc σ)
    (hrescur : ∀ sc, iv = .invokeSchedContextYieldTo sc → ∀ σ' (y : Unit × State Z),
      y ∈ ((schedContextResume sc : SMonad Z Unit) σ').1 → y.2.curThread = σ'.curThread)
    (h : y ∈ ((invokeSchedContext iv : SMonad Z (List Data)) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 :=
  invokeSchedContext_step hmq hp ha (fun sc e y' hy' => by
    subst e; exact schedContextYieldTo_step hmq hp ha hcur (hpre sc rfl) (hrescur sc rfl) hy') h

end

end Fl4ProofsA64.P4
