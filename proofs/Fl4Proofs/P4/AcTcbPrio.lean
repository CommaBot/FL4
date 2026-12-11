/-
P4 (DESIGN.md §9), S2c, AArch64: **priorities and scheduling-context binding of `threadControlSched`** (row c3, second
half): `setMcpriority`, `setPriority` (with the endpoint / notification queue reorder of a blocked thread),
`schedContextResume`, `schedContextBindTcb` and `schedContextUnbindTcb` keep `Integrity ∧ PasRefined`.

Everything here is on `State Unit` (the FinInv state, whose `getEndpoint_mem` / `setEndpoint_mem` it reuses).
Premises (named): `hmq` (S0 flag); the target thread is the subject's; the bound context is the subject's
(`hsc`, from the `SchedContext` cap of the decoded invocation).  A blocked thread's reorder needs the policy edge its
own state gives (`StateObjsToPolicy.threadSt`), which `PasRefined` provides; no premise.
-/
import Fl4Proofs.P4.AcTcbThread
import Fl4Proofs.P4.AcScInv
import Fl4Proofs.P4.AcSched2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

instance {Z : Type} [StateExt Z] (t : ObjRef) (qs : List ObjRef) : IsFC (tcbAppend t qs : SMonad Z (List ObjRef)) := by
  unfold tcbAppend; infer_instance

theorem PIV.maybeM {α : Type} {Z : Type} [StateExt Z] {o : Option α} {f : α → SMonad Z Unit}
    (h : ∀ a, o = some a → PIV aag (f a)) : PIV aag (NonDet.maybeM f o) := by
  cases o with
  | none => exact PIV.pure ()
  | some a => exact h a rfl

/-! ### Endpoint and notification queue writes -/

theorem Integrity.of_epUpd (hmq : aag.mayEditReadyQueues) {σ : State Unit} {p : ObjRef} {e e' : Endpoint}
    (hk : σ.kheap p = some (.endpoint e)) (a : Auth) (ha : a ∈ ({.receive, .syncSend, .reset} : Set Auth))
    (hpol : (aag.subject, a, aag.objAbs p) ∈ aag.policy) : Integrity aag σ (updHeap σ p (.endpoint e')) :=
  Integrity.of_updAtomic hmq hk trivial trivial (fun hw => rfl)
    (Relation.ReflTransGen.single (IntegrityAtomic.ep e e' a aag.subject ha rfl hpol))

theorem PasRefined.of_epUpd {σ : State Unit} (hp : PasRefined aag σ) {p : ObjRef} {e e' : Endpoint}
    (hk : σ.kheap p = some (.endpoint e)) : PasRefined aag (updHeap σ p (.endpoint e')) := by
  refine hp.of_noEdgeHeap (fun x hx => ?_) (fun x t hx ht => ?_) rfl rfl rfl
  · left
    by_cases h : x = p
    · subst h
      simp only [updHeap, Function.update_self]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ h; simp [Fl4Spec.capOf] at h
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ _ h; cases h
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ _ h; cases h
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ h; simp [VsEdge, PoolEnt, VsTable, VsFrame] at h
    · exact absurd (by simp [updHeap, Function.update_of_ne h]) hx
  · by_cases h : x = p
    · subst h; simp [updHeap] at ht
    · exact absurd (by simp [updHeap, Function.update_of_ne h]) hx

theorem reorderEp_step (hmq : aag.mayEditReadyQueues) {σ : State Unit} {ep t : ObjRef} {y : Unit × State Unit}
    (hp : PasRefined aag σ) (a : Auth) (ha : a ∈ ({.receive, .syncSend, .reset} : Set Auth))
    (hpol : (aag.subject, a, aag.objAbs ep) ∈ aag.policy)
    (h : y ∈ ((reorderEp ep t : SMonad Unit Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold reorderEp at h
  obtain ⟨⟨e0, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hk1, e1⟩ := getEndpoint_mem hy1
  simp only at hk1 e1
  subst e1
  obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := hy2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  obtain ⟨⟨qs, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem hy3)
  obtain ⟨⟨u4, s4⟩, hy4, h4⟩ := bind_mem h3
  obtain ⟨-, e4⟩ := hy4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
  obtain ⟨⟨qs', s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem hy5)
  obtain ⟨⟨qs'', s6⟩, hy6, h6⟩ := bind_mem h5
  obtain ⟨I6, P6, F6⟩ := fc_step hmq hp hy6
  obtain ⟨old, hold, e7⟩ := setEndpoint_mem h6
  rw [e7]
  have hk6 : s6.kheap ep = some (.endpoint old) := hold
  exact ⟨Integrity.trans I6 (Integrity.of_epUpd hmq hk6 a ha hpol), P6.of_epUpd hk6⟩

theorem reorderNtfn_step (hmq : aag.mayEditReadyQueues) {σ : State Unit} {n t : ObjRef} {y : Unit × State Unit}
    (hp : PasRefined aag σ) (a : Auth) (ha : a ∈ ({.receive, .notify, .reset} : Set Auth))
    (hpol : (aag.subject, a, aag.objAbs n) ∈ aag.policy)
    (h : y ∈ ((reorderNtfn n t : SMonad Unit Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold reorderNtfn at h
  obtain ⟨⟨e0, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hk1, e1⟩ := getNotification_mem hy1
  simp only at hk1 e1
  subst e1
  obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := hy2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  obtain ⟨⟨qs, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem hy3)
  obtain ⟨⟨u4, s4⟩, hy4, h4⟩ := bind_mem h3
  obtain ⟨-, e4⟩ := hy4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
  obtain ⟨⟨qs', s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem hy5)
  obtain ⟨⟨qs'', s6⟩, hy6, h6⟩ := bind_mem h5
  obtain ⟨I6, P6, F6⟩ := fc_step hmq hp hy6
  obtain ⟨old, hold, e7⟩ := setNotification_mem h6
  rw [e7]
  have hk6 : s6.kheap n = some (.notification old) := hold
  have hold6 : old = e0 := by
    rcases F6.kheap n with h | ⟨sc, k, sc', h1, -⟩
    · rw [h, hk1] at hold
      exact (KernelObject.notification.inj (Option.some.inj hold)).symm
    · rw [hk1] at h1
      cases h1
  exact ⟨Integrity.trans I6 (Integrity.of_ntfnUpd s6 n old _ a hk6 ha hpol), P6.of_ntfnUpd hk6 (by rw [hold6])⟩

/-! ### `setPriority` -/

theorem setMcpriority_piv {Z : Type} [StateExt Z] {t : ObjRef} (hown : aag.objAbs t = aag.subject) (p : Priority) :
    PIV aag (setMcpriority t p : SMonad Z Unit) := by
  unfold setMcpriority
  exact PIV.threadSet hown fun x => TcbPolEq.mcp x p

theorem threadSetPriority_piv {Z : Type} [StateExt Z] {t : ObjRef} (hown : aag.objAbs t = aag.subject) (p : Priority) :
    PIV aag (threadSetPriority t p : SMonad Z Unit) := by
  unfold threadSetPriority
  exact PIV.threadSet hown fun x => TcbPolEq.priority x p

/-- The runnable branch of `setPriority`. -/
def prioRun (tptr : ObjRef) (prio : Priority) : SMonad Z Unit := do
  let d ← threadGet Tcb.tcbDomain tptr
  let p ← threadGet Tcb.tcbPriority tptr
  let queue ← getTcbQueue d p
  let cur ← NonDet.gets fun s : State Z => s.curThread
  if tptr ∈ queue ∨ tptr = cur then do
    tcbSchedAction tcbSchedDequeue tptr
    threadSetPriority tptr prio
    tcbSchedAction tcbSchedEnqueue tptr
    rescheduleRequired
  else
    threadSetPriority tptr prio

theorem prioRun_piv {Z : Type} [StateExt Z] (hmq : aag.mayEditReadyQueues) {t : ObjRef}
    (hown : aag.objAbs t = aag.subject) (p : Priority) : PIV aag (prioRun t p : SMonad Z Unit) := by
  unfold prioRun
  refine PIV.bind (PIV.threadGet _ _) fun d => PIV.bind (PIV.threadGet _ _) fun q => PIV.bind (piv_fc hmq _) fun queue =>
    PIV.bind (PIV.gets _) fun cur => PIV.ite _ (fun _ => ?_) (fun _ => threadSetPriority_piv hown p)
  exact PIV.bind (tcbSchedAction_piv hmq _ t) fun _ => PIV.bind (threadSetPriority_piv hown p) fun _ =>
    PIV.bind (tcbSchedAction_piv hmq _ t) fun _ => rescheduleRequired_piv hmq

/-- The non-runnable branch of `setPriority`. -/
def prioNR (tptr : ObjRef) (prio : Priority) (ts : ThreadState) : SMonad Z Unit := do
  threadSetPriority tptr prio
  NonDet.maybeM (fun ep => reorderEp ep tptr) (epBlocked ts)
  NonDet.maybeM (fun ntfn => reorderNtfn ntfn tptr) (ntfnBlocked ts)

theorem prioNR_piv (hmq : aag.mayEditReadyQueues) {t : ObjRef} (hown : aag.objAbs t = aag.subject) (p : Priority)
    (ts : ThreadState)
    (hE : ∀ ep, epBlocked ts = some ep → ∃ a, a ∈ ({.receive, .syncSend, .reset} : Set Auth) ∧
      (aag.subject, a, aag.objAbs ep) ∈ aag.policy)
    (hN : ∀ n, ntfnBlocked ts = some n → ∃ a, a ∈ ({.receive, .notify, .reset} : Set Auth) ∧
      (aag.subject, a, aag.objAbs n) ∈ aag.policy) : PIV aag (prioNR t p ts : SMonad Unit Unit) := by
  unfold prioNR
  refine PIV.bind (threadSetPriority_piv hown p) fun _ => PIV.bind (PIV.maybeM fun ep hep => ?_) fun _ =>
    PIV.maybeM fun n hn => ?_
  · obtain ⟨a, ha, hpol⟩ := hE ep hep
    exact fun σ hp y hy => reorderEp_step hmq hp a ha hpol hy
  · obtain ⟨a, ha, hpol⟩ := hN n hn
    exact fun σ hp y hy => reorderNtfn_step hmq hp a ha hpol hy

theorem epBlocked_auth {ts : ThreadState} {ep : ObjRef} (he : epBlocked ts = some ep) :
    (ep, Auth.receive) ∈ tcbStToAuth ts ∨ (ep, Auth.syncSend) ∈ tcbStToAuth ts := by
  cases ts <;> simp_all [epBlocked, tcbStToAuth]

theorem ntfnBlocked_auth {ts : ThreadState} {n : ObjRef} (he : ntfnBlocked ts = some n) :
    (n, Auth.receive) ∈ tcbStToAuth ts := by
  cases ts <;> simp_all [ntfnBlocked, tcbStToAuth]

theorem setPriority_piv (hmq : aag.mayEditReadyQueues) {σ : State Unit} {t : ObjRef} {y : Unit × State Unit}
    (hp : PasRefined aag σ) (hown : aag.objAbs t = aag.subject) (prio : Priority)
    (h : y ∈ ((setPriority t prio : SMonad Unit Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold setPriority at h
  obtain ⟨⟨ts, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨x, hkx, e1⟩ := threadGet_memT hy1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  by_cases hr : runnable x.tcbState
  · rw [if_pos hr] at h1
    exact prioRun_piv hmq hown prio _ hp y h1
  · rw [if_neg hr] at h1
    have edge : ∀ ep a, (ep, a) ∈ tcbStToAuth x.tcbState → (aag.subject, a, aag.objAbs ep) ∈ aag.policy :=
      fun ep a hmem => by
        have := hp.objs _ _ _ (StateObjsToPolicy.threadSt t ep x.tcbState a (by simp [tcbStates, tcbOf, hkx]) hmem)
        rwa [hown] at this
    refine prioNR_piv hmq hown prio _ (fun ep he => ?_) (fun n hn => ?_) _ hp y h1
    · rcases epBlocked_auth he with h | h
      exacts [⟨.receive, by simp, edge _ _ h⟩, ⟨.syncSend, by simp, edge _ _ h⟩]
    · exact ⟨.receive, by simp, edge _ _ (ntfnBlocked_auth hn)⟩

/-! ### Scheduling-context binding -/

theorem fl4SchedContextResume_piv {Z : Type} [StateExt Z] (hmq : aag.mayEditReadyQueues) (p : ObjRef) :
    PIV aag (schedContextResume p : SMonad Z Unit) := by
  unfold schedContextResume
  refine PIV.bind (PIV.getSchedContext p) fun sc => PIV.bind (PIV.assertOpt _) fun t => PIV.bind (PIV.gets _) fun sched => ?_
  refine PIV.when _ fun _ => PIV.bind (PIV.threadGet _ _) fun ts => PIV.bind (piv_fc hmq _) fun _ =>
    PIV.bind (piv_fc hmq _) fun _ => PIV.when _ fun _ => ?_
  exact PIV.bind (PIV.threadGet _ _) fun _ => PIV.bind (PIV.threadGet _ _) fun _ => PIV.bind (piv_fc hmq _) fun q =>
    PIV.bind (PIV.assert _) fun _ => postpone_piv hmq p

/-- The `none` arm of the scheduling-context argument: unbind the target's own context. -/
def unbindOwn (target : ObjRef) : SMonad Z Unit := do
  let scPtrOpt ← getTcbObjRef Tcb.tcbSchedContext target
  NonDet.maybeM schedContextUnbindTcb scPtrOpt

/-- `hScOwn` [J] (S3b entry layer): the scheduling context bound to the target is the subject's (it holds the
`SchedContext` cap of the decoded invocation). -/
theorem unbindOwn_piv (hmq : aag.mayEditReadyQueues) {target : ObjRef}
    (hScOwn : ∀ σ : State Unit, PasRefined aag σ → ∀ x sc, σ.kheap target = some (.tcb x) →
      x.tcbSchedContext = some sc → aag.objAbs sc = aag.subject) :
    PIV aag (unbindOwn target : SMonad Unit Unit) := by
  intro σ hp y hy
  unfold unbindOwn at hy
  obtain ⟨⟨no, s1⟩, hy1, h1⟩ := bind_mem hy
  unfold getTcbObjRef at hy1
  obtain ⟨x, hkx, e1⟩ := threadGet_memT hy1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  cases hs : x.tcbSchedContext with
  | none =>
    rw [hs] at h1
    have : y = ((), _) := h1
    subst this
    exact ⟨Integrity.refl _ _, hp⟩
  | some sc =>
    rw [hs] at h1
    have := schedContextUnbindTcb_step hmq hp (hScOwn _ hp x sc hkx hs) h1
    exact ⟨this.1, this.2.1⟩

/-- The scheduling tail of `threadControlSched` (mirrors the `invokeTcb` arm). -/
def schedTail {α β : Type} (target : ObjRef) (mcp : Option (Priority × α)) (priority : Option (Priority × β))
    (sc : Option (Option ObjRef)) : SMonad Z Unit := do
  NonDet.maybeM (fun (newmcp, _) => setMcpriority target newmcp) mcp
  NonDet.maybeM (fun (prio, _) => setPriority target prio) priority
  NonDet.maybeM (fun scopt =>
      match scopt with
      | none => unbindOwn target
      | some scPtr => schedContextBindTcb scPtr target) sc

theorem schedTail_piv {α β : Type} (hmq : aag.mayEditReadyQueues) {target : ObjRef}
    (hown : aag.objAbs target = aag.subject) (mcp : Option (Priority × α)) (priority : Option (Priority × β))
    (sc : Option (Option ObjRef)) (hsc : ∀ p, sc = some (some p) → aag.objAbs p = aag.subject)
    (hScOwn : ∀ σ : State Unit, PasRefined aag σ → ∀ x s, σ.kheap target = some (.tcb x) →
      x.tcbSchedContext = some s → aag.objAbs s = aag.subject) :
    PIV aag (schedTail target mcp priority sc : SMonad Unit Unit) := by
  unfold schedTail
  refine PIV.bind (PIV.maybeM fun a _ => ?_) fun _ => PIV.bind (PIV.maybeM fun a _ => ?_) fun _ =>
    PIV.maybeM fun scopt hs => ?_
  · obtain ⟨newmcp, _⟩ := a
    exact setMcpriority_piv hown newmcp
  · obtain ⟨prio, _⟩ := a
    exact fun σ hp y hy => setPriority_piv hmq hp hown prio hy
  · cases scopt with
    | none => exact unbindOwn_piv hmq hScOwn
    | some p => exact fun σ hp y hy => schedContextBindTcb_step hmq hp (hsc p hs) hown hy

end

end Fl4Proofs.P4
