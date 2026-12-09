/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, real runs under `cancelBadgedSends_rr` and `invokeCnode_rr_all`** (delete, revoke
and badged-cancel arms). Badged cancel runs in the world `σXr` of `ConfWitIpc2RecvX` (one sender with badge 7 queued on the endpoint):
the queue is emptied and the sender restarted. Delete and revoke run in `xwu_S` (`ConfWitDeleteX`), with `RdCtxX` by `xwdel_ctx`.
Not covered: a queued sender with a scheduling context or a fault, a badge that does not match, revoke of a slot with children.
Premise **[P]** `X86HwP` (of `invokeCnode_rr_all`). No [J]/[W].
-/
import Fl4Proofs.P4.ConfInvCnodeAllX
import Fl4Proofs.P4.ConfWitDeleteX
import Fl4Proofs.P4.ConfWitIpc2RecvX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

/-- The world after the cancel: the queue emptied, the sender restarted, a reschedule requested. -/
def xwcn_post (q : Priority) : State DetExt :=
  schedUpd (updK (updK (σXr q false none) xw3_ep (.endpoint (cx_epDeq (.sendEP [xw3_t3]) xw3_t3))) xw3_t3
    (.tcb { xw3_snd false none with tcbState := .restart })) .chooseNewThread

/-- **`cancelBadgedSends` runs** in the witness world. -/
theorem xwcn_run (q : Priority) : ((), xwcn_post q) ∈ ((cancelBadgedSends xw3_ep 7 : SMonad DetExt Unit) (σXr q false none)).1 := by
  let σ := σXr q false none
  let σ1 := updK σ xw3_ep (.endpoint (cx_epDeq (.sendEP [xw3_t3]) xw3_t3))
  let σ2 := updK σ1 xw3_t3 (.tcb { xw3_snd false none with tcbState := .restart })
  have ne : xw3_t3 ≠ xw3_ep := by decide
  have k1 : σ1.kheap xw3_t3 = some (.tcb (xw3_snd false none)) := by
    show (updK σ _ _).kheap xw3_t3 = _
    rw [updK_kheap, Function.update_of_ne ne]; exact xw3_k3 q false none
  have k2 : σ2.kheap xw3_t3 = some (.tcb { xw3_snd false none with tcbState := .restart }) := by
    show (updK σ1 _ _).kheap xw3_t3 = _
    rw [updK_kheap, Function.update_self]
  have sts : stsAct σ2 xw3_t3 = σ2 := by
    unfold stsAct
    exact if_neg fun c => absurd (show xw3_t3 = xwp_t1 from c.1) (by decide)
  have step : ((), σ2) ∈ ((removeAndRestartBadgedThread xw3_t3 xw3_ep 7 : SMonad DetExt Unit) σ).1 := by
    rw [xcbs_run (xw3_k3 q false none) (Or.inl ⟨_, rfl⟩) (xw3_kE q false none) (List.mem_singleton_self _), if_pos (show blockingIpcBadge (xw3_snd false none).tcbState = 7 from rfl),
      xcn_ep_prefix (xw3_k3 q false none) (Or.inl ⟨_, rfl⟩) (xw3_kE q false none) (List.mem_singleton_self _)]
    unfold restartThreadIfNoFault
    refine bi (none, σ1) (by rw [threadGet_eq _ k1]; exact Set.mem_singleton _) ?_
    dsimp only
    rw [if_pos rfl]
    refine bi ((), σ2) (by rw [setThreadState_eq _ k1, ← sts]; exact Set.mem_singleton _) ?_
    refine bi (none, σ2) (by rw [xsc_getTcbObjRef k2]; exact Set.mem_singleton _) ?_
    refine bi ((), σ2) (Set.mem_singleton _) ?_
    unfold possibleSwitchTo
    refine bi (none, σ2) (by rw [xsc_getTcbObjRef k2]; exact Set.mem_singleton _) ?_
    refine bi (inReleaseQueue xw3_t3 σ2, σ2) (Set.mem_singleton _) ?_
    rw [nd_when_false (fun c => c.1 rfl)]
    exact Set.mem_singleton _
  unfold cancelBadgedSends
  refine bi (.sendEP [xw3_t3], σ) (by rw [getEndpoint_eq (xw3_kE q false none)]; exact Set.mem_singleton _) ?_
  refine bi ((), σ2) (bi ((), σ2) step (Set.mem_singleton _)) ?_
  rw [xsc_resched (σ := σ2) (fun p h => by cases (show SchedulerAction.resumeCurThread = .switchThread p from h))]
  exact Set.mem_singleton _

/-- A readable thread's context is readable in any `PasRefined` state. -/
theorem xwcn_scRd {σ : State DetExt} (hp : PasRefined wAagSX σ) : ScRdX wAagSX σ := fun p x sc hk hs hr =>
  SubjectReads.schedBind hr (hp.objs _ _ _ (StateObjsToPolicy.tcbSc p sc ⟨x, by unfold tcbOf; rw [hk], hs⟩))

theorem xwcn_inv (q : Priority) (hp : PasRefined wAagSX (σXr q false none)) :
    XcbsInv wAagSX xw3_ep (σXr q false none) [xw3_t3] := by
  refine ⟨(xw3_quietSw q false none).1, xwcn_scRd hp, List.nodup_singleton _, fun u hu => ?_⟩
  obtain rfl := List.mem_singleton.mp hu
  exact ⟨canRead_of_owned xw3_lo3, _, _, xw3_k3 q false none, Or.inl ⟨_, rfl⟩, xw3_kE q false none, List.mem_singleton_self _⟩

/-- The badged-cancel invocation of the witness. -/
def xwcn_badged : CnodeInvocation := .cancelBadgedSendsCall (.endpointCap xw3_ep 7 ∅)

/-- **Real runs**: badged cancel (`cancelBadgedSends_rr` and its `invokeCnode` arm; the endpoint is emptied and the post-states differ),
delete (the slot is emptied, the post-states differ) and revoke (childless slot), each related in the two runs. -/
theorem xwcn_witness [X86HwP] : PolicyWfNI wAagSX ∧
    (∃ s t : State DetExt, xwe_Joint s t ∧ XcdrPre wAagSX ExL.lo xwdel_K s t xwcn_badged ∧
      ∃ x y : Except Unit Unit × State DetExt, x ∈ ((invokeCnode xwcn_badged : PMonad DetExt Unit) s).1 ∧
        y ∈ ((invokeCnode xwcn_badged : PMonad DetExt Unit) t).1 ∧ x.2.kheap xw3_ep ≠ s.kheap xw3_ep ∧ x.2 ≠ y.2 ∧
        x.1 = y.1 ∧ ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2) ∧
    ∃ s t : State DetExt, xwe_Joint s t ∧
      (∃ x y : Except Unit Unit × State DetExt, x ∈ ((invokeCnode (.deleteCall xwu_slot) : PMonad DetExt Unit) s).1 ∧
        y ∈ ((invokeCnode (.deleteCall xwu_slot) : PMonad DetExt Unit) t).1 ∧ x.2 ≠ y.2 ∧ x.1 = y.1 ∧
        ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2) ∧
      (Except.ok (), s) ∈ ((invokeCnode (.revokeCall xwu_slot) : PMonad DetExt Unit) s).1 ∧
      (Except.ok (), t) ∈ ((invokeCnode (.revokeCall xwu_slot) : PMonad DetExt Unit) t).1 ∧ ReadsEquivX wAagSX s t := by
  have differ : ∀ (a b : State DetExt) (q q' : Priority), q ≠ q' → a.kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) →
      b.kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q')) → a ≠ b := fun a b q q' h ka kb e => by
    rw [e, kb] at ka
    exact h (congrArg Tcb.tcbPriority (KernelObject.tcb.inj (Option.some.inj ka))).symm
  have J := xw3_joint (q := 0) (q' := 1) (by decide) false none (Or.inl rfl)
  have J' := J
  obtain ⟨hs, ht, hI, hA, -, -, -⟩ := J'
  have P : XcdrPre wAagSX ExL.lo xwdel_K (σXr 0 false none) (σXr 1 false none) xwcn_badged := fun _ =>
    ⟨.sendEP [xw3_t3], xw3_kE 0 false none, xw3_kE 1 false none, xwcn_inv 0 hs, xwcn_inv 1 ht⟩
  have run : ∀ q : Priority, (Except.ok (), xwcn_post q) ∈ ((invokeCnode xwcn_badged : PMonad DetExt Unit) (σXr q false none)).1 := by
    intro q
    unfold xwcn_badged invokeCnode withoutPreemption
    refine xwdel_le ?_
    unfold NonDet.when
    rw [if_pos (show (7 : Badge) ≠ 0 by decide)]
    exact xwcn_run q
  have kh : ∀ q : Priority, (xwcn_post q).kheap = Function.update (Function.update (σXr q false none).kheap xw3_ep
      (some (.endpoint (cx_epDeq (.sendEP [xw3_t3]) xw3_t3)))) xw3_t3 (some (.tcb { xw3_snd false none with tcbState := .restart })) :=
    fun _ => rfl
  have k2 : ∀ q : Priority, (xwcn_post q).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := fun q => by
    rw [kh, Function.update_of_ne (show xwp_t2 ≠ xw3_t3 by decide), Function.update_of_ne (show xwp_t2 ≠ xw3_ep by decide)]
    exact xw3_k2 q false none
  have kE : (xwcn_post 0).kheap xw3_ep ≠ (σXr 0 false none).kheap xw3_ep := by
    have e : (xwcn_post 0).kheap xw3_ep = some (.endpoint (cx_epDeq (.sendEP [xw3_t3]) xw3_t3)) := by
      rw [kh, Function.update_of_ne (show xw3_ep ≠ xw3_t3 by decide), Function.update_self]
    have d : cx_epDeq (.sendEP [xw3_t3]) xw3_t3 = .idleEP := by
      have h : removeAll xw3_t3 (Endpoint.sendEP [xw3_t3]).epQueue = [] := by simp [removeAll, Endpoint.epQueue]
      unfold cx_epDeq
      rw [h]
    rw [e, xw3_kE, d]
    intro h
    cases h
  have R := invokeCnode_rr_all xwdel_ctx hI hA xwcn_badged P (run 0) (run 1)
  obtain ⟨x, hx, kx⟩ := xwdel_run 0
  obtain ⟨y, hy, ky⟩ := xwdel_run 1
  obtain ⟨ds, dt, dI, dA, -, -, -⟩ := xwu_joint
  have own : wAagSX.objAbs xwu_slot.1 = wAagSX.subject := xwp_lo (by decide)
  have D : RdRX wAagSX ExL.lo xwdel_K (.cTEDeleteCall xwu_slot true) (xwu_S 0) (xwu_S 1) :=
    { rd := dI, af := dA, ps := ds, pt := dt, ks := xwdel_K_world 0, kt := xwdel_K_world 1, pre := own }
  refine ⟨xwp_wfNI, ⟨_, _, J, P, _, _, run 0, run 1, kE, differ _ _ 0 1 (by decide) (k2 0) (k2 1), R⟩,
    xwu_S 0, xwu_S 1, xwu_joint, ⟨_, _, hx, hy, fun e => ?_, invokeCnode_rr_all xwdel_ctx dI dA (.deleteCall xwu_slot) D hx hy⟩,
    xwdel_revoke 0, xwdel_revoke 1, dI⟩
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have h := congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e
  simp only [kx, ky] at h
  exact absurd h (by decide)

end

end Fl4Proofs.P4
