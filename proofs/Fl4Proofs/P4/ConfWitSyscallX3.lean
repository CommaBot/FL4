/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the system-call witness of `callKernel_rrX`**: `NBSend` to the notification, `schedule`
(resume the current thread) and `activateThread`. Every premise of `callKernel_rrX` holds (the event-stage relation `hE` is shown from the
two runs' one outcomes, not yet from a general `handleEvent` theorem), both runs have a result, the results are `PasRefined` and differ.
`callKernel_rrX` uses [P] `X86HwP`; no other [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitSyscallX2
import Fl4Proofs.P4.ConfTopKernelX
import Fl4Proofs.P4.ConfTopIrqX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

theorem xwsy_okUpd {σ : State DetExt} (h : ∀ p ko, σ.kheap p = some ko → xws_Ok p ko) {q : ObjRef} {o : KernelObject}
    (ho : xws_Ok q o) : ∀ p ko, (updK σ q o).kheap p = some ko → xws_Ok p ko := fun p ko hk => by
  by_cases e : p = q
  · subst e
    obtain rfl : o = ko := by simpa [updK] using hk
    exact ho
  · exact h p ko (by simpa [updK, Function.update_of_ne e] using hk)

theorem xwsy_finOk (b : Bool) : ∀ p ko, (xwsy_fin b).kheap p = some ko → xws_Ok p ko := by
  have t : ∀ x : Tcb, x = xwsy_tcb ∨ x = xwsy_tcbR → xws_Ok xwp_t1 (.tcb x) := fun x h => by
    have o : xws_Ok xwp_t1 (.tcb xwsy_tcb) := ⟨xws_t1Ok.1, fun i c e => xws_t1Ok.2 i c e⟩
    rcases h with rfl | rfl
    · exact o
    · have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
      have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
      have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
      exact ⟨by simp [xww_ObjL, xwsy_tcbR, xwsy_tcb, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, a1, a2, a3], fun i c e => o.2 i c e⟩
  have n : xws_Ok xwp_n1 (.notification xwsy_nt) := ⟨fun s h => (by cases h), fun i c e => (by cases e)⟩
  exact xwsy_okUpd (σ := xwsy_s2 b) (xwsy_okUpd (σ := xwsy_s1 b) (xwsy_okUpd (σ := xwsy_e0 b) (fun _ _ h => xwsy_ok b h)
    (t _ (Or.inr rfl))) n) (t _ (Or.inl rfl))

theorem xwsy_finRef (b : Bool) : PasRefined wAagSX (xwsy_fin b) := xws_refined (xwsy_finOk b) rfl rfl rfl

theorem xwsy_finE : ReadsEquivX wAagSX (xwsy_fin false) (xwsy_fin true) ∧ AffectsEquivX wAagSX ExL.lo (xwsy_fin false) (xwsy_fin true) := by
  have u := updateTimeStamp_rrX wAagSX ExL.lo xwsy_reads xwsy_affects (xne_uts (xwsy_st false)) (xne_uts (xwsy_st true))
  have w : ∀ {s t : State DetExt}, ReadsEquivX wAagSX s t ∧ AffectsEquivX wAagSX ExL.lo s t → ∀ (p : ObjRef) (ko : KernelObject),
      NonArchObj ko → ReadsEquivX wAagSX (updK s p ko) (updK t p ko) ∧ AffectsEquivX wAagSX ExL.lo (updK s p ko) (updK t p ko) :=
    fun h p ko na => ⟨xcb_reads_write h.1 (p := p) (ko := ko) (ko' := ko) na na (fun _ => rfl),
      xcb_affects_write h.2 (p := p) (ko := ko) (ko' := ko) na na (fun _ => rfl)⟩
  exact w (w (w u xwp_t1 (.tcb xwsy_tcbR) trivial) xwp_n1 (.notification xwsy_nt) trivial) xwp_t1 (.tcb xwsy_tcb) trivial

theorem xwsy_fk1 (b : Bool) : (xwsy_fin b).kheap (xwsy_fin b).curThread = some (.tcb xwsy_tcb) := by
  show (updK (xwsy_s2 b) xwp_t1 (.tcb xwsy_tcb)).kheap xwp_t1 = _
  simp [updK]
theorem xwsy_fks (b : Bool) : (xwsy_fin b).kheap xwp_s1 = some (.schedContext xwsy_sc 0) := by
  show Function.update (Function.update (Function.update (xwsy_e0 b).kheap xwp_t1 (some (KernelObject.tcb xwsy_tcbR)))
    xwp_n1 (some (KernelObject.notification xwsy_nt))) xwp_t1 (some (KernelObject.tcb xwsy_tcb)) xwp_s1 = _
  rw [Function.update_of_ne xwsy_ne1.1, Function.update_of_ne xwsy_ne1.2.2.2, Function.update_of_ne xwsy_ne1.1]; exact xwsy_ks b
theorem xwsy_fk2 (b : Bool) : (xwsy_fin b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := by
  have e : xwp_t2 ≠ xwp_t1 ∧ xwp_t2 ≠ xwp_n1 := by decide
  show Function.update (Function.update (Function.update (xwsy_e0 b).kheap xwp_t1 (some (KernelObject.tcb xwsy_tcbR)))
    xwp_n1 (some (KernelObject.notification xwsy_nt))) xwp_t1 (some (KernelObject.tcb xwsy_tcb)) xwp_t2 = _
  rw [Function.update_of_ne e.1, Function.update_of_ne e.2, Function.update_of_ne e.1]; exact xwsy_k2 b

theorem xwsy_scRead (b : Bool) (t : ObjRef) (x : Tcb) (sc : ObjRef) (hk : (xwsy_fin b).kheap t = some (.tcb x))
    (hs : x.tcbSchedContext = some sc) (hr : wAagSX.canRead t) : wAagSX.canRead sc := by
  have e : wAagSX.objAbs sc = wAagSX.objAbs t := (xwsy_finOk b _ _ hk).1.2.2.2.1 sc hs
  unfold PAS.canRead at hr ⊢; rw [e]; exact hr

theorem xwsy_inv (b : Bool) : AwInvX wAagSX ExL.lo (xwsy_fin b) := by
  have rq : (xwsy_fin b).releaseQueue = [] := rfl
  refine ⟨fun t ht => ?_, ?_, (xwsy_finRef b).domMap, fun p h => ?_, fun t ht => ?_, fun t x sc hk hs hr => xwsy_scRead b t x sc hk hs hr⟩
  · rw [rq] at ht; cases ht
  · rw [rq]; exact List.Pairwise.nil
  · cases (show SchedulerAction.resumeCurThread = .switchThread p from h)
  · rw [rq] at ht; cases ht

theorem xwsy_domTime (b : Bool) : (xwsy_fin b).domainTime ≠ 0 := by
  have e : (xwsy_fin b).domainTime = -1 := (xwsy_ts b).2
  rw [e]
  show (-1 : BitVec 64) ≠ 0
  decide

theorem xwsy_sat (b : Bool) : (scAndTimer : SMonad DetExt Unit) (xwsy_fin b) = ({((), xwsy_fin b)}, False) :=
  xtw_scAndTimer (x := xwsy_tcb) (c := xwsy_sc) (n := 0) (xwsy_fk1 b) rfl (xwsy_fks b) rfl

theorem xwsy_schedule (b : Bool) : (∀ x ∈ ((schedule : SMonad DetExt Unit) (xwsy_fin b)).1, x = ((), xwsy_fin b)) ∧
    ((), xwsy_fin b) ∈ ((schedule : SMonad DetExt Unit) (xwsy_fin b)).1 := by
  have aw := xwsc_awaken (σ := xwsy_fin b) rfl
  have ck := xwsc_chk (xwsy_domTime b)
  have sa : (xwsy_fin b).schedulerAction = .resumeCurThread := rfl
  have u : ∀ x ∈ ((schedule : SMonad DetExt Unit) (xwsy_fin b)).1, x = ((), xwsy_fin b) := fun x hx => by
    obtain ⟨a, ha, c, hc, h⟩ := schedule_split hx
    rw [aw] at ha
    rw [show a = ((), xwsy_fin b) from ha, ck] at hc
    rw [show c = ((), xwsy_fin b) from hc] at h
    simp only [sa, armK, xwsy_sat] at h
    exact h
  have ne : ∃ y, y ∈ ((schedule : SMonad DetExt Unit) (xwsy_fin b)).1 := by
    have sat : ∃ y, y ∈ ((scAndTimer : SMonad DetExt Unit) (xwsy_fin b)).1 := ⟨((), xwsy_fin b), by rw [xwsy_sat]; exact rfl⟩
    unfold schedule
    refine xne_bind ⟨((), xwsy_fin b), by rw [aw]; exact rfl⟩ fun a ha => ?_
    rw [aw] at ha
    rw [show a = ((), xwsy_fin b) from ha]
    refine xne_bind ⟨((), xwsy_fin b), by rw [ck]; exact rfl⟩ fun c hc => ?_
    rw [ck] at hc
    rw [show c = ((), xwsy_fin b) from hc]
    refine xne_bind (xne_gets _ _) fun d hd => ?_
    rw [show d = ((xwsy_fin b).curThread, xwsy_fin b) from hd]
    refine xne_bind (xne_gets _ _) fun f hf => ?_
    rw [show f = (schedulable (xwsy_fin b).curThread (xwsy_fin b), xwsy_fin b) from hf]
    refine xne_bind (xne_gets _ _) fun g hg => ?_
    rw [show g = (SchedulerAction.resumeCurThread, xwsy_fin b) from hg]
    dsimp only
    exact sat
  refine ⟨u, ?_⟩
  obtain ⟨y, hy⟩ := ne
  rw [u y hy] at hy
  exact hy

/-- **The system-call witness of `callKernel_rrX`.** -/
theorem xwsy_witness [X86HwP] : PolicyWfNI wAagSX ∧ wAagSX.DomainsDistinct ∧ PasRefined wAagSX (xwsy_st false) ∧
    PasRefined wAagSX (xwsy_st true) ∧ xwsy_st false ≠ xwsy_st true ∧
    (∃ x, x ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (xwsy_st false)).1) ∧
    (∃ y, y ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (xwsy_st true)).1) ∧
    ∀ x ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (xwsy_st false)).1,
      ∀ y ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (xwsy_st true)).1,
      KernOutX wAagSX ExL.lo x.2 y.2 ∧ PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 := by
  have cr : wAagSX.canRead xwp_t1 := xwp_read (by decide)
  have cs : wAagSX.canRead xwp_s1 := xwp_read (by decide)
  have hy : xwsy_tcb.tcbYieldTo = none := rfl
  have hr : xwsy_tcb.tcbState = .running := rfl
  have act : ∀ b, ActOneX wAagSX (xwsy_fin b) := fun b =>
    ⟨_, xwsy_fk1 b, hy, fun _ sc h => by rw [show sc = xwp_s1 from (Option.some.inj h).symm]; exact cs⟩
  have ev := fun b x (h : x ∈ (evStageX (.syscallEvent .sysNBSend) (xwsy_st b)).1) =>
    show x.2 = xwsy_fin b by rw [(xwsy_ev b).1 x h]
  have run : ∀ b, ∃ x, x ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (xwsy_st b)).1 := fun b => by
    rw [callKernel_eqX]
    exact ⟨((), xwsy_fin b), (Except.ok (), xwsy_fin b), (xwsy_ev b).2, ((), xwsy_fin b), (xwsy_schedule b).2,
      xwsc_act_ex (xwsy_fk1 b) hy hr⟩
  have fin : ∀ b, ∀ x ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (xwsy_st b)).1, x.2 = xwsy_fin b := fun b x hx => by
    rw [callKernel_eqX] at hx
    obtain ⟨a, ha, h1⟩ := bind_mem hx
    obtain ⟨c, hc, h2⟩ := bind_mem h1
    rw [ev b a ha] at hc
    rw [(xwsy_schedule b).1 c hc] at h2
    exact xwsc_act (xwsy_fk1 b) hy hr h2
  have ne : xwsy_st false ≠ xwsy_st true := fun h => by
    have := congrArg (fun s => s.kheap xwp_t2) h
    simp only [xwsy_k2] at this
    simp [xaw_t2, xww_tcb] at this
  refine ⟨xwp_wfNI, xwp_distinct, xwsy_refined false, xwsy_refined true, ne, run false, run true, fun x hx y hy' => ?_⟩
  have nsw : ∀ b p, (xwsy_fin b).schedulerAction ≠ .switchThread p := fun b p h => by
    cases (show SchedulerAction.resumeCurThread = .switchThread p from h)
  have aw : ∀ b, ((awaken : SMonad DetExt Unit) (xwsy_fin b)).1 = {((), xwsy_fin b)} := fun b => xwsc_awaken rfl
  have ck : ∀ b, ((checkDomainTime : SMonad DetExt Unit) (xwsy_fin b)).1 = {((), xwsy_fin b)} := fun b => xwsc_chk (xwsy_domTime b)
  have Ee := xwsy_finE
  have sch : schedulable xwp_t1 (xwsy_fin false) = schedulable xwp_t1 (xwsy_fin true) :=
    schedulable_agreeX Ee.1 cr (fun t sc hk hsc => xwsy_scRead false _ t sc hk hsc cr)
  have chQ : ∀ b, ChQX wAagSX ExL.lo (xwsy_fin b) := fun b => by
    have i : SilentX wAagSX ExL.lo idleThreadPtr := xwp_silent (by simp [xwp_hiObjs])
    exact ⟨(xwsy_finRef b).domMap, fun _ _ _ ht => absurd ht (List.not_mem_nil), fun _ h => (by cases h), i⟩
  have two : ∀ a ∈ (evStageX (.syscallEvent .sysNBSend) (xwsy_st false)).1, ∀ c ∈ (evStageX (.syscallEvent .sysNBSend) (xwsy_st true)).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) a.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) c.2).1,
      u = ((), xwsy_fin false) ∧ v = ((), xwsy_fin true) := fun a ha c hc u hu v hv => by
    rw [ev false a ha, aw] at hu
    rw [ev true c hc, aw] at hv
    exact ⟨hu, hv⟩
  have three : ∀ a ∈ (evStageX (.syscallEvent .sysNBSend) (xwsy_st false)).1, ∀ c ∈ (evStageX (.syscallEvent .sysNBSend) (xwsy_st true)).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) a.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) c.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      u' = ((), xwsy_fin false) ∧ v' = ((), xwsy_fin true) := fun a ha c hc u hu v hv u' hu' v' hv' => by
    obtain ⟨e1, e2⟩ := two a ha c hc u hu v hv
    rw [e1, ck] at hu'
    rw [e2, ck] at hv'
    exact ⟨hu', hv'⟩
  have K := callKernel_rrX wAagSX ExL.lo (.syscallEvent .sysNBSend) (s := xwsy_st false) (t := xwsy_st true)
    (fun a ha c hc => by rw [ev false a ha, ev true c hc]; exact Ee)
    (fun a ha => by rw [ev false a ha]; exact xwsy_inv false) (fun c hc => by rw [ev true c hc]; exact xwsy_inv true)
    xwp_distinct xwp_cls
    (fun a ha c hc u hu v hv => by
      obtain ⟨e1, e2⟩ := two a ha c hc u hu v hv
      rw [e1, e2]
      exact ⟨(xwsy_finRef false).domMap, (xwsy_finRef true).domMap, fun p h => absurd h (nsw false p), fun p _ _ h _ _ => absurd h (nsw false p)⟩)
    (fun a ha c hc u hu v hv u' hu' v' hv' => by
      obtain ⟨e1, e2⟩ := three a ha c hc u hu v hv u' hu' v' hv'
      rw [e1, e2]
      exact { act := rfl, nsw := nsw false, ct := Or.inl ⟨rfl, Or.inl cr⟩, qs := chQ false, qt := chQ true, idle := rfl,
              cur := ⟨_, _, xwsy_fk1 false, xwsy_fk1 true, Or.inl ⟨cr, sch, rfl⟩⟩ })
    (fun a ha c hc u hu v hv u' hu' v' hv' z hz z' hz' => by
      obtain ⟨e1, e2⟩ := three a ha c hc u hu v hv u' hu' v' hv'
      rw [e1] at hz
      rw [e2] at hz'
      have ez : z = ((), xwsy_fin false) := hz
      have ez' : z' = ((), xwsy_fin true) := hz'
      rw [ez, ez']
      exact ⟨_, _, xwp_s1, xwp_s1, xwsy_fk1 false, xwsy_fk1 true, rfl, rfl, Or.inl ⟨rfl, cr, cs⟩, Or.inl ⟨cs, rfl⟩, Iff.rfl⟩)
    (fun a ha z hz => by
      rw [ev false a ha] at hz
      rw [(xwsy_schedule false).1 z hz]; exact act false)
    (fun c hc z hz => by
      rw [ev true c hc] at hz
      rw [(xwsy_schedule true).1 z hz]; exact act true)
  refine ⟨K x hx y hy', ?_⟩
  rw [fin false x hx, fin true y hy']
  refine ⟨xwsy_finRef false, xwsy_finRef true, fun h => ?_⟩
  have := congrArg (fun s => s.kheap xwp_t2) h
  simp only [xwsy_fk2] at this
  simp [xaw_t2, xww_tcb] at this

end

end Fl4Proofs.P4
