/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 Wave 2: end-to-end witnesses, the closing lemma and `Call`**. `xwtop2_close`: from an event
whose two runs each have one outcome in which the current thread simply resumes, every premise of `callKernel_event_rr2` holds, both runs
have a result, and the results are `PasRefined` and differ. `xwtop2_call_witness`: `Call` on the notification cap of `ConfWitSyscallX1`
(the signal, then the reply to the caller). [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfWitSyscallX3
import Fl4Proofs.P4.ConfTop2KernelX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

/-- What the state after the event stage looks like when the current thread resumes. -/
structure XwtopFin (x : Tcb) (σ : State DetExt) : Prop where
  ok : ∀ p ko, σ.kheap p = some ko → xws_Ok p ko
  irqN : σ.interruptIrqNode = fun _ => xww_irqN
  cdt : σ.cdt = fun _ => none
  arch : σ.archState = initArchState
  cur : σ.curThread = xwp_t1
  csc : σ.curSc = xwp_s1
  kt : σ.kheap xwp_t1 = some (.tcb x)
  ks : σ.kheap xwp_s1 = some (.schedContext xwsy_sc 0)
  act : σ.schedulerAction = .resumeCurThread
  dom : σ.domainTime = -1
  rq : σ.releaseQueue = []
  rdy : ∀ d p, σ.readyQueues d p = []
  idle : σ.idleThread = idleThreadPtr
  timer : σ.reprogramTimer = false

theorem xwtop2_close [X86HwP] (ev : Event) {s t : State DetExt} (f : Bool → State DetExt) (x : Tcb) (hI : ReadsEquivX wAagSX s t)
    (hA : AffectsEquivX wAagSX ExL.lo s t) (hev : EventPreX wAagSX ExL.lo s t ev) (F : ∀ b, XwtopFin x (f b))
    (hsc : x.tcbSchedContext = some xwp_s1) (hy : x.tcbYieldTo = none) (hr : x.tcbState = .running)
    (run : ∀ b, (∀ z ∈ (evStageX ev (cond b t s)).1, z = (Except.ok (), f b)) ∧ (Except.ok (), f b) ∈ (evStageX ev (cond b t s)).1)
    (h2 : (f false).kheap xwp_t2 ≠ (f true).kheap xwp_t2) :
    (∃ a, a ∈ ((callKernel ev : SMonad DetExt Unit) s).1) ∧ (∃ c, c ∈ ((callKernel ev : SMonad DetExt Unit) t).1) ∧
    ∀ a ∈ ((callKernel ev : SMonad DetExt Unit) s).1, ∀ c ∈ ((callKernel ev : SMonad DetExt Unit) t).1,
      KernOutX wAagSX ExL.lo a.2 c.2 ∧ PasRefined wAagSX a.2 ∧ PasRefined wAagSX c.2 ∧ a.2 ≠ c.2 := by
  have cr : wAagSX.canRead xwp_t1 := xwp_read (by decide)
  have cs : wAagSX.canRead xwp_s1 := xwp_read (by decide)
  have ref : ∀ b, PasRefined wAagSX (f b) := fun b => xws_refined (F b).ok (F b).irqN (F b).cdt (F b).arch
  have k1 : ∀ b, (f b).kheap (f b).curThread = some (.tcb x) := fun b => by rw [(F b).cur]; exact (F b).kt
  have sr : ∀ b t' y sc, (f b).kheap t' = some (.tcb y) → y.tcbSchedContext = some sc → wAagSX.canRead t' → wAagSX.canRead sc :=
    fun b t' y sc hk hs h => by
      have e : wAagSX.objAbs sc = wAagSX.objAbs t' := ((F b).ok _ _ hk).1.2.2.2.1 sc hs
      unfold PAS.canRead at h ⊢; rw [e]; exact h
  have inv : ∀ b, AwInvX wAagSX ExL.lo (f b) := fun b => by
    refine ⟨fun u hu => ?_, ?_, (ref b).domMap, fun p h => ?_, fun u hu => ?_, fun u y sc hk hs h => sr b u y sc hk hs h⟩
    · rw [(F b).rq] at hu; cases hu
    · rw [(F b).rq]; exact List.Pairwise.nil
    · rw [(F b).act] at h; cases h
    · rw [(F b).rq] at hu; cases hu
  have dt : ∀ b, (f b).domainTime ≠ 0 := fun b => by
    rw [(F b).dom]; show (-1 : BitVec 64) ≠ 0; decide
  have aw : ∀ b, ((awaken : SMonad DetExt Unit) (f b)).1 = {((), f b)} := fun b => xwsc_awaken (F b).rq
  have ck : ∀ b, ((checkDomainTime : SMonad DetExt Unit) (f b)).1 = {((), f b)} := fun b => xwsc_chk (dt b)
  have sat : ∀ b, (scAndTimer : SMonad DetExt Unit) (f b) = ({((), f b)}, False) := fun b =>
    xtw_scAndTimer (x := x) (c := xwsy_sc) (n := 0) (k1 b) (by rw [(F b).csc]; exact hsc) (by rw [(F b).csc]; exact (F b).ks) (F b).timer
  have sched : ∀ b, (∀ z ∈ ((schedule : SMonad DetExt Unit) (f b)).1, z = ((), f b)) ∧ ((), f b) ∈ ((schedule : SMonad DetExt Unit) (f b)).1 :=
    fun b => by
      have u : ∀ z ∈ ((schedule : SMonad DetExt Unit) (f b)).1, z = ((), f b) := fun z hz => by
        obtain ⟨a, ha, c, hc, h⟩ := schedule_split hz
        rw [aw] at ha
        rw [show a = ((), f b) from ha, ck] at hc
        rw [show c = ((), f b) from hc] at h
        simp only [(F b).act, armK, sat] at h
        exact h
      have ne : ∃ z, z ∈ ((schedule : SMonad DetExt Unit) (f b)).1 := by
        unfold schedule
        refine xne_bind ⟨((), f b), by rw [aw]; exact rfl⟩ fun a ha => ?_
        rw [aw] at ha
        rw [show a = ((), f b) from ha]
        refine xne_bind ⟨((), f b), by rw [ck]; exact rfl⟩ fun c hc => ?_
        rw [ck] at hc
        rw [show c = ((), f b) from hc]
        refine xne_bind (xne_gets _ _) fun d hd => ?_
        rw [show d = ((f b).curThread, f b) from hd]
        refine xne_bind (xne_gets _ _) fun g hg => ?_
        rw [show g = (schedulable (f b).curThread (f b), f b) from hg]
        refine xne_bind (xne_gets _ _) fun m hm => ?_
        rw [show m = (SchedulerAction.resumeCurThread, f b) from (show m = ((f b).schedulerAction, f b) from hm).trans (by rw [(F b).act])]
        exact ⟨((), f b), by dsimp only; rw [sat]; exact rfl⟩
      obtain ⟨z, hz⟩ := ne
      rw [u z hz] at hz
      exact ⟨u, hz⟩
  have act : ∀ b, ActOneX wAagSX (f b) := fun b => ⟨_, k1 b, hy, fun _ sc h => by
    rw [show sc = xwp_s1 from Option.some.inj (h.symm.trans hsc)]; exact cs⟩
  have evf : ∀ b a, a ∈ (evStageX ev (cond b t s)).1 → a.2 = f b := fun b a h => by rw [(run b).1 a h]
  have ex : ∀ b, ∃ z, z ∈ ((callKernel ev : SMonad DetExt Unit) (cond b t s)).1 := fun b => by
    rw [callKernel_eqX]
    exact ⟨((), f b), (Except.ok (), f b), (run b).2, ((), f b), (sched b).2, xwsc_act_ex (k1 b) hy hr⟩
  have fin : ∀ b, ∀ z ∈ ((callKernel ev : SMonad DetExt Unit) (cond b t s)).1, z.2 = f b := fun b z hz => by
    rw [callKernel_eqX] at hz
    obtain ⟨a, ha, h1⟩ := bind_mem hz
    obtain ⟨c, hc, h2'⟩ := bind_mem h1
    rw [evf b a ha] at hc
    rw [(sched b).1 c hc] at h2'
    exact xwsc_act (k1 b) hy hr h2'
  refine ⟨ex false, ex true, fun a ha c hc => ?_⟩
  have E := event_rrX hI hA hev _ (run false).2 _ (run true).2
  have nsw : ∀ b p, (f b).schedulerAction ≠ .switchThread p := fun b p h => by rw [(F b).act] at h; cases h
  have sch : schedulable xwp_t1 (f false) = schedulable xwp_t1 (f true) :=
    schedulable_agreeX E.1 cr (fun y sc hk h => sr false _ y sc hk h cr)
  have chQ : ∀ b, ChQX wAagSX ExL.lo (f b) := fun b => by
    have i : SilentX wAagSX ExL.lo (f b).idleThread := by rw [(F b).idle]; exact xwp_silent (by simp [xwp_hiObjs])
    exact ⟨(ref b).domMap, fun d p u hu => (by rw [(F b).rdy] at hu; exact absurd hu List.not_mem_nil),
      fun p h => (by rw [(F b).arch] at h; cases h), i⟩
  have two : ∀ a ∈ (evStageX ev s).1, ∀ c ∈ (evStageX ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) a.2).1,
      ∀ v ∈ ((awaken : SMonad DetExt Unit) c.2).1, u = ((), f false) ∧ v = ((), f true) := fun a ha c hc u hu v hv => by
    rw [evf false a ha, aw] at hu
    rw [evf true c hc, aw] at hv
    exact ⟨hu, hv⟩
  have three : ∀ a ∈ (evStageX ev s).1, ∀ c ∈ (evStageX ev t).1, ∀ u ∈ ((awaken : SMonad DetExt Unit) a.2).1,
      ∀ v ∈ ((awaken : SMonad DetExt Unit) c.2).1, ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1,
      ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, u' = ((), f false) ∧ v' = ((), f true) :=
    fun a ha c hc u hu v hv u' hu' v' hv' => by
      obtain ⟨e1, e2⟩ := two a ha c hc u hu v hv
      rw [e1, ck] at hu'
      rw [e2, ck] at hv'
      exact ⟨hu', hv'⟩
  have K := callKernel_event_rr2 wAagSX ExL.lo ev hI hA hev
    (fun a ha => by rw [evf false a ha]; exact inv false) (fun c hc => by rw [evf true c hc]; exact inv true)
    xwp_distinct xwp_cls
    (fun a ha c hc u hu v hv => by
      obtain ⟨e1, e2⟩ := two a ha c hc u hu v hv
      rw [e1, e2]
      exact ⟨(ref false).domMap, (ref true).domMap, fun p h => absurd h (nsw false p), fun p _ _ h _ _ => absurd h (nsw false p)⟩)
    (fun a ha c hc u hu v hv u' hu' v' hv' => by
      obtain ⟨e1, e2⟩ := three a ha c hc u hu v hv u' hu' v' hv'
      rw [e1, e2]
      have c0 : (f false).curThread = xwp_t1 := (F false).cur
      exact { act := by rw [(F false).act, (F true).act], ct := Or.inl ⟨by rw [(F false).cur, (F true).cur], Or.inl (c0 ▸ cr)⟩,
              qs := chQ false, qt := chQ true, idle := by rw [(F false).idle, (F true).idle],
              cur := ⟨x, x, k1 false, by rw [c0]; exact (F true).kt, Or.inl ⟨c0 ▸ cr, by rw [c0]; exact sch, rfl⟩⟩,
              sw := fun p h => absurd h (nsw false p) })
    (fun a ha c hc u hu v hv u' hu' v' hv' z hz z' hz' => by
      obtain ⟨e1, e2⟩ := three a ha c hc u hu v hv u' hu' v' hv'
      have ez : z = ((), f false) := by
        rw [e1] at hz; simp only [(F false).act, armK, sat] at hz; exact hz
      have ez' : z' = ((), f true) := by
        rw [e2] at hz'; simp only [(F true).act, armK, sat] at hz'; exact hz'
      rw [ez, ez']
      have c0 : (f false).curThread = xwp_t1 := (F false).cur
      exact ⟨x, x, xwp_s1, xwp_s1, k1 false, k1 true, hsc, hsc,
        Or.inl ⟨by rw [c0, (F true).cur], c0 ▸ cr, cs⟩, Or.inl ⟨(F false).csc ▸ cs, by rw [(F false).csc, (F true).csc]⟩,
        by rw [(F false).timer, (F true).timer, (F false).csc, (F true).csc]⟩)
    (fun a ha z hz => by
      rw [evf false a ha] at hz
      rw [(sched false).1 z hz]; exact act false)
    (fun c hc z hz => by
      rw [evf true c hc] at hz
      rw [(sched true).1 z hz]; exact act true)
  refine ⟨K a ha c hc, ?_⟩
  rw [fin false a ha, fin true c hc]
  exact ⟨ref false, ref true, fun h => h2 (by rw [h])⟩

end

end Fl4Proofs.P4
