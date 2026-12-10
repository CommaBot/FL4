/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4 TCB, `writeRegisters` resuming a runnable target, the current thread included** (`invokeTcb`, l4v
`invoke_tcb_reads_respects`): the arm `ConfInvTcbSuspResX` excluded (`dest ≠ curThread`).

The target is the current thread and is runnable (or idle) at entry: `restart` does nothing then (`xc4w_restart_nop`), so the register
writes carry `RschPre` through to the final `rescheduleRequired` (`resched_rr`). Premises, all [S]: the target is readable and
`RschPre` holds at entry; the runnable test is on the thread's own state, which both runs share. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvTcbSuspResX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The thread is a runnable TCB. -/
def XcwRun (d : ObjRef) (σ : State DetExt) : Prop := ∃ y, σ.kheap d = some (.tcb y) ∧ runnable y.tcbState

theorem xc4w_restart_nop {d : ObjRef} {σ : State DetExt} (h : XcwRun d σ) :
    (restart d : SMonad DetExt Unit) σ = ({((), σ)}, False) := by
  obtain ⟨x, hk, hr⟩ := h
  unfold restart
  rw [nd_bind_one (getThreadState_eq hk),
    nd_bind_one (show getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d σ = ({(x.tcbSchedContext, σ)}, False) from threadGet_eq _ hk)]
  unfold NonDet.when
  rw [if_neg (fun c => c.1 hr)]
  rfl

theorem xc4w_archWr {d : ObjRef} {σ τ : State DetExt} (h : XcwRun d σ) (w : ArchWr d σ τ) : XcwRun d τ := by
  obtain ⟨y, hy, hr⟩ := h
  obtain ⟨x, ar, hk, rfl⟩ := w
  obtain rfl : x = y := KernelObject.tcb.inj (Option.some.inj (hk.symm.trans hy))
  exact ⟨_, Function.update_self .., hr⟩

theorem xc4w_post {aag : PASX L} {d self : ObjRef} {σ τ : State DetExt} (h : XcwRun d σ ∧ RschPre aag σ)
    (hm : ((), τ) ∈ ((archPostModifyRegisters self d : SMonad DetExt Unit) σ).1) : XcwRun d τ ∧ RschPre aag τ := by
  unfold archPostModifyRegisters NonDet.when at hm
  split_ifs at hm
  · exact ⟨xc4w_archWr h.1 (asUser_wr hm), h.2.archWr (asUser_wr hm)⟩
  · obtain rfl : τ = σ := (Prod.mk.inj (pure_mem hm)).2
    exact h

theorem xc4w_postR {d self : ObjRef} {σ τ : State DetExt} (h : XcwRun d σ)
    (hm : ((), τ) ∈ ((archPostModifyRegisters self d : SMonad DetExt Unit) σ).1) : XcwRun d τ := by
  unfold archPostModifyRegisters NonDet.when at hm
  split_ifs at hm
  · exact xc4w_archWr h (asUser_wr hm)
  · obtain rfl : τ = σ := (Prod.mk.inj (pure_mem hm)).2
    exact h

/-- **`writeRegisters`** resuming the current thread. -/
theorem writeRegisters_resume_cur_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {dest : ObjRef} (hd : aag.canRead dest) (values : List Word) (a : ArchCopyRegisterSets)
    {x : Tcb} (hk : s.kheap dest = some (.tcb x)) (hrun : runnable x.tcbState) (rs : RschPre aag s) :
    ERun aag l (invokeTcb (.writeRegisters dest true values a) : PMonad DetExt (List Data)) s t := by
  have hk' : t.kheap dest = some (.tcb x) := (xcl_kheap hI hA (Or.inl hd)).symm.trans hk
  unfold invokeTcb
  refine liftE_rr ?_
  refine rr_bind (xtcr_gets hI hA hI.curThread) (fun self s1 t1 h1 g1 I1 A1 => ?_)
  obtain ⟨es, e1⟩ := Prod.mk.inj (show (self, s1) = (s.curThread, s) from h1)
  have f1 : t1 = t := (Prod.mk.inj (show (self, t1) = (t.curThread, t) from g1)).2
  rw [e1, f1] at I1 A1 ⊢
  refine rr_bind (xtcr_sanitise I1 A1 dest) (fun b s2 t2 h2 g2 I2 A2 => ?_)
  rw [xtcr_sanitise_state h2, xtcr_sanitise_state g2] at I2 A2 ⊢
  refine rr_bind (asUser_rr I2 A2 hd ?_) (fun _ s3 t3 h3 g3 I3 A3 => ?_)
  · exact UDet.bind (UDet.zipWithM (fun r v => UDet.setRegister r _) _ _) fun _ =>
      UDet.bind (UDet.getRegister _) fun _ => UDet.setRegister _ _
  have p3 : XcwRun dest s3 ∧ RschPre aag s3 := ⟨xc4w_archWr ⟨x, hk, hrun⟩ (asUser_wr h3), rs.archWr (asUser_wr h3)⟩
  have q3 : XcwRun dest t3 := xc4w_archWr ⟨x, hk', hrun⟩ (asUser_wr g3)
  have post : ERun aag l (archPostModifyRegisters self dest : SMonad DetExt Unit) s3 t3 :=
    xtcr_when I3 A3 (fun _ => asUser_rr I3 A3 hd (UDet.setRegister _ _))
  refine rr_bind post (fun _ s4 t4 h4 g4 I4 A4 => ?_)
  have p4 := xc4w_post p3 h4
  have q4 := xc4w_postR q3 g4
  have rest : ∀ σ : State DetExt, XcwRun dest σ → RestPreX aag dest σ := fun σ ⟨y, hy, hr⟩ => ⟨y, hy, fun c => absurd hr c.1⟩
  refine rr_bind (xtcr_when I4 A4 fun _ => restart_rr I4 A4 hd (rest _ p4.1) (rest _ q4)) (fun _ s5 t5 h5 g5 I5 A5 => ?_)
  have e5 : s5 = s4 := by
    unfold NonDet.when at h5
    rw [if_pos rfl, xc4w_restart_nop p4.1] at h5
    exact (Prod.mk.inj (Set.mem_singleton_iff.mp h5)).2
  subst e5
  refine rr_bind (xtcr_when I5 A5 fun _ => resched_rr I5 A5 p4.2) (fun _ _ _ _ _ I6 A6 => ?_)
  exact pureRR I6 A6 _

end

end Fl4Proofs.P4
