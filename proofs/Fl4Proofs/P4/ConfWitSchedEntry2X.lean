/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the witness of `callKernel_rrX2`** on a spurious interrupt (the worlds of
`ConfWitTopWorldX`). Every premise holds, `sev_PreX` on the exits of the event stage included; both runs have a result and the results
differ. The scheduler resumes the current thread here; the switch is witnessed at `scheduleX_rr2` (`ConfWitSchedEntryX`).
**Vacuous here**: `dz` (the domain time is not 0) and `irs` / `irt` (the idle thread has no object). [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfTopKernelSevX
import Fl4Proofs.P4.ConfWitTopWorldX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

theorem xwsev_interruptPre : sev_PreX wAagSX ExL.lo (xtw_e false) (xtw_e true) := by
  have k1 : ∀ b, (xtw_e b).kheap (xtw_e b).curThread = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := xtw_k1
  have chQ : ∀ b, ChQX wAagSX ExL.lo (xtw_e b) := fun b => by
    have i : SilentX wAagSX ExL.lo idleThreadPtr := xwp_silent (by simp [xwp_hiObjs])
    exact ⟨(xtw_refinedE b).domMap, fun _ _ _ ht => absurd ht (List.not_mem_nil), fun _ h => (by cases h), i⟩
  exact { qs := chQ false, qt := chQ true, idle := rfl, cds := ⟨_, k1 false, Or.inr rfl⟩, cdt := ⟨_, k1 true, Or.inr rfl⟩,
          dz := fun h => absurd h (xtw_domTime false), irs := fun _ h => (by cases h), irt := fun _ h => (by cases h) }

/-- **The witness of `callKernel_rrX2`.** -/
theorem xwsev_kernel_witness [X86HwP] : PolicyWfNI wAagSX ∧ wAagSX.DomainsDistinct ∧ PasRefined wAagSX (xtw_st false) ∧
    PasRefined wAagSX (xtw_st true) ∧ xtw_st false ≠ xtw_st true ∧
    (∃ x, x ∈ ((callKernel .interrupt : SMonad DetExt Unit) (xtw_st false)).1) ∧
    (∃ y, y ∈ ((callKernel .interrupt : SMonad DetExt Unit) (xtw_st true)).1) ∧
    ∀ x ∈ ((callKernel .interrupt : SMonad DetExt Unit) (xtw_st false)).1,
      ∀ y ∈ ((callKernel .interrupt : SMonad DetExt Unit) (xtw_st true)).1,
      KernOutX wAagSX ExL.lo x.2 y.2 ∧ PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 := by
  have cr : wAagSX.canRead xwp_t1 := xwp_read (by decide)
  have cs : wAagSX.canRead xwp_s1 := xwp_read (by decide)
  have hy : (xww_tcb xwp_loD xwp_n1 xwp_s1 0).tcbYieldTo = none := rfl
  have hr : (xww_tcb xwp_loD xwp_n1 xwp_s1 0).tcbState = .running := rfl
  have k1 : ∀ b, (xtw_e b).kheap (xtw_e b).curThread = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := xtw_k1
  have act : ∀ b, ActOneX wAagSX (xtw_e b) := fun b =>
    ⟨_, k1 b, hy, fun _ sc h => by rw [show sc = xwp_s1 from (Option.some.inj h).symm]; exact cs⟩
  have run : ∀ b, ∃ x, x ∈ ((callKernel .interrupt : SMonad DetExt Unit) (xtw_st b)).1 := fun b => by
    rw [callKernel_eqX]
    exact ⟨((), xtw_e b), (Except.ok (), xtw_e b), (xtw_ev b).2, ((), xtw_e b), (xtw_schedule b).2, xwsc_act_ex (k1 b) hy hr⟩
  have fin : ∀ b, ∀ x ∈ ((callKernel .interrupt : SMonad DetExt Unit) (xtw_st b)).1, x.2 = xtw_e b := fun b x hx => by
    rw [callKernel_eqX] at hx
    obtain ⟨a, ha, h1⟩ := bind_mem hx
    obtain ⟨c, hc, h2⟩ := bind_mem h1
    rw [(xtw_ev b).1 a ha] at hc
    rw [(xtw_schedule b).1 c hc] at h2
    exact xwsc_act (k1 b) hy hr h2
  refine ⟨xwp_wfNI, xwp_distinct, xtw_refined false, xtw_refined true, xtw_stne, run false, run true, fun x hx y hy' => ?_⟩
  have aw : ∀ b, ((awaken : SMonad DetExt Unit) (xtw_e b)).1 = {((), xtw_e b)} := fun b => xwsc_awaken rfl
  have ck : ∀ b, ((checkDomainTime : SMonad DetExt Unit) (xtw_e b)).1 = {((), xtw_e b)} := fun b => xwsc_chk (xtw_domTime b)
  have ev := fun b => (xtw_ev b).1
  have E := interrupt_rrX wAagSX ExL.lo xtw_reads xtw_affects (xtw_budget false)
    (fun irq h => by rw [xtw_masked _ rfl] at h; cases h)
  have Ee := E _ (xtw_ev false).2 _ (xtw_ev true).2
  have dom : ∀ b p t, (xtw_e b).kheap p = some (.tcb t) → wAagSX.objAbs p ∈ wAagSX.domainAbs t.tcbDomain :=
    fun b => (xtw_refinedE b).domMap
  have chQ : ∀ b, ChQX wAagSX ExL.lo (xtw_e b) := fun b => by
    have i : SilentX wAagSX ExL.lo idleThreadPtr := xwp_silent (by simp [xwp_hiObjs])
    exact ⟨dom b, fun _ _ _ ht => absurd ht (List.not_mem_nil), fun _ h => (by cases h), i⟩
  have two : ∀ a ∈ (evStageX .interrupt (xtw_st false)).1, ∀ c ∈ (evStageX .interrupt (xtw_st true)).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) a.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) c.2).1,
      u = ((), xtw_e false) ∧ v = ((), xtw_e true) := fun a ha c hc u hu v hv => by
    rw [ev false a ha, aw] at hu
    rw [ev true c hc, aw] at hv
    exact ⟨hu, hv⟩
  have three : ∀ a ∈ (evStageX .interrupt (xtw_st false)).1, ∀ c ∈ (evStageX .interrupt (xtw_st true)).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) a.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) c.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      u' = ((), xtw_e false) ∧ v' = ((), xtw_e true) := fun a ha c hc u hu v hv u' hu' v' hv' => by
    obtain ⟨e1, e2⟩ := two a ha c hc u hu v hv
    rw [e1, ck] at hu'
    rw [e2, ck] at hv'
    exact ⟨hu', hv'⟩
  have K := callKernel_rrX2 wAagSX ExL.lo .interrupt (s := xtw_st false) (t := xtw_st true) E
    (fun a ha => by rw [ev false a ha]; exact xtw_inv false) (fun c hc => by rw [ev true c hc]; exact xtw_inv true)
    xwp_distinct xwp_cls
    (fun a ha c hc => by rw [ev false a ha, ev true c hc]; exact xwsev_interruptPre)
    (fun a ha c hc u hu v hv u' hu' v' hv' z hz z' hz' => by
      obtain ⟨e1, e2⟩ := three a ha c hc u hu v hv u' hu' v' hv'
      rw [e1] at hz
      rw [e2] at hz'
      have ez : z = ((), xtw_e false) := hz
      have ez' : z' = ((), xtw_e true) := hz'
      rw [ez, ez']
      exact ⟨_, _, xwp_s1, xwp_s1, k1 false, k1 true, rfl, rfl, Or.inl ⟨rfl, cr, cs⟩, Or.inl ⟨cs, rfl⟩, Iff.rfl⟩)
    (fun a ha z hz => by
      rw [ev false a ha] at hz
      rw [(xtw_schedule false).1 z hz]; exact act false)
    (fun c hc z hz => by
      rw [ev true c hc] at hz
      rw [(xtw_schedule true).1 z hz]; exact act true)
  refine ⟨K x hx y hy', ?_⟩
  rw [fin false x hx, fin true y hy']
  refine ⟨xtw_refinedE false, xtw_refinedE true, fun h => ?_⟩
  have := congrArg (fun s => s.kheap xwp_t2) h
  have k : ∀ b, (xtw_e b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := xtw_k2
  simp only [k] at this
  simp [xaw_t2, xww_tcb] at this

end

end Fl4Proofs.P4
