/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the witness of FL4's event stage and entry pieces** on the system-call worlds
`xwsy_st` (`NBSend` on a notification cap). `xwflev_pre`: the invoked cap is shared with l4v. `xwflev_kernel`: every premise of
`xflev_callKernel_rr` holds with no timer firing, `fl4CallKernel` runs on both sides, and the exits are related, `PasRefined`
and different. `xwflev_ip`: the `FaultIP` write of the entry runs on both worlds and its results are related and different.
**Not witnessed: `fl4KernelEntrySyscall` as a whole** (these worlds have `FaultIP ≠ NextIP - 2`, so the written state is not one of
them), and a non-empty firing sequence. [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfFl4EntryX
import Fl4Proofs.P4.ConfWitSyscallX3

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

theorem xwflev_pre (b : Bool) : XflevEvPre (xwsy_st b) (.syscallEvent .sysNBSend) := by
  intro s1 h1 s2 h2
  have e1 : s1 = xwsy_e0 b := (Prod.mk.inj (uts_mem h1)).2
  rw [e1] at h2
  have e2 : s2 = xwsy_e0 b := (Prod.mk.inj (checkBudgetRestart_suffX (xwsy_suff b) (xwsy_nexp b) h2)).2
  rw [e2]
  intro cptr s hc
  have k : (xwsy_e0 b).kheap xwp_t1 = some (.tcb xwsy_tcb) := xwsy_k1 b
  have creg : (getCapReg cap_register : SMonad DetExt CapRef) (xwsy_e0 b) = ({(xwsy_cref, xwsy_e0 b)}, False) :=
    getCapReg_eqX (σ := xwsy_e0 b) (x := xwsy_tcb) k cap_register
  rw [creg] at hc
  obtain ⟨ec, es⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hc)
  rw [ec, es]
  refine ⟨fun info s0 mi a s1' fr => ?_, fun h => nomatch h⟩
  have m : (getMessageInfo xwp_t1 : SMonad DetExt MessageInfo) (xwsy_e0 b) = ({(xwsy_mi, xwsy_e0 b)}, False) :=
    getMessageInfo_eq k
  have mi' : (info, s0) ∈ ((getMessageInfo xwp_t1 : SMonad DetExt MessageInfo) (xwsy_e0 b)).1 := mi
  rw [m] at mi'
  obtain ⟨-, es0⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp mi')
  rw [es0] at fr
  obtain ⟨slot, cap, ex, buf⟩ := a
  obtain ⟨-, -, -, -, -, look⟩ := frontX_ok (xwsy_frontPre b) fr
  have look' : (Except.ok (cap, slot), xwsy_e0 b) ∈
      ((lookupCapAndSlot xwp_t1 xwsy_cref : LFMonad DetExt (Cap × CslotPtr)) (xwsy_e0 b)).1 := look
  rw [xwsy_look] at look'
  have e := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp look')).1
  show XflevShared cap
  rw [(Prod.mk.inj e).1]
  exact trivial

theorem xwflev_ip : ∃ x : Tcb, (xwsy_st false).kheap (xwsy_st false).curThread = some (.tcb x) ∧
    fl4SyscallFaultIP (Z := DetExt) xwp_t1 (xwsy_st false) = ({((), xflevIP (xwsy_st false) x)}, False) ∧
    fl4SyscallFaultIP (Z := DetExt) xwp_t1 (xwsy_st true) = ({((), xflevIP (xwsy_st true) x)}, False) ∧
    ReadsEquivX wAagSX (xflevIP (xwsy_st false) x) (xflevIP (xwsy_st true) x) ∧
    AffectsEquivX wAagSX ExL.lo (xflevIP (xwsy_st false) x) (xflevIP (xwsy_st true) x) ∧
    xflevIP (xwsy_st false) x ≠ xflevIP (xwsy_st true) x := by
  have k : ∀ b, (xwsy_st b).kheap xwp_t1 = some (.tcb xwsy_tcb) := xwsy_k1
  have ct : ∀ b, (xwsy_st b).curThread = xwp_t1 := fun _ => rfl
  have cr : wAagSX.canRead (xwsy_st false).curThread := xwp_read (p := xwp_t1) (by decide)
  have kc : (xwsy_st false).kheap (xwsy_st false).curThread = some (.tcb xwsy_tcb) := k false
  obtain ⟨-, I, A⟩ := xflev_ip_rr wAagSX ExL.lo xwsy_reads xwsy_affects cr kc
  refine ⟨xwsy_tcb, kc, xflev_ip_out (k false), xflev_ip_out (k true), I, A, fun h => ?_⟩
  have h2 := congrArg (fun s : State DetExt => s.kheap xwp_t2) h
  have o : ∀ b, (xflevIP (xwsy_st b) xwsy_tcb).kheap xwp_t2 = (xwsy_st b).kheap xwp_t2 := fun b => by
    unfold xflevIP
    rw [updK_kheap, Function.update_of_ne (show xwp_t2 ≠ (xwsy_st b).curThread by rw [ct]; decide)]
  have k2 : ∀ b, (xwsy_st b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := xwsy_k2
  simp only [o, k2] at h2
  simp [xaw_t2, xww_tcb] at h2

/-- **The witness of `xflev_callKernel_rr`.** -/
theorem xwflev_kernel [X86HwP] (rep : Bool) : PolicyWfNI wAagSX ∧ wAagSX.DomainsDistinct ∧ PasRefined wAagSX (xwsy_st false) ∧
    PasRefined wAagSX (xwsy_st true) ∧ xwsy_st false ≠ xwsy_st true ∧
    (∃ x, x ∈ ((fl4CallKernel rep (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (xwsy_st false)).1) ∧
    (∃ y, y ∈ ((fl4CallKernel rep (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (xwsy_st true)).1) ∧
    KernOutX wAagSX ExL.lo (xwsy_fin false) (xwsy_fin true) ∧ PasRefined wAagSX (xwsy_fin false) ∧
    PasRefined wAagSX (xwsy_fin true) ∧ xwsy_fin false ≠ xwsy_fin true := by
  have cr : wAagSX.canRead xwp_t1 := xwp_read (by decide)
  have cs : wAagSX.canRead xwp_s1 := xwp_read (by decide)
  have hy : xwsy_tcb.tcbYieldTo = none := rfl
  have hr : xwsy_tcb.tcbState = .running := rfl
  have act : ∀ b, ActOneX wAagSX (xwsy_fin b) := fun b =>
    ⟨_, xwsy_fk1 b, hy, fun _ sc h => by rw [show sc = xwp_s1 from (Option.some.inj h).symm]; exact cs⟩
  have ev := fun b x (h : x ∈ (xflEv rep (.syscallEvent .sysNBSend) (xwsy_st b)).1) =>
    show x.2 = xwsy_fin b by
      rw [xflev_stage_eq (xwflev_pre b)] at h
      rw [(xwsy_ev b).1 x h]
  have evr : ∀ b, (Except.ok (), xwsy_fin b) ∈ (xflEv rep (.syscallEvent .sysNBSend) (xwsy_st b)).1 := fun b => by
    rw [xflev_stage_eq (xwflev_pre b)]
    exact (xwsy_ev b).2
  have run : ∀ b, ∃ x, x ∈ ((fl4CallKernel rep (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (xwsy_st b)).1 := fun b => by
    rw [xfl_callKernel_eq]
    exact ⟨((), xwsy_fin b), (Except.ok (), xwsy_fin b), evr b, ((), xwsy_fin b), (xfl_awaken_iff _ _).mpr ⟨[], .nil _⟩,
      ((), xwsy_fin b), (xwsy_schedule b).2, xwsc_act_ex (xwsy_fk1 b) hy hr⟩
  have fin : ∀ b, ∀ x ∈ ((xflExit) (xwsy_fin b)).1, x.2 = xwsy_fin b := fun b x hx => by
    unfold xflExit at hx
    obtain ⟨c, hc, h2⟩ := bind_mem hx
    rw [(xwsy_schedule b).1 c hc] at h2
    exact xwsc_act (xwsy_fk1 b) hy hr h2
  have ne : xwsy_st false ≠ xwsy_st true := fun h => by
    have := congrArg (fun s => s.kheap xwp_t2) h
    simp only [xwsy_k2] at this
    simp [xaw_t2, xww_tcb] at this
  refine ⟨xwp_wfNI, xwp_distinct, xwsy_refined false, xwsy_refined true, ne, run false, run true, ?_⟩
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
  have two : ∀ a ∈ (xflEv rep (.syscallEvent .sysNBSend) (xwsy_st false)).1, ∀ c ∈ (xflEv rep (.syscallEvent .sysNBSend) (xwsy_st true)).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) a.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) c.2).1,
      u = ((), xwsy_fin false) ∧ v = ((), xwsy_fin true) := fun a ha c hc u hu v hv => by
    rw [ev false a ha, aw] at hu
    rw [ev true c hc, aw] at hv
    exact ⟨hu, hv⟩
  have three : ∀ a ∈ (xflEv rep (.syscallEvent .sysNBSend) (xwsy_st false)).1, ∀ c ∈ (xflEv rep (.syscallEvent .sysNBSend) (xwsy_st true)).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) a.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) c.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      u' = ((), xwsy_fin false) ∧ v' = ((), xwsy_fin true) := fun a ha c hc u hu v hv u' hu' v' hv' => by
    obtain ⟨e1, e2⟩ := two a ha c hc u hu v hv
    rw [e1, ck] at hu'
    rw [e2, ck] at hv'
    exact ⟨hu', hv'⟩
  have nil : ∀ (σ τ : State DetExt), XflFires [] σ τ → τ = σ := fun σ τ h => by
    cases h
    rfl
  have K := xflev_callKernel_rr wAagSX ExL.lo rep (.syscallEvent .sysNBSend) [] (s := xwsy_st false) (t := xwsy_st true)
    xwsy_reads xwsy_affects xwsy_pre (xwflev_pre false) (xwflev_pre true) (fun _ _ _ _ => trivial)
    (fun a ha u hu => by
      rw [nil _ _ hu, ev false a ha]
      exact xwsy_inv false)
    (fun c hc v hv => by
      rw [nil _ _ hv, ev true c hc]
      exact xwsy_inv true)
    xwp_distinct xwp_cls
    (fun a ha c hc p q hp hq u hu v hv => by
      obtain ⟨e1, e2⟩ := two a ha c hc u (nil _ _ hp ▸ hu) v (nil _ _ hq ▸ hv)
      rw [e1, e2]
      exact ⟨(xwsy_finRef false).domMap, (xwsy_finRef true).domMap, fun p h => absurd h (nsw false p), fun p _ _ h _ _ => absurd h (nsw false p)⟩)
    (fun a ha c hc p q hp hq u hu v hv u' hu' v' hv' => by
      obtain ⟨e1, e2⟩ := three a ha c hc u (nil _ _ hp ▸ hu) v (nil _ _ hq ▸ hv) u' hu' v' hv'
      rw [e1, e2]
      exact { act := rfl, sw := fun p h => absurd h (nsw false p), ct := Or.inl ⟨rfl, Or.inl cr⟩, qs := chQ false, qt := chQ true, idle := rfl,
              cur := ⟨_, _, xwsy_fk1 false, xwsy_fk1 true, Or.inl ⟨cr, sch, rfl⟩⟩ })
    (fun a ha c hc p q hp hq u hu v hv u' hu' v' hv' z hz z' hz' => by
      obtain ⟨e1, e2⟩ := three a ha c hc u (nil _ _ hp ▸ hu) v (nil _ _ hq ▸ hv) u' hu' v' hv'
      rw [e1] at hz
      rw [e2] at hz'
      have ez : z = ((), xwsy_fin false) := hz
      have ez' : z' = ((), xwsy_fin true) := hz'
      rw [ez, ez']
      exact ⟨_, _, xwp_s1, xwp_s1, xwsy_fk1 false, xwsy_fk1 true, rfl, rfl, Or.inl ⟨rfl, cr, cs⟩, Or.inl ⟨cs, rfl⟩, Iff.rfl⟩)
    (fun a ha u hu z hz => by
      rw [nil _ _ hu, ev false a ha] at hz
      rw [(xwsy_schedule false).1 z hz]
      exact act false)
    (fun c hc v hv z hz => by
      rw [nil _ _ hv, ev true c hc] at hz
      rw [(xwsy_schedule true).1 z hz]
      exact act true)
  have ex : ∀ b, ((), xwsy_fin b) ∈ ((xflExit) (xwsy_fin b)).1 := fun b =>
    ⟨((), xwsy_fin b), (xwsy_schedule b).2, xwsc_act_ex (xwsy_fk1 b) hy hr⟩
  have Ko := K _ (evr false) _ (evr true) _ _ (.nil _) (.nil _) _ (ex false) _ (ex true)
  refine ⟨Ko, xwsy_finRef false, xwsy_finRef true, fun h => ?_⟩
  have := congrArg (fun s => s.kheap xwp_t2) h
  simp only [xwsy_fk2] at this
  simp [xaw_t2, xww_tcb] at this

end

end Fl4Proofs.P4
