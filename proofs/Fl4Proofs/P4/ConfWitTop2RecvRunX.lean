/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 Wave 2: the receive witness, the event and `callKernel`**: `Wait` on the worlds of
`ConfWitTop2RecvX`; the premises of the general event theorem hold, and `xwtop2_close` gives the end-to-end run. [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfWitTop2RecvX
import Fl4Proofs.P4.ConfWitTop2CallX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

theorem xwtop2_rfinF (b : Bool) : XwtopFin xwtop2_x (xwtop2_rfin b) := by
  have xo : xws_Ok xwp_t1 (.tcb xwtop2_x) := xwtop2_okT xwtop2_x.tcbArch .running (Or.inl rfl)
  have ok : ∀ p ko, (xwtop2_rfin b).kheap p = some ko → xws_Ok p ko :=
    xwsy_okUpd (σ := updK (xwtop2_r0 b) xwp_t1 (.tcb xwtop2_x))
      (xwsy_okUpd (σ := xwtop2_r0 b) (fun p ko h => xwtop2_stOk b p ko h) xo) (xwtop2_nOk _ (Or.inl rfl))
  have kt : (xwtop2_rfin b).kheap xwp_t1 = some (.tcb xwtop2_x) := by
    unfold xwtop2_rfin
    rw [xwtop2_upd, if_neg xwtop2_ne.2.2.1, xwtop2_upd, if_pos rfl]
  have ks : (xwtop2_rfin b).kheap xwp_s1 = some (.schedContext xwsy_sc 0) := by
    unfold xwtop2_rfin
    rw [xwtop2_upd, if_neg xwtop2_ne.2.2.2.2.2.1, xwtop2_upd, if_neg xwsy_ne1.1]; exact xwtop2_rks b
  exact { ok := ok, irqN := rfl, cdt := rfl, arch := rfl, cur := rfl, csc := rfl, kt := kt, ks := ks, act := rfl,
          dom := (xwsy_ts b).2, rq := rfl, rdy := fun _ _ => rfl, idle := rfl, timer := rfl }

theorem xwtop2_rcb (b : Bool) : (true, xwtop2_r0 b) ∈ ((checkBudgetRestart : SMonad DetExt Bool) (xwtop2_r0 b)).1 := by
  have e : ∃ w, w ∈ ((checkBudgetRestart : SMonad DetExt Bool) (xwtop2_r0 b)).1 := by
    unfold checkBudgetRestart
    refine xne_bind ⟨_, xne_checkBudget (xwtop2_suff b)⟩ fun a ha => ?_
    rw [checkBudget_suffX (xwtop2_suff b) ha, xwtop2_nexp]
    refine xne_bind (xne_gets _ _) fun c hc => ?_
    rw [show c = (xwp_t1, xwtop2_r0 b) from hc]
    refine xne_bind ⟨(.running, xwtop2_r0 b), by
      show _ ∈ ((threadGet Tcb.tcbState xwp_t1 : SMonad DetExt ThreadState) (xwtop2_r0 b)).1
      rw [threadGet_eq _ (xwtop2_rk1 b)]; exact rfl⟩ fun d _ => ?_
    unfold NonDet.when
    rw [if_neg (by simp)]
    exact xne_bind (xne_pure _ _) fun _ _ => xne_pure _ _
  obtain ⟨w, hw⟩ := e
  rw [checkBudgetRestart_suffX (xwtop2_suff b) (xwtop2_nexp b) hw] at hw
  exact hw

theorem xwtop2_wbody (b : Bool) : (sysBodyX .sysWait : PMonad DetExt Unit) (xwtop2_r0 b) = ({(Except.ok (), xwtop2_rfin b)}, False) :=
  hiLiftX (xwtop2_recv b)

theorem xwtop2_wuniq (b : Bool) : ∀ z ∈ ((handleEvent (.syscallEvent .sysWait) : PMonad DetExt Unit) (xwtop2_st b)).1,
    z = (Except.ok (), xwtop2_rfin b) := by
  intro z hz
  rw [handleEvent_sysX] at hz
  obtain ⟨a, ha, h1⟩ := bind_mem (show z ∈ ((NonDet.bind (NonDetE.liftE updateTimeStamp : PMonad DetExt Unit) _) (xwtop2_st b)).1 from hz)
  obtain ⟨y, hy, ea⟩ := bind_mem (show a ∈ ((updateTimeStamp >>= fun x => (pure (Except.ok x) : SMonad DetExt (Except Unit Unit))) (xwtop2_st b)).1 from ha)
  rw [uts_mem hy] at ea
  rw [show a = (Except.ok (), xwtop2_r0 b) from ea] at h1
  obtain ⟨c, hc, h2⟩ := bind_mem (show z ∈ ((NonDet.bind (NonDetE.liftE checkBudgetRestart : PMonad DetExt Bool) _) (xwtop2_r0 b)).1 from h1)
  obtain ⟨w, hw, ec⟩ := bind_mem (show c ∈ ((checkBudgetRestart >>= fun x => (pure (Except.ok x) : SMonad DetExt (Except Unit Bool))) (xwtop2_r0 b)).1 from hc)
  rw [checkBudgetRestart_suffX (xwtop2_suff b) (xwtop2_nexp b) hw] at ec
  rw [show c = (Except.ok true, xwtop2_r0 b) from ec] at h2
  have h3 : z ∈ ((sysBodyX .sysWait : PMonad DetExt Unit) (xwtop2_r0 b)).1 := h2
  rw [xwtop2_wbody] at h3
  exact h3

theorem xwtop2_wev (b : Bool) : (∀ x ∈ (evStageX (.syscallEvent .sysWait) (xwtop2_st b)).1, x = (Except.ok (), xwtop2_rfin b)) ∧
    (Except.ok (), xwtop2_rfin b) ∈ (evStageX (.syscallEvent .sysWait) (xwtop2_st b)).1 := by
  have ne : (Except.ok (), xwtop2_rfin b) ∈ ((handleEvent (.syscallEvent .sysWait) : PMonad DetExt Unit) (xwtop2_st b)).1 := by
    rw [handleEvent_sysX]
    refine ⟨(Except.ok (), xwtop2_r0 b), ⟨((), xwtop2_r0 b), xne_uts _, rfl⟩, (Except.ok true, xwtop2_r0 b), ⟨(true, xwtop2_r0 b), xwtop2_rcb b, rfl⟩, ?_⟩
    show _ ∈ ((sysBodyX .sysWait : PMonad DetExt Unit) (xwtop2_r0 b)).1
    rw [xwtop2_wbody]; exact rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · unfold evStageX NonDetE.handleE at hx
    obtain ⟨z, hz, h⟩ := bind_mem (show x ∈ ((ExceptT.run (handleEvent (.syscallEvent .sysWait) : PMonad DetExt Unit) >>= _) (xwtop2_st b)).1 from hx)
    rw [xwtop2_wuniq b z hz] at h
    exact h
  · unfold evStageX NonDetE.handleE
    exact ⟨(Except.ok (), xwtop2_rfin b), ne, rfl⟩

theorem xwtop2_rfront (b : Bool) : FrontPreX wAagSX xwp_t1 (xwtop2_r0 b) :=
  ⟨xws_refined (fun p ko h => xwtop2_stOk b p ko h) rfl rfl rfl, rfl, (xwp_lo (p := xwp_t1) (by decide)).trans rfl,
    xwsy_tcb, xwtop2_rk1 b, rfl⟩

theorem xwtop2_wpre [X86HwP] : EventPreX wAagSX ExL.lo (xwtop2_st false) (xwtop2_st true) (.syscallEvent .sysWait) := by
  refine ⟨fun s1 t1 h1 h2 => ?_, fun _ _ h _ => ?_⟩
  swap
  · cases (Prod.mk.inj (xwtop2_wuniq false _ h)).1
  rw [(Prod.mk.inj (uts_mem h1)).2, (Prod.mk.inj (uts_mem h2)).2]
  refine ⟨Or.inr ⟨⟨xwp_read (p := xwp_s1) (by decide), xwtop2_suff false⟩, xwtop2_nexp false⟩, fun s2 t2 g1 g2 => ?_⟩
  rw [(Prod.mk.inj (checkBudgetRestart_suffX (xwtop2_suff false) (xwtop2_nexp false) g1)).2,
    (Prod.mk.inj (checkBudgetRestart_suffX (xwtop2_suff true) (xwtop2_nexp true) g2)).2]
  show RecvPreX wAagSX true false (xwtop2_r0 false) (xwtop2_r0 true)
  have cr : ∀ x, (xwtop2_r0 false).kheap xwp_t1 = some (.tcb x) → recvCptrX (xwtop2_r0 false) x = xwsy_cref := fun x h => by
    rw [show x = xwsy_tcb from KernelObject.tcb.inj (Option.some.inj (h.symm.trans (xwtop2_rk1 false)))]; rfl
  have one : ∀ c, (Except.ok c, xwtop2_r0 false) ∈ ((lookupCap xwp_t1 xwsy_cref : LFMonad DetExt Cap) (xwtop2_r0 false)).1 →
      c = xwtop2_rcap := fun c h => by
    rw [xwtop2_look] at h
    exact Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp h)).1
  refine { front := xwtop2_rfront false, ipc := fun x hx e bg R hl _ rc hrc => ?_, sig := fun x hx n bg R hl _ => ?_,
           fault := fun x hx f s1 t1 h _ => ?_ }
  · rw [show (xwtop2_r0 false).curThread = xwp_t1 from rfl] at hx hl ⊢
    rw [cr x hx] at hl
    have ec := one _ hl
    unfold xwtop2_rcap at ec
    obtain ⟨rfl, rfl, rfl⟩ := Cap.endpointCap.inj ec
    rw [if_neg (by simp)] at hrc
    have er : rc = .nullCap := Except.ok.inj (Prod.mk.inj (show (Except.ok rc, xwtop2_r0 false) = (Except.ok Cap.nullCap, xwtop2_r0 false) from hrc)).1
    rw [er]
    exact RecvArmX.complete _ xwp_n1 _ _ (xwp_read (by decide)) (xwtop2_cpl false) (xwtop2_cpl true)
  · rw [show (xwtop2_r0 false).curThread = xwp_t1 from rfl] at hx hl
    rw [cr x hx] at hl
    cases one _ hl
  · rw [show (xwtop2_r0 false).curThread = xwp_t1 from rfl] at hx h
    rw [cr x hx, xwtop2_body] at h
    cases (Prod.mk.inj (Set.mem_singleton_iff.mp h)).1

/-- **The receive witness.** -/
theorem xwtop2_recv_witness [X86HwP] : PasRefined wAagSX (xwtop2_st false) ∧ PasRefined wAagSX (xwtop2_st true) ∧
    xwtop2_st false ≠ xwtop2_st true ∧
    (∃ a, a ∈ ((callKernel (.syscallEvent .sysWait) : SMonad DetExt Unit) (xwtop2_st false)).1) ∧
    (∃ c, c ∈ ((callKernel (.syscallEvent .sysWait) : SMonad DetExt Unit) (xwtop2_st true)).1) ∧
    ∀ a ∈ ((callKernel (.syscallEvent .sysWait) : SMonad DetExt Unit) (xwtop2_st false)).1,
      ∀ c ∈ ((callKernel (.syscallEvent .sysWait) : SMonad DetExt Unit) (xwtop2_st true)).1,
      KernOutX wAagSX ExL.lo a.2 c.2 ∧ PasRefined wAagSX a.2 ∧ PasRefined wAagSX c.2 ∧ a.2 ≠ c.2 := by
  have k2 : ∀ b, (xwtop2_st b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := fun b =>
    (xwtop2_at xwtop2_ne.2.2.2.2.2.2.2.2.2.1 xwtop2_ne.2.2.2.2.2.2.2.2.2.2.1 xwtop2_ne.2.2.2.2.2.2.2.2.2.2.2.1 b).trans (xwsy_k2 b)
  have f2 : ∀ b, (xwtop2_rfin b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := fun b => by
    unfold xwtop2_rfin
    rw [xwtop2_upd, if_neg xwtop2_ne.2.2.2.2.2.2.2.2.2.2.2.1, xwtop2_upd, if_neg xwtop2_ne.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact k2 b
  have h2 : (xwtop2_rfin false).kheap xwp_t2 ≠ (xwtop2_rfin true).kheap xwp_t2 := fun h => by
    rw [f2, f2] at h
    simp [xaw_t2, xww_tcb] at h
  have ne : xwtop2_st false ≠ xwtop2_st true := fun h => h2 (by rw [f2, f2, ← k2, ← k2, h])
  exact ⟨xws_refined (xwtop2_stOk false) rfl rfl rfl, xws_refined (xwtop2_stOk true) rfl rfl rfl, ne,
    xwtop2_close (.syscallEvent .sysWait) (s := xwtop2_st false) (t := xwtop2_st true) xwtop2_rfin xwtop2_x xwtop2_stE.1 xwtop2_stE.2
      xwtop2_wpre xwtop2_rfinF rfl rfl rfl (fun b => by cases b <;> exact xwtop2_wev _) h2⟩

end

end Fl4Proofs.P4
